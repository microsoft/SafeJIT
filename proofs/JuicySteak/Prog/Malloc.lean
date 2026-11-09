/-
The bump allocator of `src/libc/malloc.c`.

`malloc` hands out 16-byte-aligned blocks with a 16-byte header holding the
requested size, carved from a 64 MiB arena `[cur, end)` obtained by `mmap`;
requests above 64 MiB get their own mapping.  `free` is a no-op.

`AllocInv μ c e` says the arena `[c, e)` is fresh zero-filled heap memory
outside the image.  `malloc_spec` shows that a call preserves it, changes no
mapped byte outside its stack frame, the allocator globals and the arena, and
returns either `0` or a fresh zeroed block outside the remaining arena.
-/
import JuicySteak.Prog.Frame

namespace JuicySteak.Image
open JuicySteak.Proc Mem

abbrev curAddr : Addr := &cur#64
abbrev endAddr : Addr := &«end»#64
def heapPerm : Perm := ⟨true, true, false⟩

/-- The bump allocator's state `cur = c`, `end = e`: its free space `[c, e)` is
fresh zero-filled heap memory, outside the image. -/
structure AllocInv (μ : Mem) (c e : Addr) : Prop where
  cur : μ.load curAddr 8 = some c
  end_ : μ.load endAddr 8 = some e
  le : c.toNat ≤ e.toNat
  al : c.toNat % 16 = 0
  range : DataRange c (e.toNat - c.toNat)
  out : e.toNat ≤ &__ehdr_start ∨ stackTop.toNat ≤ c.toNat
  zero : ∀ i < e.toNat - c.toNat, μ (c + BitVec.ofNat 64 i) = some ⟨heapPerm, 0⟩
  /-- the arena lies in the user address space (from `mmap`) -/
  top : e.toNat ≤ 2 ^ 38

/-- The bytes `malloc` may change: its stack frame below `sp`, the globals `end`, `cur`
and `errno`, and the allocator's free space `[c, e)`. -/
def mallocFoot (sp c e : Addr) (a : Addr) : Prop :=
  InR (sp - 48) 48 a ∨ InR endAddr 20 a ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat)

/-- A fresh block `[p, p+n)` from `malloc`, preceded by its 16-byte header. -/
structure Block (μ μ' : Mem) (c e c' e' : Addr) (p : Addr) (n : Nat) : Prop where
  al : p.toNat % 16 = 0
  range : DataRange (p - 16) (n + 16)
  lo : 16 ≤ p.toNat
  hdr : μ'.load (p - 16) 8 = some (BitVec.ofNat 64 n)
  hdrRW : RW μ' (p - 16) 16
  zero : ∀ i < n, μ' (p + BitVec.ofNat 64 i) = some ⟨heapPerm, 0⟩
  /-- the block was unmapped or allocator space before -/
  fresh : ∀ i < n + 16, μ (p - 16 + BitVec.ofNat 64 i) = none ∨
    (c.toNat ≤ (p - 16 + BitVec.ofNat 64 i).toNat ∧ (p - 16 + BitVec.ofNat 64 i).toNat < e.toNat)
  /-- and is disjoint from the remaining allocator space -/
  apart : c' = e' ∨ e'.toNat ≤ (p - 16).toNat ∨ p.toNat + n ≤ c'.toNat
  /-- and lies outside the image and the stack -/
  out : p.toNat + n ≤ &__ehdr_start ∨ stackTop.toNat ≤ (p - 16).toNat
  /-- and in the user address space -/
  top : p.toNat + n ≤ 2 ^ 38

/-- The state after `malloc(n)` returned `p`. -/
structure MallocPost (μ μ' : Mem) (sp c e c' e' : Addr) (n : Nat) (p : Addr) : Prop where
  inv : AllocInv μ' c' e'
  data : RW μ' dataLo dataLen
  text : textSegment.loaded μ'
  frame : Frame μ μ' (mallocFoot sp c e)
  /-- the new allocator space was unmapped or allocator space before -/
  shrink : ∀ i < e'.toNat - c'.toNat, μ (c' + BitVec.ofNat 64 i) = none ∨
    (c.toNat ≤ (c' + BitVec.ofNat 64 i).toNat ∧ (c' + BitVec.ofNat 64 i).toNat < e.toNat)
  block : p = 0 ∨ Block μ μ' c e c' e' p n

/-! ## Facts about the footprint -/

theorem store_apply_out {μ : Mem} {b a : Addr} {m : Nat} {w : BitVec (8 * m)}
    (h : inRange b m a = false) : μ.store b m w a = μ a := by simp [store, h]

theorem mapZero_apply_in {μ : Mem} {b a : Addr} {m : Nat} {p : Perm}
    (h : inRange b m a = true) : μ.mapZero b m p a = some ⟨p, 0⟩ := by simp [mapZero, h]

theorem mapZero_apply_out {μ : Mem} {b a : Addr} {m : Nat} {p : Perm}
    (h : inRange b m a = false) : μ.mapZero b m p a = μ a := by simp [mapZero, h]

/-- Decide `inRange` by arithmetic. -/
macro "in_range" : tactic =>
  `(tactic| (simp only [inRange, decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt]; bvo))

theorem textSegment_vaddr : textSegment.vaddr = &__ehdr_start#64 := rfl
theorem textSegment_memsz : textSegment.memsz = 0x128f4 := rfl

theorem heapPerm_eq : Perm.ofProt 3#64 = heapPerm := rfl

theorem AllocInv.rw {μ : Mem} {c e : Addr} (h : AllocInv μ c e) : RW μ c (e.toNat - c.toNat) := by
  have hb : c.toNat + (e.toNat - c.toNat) ≤ 2 ^ 64 := by have := h.le; bv_omega
  exact ⟨h.range, ⟨hb, fun i hi => ⟨_, h.zero i hi, rfl⟩⟩, ⟨hb, fun i hi => ⟨_, h.zero i hi, rfl⟩⟩⟩

/-- A free range is disjoint from the arena. -/
theorem AllocInv.apart_free {μ : Mem} {c e b : Addr} {L : Nat} (hA : AllocInv μ c e) (hf : μ.free b L)
    (hL : 0 < L) :
    c = e ∨ e.toNat ≤ b.toNat ∨ b.toNat + L ≤ c.toNat := by
  have hle := hA.le
  have hb := hf.1
  by_cases hce : c = e
  · exact .inl hce
  refine .inr (Classical.byContradiction fun hn => ?_)
  obtain ⟨hn1, hn2⟩ := not_or.1 hn
  have hlt : c.toNat < e.toNat := by bv_omega
  by_cases hbc : b.toNat ≤ c.toNat
  · have h1 := hf.2 (c.toNat - b.toNat) (by omega)
    have h2 := hA.zero 0 (by omega)
    rw [show b + BitVec.ofNat 64 (c.toNat - b.toNat) = c + BitVec.ofNat 64 0 by bv_omega] at h1
    rw [h1] at h2; cases h2
  · have h1 := hf.2 0 (by omega)
    have h2 := hA.zero (b.toNat - c.toNat) (by omega)
    rw [show c + BitVec.ofNat 64 (b.toNat - c.toNat) = b + BitVec.ofNat 64 0 by bv_omega] at h2
    rw [h1] at h2; cases h2

/-- A free page-aligned range lies outside the image. -/
theorem free_out_image {μ : Mem} {b : Addr} {L : Nat} (htext : textSegment.loaded μ)
    (hD : RW μ dataLo dataLen) (hf : μ.free b L) (hL : 0 < L) (hal : b.toNat % 4096 = 0) :
    b.toNat + L ≤ &__ehdr_start ∨ stackTop.toNat ≤ b.toNat := by
  have hb := hf.1
  have ht : ∀ i < 0x128f4, μ (&__ehdr_start#64 + BitVec.ofNat 64 i) ≠ none := fun i hi => by
    rw [← textSegment_vaddr, htext i (by rw [textSegment_memsz]; exact hi)]; simp
  have hd : ∀ i < dataLen, μ (dataLo + BitVec.ofNat 64 i) ≠ none := fun i hi => by
    obtain ⟨c, hc, -⟩ := hD.2.1.2 i hi; simp [hc]
  rw [show stackTop.toNat = &__libc_stack_top from rfl]
  by_cases h1 : b.toNat < &__ehdr_start
  · refine .inl (Nat.not_lt.1 fun h2 => ht 0 (by decide) ?_)
    have := hf.2 (&__ehdr_start - b.toNat) (by omega)
    rwa [show b + BitVec.ofNat 64 (&__ehdr_start - b.toNat) = &__ehdr_start#64 + BitVec.ofNat 64 0 by
      bv_omega] at this
  by_cases h2 : b.toNat < &op_names
  · exfalso
    apply ht (b.toNat - &__ehdr_start) (by omega)
    have := hf.2 0 hL
    rwa [show b + BitVec.ofNat 64 0 = &__ehdr_start#64 + BitVec.ofNat 64 (b.toNat - &__ehdr_start) by
      bv_omega] at this
  by_cases h3 : b.toNat < &__libc_stack_top
  · exfalso
    apply hd (b.toNat - &op_names) (by unfold dataLen; omega)
    have := hf.2 0 hL
    rwa [show b + BitVec.ofNat 64 0 = dataLo + BitVec.ofNat 64 (b.toNat - &op_names) by
      unfold dataLo; bv_omega] at this
  · exact .inr (by omega)

/-- Stack bounds of a `malloc` call. -/
def MallocSp (sp : Addr) : Prop :=
  stackLo.toNat + 48 ≤ sp.toNat ∧ sp.toNat ≤ stackTop.toNat ∧ sp.toNat % 16 = 0

theorem AllocInv.frame {μ μ' : Mem} {c e : Addr} {T : Addr → Prop} (hA : AllocInv μ c e)
    (hf : Frame μ μ' T)
    (hT : ∀ a, T a → μ a ≠ none → ¬ InR endAddr 16 a ∧ ¬ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat)) :
    AllocInv μ' c e where
  cur := hf.load hA.cur fun i hi hTa => by
    obtain ⟨cl, hcl⟩ := load_some_mapped hA.cur i hi
    exact (hT _ hTa (by simp [hcl])).1 (by unfold InR; bv_omega)
  end_ := hf.load hA.end_ fun i hi hTa => by
    obtain ⟨cl, hcl⟩ := load_some_mapped hA.end_ i hi
    exact (hT _ hTa (by simp [hcl])).1 (by unfold InR; bv_omega)
  le := hA.le
  al := hA.al
  range := hA.range
  out := hA.out
  zero i hi := hf _ _ (hA.zero i hi) fun hTa => (hT _ hTa (by simp [hA.zero i hi])).2 (by
    have := hA.le; have := hA.range.lt; bv_omega)
  top := hA.top

/-- Assemble `MallocPost` from a frame including fresh bytes. -/
theorem post_of {μ μ' : Mem} {sp c e c' e' p : Addr} {n : Nat} (hA : AllocInv μ c e)
    (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : MallocSp sp)
    (hF : Frame μ μ' fun a => mallocFoot sp c e a ∨ μ a = none) (hK : KeepPerm μ μ')
    (hinv : AllocInv μ' c' e')
    (hshrink : ∀ i < e'.toNat - c'.toNat, μ (c' + BitVec.ofNat 64 i) = none ∨
      (c.toNat ≤ (c' + BitVec.ofNat 64 i).toNat ∧ (c' + BitVec.ofNat 64 i).toNat < e.toNat))
    (hblock : p = 0 ∨ Block μ μ' c e c' e' p n) :
    MallocPost μ μ' sp c e c' e' n p where
  inv := hinv
  data := hD.keep hK
  text := by
    refine Segment.loaded_frame htext hF fun i hi h => h.elim (fun h => ?_) (by rw [htext i hi]; simp)
    rw [textSegment_memsz] at hi
    rw [textSegment_vaddr] at h
    have hout := hA.out; have := hA.le
    unfold MallocSp at hsp; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl] at hsp
    rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
    unfold mallocFoot InR at h
    bv_omega
  frame := hF.of_unmapped
  shrink := hshrink
  block := hblock

theorem RW.sub {μ : Mem} {a b : Addr} {L m : Nat} (h : RW μ a L) (h1 : a.toNat ≤ b.toNat)
    (h2 : b.toNat + m ≤ a.toNat + L) : RW μ b m :=
  ⟨by unfold DataRange; rcases h.1 with h | h <;> omega, can_in h.2.1 h1 h2, can_in h.2.2 h1 h2⟩

theorem readable_of_RW {μ : Mem} {a : Addr} {n : Nat} (h : RW μ a n) : μ.readable a n := h.2.1

/-- Normalise the literal stack bounds. -/
macro "sp_lits" : tactic => `(tactic| (
  try simp only [MallocSp, show stackLo.toNat = &__libc_stack from rfl,
    show stackTop.toNat = &__libc_stack_top from rfl] at *))

/-- The fast path: the block is carved from the arena. -/
theorem fast_post {μ μ1 : Mem} {sp c e need w : Addr} (hA : AllocInv μ c e)
    (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : MallocSp sp)
    (hF : Frame μ μ1 (InR (sp - 48) 48)) (hK : KeepPerm μ μ1)
    (hn : w.toNat + 16 ≤ need.toNat) (hal : need.toNat % 16 = 0)
    (hfit : need.toNat ≤ e.toNat - c.toNat) :
    MallocPost μ ((μ1.store curAddr 8 (need + c)).store c 8 w) sp c e (need + c) e w.toNat (c + 16) := by
  have hle := hA.le
  have hlt := hA.range.lt
  have hout := hA.out
  have hcal := hA.al
  have hAr := hA.rw
  have hD1 : RW μ1 dataLo dataLen := hD.keep hK
  have hA1 : RW μ1 c (e.toNat - c.toNat) := hAr.keep hK
  unfold dataLo dataLen at hD1
  sp_lits
  have hF' : Frame μ ((μ1.store curAddr 8 (need + c)).store c 8 w)
      fun a => mallocFoot sp c e a ∨ μ a = none := by
    refine Frame.trans (Frame.trans (hF.mono fun a h => .inl (.inl h)) (frame_store _ _ _ fun a h => ?_))
      (frame_store _ _ _ fun a h => ?_) <;>
    · simp only [inRange, decide_eq_true_eq] at h
      left; unfold mallocFoot InR; bv_omega
  have hK' : KeepPerm μ ((μ1.store curAddr 8 (need + c)).store c 8 w) :=
    (hK.trans (keepPerm_store _ _ _ _)).trans (keepPerm_store _ _ _ _)
  have hzero : ∀ i, 16 ≤ i → i < e.toNat - c.toNat →
      ((μ1.store curAddr 8 (need + c)).store c 8 w) (c + BitVec.ofNat 64 i) = some ⟨heapPerm, 0⟩ := by
    intro i hi1 hi2
    rw [store_apply_out (by in_range), store_apply_out (by in_range)]
    exact hF _ _ (hA.zero i hi2) (by unfold InR; bv_omega)
  refine post_of hA hD htext hsp hF' hK' ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ (.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  · rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]
    exact load_store_eq _ rfl (by can_any hD1)
  · rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega),
      load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]
    exact hF.load hA.end_ fun i hi => by unfold InR; bv_omega
  · bv_omega
  · bv_omega
  · have := hA.range; unfold DataRange at this ⊢; bv_omega
  · bv_omega
  · intro i hi
    rw [show need + c + BitVec.ofNat 64 i = c + BitVec.ofNat 64 (need.toNat + i) by bv_omega]
    exact hzero _ (by omega) (by bv_omega)
  · exact hA.top
  · intro i hi; right; bv_omega
  · bv_omega
  · rw [show c + 16 - 16 = c by bv_omega]
    have := hA.range; unfold DataRange at this ⊢; bv_omega
  · bv_omega
  · rw [show c + 16 - 16 = c by bv_omega, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact load_store_eq _ rfl (by can_any hA1)
  · rw [show c + 16 - 16 = c by bv_omega]
    exact (hAr.keep hK').sub (by omega) (by omega)
  · intro i hi
    rw [show c + 16 + BitVec.ofNat 64 i = c + BitVec.ofNat 64 (16 + i) by bv_omega]
    exact hzero _ (by omega) (by omega)
  · intro i hi; right; bv_omega
  · right; right; bv_omega
  · bv_omega
  · have := hA.top; bv_omega

theorem RW_mapZero {μ : Mem} {b : Addr} {L : Nat} (h : DataRange b L) :
    RW (μ.mapZero b L heapPerm) b L := by
  have hb := h.lt
  have : ∀ i < L, μ.mapZero b L heapPerm (b + BitVec.ofNat 64 i) = some ⟨heapPerm, 0⟩ := fun i hi =>
    mapZero_apply_in (by simp only [inRange, decide_eq_true_eq]; bv_omega)
  exact ⟨h, ⟨by omega, fun i hi => ⟨_, this i hi, rfl⟩⟩, ⟨by omega, fun i hi => ⟨_, this i hi, rfl⟩⟩⟩

theorem MmapFresh.dataRange {μ : Mem} {b : Addr} {L : Nat} (h : MmapFresh μ b L) : DataRange b L := by
  obtain ⟨-, htop, -, hcl⟩ := h
  unfold DataRange; simp only [Sys.userTop, clintBase, clintSize] at htop hcl; omega

/-- The bytes a failed `malloc` may change: its stack frame, `errno` and unmapped bytes. -/
def failFoot (μ : Mem) (sp : Addr) (a : Addr) : Prop := InR (sp - 48) 48 a ∨ InR errnoAddr 4 a ∨ μ a = none

theorem zero_post {μ μ' : Mem} {sp c e : Addr} {n : Nat} (hA : AllocInv μ c e)
    (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : MallocSp sp)
    (hF : Frame μ μ' (failFoot μ sp)) (hK : KeepPerm μ μ') :
    MallocPost μ μ' sp c e c e n 0 := by
  have hout := hA.out
  have hle := hA.le
  have hlt := hA.range.lt
  refine post_of hA hD htext hsp (hF.mono fun a h => ?_) hK (hA.frame hF fun a h hm => ?_)
    (fun i hi => .inr (by bv_omega)) (.inl rfl)
  · unfold failFoot at h; unfold mallocFoot
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl (by unfold InR errnoAddr at *; bv_omega)))
    · exact .inr h
  · unfold failFoot at h
    sp_lits
    rcases h with h | h | h
    · unfold InR at *; constructor <;> bv_omega
    · unfold InR errnoAddr at *; constructor <;> bv_omega
    · exact absurd h hm

theorem zero_post_errno {μ μ1 : Mem} {sp c e : Addr} {n : Nat} {w : BitVec (8 * 4)} (hA : AllocInv μ c e)
    (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : MallocSp sp)
    (hF : Frame μ μ1 (InR (sp - 48) 48)) (hK : KeepPerm μ μ1) :
    MallocPost μ (μ1.store errnoAddr 4 w) sp c e c e n 0 :=
  zero_post hA hD htext hsp ((hF.mono fun _ h => .inl h).trans (frame_store _ _ _ fun a h => by
    simp only [inRange, decide_eq_true_eq] at h; right; left; unfold InR errnoAddr at *; bv_omega))
    (hK.trans (keepPerm_store _ _ _ _))

theorem zero_post_map {μ μ1 : Mem} {sp c e b : Addr} {n L : Nat} {p : Perm} (hA : AllocInv μ c e)
    (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : MallocSp sp)
    (hF : Frame μ μ1 (InR (sp - 48) 48)) (hK : KeepPerm μ μ1) (hf : μ1.free b L) :
    MallocPost μ (μ1.mapZero b L p) sp c e c e n 0 :=
  zero_post hA hD htext hsp ((hF.mono fun _ h => .inl h).trans (frame_mapZero _ hf))
    (hK.trans (keepPerm_mapZero _ hf))

/-- A request above 64 MiB: the block is a mapping of its own. -/
theorem big_post {μ μ1 : Mem} {sp c e base w : Addr} {L : Nat} (hA : AllocInv μ c e)
    (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : MallocSp sp)
    (hF : Frame μ μ1 (InR (sp - 48) 48)) (hK : KeepPerm μ μ1)
    (hfr : MmapFresh μ1 base L) (_hb0 : base ≠ 0) (hn : w.toNat + 16 ≤ L) :
    MallocPost μ ((μ1.mapZero base L heapPerm).store base 8 w) sp c e c e w.toNat (base + 16) := by
  have hle := hA.le
  have hlt := hA.range.lt
  have hout := hA.out
  have hfree : μ.free base L := free_of_keep hK hfr.2.2.1
  have hR := hfr.dataRange
  have hRlt := hR.lt
  have hbal := hfr.1
  have htop := hfr.2.1
  simp only [Sys.userTop, pageSize] at htop hbal
  have hM : RW (μ1.mapZero base L heapPerm) base L := RW_mapZero hR
  have himg := free_out_image htext hD hfree (by omega) hbal
  sp_lits
  have hFT : Frame μ ((μ1.mapZero base L heapPerm).store base 8 w) (failFoot μ sp) := by
    refine ((hF.mono fun _ h => .inl h).trans (frame_mapZero _ hfr.2.2.1)).trans
      (frame_store _ _ _ fun a h => .inr (.inr (mem_free_none hfree ?_)))
    simp only [inRange, decide_eq_true_eq] at h ⊢; omega
  have hK' : KeepPerm μ ((μ1.mapZero base L heapPerm).store base 8 w) :=
    (hK.trans (keepPerm_mapZero _ hfr.2.2.1)).trans (keepPerm_store _ _ _ _)
  have hZ := zero_post (n := 0) hA hD htext hsp hFT hK'
  refine post_of hA hD htext hsp (hZ.frame.mono fun _ h => .inl h) hK' hZ.inv hZ.shrink
    (.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  · bv_omega
  · rw [show base + 16 - 16 = base by bv_omega]; unfold DataRange at hR ⊢; omega
  · bv_omega
  · rw [show base + 16 - 16 = base by bv_omega, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact load_store_eq _ rfl (by can_any hM)
  · rw [show base + 16 - 16 = base by bv_omega]
    exact (hM.keep (keepPerm_store _ _ _ _)).sub (by omega) (by omega)
  · intro i hi
    rw [store_apply_out (by in_range), mapZero_apply_in (by in_range)]
  · intro i hi; left
    rw [show base + 16 - 16 = base by bv_omega]; exact hfree.2 i (by omega)
  · rcases hA.apart_free hfree (by omega) with h | h | h
    · exact .inl h
    · exact .inr (.inl (by rw [show base + 16 - 16 = base by bv_omega]; exact h))
    · exact .inr (.inr (by bv_omega))
  · bv_omega
  · bv_omega

/-- An exhausted arena: a fresh 64 MiB arena replaces it. -/
theorem refill_post {μ μ1 : Mem} {sp c e base need w : Addr} (hA : AllocInv μ c e)
    (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : MallocSp sp)
    (hF : Frame μ μ1 (InR (sp - 48) 48)) (hK : KeepPerm μ μ1)
    (hfr : MmapFresh μ1 base 0x4000000) (hb0 : base ≠ 0)
    (hn : w.toNat + 16 ≤ need.toNat) (hal : need.toNat % 16 = 0) (hfit : need.toNat ≤ 0x4000000) :
    MallocPost μ ((((μ1.mapZero base 0x4000000 heapPerm).store endAddr 8 (base + 0x4000000#64)).store
      curAddr 8 (need + base)).store base 8 w) sp c e (need + base) (base + 0x4000000#64) w.toNat
      (base + 16) := by
  have hfree : μ.free base 0x4000000 := free_of_keep hK hfr.2.2.1
  have hR := hfr.dataRange
  have hRlt := hR.lt
  have hD1 : RW μ1 dataLo dataLen := hD.keep hK
  have hbal := hfr.1
  have himg := free_out_image htext hD hfree (by decide) hbal
  have htop := hfr.2.1
  simp only [Sys.userTop, pageSize] at htop hbal
  have hM : RW (μ1.mapZero base 0x4000000 heapPerm) base 0x4000000 := RW_mapZero hR
  have hD2 : RW (μ1.mapZero base 0x4000000 heapPerm) dataLo dataLen := hD1.mapZero hfr.2.2.1
  unfold dataLo dataLen at hD1 hD2
  sp_lits
  have hglob : ∀ a, inRange endAddr 8 a = true ∨ inRange curAddr 8 a = true → InR endAddr 20 a := by
    intro a h; simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
  have hF' : Frame μ ((((μ1.mapZero base 0x4000000 heapPerm).store endAddr 8 (base + 0x4000000#64)).store
      curAddr 8 (need + base)).store base 8 w) fun a => mallocFoot sp c e a ∨ μ a = none := by
    refine ((((hF.mono fun _ h => .inl (.inl h)).trans (frame_mapZero _ hfr.2.2.1)).trans
      (frame_store _ _ _ fun a h => .inl (.inr (.inl (hglob a (.inl h)))))).trans
      (frame_store _ _ _ fun a h => .inl (.inr (.inl (hglob a (.inr h)))))).trans
      (frame_store _ _ _ fun a h => .inr (mem_free_none hfree ?_))
    simp only [inRange, decide_eq_true_eq] at h ⊢; omega
  have hK' : KeepPerm μ ((((μ1.mapZero base 0x4000000 heapPerm).store endAddr 8 (base + 0x4000000#64)).store
      curAddr 8 (need + base)).store base 8 w) :=
    (((hK.trans (keepPerm_mapZero _ hfr.2.2.1)).trans (keepPerm_store _ _ _ _)).trans
      (keepPerm_store _ _ _ _)).trans (keepPerm_store _ _ _ _)
  have hzero : ∀ i, 16 ≤ i → i < 0x4000000 →
      ((((μ1.mapZero base 0x4000000 heapPerm).store endAddr 8 (base + 0x4000000#64)).store
        curAddr 8 (need + base)).store base 8 w) (base + BitVec.ofNat 64 i) = some ⟨heapPerm, 0⟩ := by
    intro i hi1 hi2
    rw [store_apply_out (by in_range), store_apply_out (by in_range), store_apply_out (by in_range),
      mapZero_apply_in (by in_range)]
  refine post_of hA hD htext hsp hF' hK' ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ (.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  · rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]
    exact load_store_eq _ rfl (by can_any hD2)
  · rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega),
      load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]
    exact load_store_eq _ rfl (by can_any hD2)
  · bv_omega
  · bv_omega
  · unfold DataRange at hR ⊢; bv_omega
  · bv_omega
  · intro i hi
    rw [show need + base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (need.toNat + i) by bv_omega]
    exact hzero _ (by omega) (by bv_omega)
  · bv_omega
  · intro i hi; left
    rw [show need + base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (need.toNat + i) by bv_omega]
    exact hfree.2 _ (by bv_omega)
  · bv_omega
  · rw [show base + 16 - 16 = base by bv_omega]; unfold DataRange at hR ⊢; omega
  · bv_omega
  · rw [show base + 16 - 16 = base by bv_omega, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact load_store_eq _ rfl (by can_any hM)
  · rw [show base + 16 - 16 = base by bv_omega]
    exact (hM.keep ((keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _) |>.trans
      (keepPerm_store _ _ _ _))).sub (by omega) (by omega)
  · intro i hi
    rw [show base + 16 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (16 + i) by bv_omega]
    exact hzero _ (by omega) (by omega)
  · intro i hi; left
    rw [show base + 16 - 16 = base by bv_omega]; exact hfree.2 i (by omega)
  · right; right; bv_omega
  · bv_omega
  · bv_omega

theorem text_frame {μ μ1 : Mem} {sp : Addr} (htext : textSegment.loaded μ) (hsp : MallocSp sp)
    (hF : Frame μ μ1 (InR (sp - 48) 48)) : textSegment.loaded μ1 := by
  refine Segment.loaded_frame htext hF fun i hi h => ?_
  rw [textSegment_memsz] at hi
  rw [textSegment_vaddr] at h
  unfold MallocSp at hsp; rw [show stackLo.toNat = &__libc_stack from rfl] at hsp
  unfold InR at h; bv_omega

theorem errno_rw {μ μ1 : Mem} (hD : RW μ dataLo dataLen) (hK : KeepPerm μ μ1) : RW μ1 errnoAddr 4 :=
  RW.sub (hD.keep hK) (by decide) (by decide)

theorem pageUp_of_aligned {n : Nat} (h : n % 4096 = 0) : pageUp n = n := by
  unfold pageUp pageSize; omega

def mallocAddr : Addr := &malloc#64

set_option maxHeartbeats 8000000 in
/-- `malloc(n)` keeps the allocator invariant and returns `0` or a fresh block (`MallocPost`). -/
theorem malloc_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : MallocSp (x 2)) (c e : Addr) (hA : AllocInv μ c e)
    (k : ∀ x' μ' c' e', Clobbers x x' callerSaved →
      MallocPost μ μ' (x 2) c e c' e' (x 10).toNat (x' 10) → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨mallocAddr, x, f, μ, os⟩ := by
  have hgp' : x 3 = &vm_global_names+0x738#64 := hgp
  clear hgp
  have hsp' := hsp
  unfold MallocSp at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD
  unfold dataLo dataLen at hD'
  have hcal := hA.al
  have hle := hA.le
  have hlt := hA.range.lt
  have hout := hA.out
  have hAr := hA.rw
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
  unfold mallocAddr
  simp only [BitVec.reduceNot] at k
  wp_step; wp_step; wp_step
  by_cases hsz : 18446744073709547503#64 < x 10
  · rw [if_pos hsz]
    wp_step; wp_step
    exact k _ _ c e (by unfold callerSaved; clobbers) (zero_post hA hD htext hsp (Frame.refl _ _) (KeepPerm.refl _))
  rw [if_neg hsz]
  have hr : x 10 ≤ (x 10 + 15#64 &&& 18446744073709551600#64) ∧
      (x 10 + 15#64 &&& 18446744073709551600#64) ≤ 18446744073709547504#64 ∧
      (x 10 + 15#64 &&& 18446744073709551600#64) + 16#64 ≤ x 10 + 31#64 ∧
      (x 10 + 15#64 &&& 18446744073709551600#64) % 16#64 = 0 := by bv_decide
  wp_step; wp_step; wp_step; wp_step
  rotate_left; rw_pre hD'
  wps hD'
  wps hD'
  wps hD'
  wp_step; wp_step; wp_step; wp_step
  by_cases hbig : 67108864#64 < (x 10 + 15#64 &&& 18446744073709551600#64) + 16#64
  · rw [if_pos hbig]
    have ha1 : 0#64 < ((x 10 + 15#64 &&& 18446744073709551600#64) + 4111#64 &&& 18446744073709547520#64) ∧
        (x 10 + 15#64 &&& 18446744073709551600#64) + 16#64 ≤ ((x 10 + 15#64 &&& 18446744073709551600#64) + 4111#64 &&& 18446744073709547520#64) ∧
        ((x 10 + 15#64 &&& 18446744073709551600#64) + 4111#64 &&& 18446744073709547520#64) % 4096#64 = 0 := by
      bv_decide
    iterate 11 wp_step
    mem_let μ1
    have hK1 : KeepPerm μ μ1 := by keep_perm
    have hF1 : Frame μ μ1 (InR (x 2 - 48) 48) := by stack_frame
    refine mmap_anon_spec n _ f μ1 os (by simp [hx0]) (by simp [hgp']) (errno_rw hD hK1) (text_frame htext hsp hF1) (by simp) ?_ (by simp) (by simp) (by simp) ?_
    · simp only [updX, Nat.reduceEqDiff]
      exact BitVec.lt_def.mp ha1.1
    intro x' μ' hc hres
    simp only [updX, Nat.reduceEqDiff, ↓reduceIte, ne_eq,
      not_false_eq_true, and_true, and_self, heapPerm_eq] at hres
    generalize x 10 + 15#64 &&& 18446744073709551600#64 = r at *
    generalize r + 4111#64 &&& 18446744073709547520#64 = a1 at *
    have ha1' : a1.toNat % 4096 = 0 := by have := ha1.2.2; simp only [bv_umod_eq_zero'] at this; simpa using this
    rw [pageUp_of_aligned ha1'] at hres
    rw [clobbers_eq hc (by decide)]; try simp only [List.foldl]
    rcases hres with ⟨h10, w, rfl⟩ | ⟨hfr, rfl⟩
    · rw [h10]
      pc_simp
      wp_step; wp_step
      rw [if_pos (by decide)]
      simp only [μ1]
      repeat wps hD'
      unfold errnoAddr
      mem_simp hD'
      refine k _ _ c e ?_ (zero_post_errno hA hD htext hsp hF1 hK1)
      unfold callerSaved; clobbers
    · generalize x' 10 = base at *
      have hfree := hfr.2.2.1
      have htop := hfr.2.1
      simp only [Sys.userTop] at htop
      have hM := RW_mapZero (μ := μ1) hfr.dataRange
      simp only [μ1] at *
      pc_simp
      wp_step; wp_step
      rw [if_neg (by intro h; subst h; simp at htop; try omega)]
      wp_step; wp_step
      by_cases hb0 : base = 0
      · subst hb0
        simp only [not_true_eq_false, ↓reduceIte]
        repeat wps hD'
        mem_simp hD'
        refine k _ _ c e ?_ (zero_post_map hA hD htext hsp hF1 hK1 hfree)
        unfold callerSaved; clobbers
      rw [if_pos hb0]
      have h16 : 16 ≤ a1.toNat := by bv_omega
      have hbal : base.toNat % 4096 = 0 := hfr.1
      have himg := free_out_image htext hD (free_of_keep hK1 hfree) (by omega) hbal
      rw [show stackTop.toNat = &__libc_stack_top from rfl] at himg
      wps hM
      repeat wps hD'
      mem_simp hD', hM
      refine k _ _ c e ?_ (big_post hA hD htext hsp hF1 hK1 hfr hb0 ?_)
      · unfold callerSaved; clobbers
      · bvo
  rw [if_neg hbig]
  wps hD'
  wps hD'
  wps hD'
  wps hD'
  wps hD'
  wp_step; wp_step
  mem_simp hD'
  simp only [hA.cur, hA.end_, Option.getD_some]
  by_cases hfit : e - c < (x 10 + 15#64 &&& 18446744073709551600#64) + 16#64
  · rw [if_pos hfit]
    iterate 7 wp_step
    mem_let μ1
    have hK1 : KeepPerm μ μ1 := by keep_perm
    have hF1 : Frame μ μ1 (InR (x 2 - 48) 48) := by stack_frame
    refine mmap_anon_spec n _ f μ1 os (by simp [hx0]) (by simp [hgp']) (errno_rw hD hK1) (text_frame htext hsp hF1) (by simp) (by simp) (by simp) (by simp) (by simp) ?_
    intro x' μ' hc hres
    simp only [updX, Nat.reduceEqDiff, ↓reduceIte, ne_eq,
      not_false_eq_true, and_true, and_self, heapPerm_eq] at hres
    generalize x 10 + 15#64 &&& 18446744073709551600#64 = r at *
    rw [show pageUp (67108864#64 : BitVec 64).toNat = 0x4000000 from rfl] at hres
    rw [clobbers_eq hc (by decide)]; try simp only [List.foldl]
    rcases hres with ⟨h10, w, rfl⟩ | ⟨hfr, rfl⟩
    · rw [h10]
      pc_simp
      wp_step; wp_step
      rw [if_pos (by decide)]
      simp only [μ1]
      repeat wps hD'
      unfold errnoAddr
      mem_simp hD'
      refine k _ _ c e ?_ (zero_post_errno hA hD htext hsp hF1 hK1)
      unfold callerSaved; clobbers
    · generalize x' 10 = base at *
      have hfree := hfr.2.2.1
      have htop := hfr.2.1
      simp only [Sys.userTop] at htop
      have hM := RW_mapZero (μ := μ1) hfr.dataRange
      simp only [μ1] at *
      pc_simp
      wp_step; wp_step
      rw [if_neg (by intro h; subst h; simp at htop; try omega)]
      wp_step; wp_step
      by_cases hb0 : base = 0
      · subst hb0
        simp only [↓reduceIte]
        repeat wps hD'
        mem_simp hD'
        refine k _ _ c e ?_ (zero_post_map hA hD htext hsp hF1 hK1 hfree)
        unfold callerSaved; clobbers
      rw [if_neg hb0]
      have hbal : base.toNat % 4096 = 0 := hfr.1
      have himg := free_out_image htext hD (free_of_keep hK1 hfree) (by omega) hbal
      rw [show stackTop.toNat = &__libc_stack_top from rfl] at himg
      repeat wps hD', hM
      mem_simp hD', hM
      refine k _ _ _ _ ?_ (refill_post hA hD htext hsp hF1 hK1 hfr hb0 ?_ ?_ ?_)
      · unfold callerSaved; clobbers
      · bv_omega
      · bvo
      · bv_omega
  rw [if_neg hfit]
  wp_step; wps hD'
  wps hD'
  wps hD'
  wps hAr
  repeat wps hD'
  mem_simp hD', hAr
  generalize x 10 + 15#64 &&& 18446744073709551600#64 = r at *
  refine k _ _ _ e ?_ (fast_post hA hD htext hsp ?_ ?_ ?_ ?_ ?_)
  · unfold callerSaved; clobbers
  · stack_frame
  · keep_perm
  · bv_omega
  · bvo
  · bv_omega

end JuicySteak.Image
