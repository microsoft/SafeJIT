import JuicySteak.Prog.Malloc

/-!
# calloc, free, realloc

Specs for the remaining allocator entry points (`src/libc/malloc.c`), proven on
the binary on top of `malloc_spec`.
-/

namespace JuicySteak.Image
open JuicySteak.Proc Mem

theorem mulhu_zero {a b : BitVec 64}
    (h : BitVec.extractLsb' 64 64 (BitVec.setWidth 128 a * BitVec.setWidth 128 b) = 0) :
    (a * b).toNat = a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hp : a.toNat * b.toNat < 2 ^ 128 := by
    have := Nat.mul_lt_mul_of_lt_of_lt ha hb; simpa using this
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide : 2^64 < 2^128)),
    Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide : 2^64 < 2^128)), Nat.mod_eq_of_lt hp,
    Nat.shiftRight_eq_div_pow] at h2
  have : a.toNat * b.toNat < 2 ^ 64 := by
    have h3 : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by simpa [← Nat.pow_add] using hp)
    rw [Nat.mod_eq_of_lt h3] at h2
    exact (Nat.div_eq_zero_iff_lt (by decide)).1 h2
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt this]

def callocAddr : Addr := &calloc#64

theorem calloc_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : MallocSp (x 2)) (c e : Addr) (hA : AllocInv μ c e)
    (k : ∀ x' μ' c' e', Clobbers x x' callerSaved →
      MallocPost μ μ' (x 2) c e c' e' ((x 10).toNat * (x 11).toNat) (x' 10) →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨callocAddr, x, f, μ, os⟩ := by
  unfold callocAddr
  wp_step
  by_cases h0 : x 11 = 0
  · rw [if_pos h0]
    wp_step; wp_step
    apply malloc_spec n _ f μ os (by simp [hx0]) (by simpa) hD htext (by simpa) c e hA
    intro x' μ' c' e' hc hp
    refine k x' μ' c' e' (fun j hj => (hc j hj).trans ?_) ?_
    · simp [updX]; intro h; subst h; simp [callerSaved] at hj
    · simpa [h0] using hp
  rw [if_neg h0]
  wp_step; wp_step
  by_cases hov : BitVec.extractLsb' 64 64 (BitVec.setWidth 128 (x 11) * BitVec.setWidth 128 (x 10)) = 0
  · rw [if_neg (by simpa using hov)]
    wp_step; wp_step
    apply malloc_spec n _ f μ os (by simp [hx0]) (by simpa) hD htext (by simpa) c e hA
    intro x' μ' c' e' hc hp
    refine k x' μ' c' e' (fun j hj => (hc j hj).trans ?_) ?_
    · simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      simp [updX, hj]
    · simpa [mulhu_zero hov, Nat.mul_comm] using hp
  rw [if_pos (by simpa using hov)]
  wp_step; wp_step
  simp only [BitVec.reduceNot] at k
  refine k _ μ c e (by unfold callerSaved; clobbers) (zero_post hA hD htext hsp (Frame.refl _ _) (KeepPerm.refl _))

def freeAddr : Addr := &free#64

/-- `free` is a no-op. -/
theorem free_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (k : Wp n ⟨x 1 &&& ~~~1#64, x, f, μ, os⟩) :
    Wp n ⟨freeAddr, x, f, μ, os⟩ := by
  unfold freeAddr
  wp_step
  simpa using k

/-! ### realloc -/

theorem loadList_of_bytes {μ : Mem} : ∀ {n : Nat} {a : Addr} {l : List Byte}, l.length = n →
    (∀ i < n, ∃ c, μ (a + BitVec.ofNat 64 i) = some c ∧ l[i]? = some c.val) → μ.loadList a n = some l
  | 0, _, l, hl, _ => by simp_all [loadList]
  | n + 1, a, l, hl, h => by
    cases l with
    | nil => simp at hl
    | cons b l =>
      obtain ⟨c, hc, hv⟩ := h 0 (by omega)
      simp only [BitVec.add_zero, List.getElem?_cons_zero, Option.some.injEq] at hc hv
      have ih := loadList_of_bytes (μ := μ) (a := a + 1#64) (l := l) (by simpa using hl) fun i hi => by
        obtain ⟨c', h1, h2⟩ := h (i + 1) (by omega)
        refine ⟨c', ?_, by simpa using h2⟩
        rw [show (1#64 : Addr) = BitVec.ofNat 64 1 from rfl, ofNat_add_ofNat, Nat.add_comm]; exact h1
      simp [loadList, hc, ih, hv]

theorem loadList_congr {μ μ' : Mem} : ∀ {n : Nat} {a : Addr},
    (∀ i < n, μ (a + BitVec.ofNat 64 i) = μ' (a + BitVec.ofNat 64 i)) → μ.loadList a n = μ'.loadList a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have h0 := h 0 (by omega); simp only [BitVec.add_zero] at h0
    have ih : μ.loadList (a + 1) n = μ'.loadList (a + 1) n := loadList_congr fun i hi => by
      rw [show (1 : Addr) = BitVec.ofNat 64 1 from rfl, ofNat_add_ofNat, Nat.add_comm]; exact h (i + 1) (by omega)
    simp only [loadList, h0, ih]

theorem loadList_of_readable {μ : Mem} {a : Addr} {n : Nat} (h : μ.readable a n) :
    ∃ l, l.length = n ∧ μ.loadList a n = some l := by
  refine ⟨(List.range n).map fun i => ((μ (a + BitVec.ofNat 64 i)).map Cell.val).getD 0, by simp,
    loadList_of_bytes (by simp) fun i hi => ?_⟩
  obtain ⟨c, hc, -⟩ := h.2 i hi
  exact ⟨c, hc, by simp [List.getElem?_range hi, hc]⟩

theorem Frame.loadList {μ μ' : Mem} {S : Addr → Prop} (hf : Frame μ μ' S) {a : Addr} {m : Nat}
    {l : List Byte} (h : μ.loadList a m = some l) (hS : ∀ i < m, ¬ S (a + BitVec.ofNat 64 i)) :
    μ'.loadList a m = some l := by
  rw [← h]; symm
  refine loadList_congr fun i hi => ?_
  obtain ⟨c, hc, -⟩ := loadList_get h i hi
  rw [hc, hf _ _ hc (hS i hi)]

theorem keepPerm_storeList (μ : Mem) (a : Addr) (bs : List Byte) : KeepPerm μ (μ.storeList a bs) := by
  intro x c h
  have := samePerm_storeList μ a bs x
  rw [h] at this
  cases h' : μ.storeList a bs x with
  | none => rw [h'] at this; cases this
  | some c' => rw [h'] at this; exact ⟨c', rfl, by simpa using this⟩

theorem frame_storeList {μ : Mem} {S : Addr → Prop} (a : Addr) (bs : List Byte)
    (h : ∀ x, (x - a).toNat < bs.length → S x) : Frame μ (μ.storeList a bs) S := by
  intro x c hc hS
  rw [storeList_outside _ _ _ _ fun h' => hS (h x h'), hc]

theorem storeList_apply_in (μ : Mem) (a : Addr) (bs : List Byte) {i : Nat} (hi : i < bs.length)
    (hl : bs.length < 2 ^ 64) :
    μ.storeList a bs (a + BitVec.ofNat 64 i) = (μ (a + BitVec.ofNat 64 i)).map fun c => { c with val := bs.getD i 0 } := by
  simp only [storeList, inRange, decide_eq_true_eq, sub_add_ofNat a (by omega : i < 2 ^ 64), hi, if_true]

theorem loadList_storeList {μ : Mem} {a : Addr} {bs : List Byte} (h : μ.readable a bs.length)
    (hl : bs.length < 2 ^ 64) : (μ.storeList a bs).loadList a bs.length = some bs := by
  refine loadList_of_bytes rfl fun i hi => ?_
  obtain ⟨c, hc, -⟩ := h.2 i hi
  refine ⟨{ c with val := bs.getD i 0 }, by rw [storeList_apply_in μ a bs hi hl, hc]; rfl, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem none_of_keep {μ μ' : Mem} (h : KeepPerm μ μ') {a : Addr} (h' : μ' a = none) : μ a = none := by
  cases hc : μ a with
  | none => rfl
  | some c => obtain ⟨c', h1, -⟩ := h a c hc; rw [h'] at h1; cases h1

theorem Block.rw {μ μ' : Mem} {c e c' e' p : Addr} {n : Nat} (hB : Block μ μ' c e c' e' p n) :
    RW μ' (p - 16) (n + 16) := by
  have hr := hB.range.lt
  have hlo := hB.lo
  have hz : ∀ i < n + 16, 16 ≤ i → μ' (p - 16 + BitVec.ofNat 64 i) = some ⟨heapPerm, 0⟩ := fun i hi h16 => by
    rw [show p - 16 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i - 16) by bv_omega]
    exact hB.zero _ (by omega)
  refine ⟨hB.range, ⟨by omega, fun i hi => ?_⟩, ⟨by omega, fun i hi => ?_⟩⟩
  · by_cases h16 : i < 16
    · exact hB.hdrRW.2.1.2 i h16
    · exact ⟨_, hz i hi (by omega), rfl⟩
  · by_cases h16 : i < 16
    · exact hB.hdrRW.2.2.2 i h16
    · exact ⟨_, hz i hi (by omega), rfl⟩


/-- The bytes `realloc` may change: its frame and `malloc`'s below it, the allocator
globals and the arena. -/
def reallocFoot (sp c e : Addr) (a : Addr) : Prop :=
  InR (sp - 80) 80 a ∨ InR endAddr 20 a ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat)

/-- Stack bounds of a `realloc` call. -/
def ReallocSp (sp : Addr) : Prop :=
  stackLo.toNat + 80 ≤ sp.toNat ∧ sp.toNat ≤ stackTop.toNat ∧ sp.toNat % 16 = 0

/-- A live block `[p, p+m)` from `malloc`: header, accessible, outside the image,
the stack and the arena. -/
structure OldBlock (μ : Mem) (c e p : Addr) (m : Nat) : Prop where
  al : p.toNat % 16 = 0
  hdr : μ.load (p - 16) 8 = some (BitVec.ofNat 64 m)
  rw : RW μ (p - 16) (m + 16)
  lo : 16 ≤ p.toNat
  out : p.toNat + m ≤ &__ehdr_start ∨ stackTop.toNat ≤ (p - 16).toNat
  apart : ∀ a, InR (p - 16) (m + 16) a → ¬ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat)

/-- A fresh block `[r, r+n)` holding a copy of `[p, p+m)` followed by zeros. -/
structure NewBlock (μ μ' : Mem) (c e c' e' p : Addr) (m n : Nat) (r : Addr) : Prop where
  al : r.toNat % 16 = 0
  lo : 16 ≤ r.toNat
  hdr : μ'.load (r - 16) 8 = some (BitVec.ofNat 64 n)
  rw : RW μ' (r - 16) (n + 16)
  copy : μ'.loadList r m = μ.loadList p m
  zero : ∀ i, m ≤ i → i < n → μ' (r + BitVec.ofNat 64 i) = some ⟨heapPerm, 0⟩
  fresh : ∀ i < n + 16, μ (r - 16 + BitVec.ofNat 64 i) = none ∨
    (c.toNat ≤ (r - 16 + BitVec.ofNat 64 i).toNat ∧ (r - 16 + BitVec.ofNat 64 i).toNat < e.toNat)
  apart : c' = e' ∨ e'.toNat ≤ (r - 16).toNat ∨ r.toNat + n ≤ c'.toNat
  out : r.toNat + n ≤ &__ehdr_start ∨ stackTop.toNat ≤ (r - 16).toNat
  top : r.toNat + n ≤ 2 ^ 38

/-- The state after `realloc(p, n)` (with `[p, p+m)` the old block) returned `r`. -/
structure ReallocPost (μ μ' : Mem) (sp c e c' e' p : Addr) (m n : Nat) (r : Addr) : Prop where
  inv : AllocInv μ' c' e'
  data : RW μ' dataLo dataLen
  text : textSegment.loaded μ'
  frame : Frame μ μ' (reallocFoot sp c e)
  shrink : ∀ i < e'.toNat - c'.toNat, μ (c' + BitVec.ofNat 64 i) = none ∨
    (c.toNat ≤ (c' + BitVec.ofNat 64 i).toNat ∧ (c' + BitVec.ofNat 64 i).toNat < e.toNat)
  res : (r = p ∧ p ≠ 0 ∧ n ≤ m ∧ c' = c ∧ e' = e) ∨ r = 0 ∨ NewBlock μ μ' c e c' e' p m n r

theorem ReallocSp.malloc {sp sp1 : Addr} (hsp : ReallocSp sp) (h : sp1 = sp ∨ sp1 = sp - 32) :
    MallocSp sp1 := by
  unfold ReallocSp MallocSp at *; rcases h with rfl | rfl <;> bv_omega

/-- `realloc`'s result is `malloc`'s, called with `sp1` from memory `μ1`. -/
theorem post_of_malloc {μ μ1 μ2 : Mem} {sp sp1 c e c' e' p q : Addr} {n : Nat}
    (hsp : ReallocSp sp) (hsp1 : sp1 = sp ∨ sp1 = sp - 32)
    (hF : Frame μ μ1 (InR (sp - 32) 32)) (hK : KeepPerm μ μ1)
    (hM : MallocPost μ1 μ2 sp1 c e c' e' n q) :
    ReallocPost μ μ2 sp c e c' e' p 0 n q where
  inv := hM.inv
  data := hM.data
  text := hM.text
  frame := (hF.mono fun a h => .inl (by unfold ReallocSp at hsp; unfold InR at *; bv_omega)).trans
    (hM.frame.mono fun a h => by
      unfold ReallocSp at hsp; unfold mallocFoot at h; unfold reallocFoot
      rcases h with h | h
      · left; rcases hsp1 with rfl | rfl <;> (unfold InR at *; bv_omega)
      · exact .inr h)
  shrink i hi := (hM.shrink i hi).imp_left (none_of_keep hK)
  res := by
    rcases hM.block with h | hB
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨hB.al, hB.lo, hB.hdr, hB.rw, by simp [Mem.loadList], fun i _ hi => hB.zero i hi,
        fun i hi => (hB.fresh i hi).imp_left (none_of_keep hK), hB.apart, hB.out, hB.top⟩)

/-- `realloc` returned the old block. -/
theorem post_same {μ μ1 : Mem} {sp c e p : Addr} {m n : Nat} (hA : AllocInv μ c e)
    (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : ReallocSp sp)
    (hF : Frame μ μ1 (InR (sp - 32) 32)) (hK : KeepPerm μ μ1) (hp : p ≠ 0) (hn : n ≤ m) :
    ReallocPost μ μ1 sp c e c e p m n p := by
  have hZ := zero_post (n := 0) hA hD htext (hsp.malloc (.inl rfl))
    (hF.mono fun a h => .inl (by unfold ReallocSp at hsp; unfold InR at *; bv_omega)) hK
  exact ⟨hZ.inv, hZ.data, hZ.text, hF.mono fun a h => .inl (by unfold ReallocSp at hsp; unfold InR at *; bv_omega),
    hZ.shrink, .inl ⟨rfl, hp, hn, rfl, rfl⟩⟩


theorem Frame.can {μ μ' : Mem} {S : Addr → Prop} (hf : Frame μ μ' S) {P : Perm → Bool} {a : Addr} {m : Nat}
    (h : μ.can P a m) (hS : ∀ i < m, ¬ S (a + BitVec.ofNat 64 i)) : μ'.can P a m :=
  ⟨h.1, fun i hi => let ⟨c, hc, hp⟩ := h.2 i hi; ⟨c, hf _ _ hc (hS i hi), hp⟩⟩

theorem OldBlock.apart_foot {μ : Mem} {c e p sp : Addr} {m : Nat} (hO : OldBlock μ c e p m)
    (hsp : ReallocSp sp) : ∀ i < m, ¬ reallocFoot sp c e (p + BitVec.ofNat 64 i) := by
  intro i hi h
  have hr := hO.rw.1.lt; have hlo := hO.lo; have hout := hO.out
  have hap := hO.apart (p + BitVec.ofNat 64 i) (by unfold InR; bv_omega)
  unfold ReallocSp at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
  unfold reallocFoot InR at h
  bv_omega

theorem NewBlock.disjoint {μ μ2 : Mem} {c e c' e' p q : Addr} {m n : Nat}
    (hN : NewBlock μ μ2 c e c' e' p 0 n q) (hO : OldBlock μ c e p m) (hm : m < n) : Disjoint q m p m := by
  unfold Disjoint
  have hr := hO.rw.1.lt; have hlo := hO.lo; have hqlo := hN.lo; have hqr := hN.rw.1.lt
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨i, j, hi, hj, heq⟩ : ∃ i j, i < n + 16 ∧ j < m ∧
      q - 16 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 j := by
    by_cases hqp : q.toNat ≤ p.toNat
    · exact ⟨p.toNat - q.toNat + 16, 0, by omega, by omega, by bv_omega⟩
    · exact ⟨16, q.toNat - p.toNat, by omega, by omega, by bv_omega⟩
  obtain ⟨cl, hcl, -⟩ := hO.rw.2.1.2 (j + 16) (by omega)
  rw [show p - 16 + BitVec.ofNat 64 (j + 16) = p + BitVec.ofNat 64 j by bv_omega] at hcl
  rcases hN.fresh i hi with h | h
  · rw [heq, hcl] at h; cases h
  · rw [heq] at h; exact hO.apart _ (by unfold InR; bv_omega) h

/-- What `memcpy` needs to copy the old block into the new one. -/
theorem copy_pre {μ μ2 : Mem} {sp c e c' e' p q : Addr} {m n : Nat} (hsp : ReallocSp sp)
    (hR : ReallocPost μ μ2 sp c e c' e' p 0 n q) (hN : NewBlock μ μ2 c e c' e' p 0 n q)
    (hO : OldBlock μ c e p m) (hm : m < n) :
    ∃ bs : List Byte, bs.length = m ∧ μ.loadList p m = some bs ∧ μ2.loadList p bs.length = some bs ∧
      DataRange p bs.length ∧ μ2.readable p bs.length ∧ RW μ2 q bs.length ∧
      Disjoint q bs.length p bs.length := by
  have hr := hO.rw.1.lt; have hlo := hO.lo
  have hrd : μ.readable p m := can_in hO.rw.2.1 (by bv_omega) (by bv_omega)
  obtain ⟨bs, hl, hbs⟩ := loadList_of_readable hrd
  subst hl
  refine ⟨bs, rfl, hbs, hR.frame.loadList hbs (hO.apart_foot hsp), ?_, hR.frame.can hrd (hO.apart_foot hsp),
    hN.rw.sub (by have := hN.lo; bv_omega) (by have := hN.lo; bv_omega), hN.disjoint hO hm⟩
  have := hO.rw.1; unfold DataRange at this ⊢; bv_omega

/-- `realloc` copied the old block into the new one. -/
theorem post_copy {μ μ2 : Mem} {sp c e c' e' p q : Addr} {m n : Nat} {bs : List Byte}
    (hR : ReallocPost μ μ2 sp c e c' e' p 0 n q) (hN : NewBlock μ μ2 c e c' e' p 0 n q)
    (hm : m < n) (hbs : μ.loadList p m = some bs) (hlen : bs.length = m) :
    ReallocPost μ (μ2.storeList q bs) sp c e c' e' p m n q := by
  have hqr := hN.rw.1.lt; have hqlo := hN.lo; have hout := hN.out; have hap := hN.apart
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
  have hF3 : Frame μ2 (μ2.storeList q bs) (InR q m) :=
    frame_storeList q bs fun x h => by unfold InR; bv_omega
  have hK3 := keepPerm_storeList μ2 q bs
  refine ⟨hR.inv.frame hF3 fun a h _ => ?_, hR.data.keep hK3, ?_, ?_, hR.shrink, .inr (.inr ⟨hN.al, hN.lo, ?_,
    hN.rw.keep hK3, ?_, fun i hi1 hi2 => ?_, hN.fresh, hN.apart, hN.out, hN.top⟩)⟩
  · unfold InR at *; rcases hap with h' | h' | h' <;> (subst_vars; constructor <;> bv_omega)
  · refine Segment.loaded_frame hR.text hF3 fun i hi h => ?_
    rw [textSegment_memsz] at hi
    rw [textSegment_vaddr] at h
    unfold InR at h; bv_omega
  · refine Frame.of_unmapped ((hR.frame.mono fun _ h => .inl h).trans (hF3.mono fun a h => ?_))
    have h' := hN.fresh (a.toNat - (q - 16).toNat) (by unfold InR at h; bv_omega)
    rw [show q - 16 + BitVec.ofNat 64 (a.toNat - (q - 16).toNat) = a by unfold InR at h; bv_omega] at h'
    rcases h' with h' | h'
    · exact .inr h'
    · exact .inl (.inr (.inr h'))
  · exact hF3.load hN.hdr fun i hi h => by unfold InR at h; bv_omega
  · rw [hbs, ← hlen]
    exact loadList_storeList (can_in hN.rw.2.1 (by bv_omega) (by bv_omega)) (by bv_omega)
  · rw [storeList_outside _ _ _ _ (by rw [sub_add_ofNat q (by omega)]; omega)]
    exact hN.zero i (Nat.zero_le _) hi2


theorem malloc_pre {μ μ1 : Mem} {sp c e : Addr} (hA : AllocInv μ c e) (hD : RW μ dataLo dataLen)
    (htext : textSegment.loaded μ) (hsp : ReallocSp sp)
    (hF : Frame μ μ1 (InR (sp - 32) 32)) (hK : KeepPerm μ μ1) :
    AllocInv μ1 c e ∧ RW μ1 dataLo dataLen ∧ textSegment.loaded μ1 := by
  have hF' : Frame μ μ1 (InR (sp - 48) 48) :=
    hF.mono fun a h => by unfold ReallocSp at hsp; unfold InR at *; bv_omega
  have hZ := zero_post (n := 0) hA hD htext (hsp.malloc (.inl rfl)) (hF'.mono fun _ h => .inl h) hK
  exact ⟨hZ.inv, hZ.data, hZ.text⟩

/-- `Clobbers x x' callerSaved` for `x'` an `updX` chain restoring `ra`, `sp`, `s0`, `s1`, `s2`. -/
macro "saved_regs" : tactic => `(tactic| focus
  intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  by_cases a1 : j = 1
  · subst a1; simp [updX]
  by_cases a2 : j = 2
  · subst a2; simp [updX]; try bv_omega
  by_cases a8 : j = 8
  · subst a8; simp [updX]
  by_cases a9 : j = 9
  · subst a9; simp [updX]
  by_cases a18 : j = 18
  · subst a18; simp [updX]
  simp [updX, hj, a1, a2, a8, a9, a18])

/-- `realloc`'s saved registers survive the inner `malloc`. -/
theorem stack_load_malloc {μ1 μ2 : Mem} {sp sp1 c e c' e' q a : Addr} {n : Nat} {v : BitVec (8 * 8)}
    (hM : MallocPost μ1 μ2 sp1 c e c' e' n q) (hA : AllocInv μ1 c e) (hsp : ReallocSp sp)
    (hsp1 : sp1 = sp - 32) (ha : sp1.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ sp.toNat)
    (h : μ1.load a 8 = some v) : μ2.load a 8 = some v :=
  hM.frame.load h fun i hi hf => by
    have := hA.out; have := hA.le
    subst hsp1
    unfold ReallocSp at hsp
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
    rw [show stackTop.toNat = &__libc_stack_top from rfl] at *
    unfold mallocFoot InR at hf; bv_omega

/-- ... and the copy into the new block. -/
theorem stack_load_copy {μ μ2 : Mem} {sp c e c' e' p q a : Addr} {n : Nat} {bs : List Byte}
    {v : BitVec (8 * 8)} (hN : NewBlock μ μ2 c e c' e' p 0 n q) (hlen : bs.length ≤ n)
    (hsp : ReallocSp sp) (ha : sp.toNat - 32 ≤ a.toNat ∧ a.toNat + 8 ≤ sp.toNat)
    (h : μ2.load a 8 = some v) : (μ2.storeList q bs).load a 8 = some v := by
  have hqr := hN.rw.1.lt; have hqlo := hN.lo; have hout := hN.out
  unfold ReallocSp at hsp
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
  exact (frame_storeList (S := InR q bs.length) q bs fun x h => by unfold InR; bv_omega).load h
    fun i hi hf => by unfold InR at hf; bv_omega

theorem ReallocPost.null {μ μ' : Mem} {sp c e c' e' p : Addr} {m n : Nat}
    (h : ReallocPost μ μ' sp c e c' e' p 0 n 0) : ReallocPost μ μ' sp c e c' e' p m n 0 :=
  ⟨h.inv, h.data, h.text, h.frame, h.shrink, .inr (.inl rfl)⟩

def reallocAddr : Addr := &realloc#64

set_option maxHeartbeats 4000000 in
theorem realloc_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : ReallocSp (x 2)) (c e : Addr) (hA : AllocInv μ c e) (m : Nat)
    (hold : x 10 = 0 ∧ m = 0 ∨ x 10 ≠ 0 ∧ OldBlock μ c e (x 10) m)
    (k : ∀ x' μ' c' e', Clobbers x x' callerSaved →
      ReallocPost μ μ' (x 2) c e c' e' (x 10) m (x 11).toNat (x' 10) →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨reallocAddr, x, f, μ, os⟩ := by
  have hsp' := hsp
  unfold ReallocSp at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD
  unfold dataLo dataLen at hD'
  unfold reallocAddr
  simp only [BitVec.reduceNot] at k
  wp_step
  wps hD'
  wps hD'
  wp_step; wp_step; wp_step
  by_cases hp : x 10 = 0
  · have hm : m = 0 := by rcases hold with h | h; exact h.2; exact absurd hp h.1
    subst hm
    rw [if_pos hp]
    wps hD'
    wps hD'
    wp_step; wp_step
    mem_let μ1
    have hK1 : KeepPerm μ μ1 := by keep_perm
    have hF1 : Frame μ μ1 (InR (x 2 - 32) 32) := by stack_frame
    obtain ⟨hA1, hD1, ht1⟩ := malloc_pre hA hD htext hsp hF1 hK1
    simp only [μ1] at *
    mem_simp hD'
    have h2 : x 2 + 18446744073709551584#64 + 32#64 = x 2 := by bv_omega
    apply malloc_spec n _ f _ os (by simp [hx0]) (by simp only [updX, Nat.reduceEqDiff]; exact hgp) hD1 ht1
      (by simpa [h2] using hsp.malloc (.inl rfl)) c e hA1
    intro x' μ' c' e' hc hM
    simp only [h2] at hM
    have hcl : Clobbers x x' callerSaved := fun j hj => (hc j hj).trans (by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      by_cases a2 : j = 2; · simp [updX, a2, h2]
      by_cases a1 : j = 1; · simp [updX, a1]
      by_cases a8 : j = 8; · simp [updX, a8]
      simp [updX, a1, a2, a8, hj])
    simpa [updX] using k x' μ' c' e' hcl (post_of_malloc hsp (.inl rfl) hF1 hK1 hM)
  obtain ⟨-, hO⟩ := hold.resolve_left (fun h => hp h.1)
  rw [if_neg hp]
  have hr := hO.rw.1.lt
  have hlo := hO.lo
  have hout := hO.out
  have hOrw := hO.rw
  have hal := hO.al
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
  wps hD'
  wps hOrw
  wps hD'
  wp_step
  mem_simp hD'
  have hh : μ.load (x 10 + 18446744073709551600#64) 8 = some (BitVec.ofNat 64 m) := by
    rw [← hO.hdr, BitVec.sub_eq_add_neg]; rfl
  rw [hh, Option.getD_some]
  wp_step
  have hm64 : m < 2 ^ 64 := by omega
  by_cases hlt : BitVec.ofNat 64 m < x 11
  · rw [if_pos hlt]
    have hmn : m < (x 11).toNat := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64] at hlt; omega
    have hs32 : x 2 + 18446744073709551584#64 = x 2 - 32 := by bv_omega
    wp_step
    mem_let μ1
    have hK1 : KeepPerm μ μ1 := by keep_perm
    have hF1 : Frame μ μ1 (InR (x 2 - 32) 32) := by stack_frame
    obtain ⟨hA1, hD1, ht1⟩ := malloc_pre hA hD htext hsp hF1 hK1
    have hl0 : μ1.load (x 2 + 18446744073709551584#64) 8 = some (x 18) := by simp only [μ1]; mem_simp hD'
    have hl8 : μ1.load (x 2 + 18446744073709551584#64 + 8#64) 8 = some (x 9) := by simp only [μ1]; mem_simp hD'
    have hl16 : μ1.load (x 2 + 18446744073709551584#64 + 16#64) 8 = some (x 8) := by simp only [μ1]; mem_simp hD'
    have hl24 : μ1.load (x 2 + 18446744073709551584#64 + 24#64) 8 = some (x 1) := by simp only [μ1]; mem_simp hD'
    apply malloc_spec n _ f μ1 os (by simp [hx0]) (by simp only [updX, Nat.reduceEqDiff]; exact hgp) hD1 ht1
      (by simpa [hs32] using hsp.malloc (.inr rfl)) c e hA1
    intro x' μ2 c' e' hc hM
    clear_value μ1
    simp [updX] at hM
    have hR := post_of_malloc (p := x 10) hsp (.inr hs32) hF1 hK1 hM
    rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
    pc_simp
    wp_step; wp_step
    have hD2 := hM.data
    unfold dataLo dataLen at hD2
    have hm0 := stack_load_malloc hM hA1 hsp hs32 ⟨by bv_omega, by bv_omega⟩ hl0
    have hm8 := stack_load_malloc hM hA1 hsp hs32 ⟨by bv_omega, by bv_omega⟩ hl8
    have hm16 := stack_load_malloc hM hA1 hsp hs32 ⟨by bv_omega, by bv_omega⟩ hl16
    have hm24 := stack_load_malloc hM hA1 hsp hs32 ⟨by bv_omega, by bv_omega⟩ hl24
    by_cases hq : x' 10 = 0
    · rw [if_pos hq]
      repeat wps hD2
      simp only [hm0, hm8, hm16, hm24, Option.getD_some]
      rw [hq] at hR
      refine k _ _ c' e' ?_ (by simpa [updX, hq] using hR.null (m := m))
      saved_regs
    rw [if_neg hq]
    have hN : NewBlock μ μ2 c e c' e' (x 10) 0 (x 11).toNat (x' 10) := by
      rcases hR.res with h | h | h
      · omega
      · exact absurd h hq
      · exact h
    obtain ⟨bs, hlen, hbs, hbs2, hdr, hrd, hrw, hdis⟩ := copy_pre hsp hR hN hO hmn
    wp_step; wp_step; wp_step
    apply memcpy_spec n _ f μ2 os (by simp [updX, hx0]) bs
      (by simp [updX, hlen, Nat.mod_eq_of_lt hm64]) (by simpa [updX] using hbs2)
      (by simpa [updX] using hdr) (by simpa [updX] using hrd) (by simpa [updX] using hrw)
      (by simpa [updX] using hdis)
    intro x'' hc2
    rw [clobbers_eq hc2 (by decide)]; simp only [List.foldl]
    pc_simp
    have hK3 := keepPerm_storeList μ2 (x' 10) bs
    have hD3 := hM.data.keep hK3
    unfold dataLo dataLen at hD3
    have hc0 := stack_load_copy (bs := bs) hN (by omega) hsp ⟨by bv_omega, by bv_omega⟩ hm0
    have hc8 := stack_load_copy (bs := bs) hN (by omega) hsp ⟨by bv_omega, by bv_omega⟩ hm8
    have hc16 := stack_load_copy (bs := bs) hN (by omega) hsp ⟨by bv_omega, by bv_omega⟩ hm16
    have hc24 := stack_load_copy (bs := bs) hN (by omega) hsp ⟨by bv_omega, by bv_omega⟩ hm24
    repeat wps hD3
    simp only [hc0, hc8, hc16, hc24, Option.getD_some]
    refine k _ _ c' e' ?_ (by simpa [updX] using post_copy hR hN hmn hbs hlen)
    saved_regs
  rw [if_neg hlt]
  repeat wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (InR (x 2 - 32) 32) := by stack_frame
  simp only [μ1] at *
  mem_simp hD'
  have hn : (x 11).toNat ≤ m := by
    simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64] at hlt; omega
  refine k _ _ c e ?_ (by simpa [updX] using post_same hA hD htext hsp hF1 hK1 hp hn)
  unfold callerSaved; clobbers

end JuicySteak.Image
