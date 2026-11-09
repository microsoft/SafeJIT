/-
`to_string` (`src/runtime.c`), with `number_to_cstr` inlined.
-/
import JuicySteak.Prog.Value
import JuicySteak.Prog.Snprintf

namespace JuicySteak.Image
open JuicySteak.Proc Mem

def toStringAddr : Addr := &to_string#64

theorem loadList_take {μ : Mem} : ∀ (n m : Nat) {a : Addr} {l : List Byte},
    μ.loadList a (n + m) = some l → μ.loadList a n = some (l.take n)
  | 0, _, _, _, _ => rfl
  | n + 1, m, a, l, h => by
    rw [Nat.succ_add] at h
    simp only [loadList] at h ⊢
    cases hc : μ a with
    | none => rw [hc] at h; cases h
    | some c =>
      cases hr : μ.loadList (a + 1) (n + m) with
      | none => rw [hc, hr] at h; cases h
      | some r =>
        rw [hc, hr] at h
        cases h
        rw [loadList_take n m hr]
        rfl

theorem cstring_loadList {μ : Mem} {a : Addr} {s : List Byte} (hs : μ.cstring a s) :
    μ.loadList a s.length = some s :=
  by have := loadList_take s.length 1 hs.2.1; simpa using this

set_option maxHeartbeats 4000000 in
/-- `&to_string+0x73c`: report "out of memory" on `stderr` and exit. -/
theorem ts_c04 (n : Nat) (y g : Nat → BitVec 64) (ν : Mem) (os : OS) (c e : Addr)
    (hx0 : y 0 = 0) (hgp : y 3 = gpAddr) (hW : World ν os c e) (hsp : SpOk 128 (y 2))
    (hup : (y 2).toNat + 256 ≤ &__libc_stack_top) :
    Wp n ⟨&to_string+0x73c#64, y, g, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  obtain ⟨po, pe, h1, h2, -⟩ := hW.std
  wp_step
  rotate_left
  · rw [hgp]; rw_pre hD'
  rw [hgp, show gpAddr + 18446744073709549664#64 = stderrAddr from rfl, h2, Option.getD_some]
  iterate 4 wp_step
  wps hD'
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (y 2) 256) := by stack_frame
  have hW1 : World ν1 os c e := hW.frame hF1 hK1 (fun a ha => by
    unfold EngineSafe; right; right; right; left; unfold InR at *
    rw [show stackLo = &__libc_stack#64 from rfl]; bv_omega) rfl
  have h2' : ν1.load stderrAddr 8 = some pe := hF1.load h2 fun i hi h => by
    unfold InR stderrAddr at h; bv_omega
  wp_step
  obtain ⟨bs, hbl, hB⟩ := rodata_bytes hW1.text &"out of memory\n"#64 14 (by decide) (by decide)
  have hB1 := hB.1; have hB2 := hB.2.1; rw [hbl] at hB1 hB2
  refine fwrite_std n _ g ν1 os c e (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW1
    (by reg_simp; exact hsp) (by reg_simp; exact .inr h2') 14 (by reg_simp; rfl)
    (by reg_simp; exact hB1) (by reg_simp; exact hB2) ?_
  intro x' μ' os' hc hW' _ _
  reg_simp; simp only [BitVec.reduceNot, BitVec.reduceAnd]
  wp_step; wp_step
  exact libc_exit_spec n _ g μ' os' (by simp [updX]; rw [hc 0 (by decide)]; simp [updX, hx0])
    (by simp [updX]; rw [hc 3 (by decide)]; simp [updX, hgp]) hW'.data hW'.text
    (by simp [updX]; rw [hc 2 (by decide)]; simp [updX]; exact hsp.mono (by omega)) hW'.std.streams

/-- `to_string`'s out-of-memory exits: spill callee-saved registers, then
`fwrite("out of memory\n", 1, 14, stderr); exit(1)`. -/
theorem ts_oom (n : Nat) (pc : Addr) (y g : Nat → BitVec 64) (ν : Mem) (os : OS) (c e : Addr)
    (hx0 : y 0 = 0) (hgp : y 3 = gpAddr) (hW : World ν os c e) (hsp : SpOk 128 (y 2))
    (hup : (y 2).toNat + 256 ≤ stackTop.toNat) (hpc : pc = &to_string+0x718#64 ∨ pc = &to_string+0x760#64) :
    Wp n ⟨pc, y, g, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hup
  have H : ∀ (y : Nat → BitVec 64) (ν : Mem), y 0 = 0 → y 3 = gpAddr → World ν os c e → SpOk 128 (y 2) →
      (y 2).toNat + 256 ≤ &__libc_stack_top → Wp n ⟨&to_string+0x73c#64, y, g, ν, os⟩ :=
    fun y ν hx0 hgp hW hsp hup => ts_c04 n y g ν os c e hx0 hgp hW hsp hup
  rcases hpc with rfl | rfl
  · wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
    mem_let ν1
    have hK1 : KeepPerm ν ν1 := by keep_perm
    have hF1 : Frame ν ν1 (InR (y 2) 256) := by stack_frame
    refine H _ ν1 hx0 hgp (hW.frame hF1 hK1 (fun a ha => ?_) rfl) hsp hup
    unfold EngineSafe; right; right; right; left; unfold InR at *
    rw [show stackLo = &__libc_stack#64 from rfl]; bv_omega
  · wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
    mem_let ν1
    have hK1 : KeepPerm ν ν1 := by keep_perm
    have hF1 : Frame ν ν1 (InR (y 2) 256) := by stack_frame
    wp_step
    refine H _ ν1 hx0 hgp (hW.frame hF1 hK1 (fun a ha => ?_) rfl) hsp hup
    unfold EngineSafe; right; right; right; left; unfold InR at *
    rw [show stackLo = &__libc_stack#64 from rfl]; bv_omega

/-- What `to_string` may write: its stack, the allocator's state and free space, and the
engine's and libc's globals in `.bss` (`njoining`, `joining`, `errno`, the printf and
`strtod` scratch). -/
def TFoot (sp : Addr) (d : Nat) (c e : Addr) (a : Addr) : Prop :=
  AFoot sp d c e a ∨ InR &cur_line#64 0x2c a ∨ InR &errno#64 0x12ba0 a

theorem World.some_of_data {ν : Mem} {os : OS} {c e a : Addr} (hW : World ν os c e)
    (h1 : &op_names ≤ a.toNat) (h2 : a.toNat < &__libc_stack_top) : ∃ b, ν a = some b := by
  obtain ⟨b, hb, -⟩ := hW.data.2.1.2 (a.toNat - &op_names) (by unfold dataLen; omega)
  rw [show dataLo + BitVec.ofNat 64 (a.toNat - &op_names) = a by unfold dataLo; bv_omega] at hb
  exact ⟨b, hb⟩

/-- A byte unmapped after a `TFoot`-framed step was unmapped before, or allocator space. -/
theorem tfoot_none {μ ν : Mem} {os : OS} {c e sp a : Addr} {D : Nat} (hW : World ν os c e)
    (hF : Frame μ ν (TFoot sp D c e)) (hsp : SpOk D sp) (h : ν a = none) :
    μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat) := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  cases hm : μ a with
  | none => exact .inl rfl
  | some cl =>
    by_cases hS : TFoot sp D c e a
    · have hd : ∀ (_ : &op_names ≤ a.toNat) (_ : a.toNat < &__libc_stack_top), False := fun h1 h2 => by
        obtain ⟨b, hb⟩ := hW.some_of_data h1 h2; rw [h] at hb; cases hb
      rcases hS with (h1 | h1 | h1) | h1 | h1
      · unfold InR at h1; exact (hd (by bv_omega) (by bv_omega)).elim
      · unfold InR endAddr at h1; exact (hd (by bv_omega) (by bv_omega)).elim
      · exact .inr h1
      · unfold InR at h1; exact (hd (by bv_omega) (by bv_omega)).elim
      · unfold InR at h1; exact (hd (by bv_omega) (by bv_omega)).elim
    · rw [hF a cl hm hS] at h; cases h

/-- The continuation of `to_string`: a string object `cs` is returned. -/
def TsK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat) : Prop :=
  ∀ x' f' μ' os' c' e' G' cs, Clobbers x x' callerSaved → FKeep f f' → World μ' os' c' e' →
    HeapOk μ' c' e' G' → G.le G' → G'.ty (x' 10) = some (.str cs) → Frame μ μ' (TFoot (x 2) D c e) →
    (∀ i < e'.toNat - c'.toNat, μ (c' + BitVec.ofNat 64 i) = none ∨
      (c.toNat ≤ (c' + BitVec.ofNat 64 i).toNat ∧ (c' + BitVec.ofNat 64 i).toNat < e.toNat)) →
    os'.fs = os.fs → os'.fds = os.fds → Wp n ⟨x 1 &&& ~~~1#64, x', f', μ', os'⟩

/-- The state inside `to_string`'s frame: `ra, s0, s1, s2` saved, `sp` lowered by 256. -/
structure TsSt (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) : Prop where
  hy : Clobbers x y (callerSaved ++ [1, 2, 8, 9, 18])
  y2 : y 2 = x 2 - 256#64
  hg : FKeep f g
  ra : ν.load (x 2 - 256#64 + 248#64) 8 = some (x 1)
  s0 : ν.load (x 2 - 256#64 + 240#64) 8 = some (x 8)
  s1 : ν.load (x 2 - 256#64 + 232#64) 8 = some (x 9)
  s2 : ν.load (x 2 - 256#64 + 224#64) 8 = some (x 18)
  W : World ν os1 c e
  H : HeapOk ν c e G
  F : Frame μ ν (TFoot (x 2) D c e)
  fs : os1.fs = os.fs
  fds : os1.fds = os.fds

theorem TsSt.upd {x f : Nat → BitVec 64} {μ : Mem} {os : OS} {c e : Addr} {G : Ghost} {D : Nat}
    {y g : Nat → BitVec 64} {ν : Mem} {os1 : OS} (I : TsSt x f μ os c e G D y g ν os1) {j : Nat}
    {v : BitVec 64} (hj : j ∈ callerSaved ++ [1, 2, 8, 9, 18]) (hj2 : j ≠ 2 := by decide) :
    TsSt x f μ os c e G D (updX y j v) g ν os1 :=
  { I with hy := I.hy.upd hj, y2 := by simp only [updX, Ne.symm hj2, false_and, if_false]; exact I.y2 }

/-- `TsSt` for `updX … y …` from `TsSt` for `y`. -/
macro "tsst " h:term : tactic => `(tactic| repeat' (first | exact $h | refine TsSt.upd ?_ (by decide)))

/-- `TsSt` after stores to the frame's scratch area `[sp, sp+224)`. -/
theorem TsSt.stk {x f : Nat → BitVec 64} {μ : Mem} {os : OS} {c e : Addr} {G : Ghost} {D : Nat}
    {y g : Nat → BitVec 64} {ν ν' : Mem} {os1 : OS} (I : TsSt x f μ os c e G D y g ν os1)
    (hsp : SpOk D (x 2)) (hD : 256 ≤ D)
    (hF : Frame ν ν' (InR (x 2 - 256#64) 224)) (hK : KeepPerm ν ν') :
    TsSt x f μ os c e G D y g ν' os1 := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have ld : ∀ (o : Nat) (v : BitVec 64), 224 ≤ o → o + 8 ≤ 256 →
      ν.load (x 2 - 256#64 + BitVec.ofNat 64 o) 8 = some v →
      ν'.load (x 2 - 256#64 + BitVec.ofNat 64 o) 8 = some v := fun o v ho ho' h =>
    hF.load h fun i hi h' => by unfold InR at h'; bv_omega
  exact { I with
    ra := ld 248 _ (by omega) (by omega) I.ra
    s0 := ld 240 _ (by omega) (by omega) I.s0
    s1 := ld 232 _ (by omega) (by omega) I.s1
    s2 := ld 224 _ (by omega) (by omega) I.s2
    W := I.W.stack (d := 256) (hsp.mono hD) (hF.mono fun a h => by unfold InR at *; bv_omega) hK
    H := I.H.frame hF (fun a ha => by
      right; unfold InR at ha; rw [show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
      (fun a h1 h2 => .inr ⟨h1, h2⟩)
    F := I.F.trans (hF.mono fun a h => .inl (.inl (by unfold InR at *; bv_omega))) }

/-- `TsSt` after a call that writes below the saved registers or libc's statics. -/
theorem TsSt.call {x f : Nat → BitVec 64} {μ : Mem} {os : OS} {c e : Addr} {G : Ghost} {D : Nat}
    {y g : Nat → BitVec 64} {ν : Mem} {os1 : OS} (I : TsSt x f μ os c e G D y g ν os1)
    (hsp : SpOk D (x 2)) (hD : 256 ≤ D) {y' g' : Nat → BitVec 64} {ν' : Mem} {os2 : OS}
    {S : Addr → Prop} (hc : Clobbers y y' callerSaved) (hfa : FKeep g g') (hF : Frame ν ν' S)
    (hS : ∀ a, S a → InR (x 2 - BitVec.ofNat 64 D) (D - 32) a ∨ InR &cur_line#64 0x2c a ∨
      InR &errno#64 0x12ba0 a)
    (hK : KeepPerm ν ν') (hfs : os2.fs = os1.fs) (hfds : os2.fds = os1.fds) :
    TsSt x f μ os c e G D y' g' ν' os2 := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have ld : ∀ (o : Nat) (v : BitVec 64), 224 ≤ o → o + 8 ≤ 256 →
      ν.load (x 2 - 256#64 + BitVec.ofNat 64 o) 8 = some v →
      ν'.load (x 2 - 256#64 + BitVec.ofNat 64 o) 8 = some v := fun o v ho ho' h =>
    hF.load h fun i hi h' => by
      rcases hS _ h' with h' | h' | h' <;> unfold InR at h' <;> bv_omega
  exact {
    hy := I.hy.trans (hc.mono fun j hj => by simp [callerSaved] at hj ⊢; omega)
    y2 := (hc 2 (by decide)).trans I.y2
    hg := fun r hr => (hfa r hr).trans (I.hg r hr)
    ra := ld 248 _ (by omega) (by omega) I.ra
    s0 := ld 240 _ (by omega) (by omega) I.s0
    s1 := ld 232 _ (by omega) (by omega) I.s1
    s2 := ld 224 _ (by omega) (by omega) I.s2
    W := I.W.frame hF hK (fun a ha => by
      unfold EngineSafe
      rcases hS a ha with h | h | h
      · right; right; right; left; unfold InR at *
        rw [show stackLo = &__libc_stack#64 from rfl]; bv_omega
      · right; left; unfold InR at *; bv_omega
      · right; right; left; exact h) hfds
    H := I.H.frame hF (fun a ha => by
      right; rw [show stackTop.toNat = &__libc_stack_top from rfl]
      rcases hS a ha with h | h | h <;> unfold InR at h <;> bv_omega)
      (fun a h1 h2 => .inr ⟨h1, h2⟩)
    F := I.F.trans (hF.mono fun a h => by
      rcases hS a h with h | h | h
      · left; left; unfold InR at *; bv_omega
      · right; left; exact h
      · right; right; exact h)
    fs := hfs.trans I.fs
    fds := hfds.trans I.fds }

theorem load_store_byte {μ : Mem} {a b : Addr} {n : Nat} (w : BitVec (8 * n)) (hm : μ.mapped a n)
    (i : Nat) (hi : i < n) (hb : b = a + BitVec.ofNat 64 i) :
    (μ.store a n w).load b 1 = some (w.extractLsb' (8 * i) 8) := by
  subst hb
  apply load_of_bytes; intro j hj
  obtain rfl : j = 0 := by omega
  obtain ⟨c, hc, -⟩ := hm.2 i hi
  have hn := hm.1
  refine ⟨⟨c.perm, w.extractLsb' (8 * i) 8⟩, ?_, ?_⟩
  · have : (a + BitVec.ofNat 64 i - a).toNat = i := by
      simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
    simp [Mem.store, inRange, this, hi, hc]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.getLsbD_extractLsb', hj]

theorem RW.mapped {μ : Mem} {a b : Addr} {L m : Nat} (h : RW μ a L) (h1 : a.toNat ≤ b.toNat)
    (h2 : b.toNat + m ≤ a.toNat + L) : μ.mapped b m :=
  let h' := (h.sub h1 h2).2.1
  ⟨h'.1, fun i hi => let ⟨c, hc, _⟩ := h'.2 i hi; ⟨c, hc, rfl⟩⟩

/-- A load of `n` bytes of `.rodata`, given their value. -/
theorem rodata_load {ν : Mem} (hs : textSegment.loaded ν) (j n : Nat) (hj : j + n ≤ 18560) (hn0 : 0 < n) (hn : n ≤ 8)
    (hal : (&_etext + j) % n = 0) (w : BitVec (8 * n))
    (hw : ∀ i < n, w.extractLsb' (8 * i) 8 = postText.getD (j + i) 0)
    {a : Addr} (ha : a = &_etext#64 + BitVec.ofNat 64 j) :
    DataAddr a n ∧ ν.load a n = some w ∧ ν.readable a n := by
  subst ha
  have hb : ∀ i < n, ν (&_etext#64 + BitVec.ofNat 64 j + BitVec.ofNat 64 i) =
      some ⟨⟨true, false, true⟩, postText.getD (j + i) 0⟩ := fun i hi => by
    rw [ofNat_add_ofNat]; exact rodata_byte hs (j + i) (by omega)
  refine ⟨?_, load_of_bytes w fun i hi => ⟨_, hb i hi, (hw i hi).symm⟩, ?_, fun i hi => ⟨_, hb i hi, rfl⟩⟩
  · unfold DataAddr
    have : j < 18560 := by omega
    constructor
    · have h1 : (BitVec.ofNat 64 n).toNat = n := by simp; omega
      have h2 : (&_etext#64 + BitVec.ofNat 64 j).toNat = &_etext + j := by simp; omega
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod, h1, h2]; simpa using hal
    · right; constructor <;> bv_omega
  · simp; omega

theorem byte_of_load {μ : Mem} {a : Addr} {v : BitVec 8} (h : μ.load a 1 = some v) :
    ∃ c, μ a = some c ∧ c.val = v := by
  cases hc : μ a with
  | none => simp [load, hc] at h
  | some c =>
    refine ⟨c, rfl, ?_⟩
    simp [load, hc] at h
    rw [← h]; bv_decide

theorem cstring_of_loads {μ : Mem} {a : Addr} {s : List Byte} (hr : μ.readable a (s.length + 1))
    (hb : ∀ i < s.length + 1, μ.load (a + BitVec.ofNat 64 i) 1 = some ((s ++ [0]).getD i 0))
    (h0 : 0 ∉ s) : μ.cstring a s := by
  refine ⟨hr, loadList_of_bytes (by simp) fun i hi => ?_, h0⟩
  obtain ⟨c, hc, hv⟩ := byte_of_load (hb i hi)
  refine ⟨c, hc, ?_⟩
  rw [hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; rfl

theorem exists_first_zero (b : Nat → Byte) (L : Nat) (h : ∃ i ≤ L, b i = 0) :
    ∃ i ≤ L, b i = 0 ∧ ∀ j < i, b j ≠ 0 := by
  induction L with
  | zero => obtain ⟨i, hi, h⟩ := h; exact ⟨0, by omega, by rwa [show i = 0 by omega] at h, fun j hj => by omega⟩
  | succ L ih =>
    by_cases h' : ∃ i ≤ L, b i = 0
    · obtain ⟨i, hi, h1, h2⟩ := ih h'; exact ⟨i, by omega, h1, h2⟩
    · obtain ⟨i, hi, h1⟩ := h
      refine ⟨i, hi, h1, fun j hj h0 => h' ⟨j, by omega, h0⟩⟩

/-- A terminated byte sequence holds a C string, of at most its length. -/
theorem cstring_of_prefix {μ : Mem} {a : Addr} {L : Nat} (b : Nat → Byte)
    (hr : μ.readable a (L + 1)) (hl : ∀ j ≤ L, μ.load (a + BitVec.ofNat 64 j) 1 = some (b j))
    (h0 : b L = 0) : ∃ s : List Byte, μ.cstring a s ∧ s.length ≤ L := by
  obtain ⟨i, hi, hz, hnz⟩ := exists_first_zero b L ⟨L, Nat.le_refl _, h0⟩
  refine ⟨(List.range i).map b, cstring_of_loads ?_ (fun j hj => ?_) ?_, by simp; omega⟩
  · simp only [List.length_map, List.length_range]
    exact ⟨by have := hr.1; omega, fun j hj => hr.2 j (by omega)⟩
  · simp only [List.length_map, List.length_range] at hj
    rw [hl j (by omega)]
    by_cases hji : j < i
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hji)]
      simp [hji]
    · obtain rfl : j = i := by omega
      simp [List.getD_eq_getElem?_getD, hz]
  · simp only [List.mem_map, List.mem_range, not_exists, not_and]
    exact fun j hj h => hnz j hj h

set_option maxHeartbeats 4000000 in
/-- `to_string`'s common tail at `&to_string+0x1d8`: `return str_new(buf, strlen(buf))` (inlined). -/
theorem ts_tail (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 384 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (hy9 : y 9 = x 2 - 256#64 + 64#64) (cs : List Byte) (hs : ν.cstring (y 9) cs) (hcs : cs.length < 64)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x1d8#64, y, g, ν, os1⟩ := by
  obtain ⟨hy, hy2, hg, hra, hs0, hs1, hs2, hW, hH, hF, hfs, hfds⟩ := I
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  have y0 : y 0 = 0 := by rw [hy 0 (by decide)]; exact hx0
  have y3 : y 3 = gpAddr := by rw [hy 3 (by decide)]; exact hgp
  wp_step; wp_step
  refine strlen_spec n _ g ν os1 (by reg_simp; exact y0) cs (by reg_simp; exact hs) (by
    reg_simp; rw [hy9]; unfold DataRange; right; bv_omega) ?_
  intro x1 hc1 hl1
  rw [clobbers_eq hc1 (by decide)]; simp only [List.foldl]
  pc_simp
  wp_step; wp_step; wp_step
  have hA0 := hW.alloc
  apply malloc_spec n _ g ν os1 (by reg_simp; exact y0) (by reg_simp; exact y3) hW.data hW.text
    (by unfold MallocSp; reg_simp; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) c e hA0
  intro x2 ν2 c' e' hc hM
  have hsz : (x1 10 + 9#64).toNat = cs.length + 9 := by rw [hl1]; simp; omega
  reg_simp at hM; rw [hsz, hy2] at hM
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  pc_simp
  have hW2 : World ν2 os1 c' e' := hW.malloc (by
    unfold MallocSp; rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]
    bv_omega) hM
  wp_step; wp_step
  by_cases hq : x2 10 = 0
  · rw [if_pos hq]
    exact ts_oom n _ _ g ν2 os1 c' e' (by reg_simp; exact y0) (by reg_simp; exact y3) hW2
      (by unfold SpOk; reg_simp; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
      (by reg_simp; rw [hy2, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) (.inl rfl)
  rw [if_neg hq]
  have hB := hM.block.resolve_left hq
  have hBR := hB.rw
  have hBr := hB.range; have hBlo := hB.lo; have hBal := hB.al; have hBo := hB.out
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hBo
  unfold DataRange at hBr
  wps hBR; wps hBR; wp_step; wps hBR
  wp_step; wp_step; wp_step; wp_step
  mem_let ν3
  have hK23 : KeepPerm ν2 ν3 := by keep_perm
  have hF23 : Frame ν2 ν3 (InR (x2 10 - 16) (cs.length + 9 + 16)) := by stack_frame
  have hA : APost ν ν2 (x 2) 304 c e c' e' (cs.length + 9) (x2 10) :=
    APost.of_malloc (hsp.mono (by omega)) (by omega) (by bv_omega) (Frame.refl _ _)
      (fun a h => h) hW.alloc hM hq
  have hout := hW.alloc.out; have hle := hW.alloc.le
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
  have hF13 : Frame ν ν3 (fun a => mallocFoot (x 2 - 256#64) c e a ∨ InR (x2 10 - 16) (cs.length + 9 + 16) a) :=
    (hM.frame.mono fun _ h => .inl h).trans (hF23.mono fun _ h => .inr h)
  have hsrc : ∀ i < cs.length + 1, ¬ (mallocFoot (x 2 - 256#64) c e (y 9 + BitVec.ofNat 64 i) ∨
      InR (x2 10 - 16) (cs.length + 9 + 16) (y 9 + BitVec.ofNat 64 i)) := by
    intro i hi h; rw [hy9] at h; unfold mallocFoot InR endAddr at h; bv_omega
  have hs3 : ν3.loadList (y 9) cs.length = some cs :=
    hF13.loadList (cstring_loadList hs) fun i hi => hsrc i (by omega)
  have hr3 : ν3.readable (y 9) cs.length := can_sub (hF13.can hs.1 hsrc) 0 cs.length (by omega) |>.imp
    (by simp) (by simp)
  have hd3 : RW ν3 (x2 10 + 8#64) cs.length := (hBR.keep hK23).sub (by bv_omega) (by bv_omega)
  have hsr : DataRange (y 9) cs.length := by rw [hy9]; unfold DataRange; right; bv_omega
  refine memcpy_spec n _ g ν3 os1 (by reg_simp; exact y0) cs (by reg_simp; rw [hl1]; simp; omega)
    (by reg_simp; exact hs3) (by reg_simp; exact hsr) (by reg_simp; exact hr3) (by reg_simp; exact hd3) ?_ ?_
  · reg_simp
    refine disjoint_of_ne hd3.1 hsr fun i hi j hj heq => ?_
    have hin : InR (x2 10 - 16) (cs.length + 9 + 16) (y 9 + BitVec.ofNat 64 j) := by
      rw [← heq]; unfold InR; bv_omega
    exact hsrc j (by omega) (.inr hin)
  intro x3 hc3
  rw [clobbers_eq hc3 (by decide)]; simp only [List.foldl]
  pc_simp
  generalize hμ4 : ν3.storeList _ cs = μ4
  have hF34 : Frame ν3 μ4 (InR (x2 10 - 16) (cs.length + 9 + 16)) := by
    rw [← hμ4]; exact frame_storeList _ _ fun a h => by reg_simp at h; unfold InR; bv_omega
  have hK34 : KeepPerm ν3 μ4 := by rw [← hμ4]; exact keepPerm_storeList _ _ _
  have hF24 := hF23.trans hF34
  have hK24 := hK23.trans hK34
  have hW4 : World μ4 os1 c' e' := hW2.frame hF24 hK24 (fun a ha => hB.engineSafe ha) rfl
  have hD4 := hW4.data; unfold dataLo dataLen at hD4
  have hF14 : Frame ν μ4 (fun a => mallocFoot (x 2 - 256#64) c e a ∨ InR (x2 10 - 16) (cs.length + 9 + 16) a) :=
    (hM.frame.mono fun _ h => .inl h).trans (hF24.mono fun _ h => .inr h)
  have stk : ∀ (o : Nat) (v : BitVec 64), 224 ≤ o → o + 8 ≤ 256 → ν.load (x 2 - 256#64 + BitVec.ofNat 64 o) 8 = some v →
      μ4.load (x 2 - 256#64 + BitVec.ofNat 64 o) 8 = some v := fun o v ho ho' h =>
    hF14.load h fun i hi h' => by unfold mallocFoot InR endAddr at h'; bv_omega
  have l1 := stk 248 (x 1) (by omega) (by omega) hra
  have l8 := stk 240 (x 8) (by omega) (by omega) hs0
  have l9 := stk 232 (x 9) (by omega) (by omega) hs1
  have l18 := stk 224 (x 18) (by omega) (by omega) hs2
  rw [← hy2] at l1 l8 l9 l18
  wps hD4; wp_step; wps hD4; wps hD4; wps hD4; wp_step; wp_step
  rw [l1, l8, l9, l18]; simp only [Option.getD_some]
  reg_simp at hμ4
  have hp : x2 10 - 16#64 + 16#64 = x2 10 := by bv_omega
  obtain ⟨hH2, hle1, hown⟩ := hH.alloc (hsp.mono (by omega)) hA (x2 10)
  have hty : (G.claim (x2 10 - 16#64) (cs.length + 9 + 16) (x2 10)).ty (x2 10) = none :=
    hH.ty_fresh (hA.block.fresh' (by unfold InR; bv_omega))
  have hH4 := hH2.write hF24 hK24 (fun a ha => .inl (by
    have := hown (a.toNat - (x2 10 - 16#64).toNat) (by unfold InR at ha; bv_omega)
    rwa [show x2 10 - 16#64 + BitVec.ofNat 64 (a.toNat - (x2 10 - 16#64).toNat) = a by
      unfold InR at ha; bv_omega] at this)) hty
  have hF34' : Frame ν3 μ4 (InR (x2 10 + 8#64) cs.length) := by
    rw [← hμ4]; exact frame_storeList _ _ fun a h => by unfold InR; bv_omega
  have hrange : DataRange (x2 10) (cs.length + 9) := by
    unfold DataRange; rcases hBr with h | h
    · left; bv_omega
    · right; bv_omega
  have hStr : StrAt μ4 (G.claim (x2 10 - 16#64) (cs.length + 9 + 16) (x2 10)) (x2 10) cs := by
    refine ⟨hBal, by unfold maxStrLen; omega, hrange, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · have := hown (16 + i) (by omega)
      rwa [show x2 10 - 16#64 + BitVec.ofNat 64 (16 + i) = x2 10 + BitVec.ofNat 64 i by bv_omega] at this
    · exact hF34'.load (by simp only [ν3]; mem_simp hBR; rfl) fun i hi h => by unfold InR at h; bv_omega
    · exact hF34'.load (by simp only [ν3]; mem_simp hBR; exact congrArg some (by
        apply BitVec.eq_of_toNat_eq; rw [hl1]; simp [BitVec.extractLsb'_toNat]))
        fun i hi h => by unfold InR at h; bv_omega
    · rw [← hμ4]; exact loadList_storeList hd3.2.1 (by omega)
    · exact hF34'.load (by simp only [ν3]; mem_simp hBR; rfl) fun i hi h => by unfold InR at h; bv_omega
  have hH5 := hH4.mono_ty (k := .str cs) hty hStr
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  refine k _ g μ4 os1 c' e' _ cs ?_ hg hW4 hH5 (hle1.trans (Ghost.le_setTy _ hty)) ?_
    (hF.trans ((hA.frame_block hF24).mono fun a h => .inl ?_)) (fun i hi => ?_) hfs hfds
  · intro j hj
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    by_cases a2 : j = 2
    · subst a2; reg_simp; rw [hy2]; bv_omega
    by_cases a8 : j = 8
    · subst a8; reg_simp
    by_cases a9 : j = 9
    · subst a9; reg_simp
    by_cases a18 : j = 18
    · subst a18; reg_simp
    by_cases a1 : j = 1
    · subst a1; reg_simp
    simp [updX, a1, a2, a8, a9, a18, hj]
    exact hy j (by simp [callerSaved]; omega)
  · reg_simp; exact Ghost.setTy_self _ _ _
  · unfold AFoot at h ⊢
    rcases h with h | h | h
    · left; unfold InR at *; bv_omega
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rcases hA.shrink i hi with h | h
    · exact tfoot_none hW hF hsp h
    · exact .inr h

/-- `"%d"` emits at most 26 bytes. -/
theorem fmtA_d (s : Sink) (μ : Mem) (sp : Addr) (args : List (BitVec 64)) (h : 1 ≤ args.length) :
    FmtA s μ sp [37, 100] args 26 := by
  have hd : parseDir [100] = ⟨false, false, false, 0, none, 0, 100, []⟩ := rfl
  refine FmtA.dir [100] args 26 0 ?_ ?_
  · simp only [DirA, hd]
    refine ⟨?_, fun _ => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    all_goals first | (simp at h) | skip
    · simp [Dir.nargs, Dir.hasArg, Dir.isInt]; omega
    · simp [Dir.widthA, Dir.precVA, intMax]
    · simp
  · rw [hd]; exact FmtA.nil _

theorem interval_side {a : Addr} {n L H : Nat} (hLH : L < H) (hw : a.toNat + n ≤ 2 ^ 64) (hn : 0 < n)
    (P : ∀ i < n, (a + BitVec.ofNat 64 i).toNat < L ∨ H ≤ (a + BitVec.ofNat 64 i).toNat) :
    a.toNat + n ≤ L ∨ H ≤ a.toNat := by
  have ix : ∀ i < n, (a + BitVec.ofNat 64 i).toNat = a.toNat + i := fun i hi => by
    simp [BitVec.toNat_add]; omega
  by_cases ha : a.toNat < L
  · by_cases h : a.toNat + n ≤ L
    · exact .inl h
    · have := P (L - a.toNat) (by omega); rw [ix _ (by omega)] at this; omega
  · have := P 0 hn; rw [ix 0 hn] at this; omega

/-- Where an object's name lies: below `fmt_e`'s statics, or above the stack. -/
theorem NameOk.loc {ν : Mem} {os : OS} {c e : Addr} {G : Ghost} {p nm : Addr}
    (hW : World ν os c e) (hH : HeapOk ν c e G) (hn : NameOk ν G p nm) :
    ∃ s : List Byte, ν.cstring nm s ∧ DataRange nm (s.length + 1) ∧
      (nm.toNat + s.length + 1 ≤ &x ∨ &__libc_stack_top ≤ nm.toNat) := by
  obtain ⟨s, ⟨ho, hs⟩ | ⟨j, rfl, hj, hd, h0⟩⟩ := hn
  · refine ⟨s, hs, ?_⟩
    have hw := hs.1.1
    have hb : ∀ i < s.length + 1, HeapByte ν c e (nm + BitVec.ofNat 64 i) := fun i hi => hH.own _ _ (ho i hi)
    have h1 := interval_side (L := &__ehdr_start) (H := &__libc_stack_top) (by omega) hw (by omega) fun i hi => by
      have := (hb i hi).2.2.2.1; rw [show stackTop.toNat = &__libc_stack_top from rfl] at this; exact this
    have h2 := interval_side (L := 0x2000000) (H := 0x20C0000) (by omega) hw (by omega) fun i hi => by
      have := (hb i hi).2.1; unfold DataRange at this; omega
    have h3 := (hb s.length (by omega)).2.1; unfold DataRange at h3
    have ix : (nm + BitVec.ofNat 64 s.length).toNat = nm.toNat + s.length := by
      simp [BitVec.toNat_add]; omega
    rw [ix] at h3
    refine ⟨?_, by omega⟩
    unfold DataRange; omega
  · refine ⟨s, rodata_cstring hW.text j s hj hd h0, ?_⟩
    have : (&_etext#64 + BitVec.ofNat 64 j).toNat = &_etext + j := by simp; omega
    rw [this]; unfold DataRange; omega

set_option maxHeartbeats 4000000 in
/-- `snprintf(buf, 64, fmt, …)` from `to_string`'s frame, with `fmt` a `.rodata` constant. -/
theorem ts_snprintf (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (X g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D X g ν os1)
    (hX9 : X 9 = x 2 - 256#64 + 64#64) (hX10 : X 10 = x 2 - 256#64 + 64#64) (hX11 : X 11 = 64#64)
    (j : Nat) (fs : List Byte) (hj : j + fs.length + 1 ≤ 18560)
    (hd : ∀ i < fs.length + 1, (fs ++ [0])[i]? = some (postText.getD (j + i) 0)) (h0 : 0 ∉ fs)
    (hX12 : X 12 = &_etext#64 + BitVec.ofNat 64 j) (m : Nat) (hm : m + 1 < 2 ^ 64)
    (hV : FmtA (callBuf X) ν (X 2) fs [X 13, X 14, X 15, X 16, X 17] m)
    (k : ∀ x' f' ν' os2 cs, TsSt x f μ os c e G D x' f' ν' os2 → x' 9 = x 2 - 256#64 + 64#64 →
      ν'.cstring (x 2 - 256#64 + 64#64) cs → cs.length < 64 → Wp n ⟨X 1 &&& ~~~1#64, x', f', ν', os2⟩) :
    Wp n ⟨snprintfAddr, X, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 : X 0 = 0 := by rw [I.hy 0 (by decide)]; exact hx0
  have hst := rodata_cstring (μ := ν) I.W.text j fs hj hd h0
  rw [← hX12] at hst
  have hr : DataRange (X 12) (fs.length + 1) := by unfold DataRange; right; rw [hX12]; simp; omega
  refine snprintf_spec n X g ν os1 fs m y0 I.W.data I.W.text ?_ ?_ ?_ ?_ ?_ hm
    (cstring_Bytes hst hr) ?_ (fun c hc h => h0 (h ▸ hc)) hV ?_
  · rw [y2]; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · rw [hX11]; decide
  · rw [hX10, hX11]; exact hD'.sub (by bv_omega) (by simp; bv_omega)
  · rw [hX10, hX11, y2]; unfold AboveSp; bv_omega
  · rw [hX10, hX11]; unfold Disj eStatic; bv_omega
  · simp only [callBuf, bufSink]
    have hr' := hr; unfold DataRange at hr'
    rw [hX12] at hr' ⊢; rw [hX10, hX11, y2]
    refine ⟨by rw [← hX12]; exact hr, by rw [← hX12]; simpa using hst.1,
      ⟨?_, ?_, fun h => absurd rfl h, fun _ => ?_⟩, ?_⟩ <;>
      simp only [AboveSp, Disj, eStatic] <;> simp at hr' ⊢ <;> omega
  intro x' f' μ' os' out hfa hc hF hK ht hlen hb hnul hx10 hfs hfds
  have I2 := I.call hsp (by omega) hc (fun r _ => hfa r (by omega)) hF (fun a h => by
    unfold snFoot at h; rw [hX10, hX11, y2] at h
    rcases h with h | h | h
    · left; unfold InR at *; bv_omega
    · left; unfold InR at *; bv_omega
    · right; right; unfold InR eStatic at *; bv_omega) hK hfs hfds
  have x9 : x' 9 = x 2 - 256#64 + 64#64 := by rw [hc 9 (by decide)]; exact hX9
  rw [hX10, hX11, show (64#64).toNat - 1 = 63 from rfl] at hb hnul
  have hD2 := I2.W.data; unfold dataLo dataLen at hD2
  have hl : ∀ j ≤ min out.length 63, μ'.load (x 2 - 256#64 + 64#64 + BitVec.ofNat 64 j) 1 =
      some (if j < min out.length 63 then out.getD j 0 else 0) := by
    intro j hj
    by_cases h : j < min out.length 63
    · simp only [h, if_true]; exact hb j h
    · obtain rfl : j = min out.length 63 := by omega
      simp only [h, if_false]; exact hnul
  obtain ⟨cs, hcs, hcl⟩ := cstring_of_prefix _
    (hD2.sub (by bv_omega) (by simp; bv_omega)).2.1 hl (by simp)
  exact k x' f' μ' os' cs I2 x9 hcs (by omega)

set_option maxHeartbeats 4000000 in
/-- `to_string` of an int at `&to_string+0x1bc`: `snprintf(buf, 64, "%d", v)`. -/
theorem ts_int (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x1bc#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 : y 0 = 0 := by rw [I.hy 0 (by decide)]; exact hx0
  have hst := rodata_cstring (μ := ν) I.W.text 0xee4 [37, 100] (by decide) (by decide +kernel) (by decide)
  rw [show &_etext#64 + BitVec.ofNat 64 0xee4 = &"slli    %s, %s, %d"+0x10#64 from rfl] at hst
  iterate 7 wp_step
  refine snprintf_spec n _ g ν os1 [37, 100] 26 (by reg_simp; exact y0) I.W.data I.W.text ?_ ?_ ?_ ?_ ?_
    (by decide) ?_ ?_ (by decide) (fmtA_d _ _ _ _ (by simp)) ?_
  · reg_simp; rw [y2]; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; decide
  · reg_simp; rw [y2]; exact hD'.sub (by bv_omega) (by simp; bv_omega)
  · reg_simp; rw [y2]; unfold AboveSp; bv_omega
  · reg_simp; rw [y2]; unfold Disj eStatic; bv_omega
  · reg_simp; exact cstring_Bytes hst (by unfold DataRange; right; simp)
  · simp only [callBuf, bufSink]; reg_simp; rw [y2]
    refine ⟨by unfold DataRange; right; simp, by simpa using hst.1, ⟨?_, ?_, fun h => absurd rfl h, fun _ => ?_⟩, ?_⟩ <;>
      simp only [AboveSp, Disj, eStatic, List.length_cons, List.length_nil] <;> bv_omega
  intro x' f' μ' os' out hfa hc hF hK ht hlen hb hnul hx10 hfs hfds
  have I2 := TsSt.call (f := f) (μ := μ) (os := os) (c := c) (e := e) (G := G) (by tsst I) hsp (by omega) hc (fun r _ => hfa r (by omega)) hF (fun a h => by
    unfold snFoot at h; reg_simp at h; rw [y2] at h
    rcases h with h | h | h
    · left; unfold InR at *; bv_omega
    · left; unfold InR at *; bv_omega
    · right; right; unfold InR eStatic at *; bv_omega) hK hfs hfds
  have x9 : x' 9 = x 2 - 256#64 + 64#64 := by rw [hc 9 (by decide)]; reg_simp; rw [y2]
  reg_simp at hb hnul; rw [y2] at hb hnul
  rw [show (64#64).toNat - 1 = 63 from rfl] at hb hnul
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  have hD2 := I2.W.data; unfold dataLo dataLen at hD2
  have hl : ∀ j ≤ min out.length 63, μ'.load (x 2 - 256#64 + 64#64 + BitVec.ofNat 64 j) 1 =
      some (if j < min out.length 63 then out.getD j 0 else 0) := by
    intro j hj
    by_cases h : j < min out.length 63
    · simp only [h, if_true]; exact hb j h
    · obtain rfl : j = min out.length 63 := by omega
      simp only [h, if_false]; exact hnul
  obtain ⟨cs, hcs, hcl⟩ := cstring_of_prefix _
    (hD2.sub (by bv_omega) (by simp; bv_omega)).2.1 hl (by simp)
  exact ts_tail n x f μ os c e G D hx0 hgp hsp (by omega) x' f' μ' os' I2 x9 cs (x9 ▸ hcs) (by omega) k

/-- `"true"` -/
theorem ts_true (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 384 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x230#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 : y 0 = 0 := by rw [I.hy 0 (by decide)]; exact hx0
  wp_step; wp_step; wp_step; wps hD'; wps hD'; wp_step
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 224) := by stack_frame
  have I1 := I.stk hsp (by omega) hF1 hK1
  have hs : ν1.cstring (x 2 - 256#64 + 64#64) [116, 114, 117, 101] := by
    have hD1 := I1.W.data; unfold dataLo dataLen at hD1
    refine cstring_of_loads (hD1.sub (by bv_omega) (by simp; bv_omega)).2.1 (fun i hi => ?_) (by decide)
    simp at hi
    simp only [ν1]
    by_cases h4 : i < 4
    · mem_simp hD'
      rw [load_store_byte (μ := ν) (a := y 2 + 64#64) (n := 4) _ (hD'.mapped (by bv_omega) (by bv_omega)) i h4 (by bv_omega)]
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals rfl
    · obtain rfl : i = 4 := by omega
      mem_simp hD'; rfl
  refine ts_tail n x f μ os c e G D hx0 hgp hsp hD _ g ν1 os1 ?_ ?_ [116, 114, 117, 101] ?_ (by decide) k
  · tsst I1
  · reg_simp; rw [y2]
  · reg_simp; rw [y2]; exact hs


/-- `"false"` -/
theorem ts_false (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 384 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x2d4#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 : y 0 = 0 := by rw [I.hy 0 (by decide)]; exact hx0
  wp_step; wp_step; wps hD'; wp_step; wp_step; wps hD'; wp_step
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 224) := by stack_frame
  have I1 := I.stk hsp (by omega) hF1 hK1
  have hs : ν1.cstring (x 2 - 256#64 + 64#64) [102, 97, 108, 115, 101] := by
    have hD1 := I1.W.data; unfold dataLo dataLen at hD1
    refine cstring_of_loads (hD1.sub (by bv_omega) (by simp; bv_omega)).2.1 (fun i hi => ?_) (by decide)
    simp at hi
    simp only [ν1]
    by_cases h4 : i < 4
    · mem_simp hD'
      rw [load_store_byte (μ := ν) (a := y 2 + 64#64) (n := 4) _ (hD'.mapped (by bv_omega) (by bv_omega)) i h4 (by bv_omega)]
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals rfl
    · rw [load_store_byte (μ := ν.store (y 2 + 64#64) 4 1936482662#32) (a := y 2 + 64#64 + 4#64) (n := 2) _
        ((hD'.samePerm (samePerm_store _ _ _ _)).mapped (by bv_omega) (by bv_omega)) (i - 4) (by omega) (by bv_omega)]
      obtain rfl | rfl : i = 4 ∨ i = 5 := by omega
      all_goals rfl

  refine ts_tail n x f μ os c e G D hx0 hgp hsp hD _ g ν1 os1 ?_ ?_ [102, 97, 108, 115, 101] ?_ (by decide) k
  · tsst I1
  · reg_simp; rw [y2]
  · reg_simp; rw [y2]; exact hs

/-- `"null"` -/
theorem ts_null (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 384 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x384#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 : y 0 = 0 := by rw [I.hy 0 (by decide)]; exact hx0
  wp_step; wp_step; wp_step; wps hD'; wps hD'; wp_step
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 224) := by stack_frame
  have I1 := I.stk hsp (by omega) hF1 hK1
  have hs : ν1.cstring (x 2 - 256#64 + 64#64) [110, 117, 108, 108] := by
    have hD1 := I1.W.data; unfold dataLo dataLen at hD1
    refine cstring_of_loads (hD1.sub (by bv_omega) (by simp; bv_omega)).2.1 (fun i hi => ?_) (by decide)
    simp at hi
    simp only [ν1]
    by_cases h4 : i < 4
    · mem_simp hD'
      rw [load_store_byte (μ := ν) (a := y 2 + 64#64) (n := 4) _ (hD'.mapped (by bv_omega) (by bv_omega)) i h4 (by bv_omega)]
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals rfl
    · obtain rfl : i = 4 := by omega
      mem_simp hD'; rfl

  refine ts_tail n x f μ os c e G D hx0 hgp hsp hD _ g ν1 os1 ?_ ?_ [110, 117, 108, 108] ?_ (by decide) k
  · tsst I1
  · reg_simp; rw [y2]
  · reg_simp; rw [y2]; exact hs

/-- `"0"` -/
theorem ts_zero (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 384 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x43c#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 : y 0 = 0 := by rw [I.hy 0 (by decide)]; exact hx0
  wp_step; wps hD'; wp_step; wp_step
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 224) := by stack_frame
  have I1 := I.stk hsp (by omega) hF1 hK1
  have hs : ν1.cstring (x 2 - 256#64 + 64#64) [48] := by
    have hD1 := I1.W.data; unfold dataLo dataLen at hD1
    refine cstring_of_loads (hD1.sub (by bv_omega) (by simp; bv_omega)).2.1 (fun i hi => ?_) (by decide)
    simp at hi
    simp only [ν1]
    rw [load_store_byte (μ := ν) (a := y 2 + 64#64) (n := 2) _ (hD'.mapped (by bv_omega) (by bv_omega)) i
      (by omega) (by bv_omega)]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl

  refine ts_tail n x f μ os c e G D hx0 hgp hsp hD _ g ν1 os1 ?_ ?_ [48] ?_ (by decide) k
  · tsst I1
  · reg_simp; rw [y2]
  · reg_simp; rw [y2]; exact hs


/-- `"undefined"` (copied from `.rodata`) -/
theorem ts_undef (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 384 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x3fc#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 : y 0 = 0 := by rw [I.hy 0 (by decide)]; exact hx0
  obtain ⟨r1, r2, r3⟩ := rodata_load (ν := ν) I.W.text 348 8 (by omega) (by omega) (by omega) (by decide)
    0x656e696665646e75#64 (by decide +kernel) (a := &"undefined"#64) rfl
  obtain ⟨q1, q2, q3⟩ := rodata_load (ν := ν) I.W.text 356 2 (by omega) (by omega) (by omega) (by decide)
    0x0064#16 (by decide +kernel) (a := &"undefined"+0x8#64) rfl
  wp_step; wp_step; wp_step
  rotate_left; · exact ⟨r1, ⟨_, r2⟩, r3⟩
  wp_step
  rotate_left; · exact ⟨q1, ⟨_, q2⟩, q3⟩
  rw [r2, q2]; simp only [Option.getD_some]
  wp_step; wps hD'; wps hD'; wp_step
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 224) := by stack_frame
  have I1 := I.stk hsp (by omega) hF1 hK1
  have hs : ν1.cstring (x 2 - 256#64 + 64#64) [117, 110, 100, 101, 102, 105, 110, 101, 100] := by
    have hD1 := I1.W.data; unfold dataLo dataLen at hD1
    refine cstring_of_loads (hD1.sub (by bv_omega) (by simp; bv_omega)).2.1 (fun i hi => ?_) (by decide)
    simp at hi
    simp only [ν1]
    by_cases h8 : i < 8
    · mem_simp hD'
      rw [load_store_byte (μ := ν) (a := y 2 + 64#64) (n := 8) _ (hD'.mapped (by bv_omega) (by bv_omega)) i h8 (by bv_omega)]
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      all_goals rfl
    · rw [load_store_byte (μ := ν.store (y 2 + 64#64) 8 7308895133777555061#64) (a := y 2 + 64#64 + 8#64) (n := 2) _
        ((hD'.samePerm (samePerm_store _ _ _ _)).mapped (by bv_omega) (by bv_omega)) (i - 8) (by omega) (by bv_omega)]
      obtain rfl | rfl : i = 8 ∨ i = 9 := by omega
      all_goals rfl
  refine ts_tail n x f μ os c e G D hx0 hgp hsp hD _ g ν1 os1 ?_ ?_ [117, 110, 100, 101, 102, 105, 110, 101, 100] ?_ (by decide) k
  · tsst I1
  · reg_simp; rw [y2]
  · reg_simp; rw [y2]; exact hs


set_option maxHeartbeats 1000000 in
/-- `strcpy(buf, lit)` of a `.rodata` literal, then the tail. -/
theorem ts_strcpy (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 384 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (s : List Byte) (hs : ν.cstring (y 11) s) (hl : s.length < 64)
    (hr1 : &_etext ≤ (y 11).toNat) (hr2 : (y 11).toNat + s.length + 1 ≤ &_etext + 18560)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x454#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.W.data
  unfold dataLo dataLen at hD'
  have y2 := I.y2
  have y0 : y 0 = 0 := by rw [I.hy 0 (by decide)]; exact hx0
  have hsr : DataRange (y 11) (s.length + 1) := by unfold DataRange; right; omega
  have hd : RW ν (x 2 - 256#64 + 64#64) (s.length + 1) := hD'.sub (by bv_omega) (by bv_omega)
  wp_step; wp_step; wp_step
  refine strcpy_spec n _ g ν os1 (by reg_simp; exact y0) s (by reg_simp; exact hs) (by reg_simp; exact hsr)
    (by reg_simp; rw [y2]; exact hd) (by
      reg_simp; rw [y2]
      exact disjoint_of_ne hd.1 hsr fun i hi j hj heq => by bv_omega) ?_
  intro x1 hc1
  rw [clobbers_eq hc1 (by decide)]; simp only [List.foldl]
  pc_simp
  wp_step
  generalize hν1 : ν.storeList _ (s ++ [0]) = ν1
  rw [y2] at hν1
  have hK1 : KeepPerm ν ν1 := by rw [← hν1]; exact keepPerm_storeList _ _ _
  have hF1 : Frame ν ν1 (InR (x 2 - 256#64) 224) := by
    rw [← hν1]; exact frame_storeList _ _ fun a h => by simp at h; unfold InR; bv_omega
  have I1 := I.stk hsp (by omega) hF1 hK1
  have hs1 : ν1.cstring (x 2 - 256#64 + 64#64) s := by
    have hl1 := loadList_storeList (μ := ν) (a := x 2 - 256#64 + 64#64) (bs := s ++ [0])
      (by simpa using hd.2.1) (by simp; omega)
    rw [hν1] at hl1
    refine ⟨hK1.can (by simpa [Mem.readable] using hd.2.1), by simpa using hl1, hs.2.2⟩
  refine ts_tail n x f μ os c e G D hx0 hgp hsp hD _ g ν1 os1 ?_ ?_ s ?_ hl k
  · tsst I1
  · reg_simp; rw [y2]
  · reg_simp; rw [y2]; exact hs1

theorem ts_lit (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 384 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (k : TsK n x f μ os c e G D) (j : Nat) (s : List Byte)
    (hj : j + s.length + 1 ≤ 18560) (hl : s.length < 64)
    (hd : ∀ i < s.length + 1, (s ++ [0])[i]? = some (postText.getD (j + i) 0)) (h0 : 0 ∉ s)
    (ha : y 11 = &_etext#64 + BitVec.ofNat 64 j) :
    Wp n ⟨&to_string+0x454#64, y, g, ν, os1⟩ := by
  have hs := rodata_cstring I.W.text j s hj hd h0
  rw [← ha] at hs
  refine ts_strcpy n x f μ os c e G D hx0 hgp hsp hD y g ν os1 I s hs hl ?_ ?_ k
  · rw [ha]; simp; omega
  · rw [ha]; simp; omega

theorem ts_nan (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 384 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x44c#64, y, g, ν, os1⟩ := by
  wp_step; wp_step
  refine ts_lit n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 ?_ k 0xb2c [78, 97, 78]
    (by decide) (by decide) (by decide +kernel) (by decide) (by reg_simp; rfl)
  tsst I

theorem ts_inf (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 384 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x3f0#64, y, g, ν, os1⟩ := by
  wp_step; wp_step; wp_step
  refine ts_lit n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 ?_ k 0xb44
    [73, 110, 102, 105, 110, 105, 116, 121]
    (by decide) (by decide) (by decide +kernel) (by decide) (by reg_simp; rfl)
  tsst I

theorem ts_ninf (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 384 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x6fc#64, y, g, ν, os1⟩ := by
  wp_step; wp_step; wp_step
  refine ts_lit n x f μ os c e G D hx0 hgp hsp hD _ g ν os1 ?_ k 0xb34
    [45, 73, 110, 102, 105, 110, 105, 116, 121]
    (by decide) (by decide) (by decide +kernel) (by decide) (by reg_simp; rfl)
  tsst I

theorem FmtA.lits' {s : Sink} {μ : Mem} {sp : Addr} {args : List (BitVec 64)} (l : List Byte)
    (h : 37 ∉ l) : FmtA s μ sp l args l.length := by
  simpa using FmtA.lits_app (t := []) l h (FmtA.nil args)

set_option maxHeartbeats 4000000 in
/-- `to_string` of a function at `&to_string+0x41c`. -/
theorem ts_fn (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (hk : G.ty (y 8) = some .fn) (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x41c#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have y2 := I.y2
  have y0 : y 0 = 0 := by rw [I.hy 0 (by decide)]; exact hx0
  have ho : FnAt ν G (y 8) := I.H.obj _ _ hk
  obtain ⟨nm, hnm, hN⟩ := ho.name
  obtain ⟨cs, hcs, hr, hloc⟩ := hN.loc I.W I.H
  have hR := I.H.rw ho.own ho.range
  have hlt := hR.1.lt
  have hal := ho.al
  have hA := RW.access (b := y 8 + 8#64) (m := 8) hR (by bv_omega) (by bv_omega) (by decide)
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_umod, BitVec.toNat_add]; omega)
  iterate 1 wp_step
  rotate_left; · exact ⟨hA.1, ⟨_, hnm⟩, hA.2.1⟩
  rw [hnm]; simp only [Option.getD_some]
  iterate 6 wp_step
  have hb := hr; unfold DataRange at hb
  refine ts_snprintf n x f μ os c e G D hx0 hsp hD _ g ν os1 (by tsst I) (by reg_simp; rw [y2])
    (by reg_simp; rw [y2]) (by reg_simp) 2916
    ([102, 117, 110, 99, 116, 105, 111, 110, 32] ++ 37 :: 115 :: [40, 41, 32, 123, 32, 91, 98, 121, 116, 101, 99, 111, 100, 101, 93, 32, 125])
    (by decide) (by decide +kernel) (by decide) (by reg_simp; rfl) _ ?_
    (FmtA.lits_app _ (by decide) (FmtA.str _ _ _ cs (cstring_Bytes hcs hr) ?_ hcs.2.2
      (FmtA.lits' [40, 41, 32, 123, 32, 91, 98, 121, 116, 101, 99, 111, 100, 101, 93, 32, 125] (by decide)))) ?_
  · simp; omega
  · simp only [callBuf, bufSink]; reg_simp; rw [y2]
    refine ⟨hr, hcs.1, ⟨?_, ?_, fun h => absurd rfl h, fun _ => ?_⟩, ?_⟩ <;>
      simp only [AboveSp, Disj, eStatic] <;> bv_omega
  intro x' f' ν' os2 cs' I' h9 hs' hl'
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wp_step
  exact ts_tail n x f μ os c e G D hx0 hgp hsp (by omega) x' f' ν' os2 I' h9 cs' (h9 ▸ hs') hl' k

set_option maxHeartbeats 4000000 in
/-- `to_string` of a native at `&to_string+0x3a8`. -/
theorem ts_nat (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (hk : G.ty (y 8) = some .nat) (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x3a8#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have y2 := I.y2
  have y0 : y 0 = 0 := by rw [I.hy 0 (by decide)]; exact hx0
  have ho : NatAt ν G (y 8) := I.H.obj _ _ hk
  obtain ⟨nm, hnm, hN⟩ := ho.name
  obtain ⟨cs, hcs, hr, hloc⟩ := hN.loc I.W I.H
  have hR := I.H.rw ho.own ho.range
  have hlt := hR.1.lt
  have hal := ho.al
  have hA := RW.access (b := y 8 + 8#64) (m := 8) hR (by bv_omega) (by bv_omega) (by decide)
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_umod, BitVec.toNat_add]; omega)
  iterate 1 wp_step
  rotate_left; · exact ⟨hA.1, ⟨_, hnm⟩, hA.2.1⟩
  rw [hnm]; simp only [Option.getD_some]
  iterate 6 wp_step
  have hb := hr; unfold DataRange at hb
  refine ts_snprintf n x f μ os c e G D hx0 hsp hD _ g ν os1 (by tsst I) (by reg_simp; rw [y2])
    (by reg_simp; rw [y2]) (by reg_simp) 2948
    ([102, 117, 110, 99, 116, 105, 111, 110, 32] ++ 37 :: 115 :: [40, 41, 32, 123, 32, 91, 110, 97, 116, 105, 118, 101, 32, 99, 111, 100, 101, 93, 32, 125])
    (by decide) (by decide +kernel) (by decide) (by reg_simp; rfl) _ ?_
    (FmtA.lits_app _ (by decide) (FmtA.str _ _ _ cs (cstring_Bytes hcs hr) ?_ hcs.2.2
      (FmtA.lits' [40, 41, 32, 123, 32, 91, 110, 97, 116, 105, 118, 101, 32, 99, 111, 100, 101, 93, 32, 125] (by decide)))) ?_
  · simp; omega
  · simp only [callBuf, bufSink]; reg_simp; rw [y2]
    refine ⟨hr, hcs.1, ⟨?_, ?_, fun h => absurd rfl h, fun _ => ?_⟩, ?_⟩ <;>
      simp only [AboveSp, Disj, eStatic] <;> bv_omega
  intro x' f' ν' os2 cs' I' h9 hs' hl'
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wp_step
  exact ts_tail n x f μ os c e G D hx0 hgp hsp (by omega) x' f' ν' os2 I' h9 cs' (h9 ▸ hs') hl' k

/-- `to_string` of a string at `&to_string+0x214`: return it. -/
theorem ts_str (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hsp : SpOk D (x 2)) (hD : 256 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (I : TsSt x f μ os c e G D y g ν os1)
    (cs : List Byte) (hk : G.ty (y 8) = some (.str cs)) (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0x214#64, y, g, ν, os1⟩ := by
  obtain ⟨hy, hy2, hg, hra, hs0, hs1, hs2, hW, hH, hF, hfs, hfds⟩ := I
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  rw [← hy2] at hra hs0 hs1 hs2
  wps hD'; wp_step; wps hD'; wps hD'; wps hD'; wp_step; wp_step
  rw [hra, hs0, hs1, hs2]; simp only [Option.getD_some]
  refine k _ g ν os1 c e G cs ?_ hg hW hH (Ghost.le.refl G) (by reg_simp; exact hk) hF
    (fun i hi => .inr (by bv_omega)) hfs hfds
  intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  by_cases a2 : j = 2
  · subst a2; reg_simp; rw [hy2]; bv_omega
  by_cases a8 : j = 8
  · subst a8; reg_simp
  by_cases a9 : j = 9
  · subst a9; reg_simp
  by_cases a18 : j = 18
  · subst a18; reg_simp
  by_cases a1 : j = 1
  · subst a1; reg_simp
  simp [updX, a1, a2, a8, a9, a18, hj]
  exact hy j (by simp [callerSaved]; omega)

end JuicySteak.Image
