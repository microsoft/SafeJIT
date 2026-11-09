/-
`strtod` (`src/libc/strtod.c`), proven safe on the binary. It reads its C
string argument (each read guarded by the previous byte being non-zero), the
static digit buffer `dig` and the big integers `num`, `den`, and writes only its
stack frame (and `__bn_mulpow`'s, just below), `dig`, `num`, `den`, `errno`
and `*end`. The digit count stays `≤ 800` (`≤ 801` with the sticky digit), and
`dig[0] ≠ 0` whenever digits were stored, so the trailing-zero strip cannot run
off the front of `dig`.
-/
import JuicySteak.Prog.Bignum
import JuicySteak.Prog.Math

namespace JuicySteak.Image
open JuicySteak.Proc Mem

def strtodAddr : Addr := &strtod#64
/-- `static char dig[801]`, followed by `static bn num, den` (with padding). -/
abbrev digAddr : Addr := &dig#64
abbrev numAddr : Addr := &num#64
abbrev denAddr : Addr := &den#64

/-- What `strtod` may write: its frame and `__bn_mulpow`'s, the statics, `errno`, `*end`. -/
def sdFoot (x₀ : Nat → BitVec 64) (a : Addr) : Prop :=
  InR (x₀ 2 - 112) 112 a ∨ InR digAddr 1844 a ∨ InR errnoAddr 4 a ∨ (x₀ 11 ≠ 0 ∧ InR (x₀ 11) 8 a)

/-- FP registers that agree except `fa0`, `fa4`, `fa5`. -/
def FAgS (f f' : Nat → BitVec 64) : Prop := ∀ r, r ≠ 10 → r ≠ 14 → r ≠ 15 → f' r = f r

/-- The continuation of `strtod`. -/
def SdK (n : Nat) (x₀ f : Nat → BitVec 64) (μ₀ : Mem) (os : OS) : Prop :=
  ∀ x' f' μ', Clobbers x₀ x' callerSaved → FAgS f f' → Frame μ₀ μ' (sdFoot x₀) → KeepPerm μ₀ μ' →
    textSegment.loaded μ' → Wp n ⟨x₀ 1 &&& ~~~1#64, x', f', μ', os⟩

/-- The fixed facts of a `strtod` call. -/
structure SdCtx (n : Nat) (x₀ f : Nat → BitVec 64) (μ₀ : Mem) (os : OS) (str : List Byte) : Prop where
  x0 : x₀ 0 = 0
  gp : x₀ 3 = gpAddr
  D : RW μ₀ dataLo dataLen
  sp : SpOk 112 (x₀ 2)
  text : textSegment.loaded μ₀
  s : μ₀.cstring (x₀ 10) str
  r : DataRange (x₀ 10) (str.length + 1)
  dis : ∀ i < str.length + 1, ¬ sdFoot x₀ (x₀ 10 + BitVec.ofNat 64 i)
  fin : x₀ 11 = 0 ∨ RW μ₀ (x₀ 11) 8 ∧ (x₀ 11).toNat % 8 = 0 ∧ Disjoint (x₀ 11) 8 (x₀ 2 - 112) 112 ∧
    Disjoint (x₀ 11) 8 digAddr 1844
  k : SdK n x₀ f μ₀ os

theorem SdCtx.mono {n m : Nat} {x₀ f : Nat → BitVec 64} {μ₀ : Mem} {os : OS} {str : List Byte}
    (C : SdCtx n x₀ f μ₀ os str) (h : m ≤ n) : SdCtx m x₀ f μ₀ os str :=
  { C with k := fun x' f' μ' h1 h2 h3 h4 h5 => (C.k x' f' μ' h1 h2 h3 h4 h5).mono h }

/-- The state inside `strtod`: the saved slots `L` hold the caller's registers. -/
structure SdSt (x₀ : Nat → BitVec 64) (μ₀ : Mem) (L : List (Nat × Nat)) (y : Nat → BitVec 64) (ν : Mem) :
    Prop where
  c : Clobbers x₀ y (callerSaved ++ 2 :: L.map Prod.snd)
  sp : y 2 = x₀ 2 + 18446744073709551552#64
  F : Frame μ₀ ν (sdFoot x₀)
  K : KeepPerm μ₀ ν
  text : textSegment.loaded ν
  sv : ∀ p ∈ L, ν.load (x₀ 2 + 18446744073709551552#64 + BitVec.ofNat 64 p.1) 8 = some (x₀ p.2)

abbrev sdL1 : List (Nat × Nat) := [(56, 1), (24, 19)]
abbrev sdL2 : List (Nat × Nat) := [(56, 1), (24, 19), (8, 21), (40, 9), (32, 18)]
abbrev sdL3 : List (Nat × Nat) := [(56, 1), (24, 19), (8, 21), (40, 9), (32, 18), (16, 20), (48, 8), (0, 22)]

variable {n : Nat} {x₀ f : Nat → BitVec 64} {μ₀ : Mem} {os : OS} {str : List Byte}

theorem clobbers_restore2 {x y z : Nat → BitVec 64} {A B : List Nat} (hy : Clobbers x y (A ++ B))
    (hB : ∀ j ∈ B, z j = x j) (hz : Clobbers y z (A ++ B)) : Clobbers x z A := by
  intro j hj
  by_cases hb : j ∈ B
  · exact hB j hb
  · have : j ∉ A ++ B := by simp [hj, hb]
    exact (hz j this).trans (hy j this)

macro "sd_clob" : tactic => `(tactic| (
  simp only [callerSaved, List.map, List.cons_append, List.nil_append]; clobbers))

namespace SdSt
variable {L : List (Nat × Nat)} {y : Nat → BitVec 64} {ν : Mem}

theorem regs (P : SdSt x₀ μ₀ L y ν) {z : Nat → BitVec 64}
    (hz : Clobbers y z (callerSaved ++ 2 :: L.map Prod.snd)) (h2 : z 2 = y 2) : SdSt x₀ μ₀ L z ν :=
  { P with c := fun j hj => (hz j hj).trans (P.c j hj), sp := h2.trans P.sp }

theorem x0 (P : SdSt x₀ μ₀ L y ν) (C : SdCtx n x₀ f μ₀ os str) (h : 0 ∉ L.map Prod.snd := by decide) :
    y 0 = 0 :=
  (P.c 0 (by simp only [List.mem_append, List.mem_cons, not_or] at h ⊢; simp [callerSaved, h])).trans C.x0

theorem gp (P : SdSt x₀ μ₀ L y ν) (C : SdCtx n x₀ f μ₀ os str) (h : 3 ∉ L.map Prod.snd := by decide) : y 3 = gpAddr :=
  (P.c 3 (by simp only [List.mem_append, List.mem_cons, not_or] at h ⊢; simp [callerSaved, h])).trans C.gp

/-- A store into the footprint, away from the saved slots. -/
theorem store (P : SdSt x₀ μ₀ L y ν) (hL : ∀ p ∈ L, p.1 + 8 ≤ 64) (hsp : SpOk 112 (x₀ 2))
    {a : Addr} {m : Nat} (v : BitVec (8 * m)) (hm : a.toNat + m ≤ 2 ^ 64)
    (hin : ∀ b, InR a m b → sdFoot x₀ b)
    (hd : a.toNat + m ≤ (x₀ 2).toNat - 64 ∨ (x₀ 2).toNat ≤ a.toNat) (hw : ν.writable a m) :
    SdSt x₀ μ₀ L y (ν.store a m v) := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hF : Frame ν (ν.store a m v) (InR a m) := frame_store _ _ _ fun b h => by
    simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
  refine ⟨P.c, P.sp, P.F.trans (hF.mono hin), P.K.trans (keepPerm_store _ _ _ _),
    loaded_frame_w P.text hF hw, fun p hp => hF.load (P.sv p hp) fun i hi h => ?_⟩
  have := hL p hp
  unfold InR at h
  have : p.1 < 2 ^ 64 := by omega
  bv_omega

/-- Save register `r` in the slot at `sp + o`. -/
theorem push (P : SdSt x₀ μ₀ L y ν) (hsp : SpOk 112 (x₀ 2)) (hD : RW μ₀ dataLo dataLen) (o r : Nat)
    (ho : o + 8 ≤ 64) (hal : o % 8 = 0) (hr : y r = x₀ r)
    (hL : ∀ p ∈ L, p.1 + 8 ≤ 64) (hfresh : ∀ p ∈ L, p.1 + 8 ≤ o ∨ o + 8 ≤ p.1) (v : BitVec (8 * 8)) (hv : v = y r) :
    SdSt x₀ μ₀ (L ++ [(o, r)]) y (ν.store (x₀ 2 + 18446744073709551552#64 + BitVec.ofNat 64 o) 8 v) := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD.keep P.K; unfold dataLo dataLen at hD'
  have hF : Frame ν (ν.store (x₀ 2 + 18446744073709551552#64 + BitVec.ofNat 64 o) 8 v)
      (InR (x₀ 2 + 18446744073709551552#64 + BitVec.ofNat 64 o) 8) := frame_store _ _ _ fun b h => by
    simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
  refine ⟨P.c.mono fun j hj => ?_, P.sp, P.F.trans (hF.mono fun b h => ?_), P.K.trans (keepPerm_store _ _ _ _),
    loaded_frame_w P.text hF ?_, fun p hp => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.map_append] at hj ⊢
    rcases hj with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · left; unfold InR at *; bv_omega
  · exact (RW.access hD' (b := x₀ 2 + 18446744073709551552#64 + BitVec.ofNat 64 o) (m := 8)
      (by bv_omega) (by bv_omega) (by decide) (by bvo)).2.2
  rcases List.mem_append.1 hp with hp | hp
  · refine hF.load (P.sv p hp) fun i hi h => ?_
    have := hfresh p hp
    have := hL p hp
    have : p.1 < 2 ^ 64 := by omega
    unfold InR at h; bv_omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    rw [← hr, ← hv]
    exact load_store_eq _ rfl (RW.access hD' (b := x₀ 2 + 18446744073709551552#64 + BitVec.ofNat 64 o) (m := 8)
      (by bv_omega) (by bv_omega) (by decide) (by bvo)).2.1

/-- The store to `*end`. -/
theorem storeEnd (P : SdSt x₀ μ₀ L y ν) (C : SdCtx n x₀ f μ₀ os str) (hL : ∀ p ∈ L, p.1 + 8 ≤ 64)
    (h11 : x₀ 11 ≠ 0) (v : BitVec (8 * 8)) : SdSt x₀ μ₀ L y (ν.store (x₀ 11) 8 v) := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  obtain ⟨hE, -, hd1, -⟩ := C.fin.resolve_left h11
  have := hE.1.lt
  unfold Disjoint at hd1
  refine P.store hL C.sp v (by omega) (fun b h => .inr (.inr (.inr ⟨h11, h⟩))) (by bv_omega) (hE.keep P.K).2.2

/-- The `errno` store. -/
theorem storeErrno (P : SdSt x₀ μ₀ L y ν) (C : SdCtx n x₀ f μ₀ os str) (hL : ∀ p ∈ L, p.1 + 8 ≤ 64)
    (v : BitVec (8 * 4)) : SdSt x₀ μ₀ L y (ν.store errnoAddr 4 v) := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D.keep P.K; unfold dataLo dataLen at hD'
  refine P.store hL C.sp v (by decide) (fun b h => .inr (.inr (.inl h))) (by unfold errnoAddr; bv_omega)
    (RW.access hD' (b := errnoAddr) (m := 4) (by decide) (by decide) (by decide) (by decide)).2.2

theorem cstr (P : SdSt x₀ μ₀ L y ν) (C : SdCtx n x₀ f μ₀ os str) : ν.cstring (x₀ 10) str :=
  P.F.cstring C.s C.dis

/-- Reading byte `j ≤ len` of the string. -/
theorem rd (P : SdSt x₀ μ₀ L y ν) (C : SdCtx n x₀ f μ₀ os str) {j : Nat} (hj : j ≤ str.length) {a : Addr}
    (ha : a = x₀ 10 + BitVec.ofNat 64 j) :
    ∃ c : Cell, ν a = some c ∧ (c.val = 0 ↔ j = str.length) ∧
      (DataAddr a 1 ∧ (∃ v, ν.load a 1 = some v) ∧ ν.readable a 1) := by
  subst ha
  obtain ⟨c, hc, hc0⟩ := cstring_byte (P.cstr C) j hj
  exact ⟨c, hc, hc0, cstring_pre (P.cstr C) C.r hj hc⟩

/-- A callee's changes, confined to the footprint and away from the saved slots. -/
theorem frame (P : SdSt x₀ μ₀ L y ν) (hL : ∀ p ∈ L, p.1 + 8 ≤ 64) {ν' : Mem} {R : Addr → Prop}
    (hF : Frame ν ν' R) (hR : ∀ b, R b → sdFoot x₀ b) (hd : ∀ b, R b → ¬ InR (x₀ 2 - 64#64) 64 b)
    (hK : KeepPerm ν ν') (ht : textSegment.loaded ν') (hsp : SpOk 112 (x₀ 2)) : SdSt x₀ μ₀ L y ν' := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  refine ⟨P.c, P.sp, P.F.trans (hF.mono hR), P.K.trans hK, ht, fun p hp => hF.load (P.sv p hp) fun i hi h => ?_⟩
  have := hL p hp
  have : p.1 < 2 ^ 64 := by omega
  exact hd _ h (by unfold InR; bv_omega)

/-- A `bn` routine's changes to a `bn` inside the statics. -/
theorem bn (P : SdSt x₀ μ₀ L y ν) (C : SdCtx n x₀ f μ₀ os str) (hL : ∀ p ∈ L, p.1 + 8 ≤ 64 := by decide)
    {a : Addr} (ha : digAddr.toNat ≤ a.toNat ∧ a.toNat + 516 ≤ digAddr.toNat + 1844) {ν' : Mem}
    (hF : Frame ν ν' (InR a 516)) (hK : KeepPerm ν ν') (ht : textSegment.loaded ν') : SdSt x₀ μ₀ L y ν' := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have : digAddr.toNat = &dig := rfl
  refine P.frame hL hF (fun b h => .inr (.inl ?_)) (fun b h h' => ?_) hK ht C.sp
  · unfold InR at *; omega
  · unfold InR at *; bv_omega

end SdSt

theorem BnOk.frame {ν ν' : Mem} {a : Addr} (h : BnOk ν a) {R : Addr → Prop} (hF : Frame ν ν' R)
    (hK : KeepPerm ν ν') (hd : ∀ i < 4, ¬ R (a + 512#64 + BitVec.ofNat 64 i)) : BnOk ν' a := by
  obtain ⟨hr, hal, kk, hk, hkn⟩ := h
  exact ⟨hr.keep hK, hal, kk, hF.load hk hd, hkn⟩

theorem numOk {μ : Mem} (hD : RW μ dataLo dataLen) : RW μ numAddr 516 ∧ numAddr.toNat % 4 = 0 :=
  ⟨RW.sub hD (by decide) (by decide), by decide⟩

theorem denOk {μ : Mem} (hD : RW μ dataLo dataLen) : RW μ denAddr 516 ∧ denAddr.toNat % 4 = 0 :=
  ⟨RW.sub hD (by decide) (by decide), by decide⟩

/-- `d878`: restore `ra`, `s3` and return. -/
theorem sd_ret (C : SdCtx n x₀ f μ₀ os str) (y g : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL1 y ν)
    (hg : FAgS f g) : Wp n ⟨&strtod+0x120#64, y, g, ν, os⟩ := by
  have hD' := C.D.keep P.K; unfold dataLo dataLen at hD'
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have l1 : ν.load (x₀ 2 + 18446744073709551552#64 + 56#64) 8 = some (x₀ 1) := P.sv (56, 1) (by decide)
  have l19 : ν.load (x₀ 2 + 18446744073709551552#64 + 24#64) 8 = some (x₀ 19) := P.sv (24, 19) (by decide)
  have hy2 := P.sp
  wp_step; all_goals (try rw [hy2]); all_goals try rw_pre hD'
  wp_step; all_goals (try rw [hy2]); all_goals try rw_pre hD'
  wp_step; wp_step
  simp only [hy2, l1, l19, Option.getD_some]
  have hc : Clobbers x₀ y (callerSaved ++ [2, 1, 19]) := P.c
  refine C.k _ _ _ (clobbers_restore hc ?_ (by clobbers)) hg P.F P.K P.text
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> reg_simp <;> bv_omega

/-- `d7e8`: restore `ra`, `s3` and tail-call `__make_double`. -/
theorem sd_md (C : SdCtx n x₀ f μ₀ os str) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL1 y ν) :
    Wp n ⟨&strtod+0x90#64, y, f, ν, os⟩ := by
  have hD' := C.D.keep P.K; unfold dataLo dataLen at hD'
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have l1 : ν.load (x₀ 2 + 18446744073709551552#64 + 56#64) 8 = some (x₀ 1) := P.sv (56, 1) (by decide)
  have l19 : ν.load (x₀ 2 + 18446744073709551552#64 + 24#64) 8 = some (x₀ 19) := P.sv (24, 19) (by decide)
  have hy2 := P.sp
  have hy0 : y 0 = 0 := (P.c 0 (by decide)).trans C.x0
  wp_step; all_goals (try rw [hy2]); all_goals try rw_pre hD'
  wp_step; all_goals (try rw [hy2]); all_goals try rw_pre hD'
  wp_step; wp_step
  simp only [hy2, l1, l19, Option.getD_some]
  refine make_double_spec n _ f ν os (by reg_simp; try exact hy0) fun x' r hc => ?_
  reg_simp
  have hc0 : Clobbers x₀ y (callerSaved ++ [2, 1, 19]) := P.c
  have hr : Clobbers x₀ (updX (updX (updX y 1 (x₀ 1)) 19 (x₀ 19)) 2 (x₀ 2 + 18446744073709551552#64 + 64#64))
      callerSaved := by
    refine clobbers_restore hc0 ?_ (by clobbers)
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> reg_simp <;> bv_omega
  refine C.k _ _ _ (hr.trans (hc.mono (by decide))) (fun r h1 _ _ => by simp [updF, h1]) P.F P.K P.text

/-- `dae4`: restore everything and return. -/
theorem sd_epi (C : SdCtx n x₀ f μ₀ os str) (y g : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL3 y ν)
    (hg : FAgS f g) : Wp n ⟨&strtod+0x38c#64, y, g, ν, os⟩ := by
  have hD' := C.D.keep P.K; unfold dataLo dataLen at hD'
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have l1 : ν.load (x₀ 2 + 18446744073709551552#64 + 56#64) 8 = some (x₀ 1) := P.sv (56, 1) (by decide)
  have l19 : ν.load (x₀ 2 + 18446744073709551552#64 + 24#64) 8 = some (x₀ 19) := P.sv (24, 19) (by decide)
  have l21 : ν.load (x₀ 2 + 18446744073709551552#64 + 8#64) 8 = some (x₀ 21) := P.sv (8, 21) (by decide)
  have l9 : ν.load (x₀ 2 + 18446744073709551552#64 + 40#64) 8 = some (x₀ 9) := P.sv (40, 9) (by decide)
  have l18 : ν.load (x₀ 2 + 18446744073709551552#64 + 32#64) 8 = some (x₀ 18) := P.sv (32, 18) (by decide)
  have l20 : ν.load (x₀ 2 + 18446744073709551552#64 + 16#64) 8 = some (x₀ 20) := P.sv (16, 20) (by decide)
  have l8 : ν.load (x₀ 2 + 18446744073709551552#64 + 48#64) 8 = some (x₀ 8) := P.sv (48, 8) (by decide)
  have l22 : ν.load (x₀ 2 + 18446744073709551552#64 + BitVec.ofNat 64 0) 8 = some (x₀ 22) := P.sv (0, 22) (by decide)
  rw [show (x₀ 2 + 18446744073709551552#64 + BitVec.ofNat 64 0) = x₀ 2 + 18446744073709551552#64 by bv_omega] at l22
  have hy2 := P.sp
  iterate 8 (wp_step; all_goals (try rw [hy2]); all_goals try rw_pre hD')
  wp_step; wp_step
  simp only [hy2, l1, l19, l21, l9, l18, l20, l8, l22, Option.getD_some]
  have hc : Clobbers x₀ y (callerSaved ++ [2, 1, 19, 21, 9, 18, 20, 8, 22]) := P.c
  refine C.k _ _ _ (clobbers_restore hc ?_ (by clobbers)) hg P.F P.K P.text
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reg_simp <;> bv_omega

/-- `dc28`: restore, set `errno` and tail-call `__make_double`. -/
theorem sd_md2 (C : SdCtx n x₀ f μ₀ os str) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL2 y ν) :
    Wp n ⟨&strtod+0x4d0#64, y, f, ν, os⟩ := by
  have hD' := C.D.keep P.K; unfold dataLo dataLen at hD'
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have l1 : ν.load (x₀ 2 + 18446744073709551552#64 + 56#64) 8 = some (x₀ 1) := P.sv (56, 1) (by decide)
  have l19 : ν.load (x₀ 2 + 18446744073709551552#64 + 24#64) 8 = some (x₀ 19) := P.sv (24, 19) (by decide)
  have l21 : ν.load (x₀ 2 + 18446744073709551552#64 + 8#64) 8 = some (x₀ 21) := P.sv (8, 21) (by decide)
  have l9 : ν.load (x₀ 2 + 18446744073709551552#64 + 40#64) 8 = some (x₀ 9) := P.sv (40, 9) (by decide)
  have l18 : ν.load (x₀ 2 + 18446744073709551552#64 + 32#64) 8 = some (x₀ 18) := P.sv (32, 18) (by decide)
  have hy2 := P.sp
  have hy0 := P.x0 C
  have hy3 := P.gp C
  iterate 5 (wp_step; all_goals (try rw [hy2]); all_goals try rw_pre hD')
  wp_step; wp_step
  rotate_left
  · rw [hy3]; rw_pre hD'
  rw [show y 3 + 18446744073709549752#64 = errnoAddr by rw [hy3]; rfl]
  have P' := P.storeErrno C (by decide) 34#32
  wp_step; wp_step
  simp only [hy2, l1, l19, l21, l9, l18, Option.getD_some]
  refine make_double_spec n _ f _ os (by reg_simp; try exact hy0) fun x' r hc => ?_
  reg_simp
  have hc0 : Clobbers x₀ y (callerSaved ++ [2, 1, 19, 21, 9, 18]) := P.c
  have hr : Clobbers x₀ (updX (updX (updX (updX (updX (updX (updX y 9 (x₀ 9)) 18 (x₀ 18)) 21 (x₀ 21)) 1 (x₀ 1))
      19 (x₀ 19)) 14 34#64) 2 (x₀ 2 + 18446744073709551552#64 + 64#64)) callerSaved := by
    refine clobbers_restore2 hc0 ?_ (by sd_clob)
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> reg_simp <;> bv_omega
  exact C.k _ _ _ (hr.trans (hc.mono (by decide))) (fun r h1 _ _ => by simp [updF, h1]) P'.F P'.K P'.text

/-- `d86c`: no digits; store `*end = s0` and return `0`. -/
theorem sd_none (C : SdCtx n x₀ f μ₀ os str) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL1 y ν)
    (h11 : y 11 = x₀ 11) : Wp n ⟨&strtod+0x114#64, y, f, ν, os⟩ := by
  have hy0 := P.x0 C
  have tail : ∀ ν', SdSt x₀ μ₀ sdL1 y ν' → Wp n ⟨&strtod+0x11c#64, y, f, ν', os⟩ := fun ν' P' => by
    wp_step
    exact sd_ret C _ _ _ P' fun r h _ _ => by simp [updF, h]
  wp_step
  pc_cases
  · exact tail ν P
  have h11' : x₀ 11 ≠ 0 := h11 ▸ hpc
  obtain ⟨hE, hEal, -⟩ := C.fin.resolve_left h11'
  have hE' := hE.keep P.K
  rw [← h11] at hE' hEal
  wps hE'
  rw [h11]
  exact tail _ (P.storeEnd C (by decide) h11' _)

/-- `dca0`: the end of the hex path. -/
theorem sd_hexend (C : SdCtx n x₀ f μ₀ os str) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL1 y ν)
    (h11 : y 11 = x₀ 11) : Wp n ⟨&strtod+0x548#64, y, f, ν, os⟩ := by
  have hy0 := P.x0 C
  have tail : ∀ y' ν', SdSt x₀ μ₀ sdL1 y' ν' → Wp n ⟨&strtod+0x550#64, y', f, ν', os⟩ := fun y' ν' P' => by
    have hy0' := P'.x0 C
    have hy3 := P'.gp C
    wp_step; wp_step; wp_step
    refine make_double_spec n _ f ν' os (by reg_simp; exact hy0') fun x' r hc => ?_
    have P2 : SdSt x₀ μ₀ sdL1 x' ν' := P'.regs (Clobbers.trans (by sd_clob) (hc.mono (by decide)))
      (by rw [hc 2 (by decide)]; reg_simp)
    have hx3 := P2.gp C
    reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
    wp_step; wp_step; wp_step; wp_step
    pc_cases
    · exact sd_ret C _ _ _ (P2.regs (by sd_clob) (by reg_simp)) fun r h1 h2 h3 => by simp [updF, h1, h2, h3]
    wp_step; wp_step
    rotate_left
    · have hD' := C.D.keep P2.K; unfold dataLo dataLen at hD'
      rw [hx3]; rw_pre hD'
    rw [show x' 3 + 18446744073709549752#64 = errnoAddr by rw [hx3]; rfl]
    wp_step
    exact sd_ret C _ _ _ ((P2.storeErrno C (by decide) _).regs (by sd_clob) (by reg_simp))
      fun r h1 h2 h3 => by simp [updF, h1, h2, h3]
  wp_step
  pc_cases
  · exact tail _ _ P
  have h11' : x₀ 11 ≠ 0 := h11 ▸ hpc
  obtain ⟨hE, hEal, -⟩ := C.fin.resolve_left h11'
  have hE' := hE.keep P.K
  rw [← h11] at hE' hEal
  wps hE'
  rw [h11]
  exact tail _ _ (P.storeEnd C (by decide) h11' _)

/-- The hex digit loop at `db68`, with `a5` at index `i` of the string. -/
theorem sd_hex_loop (x₀ f : Nat → BitVec 64) (μ₀ : Mem) (os : OS) (str : List Byte) :
    ∀ n, SdCtx n x₀ f μ₀ os str → ∀ (i : Nat) (y : Nat → BitVec 64) (ν : Mem), SdSt x₀ μ₀ sdL1 y ν →
      i ≤ str.length → y 15 = x₀ 10 + BitVec.ofNat 64 i → y 11 = x₀ 11 → y 17 = 54#64 →
      Wp n ⟨&strtod+0x410#64, y, f, ν, os⟩
  | 0, _, _, _, _, _, _, _, _, _ => Wp.zero _
  | m + 1, C, i, y, ν, P, hi, h15, h11, h17 => by
    have C' := C.mono (Nat.le_succ m)
    have hy0 := P.x0 C
    obtain ⟨c, hc, hc0, hpre⟩ := P.rd C hi h15
    wp_step_later
    rotate_left
    · exact hpre
    rw [load_one hc]
    have hexit : ∀ y', Clobbers y y' callerSaved → y' 11 = y 11 → Wp m ⟨&strtod+0x548#64, y', f, ν, os⟩ :=
      fun y' hy' h' => sd_hexend C' _ _ (P.regs (hy'.mono (by simp [callerSaved])) (hy' 2 (by decide)))
        (h'.trans h11)
    wp_step; wp_step; wp_step
    pc_cases
    · exact hexit _ (by sd_clob) (by reg_simp)
    have hil : i < str.length := by
      refine Nat.lt_of_le_of_ne hi fun h => ?_
      have := hc0.2 h
      rw [this] at hpc; exact hpc (by decide)
    have back : ∀ y', Clobbers y y' callerSaved → y' 11 = y 11 → y' 17 = y 17 → y' 15 = y 15 + 1#64 →
        Wp m ⟨&strtod+0x410#64, y', f, ν, os⟩ := fun y' hy' e11 e17 e15 =>
      sd_hex_loop x₀ f μ₀ os str m C' (i + 1) y' ν (P.regs (hy'.mono (by simp [callerSaved])) (hy' 2 (by decide)))
        hil (by rw [e15, h15, add_ofNat_add_one]) (e11.trans h11) (e17.trans h17)
    wp_step
    wp_step
    wp_step
    pc_cases
    · exact hexit _ (by sd_clob) (by reg_simp)
    wp_step
    wp_step
    wp_step
    pc_cases
    all_goals repeat' (first
      | (pc_is 1073797992; exact back _ (by sd_clob) (by reg_simp) (by reg_simp) (by reg_simp))
      | pc_cases
      | wp_step)

/-- `dadc`: set `errno` and return. -/
theorem sd_err (C : SdCtx n x₀ f μ₀ os str) (y g : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL3 y ν)
    (hg : FAgS f g) : Wp n ⟨&strtod+0x384#64, y, g, ν, os⟩ := by
  have hy3 := P.gp C
  wp_step; wp_step
  rotate_left
  · have hD' := C.D.keep P.K; unfold dataLo dataLen at hD'
    rw [hy3]; rw_pre hD'
  rw [show y 3 + 18446744073709549752#64 = errnoAddr by rw [hy3]; rfl]
  exact sd_epi C _ _ _ ((P.storeErrno C (by decide) _).regs (by sd_clob) (by reg_simp)) hg

/-- `daac`: build the double from the quotient and return it. -/
theorem sd_final (C : SdCtx n x₀ f μ₀ os str) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL3 y ν)
    (h21 : y 21 = digAddr) : Wp n ⟨&strtod+0x354#64, y, f, ν, os⟩ := by
  have hy0 := P.x0 C
  have hD' := C.D.keep P.K; unfold dataLo dataLen at hD'
  wp_step
  rotate_left
  · rw [h21]; rw_pre hD'
  wp_step; wp_step; wp_step; wp_step; wp_step
  refine make_double_spec n _ f ν os (by reg_simp; try exact hy0) fun x' r hc => ?_
  have P2 : SdSt x₀ μ₀ sdL3 x' ν := P.regs (Clobbers.trans (by sd_clob) (hc.mono (by decide)))
    (by rw [hc 2 (by decide)]; reg_simp)
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wp_step; wp_step; wp_step
  pc_cases
  · exact sd_err C _ _ _ (P2.regs (by sd_clob) (by reg_simp)) fun r h1 h2 h3 => by simp [updF, h1, h2, h3]
  wp_step; wp_step; wp_step
  pc_cases
  · exact sd_epi C _ _ _ (P2.regs (by sd_clob) (by reg_simp)) fun r h1 h2 h3 => by simp [updF, h1, h2, h3]
  exact sd_err C _ _ _ (P2.regs (by sd_clob) (by reg_simp)) fun r h1 h2 h3 => by simp [updF, h1, h2, h3]

theorem num_den (i : Nat) (hi : i < 4) : ¬ InR numAddr 516 (denAddr + 512#64 + BitVec.ofNat 64 i) := by
  unfold InR; have : (BitVec.ofNat 64 i).toNat = i := by simp; omega
  bv_omega
theorem den_num (i : Nat) (hi : i < 4) : ¬ InR denAddr 516 (numAddr + 512#64 + BitVec.ofNat 64 i) := by
  unfold InR; have : (BitVec.ofNat 64 i).toNat = i := by simp; omega
  bv_omega

/-- The long division loop at `da78`. -/
theorem sd_div (x₀ f : Nat → BitVec 64) (μ₀ : Mem) (os : OS) (str : List Byte) :
    ∀ n, SdCtx n x₀ f μ₀ os str → ∀ (y : Nat → BitVec 64) (ν : Mem), SdSt x₀ μ₀ sdL3 y ν →
      y 20 = numAddr → y 9 = denAddr → y 21 = digAddr → BnOk ν numAddr → BnOk ν denAddr →
      Wp n ⟨&strtod+0x320#64, y, f, ν, os⟩
  | 0, _, _, _, _, _, _, _, _, _ => Wp.zero _
  | m + 1, C, y, ν, P, h20, h9, h21, hN, hD => by
    have C' := C.mono (Nat.le_succ m)
    have hy0 := P.x0 C
    wp_step_later; wp_step; wp_step
    refine bn_cmp_spec m _ f ν os (by reg_simp; try exact hy0) (by reg_simp; rw [h20]; exact hN)
      (by reg_simp; rw [h9]; exact hD) fun x' hc => ?_
    have P1 : SdSt x₀ μ₀ sdL3 x' ν := P.regs (Clobbers.trans (by sd_clob) (hc.mono (by decide)))
      (by rw [hc 2 (by decide)]; reg_simp)
    have e20 : x' 20 = numAddr := by rw [hc 20 (by decide)]; reg_simp; exact h20
    have e9 : x' 9 = denAddr := by rw [hc 9 (by decide)]; reg_simp; exact h9
    have e21 : x' 21 = digAddr := by rw [hc 21 (by decide)]; reg_simp; exact h21
    have hx0 := P1.x0 C
    reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
    -- after the (optional) subtraction, at `daa0`
    have tail : ∀ z ν', SdSt x₀ μ₀ sdL3 z ν' → z 20 = numAddr → z 9 = denAddr → z 21 = digAddr →
        BnOk ν' numAddr → BnOk ν' denAddr → Wp m ⟨&strtod+0x348#64, z, f, ν', os⟩ := by
      intro z ν' Q z20 z9 z21 hN' hD'
      have hz0 := Q.x0 C
      wp_step; wp_step; wp_step
      pc_cases
      · wp_step
        refine bn_shr1_spec m _ f ν' os (by reg_simp; exact hz0) Q.text (by reg_simp; rw [z9]; exact hD')
          fun x2 ν2 hc2 hF2 hK2 hB2 ht2 => ?_
        reg_simp at hF2 hB2 ⊢; rw [z9] at hF2 hB2
        simp only [BitVec.reduceAnd, BitVec.reduceNot]
        wp_step
        refine sd_div x₀ f μ₀ os str m C' x2 ν2
          ((Q.regs (Clobbers.trans (by sd_clob) (hc2.mono (by decide))) (by rw [hc2 2 (by decide)]; reg_simp)).bn
            C (by decide) (by decide) hF2 hK2 ht2)
          (by rw [hc2 20 (by decide)]; reg_simp; exact z20) (by rw [hc2 9 (by decide)]; reg_simp; exact z9)
          (by rw [hc2 21 (by decide)]; reg_simp; exact z21) (hN'.frame hF2 hK2 den_num) hB2
      · exact sd_final C' _ _ (Q.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact z21)
    wp_step; wp_step; wp_step; wp_step; wp_step
    pc_cases
    · exact tail _ _ (P1.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact e20) (by reg_simp; exact e9)
        (by reg_simp; exact e21) hN hD
    wp_step
    refine bn_sub_spec m _ f ν os (by reg_simp; exact hx0) P1.text (by reg_simp; rw [e20]; exact hN)
      (by reg_simp; rw [e9]; exact hD) fun x2 ν2 hc2 hF2 hK2 hB2 ht2 => ?_
    reg_simp at hF2 hB2 ⊢; rw [e20] at hF2 hB2
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    wp_step
    exact tail _ _ ((P1.regs (Clobbers.trans (by sd_clob) (hc2.mono (by decide))) (by rw [hc2 2 (by decide)]; reg_simp)).bn
        C (by decide) (by decide) hF2 hK2 ht2 |>.regs (by sd_clob) (by reg_simp))
      (by reg_simp; rw [hc2 20 (by decide)]; reg_simp; exact e20) (by reg_simp; rw [hc2 9 (by decide)]; reg_simp; exact e9)
      (by reg_simp; rw [hc2 21 (by decide)]; reg_simp; exact e21) hB2 (hD.frame hF2 hK2 num_den)

/-- The facts about the `bn` phase. -/
structure SdB (x₀ : Nat → BitVec 64) (μ₀ : Mem) (y : Nat → BitVec 64) (ν : Mem) : Prop where
  P : SdSt x₀ μ₀ sdL3 y ν
  y20 : y 20 = numAddr
  y9 : y 9 = denAddr
  y21 : y 21 = digAddr
  N : BnOk ν numAddr
  D : BnOk ν denAddr

/-- After a call that preserves the callee-saved registers and leaves memory alone. -/
theorem SdB.ro {y z : Nat → BitVec 64} {ν : Mem} (B : SdB x₀ μ₀ y ν)
    (hz : Clobbers y z (callerSaved ++ [1, 8, 18, 19, 22])) : SdB x₀ μ₀ z ν :=
  ⟨B.P.regs (hz.mono (by decide)) (hz 2 (by decide)), (hz 20 (by decide)).trans B.y20,
    (hz 9 (by decide)).trans B.y9, (hz 21 (by decide)).trans B.y21, B.N, B.D⟩

theorem SdB.num {y z : Nat → BitVec 64} {ν ν' : Mem} (B : SdB x₀ μ₀ y ν) (C : SdCtx n x₀ f μ₀ os str)
    (hz : Clobbers y z (callerSaved ++ [1, 8, 18, 19, 22])) (hF : Frame ν ν' (InR numAddr 516)) (hK : KeepPerm ν ν')
    (hN : BnOk ν' numAddr) (ht : textSegment.loaded ν') : SdB x₀ μ₀ z ν' :=
  ⟨((B.ro hz).P.bn C (by decide) (by decide) hF hK ht), (B.ro hz).y20, (B.ro hz).y9, (B.ro hz).y21, hN,
    B.D.frame hF hK num_den⟩

theorem SdB.den {y z : Nat → BitVec 64} {ν ν' : Mem} (B : SdB x₀ μ₀ y ν) (C : SdCtx n x₀ f μ₀ os str)
    (hz : Clobbers y z (callerSaved ++ [1, 8, 18, 19, 22])) (hF : Frame ν ν' (InR denAddr 516)) (hK : KeepPerm ν ν')
    (hD : BnOk ν' denAddr) (ht : textSegment.loaded ν') : SdB x₀ μ₀ z ν' :=
  ⟨((B.ro hz).P.bn C (by decide) (by decide) hF hK ht), (B.ro hz).y20, (B.ro hz).y9, (B.ro hz).y21,
    B.N.frame hF hK den_num, hD⟩

/-- `da58`: shift `den`, check for overflow, then divide. -/
theorem sd_da58 (C : SdCtx n x₀ f μ₀ os str) (y : Nat → BitVec 64) (ν : Mem) (B : SdB x₀ μ₀ y ν) :
    Wp n ⟨&strtod+0x300#64, y, f, ν, os⟩ := by
  have hy0 := B.P.x0 C
  wp_step; wp_step; wp_step
  refine bn_shl_spec n _ f ν os (by reg_simp; try exact hy0) B.P.text (by reg_simp; rw [B.y9]; exact B.D)
    fun x2 ν2 hc2 hF2 hK2 hB2 ht2 => ?_
  reg_simp at hF2 hB2 ⊢; rw [B.y9] at hF2 hB2
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  have B2 := B.den C (Clobbers.trans (by sd_clob) (hc2.mono (by decide))) hF2 hK2 hB2 ht2
  wp_step; wp_step; wp_step
  pc_cases
  · wp_step; wp_step
    exact sd_err C _ _ _ (B2.P.regs (by sd_clob) (by reg_simp)) fun r h1 h2 h3 => by simp [updF, h1, h2, h3]
  wp_step; wp_step
  exact sd_div x₀ f μ₀ os str n C _ _ (B2.P.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact B2.y20)
    (by reg_simp; exact B2.y9) (by reg_simp; exact B2.y21) B2.N B2.D

/-- `da10`: normalise `num/den` to a 56-bit quotient. -/
theorem sd_scale (C : SdCtx n x₀ f μ₀ os str) (y : Nat → BitVec 64) (ν : Mem) (B : SdB x₀ μ₀ y ν) :
    Wp n ⟨&strtod+0x2b8#64, y, f, ν, os⟩ := by
  have hy0 := B.P.x0 C
  wp_step; wp_step
  refine bn_bitlen_spec n _ f ν os (by reg_simp; try exact hy0) (by reg_simp; rw [B.y20]; exact B.N) fun x1 hc1 => ?_
  have B1 := B.ro (Clobbers.trans (by sd_clob) (hc1.mono (by decide)))
  have hx0 := B1.P.x0 C
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wp_step; wp_step; wp_step
  refine bn_bitlen_spec n _ f ν os (by reg_simp; exact hx0) (by reg_simp; rw [B1.y9]; exact B1.D) fun x2 hc2 => ?_
  have B2 := B1.ro (Clobbers.trans (by sd_clob) (hc2.mono (by decide)))
  have hx0' := B2.P.x0 C
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  iterate 9 wp_step
  pc_cases
  · wp_step; wp_step; wp_step
    refine bn_shl_spec n _ f ν os (by reg_simp; exact hx0') B2.P.text (by reg_simp; rw [B2.y9]; exact B2.D)
      fun x3 ν3 hc3 hF3 hK3 hB3 ht3 => ?_
    reg_simp at hF3 hB3 ⊢; rw [B2.y9] at hF3 hB3
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    have B3 := B2.den C (Clobbers.trans (by sd_clob) (hc3.mono (by decide))) hF3 hK3 hB3 ht3
    wp_step; wp_step
    exact sd_da58 C _ _ (B3.ro (by sd_clob))
  wp_step; wp_step; wp_step
  refine bn_shl_spec n _ f ν os (by reg_simp; exact hx0') B2.P.text (by reg_simp; rw [B2.y20]; exact B2.N)
    fun x3 ν3 hc3 hF3 hK3 hB3 ht3 => ?_
  reg_simp at hF3 hB3 ⊢; rw [B2.y20] at hF3 hB3
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  have B3 := B2.num C (Clobbers.trans (by sd_clob) (hc3.mono (by decide))) hF3 hK3 hB3 ht3
  wp_step
  exact sd_da58 C _ _ (B3.ro (by sd_clob))

theorem sd_sp48 (C : SdCtx n x₀ f μ₀ os str) : SpOk 48 (x₀ 2 + 18446744073709551552#64) := by
  have hsp' := C.sp; unfold SpOk at *
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at *
  bv_omega

/-- `__bn_mulpow` on a `bn` in the statics. -/
theorem SdSt.mp {L : List (Nat × Nat)} {y : Nat → BitVec 64} {ν ν' : Mem} (P : SdSt x₀ μ₀ L y ν)
    (C : SdCtx n x₀ f μ₀ os str) (hL : ∀ p ∈ L, p.1 + 8 ≤ 64 := by decide)
    {a : Addr} (ha : digAddr.toNat ≤ a.toNat ∧ a.toNat + 516 ≤ digAddr.toNat + 1844)
    (hF : Frame ν ν' (mpFoot (x₀ 2 + 18446744073709551552#64) a)) (hK : KeepPerm ν ν')
    (ht : textSegment.loaded ν') : SdSt x₀ μ₀ L y ν' := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have : digAddr.toNat = &dig := rfl
  refine P.frame hL hF (fun b h => ?_) (fun b h h' => ?_) hK ht C.sp
  · rcases h with h | h
    · right; left; unfold InR at *; omega
    · left; unfold InR at *; bv_omega
  · rcases h with h | h <;> unfold InR at * <;> bv_omega

theorem mp_num (C : SdCtx n x₀ f μ₀ os str) (i : Nat) (hi : i < 4) :
    ¬ mpFoot (x₀ 2 + 18446744073709551552#64) numAddr (denAddr + 512#64 + BitVec.ofNat 64 i) := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have : (BitVec.ofNat 64 i).toNat = i := by simp; omega
  rintro (h | h) <;> unfold InR at h <;> bv_omega

theorem mp_den (C : SdCtx n x₀ f μ₀ os str) (i : Nat) (hi : i < 4) :
    ¬ mpFoot (x₀ 2 + 18446744073709551552#64) denAddr (numAddr + 512#64 + BitVec.ofNat 64 i) := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have : (BitVec.ofNat 64 i).toNat = i := by simp; omega
  rintro (h | h) <;> unfold InR at h <;> bv_omega

/-- `d9ec`: `den = 1`, then scale by `10^|e|`. -/
theorem sd_d9ec (C : SdCtx n x₀ f μ₀ os str) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL3 y ν)
    (h20 : y 20 = numAddr) (h21 : y 21 = digAddr) (hN : BnOk ν numAddr) :
    Wp n ⟨&strtod+0x294#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hy0 := P.x0 C
  wp_step; wp_step; wp_step; wp_step
  refine bn_set_spec n _ f ν os (by reg_simp; try exact hy0) P.text (C.D.keep P.K)
    (by reg_simp; rw [h21]; exact denOk (C.D.keep P.K)) fun x1 ν1 hc1 hF1 hK1 hB1 ht1 => ?_
  reg_simp at hF1 hB1 ⊢; rw [h21] at hF1 hB1
  rw [show digAddr + 1328#64 = denAddr from rfl] at hF1 hB1
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  have B : SdB x₀ μ₀ x1 ν1 := ⟨(P.regs (Clobbers.trans (by sd_clob) (hc1.mono (by decide)))
      (by rw [hc1 2 (by decide)]; reg_simp)).bn C (by decide) (by decide) hF1 hK1 ht1,
    by rw [hc1 20 (by decide)]; reg_simp; exact h20, by rw [hc1 9 (by decide)]; reg_simp; rw [h21]; rfl,
    by rw [hc1 21 (by decide)]; reg_simp; exact h21, hN.frame hF1 hK1 den_num, hB1⟩
  have hx0 := B.P.x0 C
  have hx2 := B.P.sp
  wp_step; wp_step
  pc_cases
  · wp_step; wp_step; wp_step; wp_step
    refine bn_mulpow_spec n _ f ν1 os (by reg_simp; exact hx0) (C.D.keep B.P.K) B.P.text
      (by reg_simp; rw [hx2]; exact sd_sp48 C) (by reg_simp; rw [B.y9]; exact B.D)
      (by reg_simp; rw [hx2, B.y9]; left; bv_omega) fun x2 ν2 hc2 hF2 hK2 hB2 ht2 => ?_
    reg_simp at hF2 hB2 ⊢; rw [B.y9, hx2] at hF2; rw [B.y9] at hB2
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    have hz : Clobbers x1 x2 (callerSaved ++ [1, 8, 18, 19, 22]) := Clobbers.trans (by sd_clob) (hc2.mono (by decide))
    wp_step
    exact sd_scale C _ _ ⟨(B.ro hz).P.mp C (by decide) (by decide) hF2 hK2 ht2, (B.ro hz).y20, (B.ro hz).y9,
      (B.ro hz).y21, B.N.frame hF2 hK2 (mp_den C), hB2⟩
  wp_step; wp_step; wp_step
  refine bn_mulpow_spec n _ f ν1 os (by reg_simp; exact hx0) (C.D.keep B.P.K) B.P.text
    (by reg_simp; rw [hx2]; exact sd_sp48 C) (by reg_simp; rw [B.y20]; exact B.N)
    (by reg_simp; rw [hx2, B.y20]; left; bv_omega) fun x2 ν2 hc2 hF2 hK2 hB2 ht2 => ?_
  reg_simp at hF2 hB2 ⊢; rw [B.y20, hx2] at hF2; rw [B.y20] at hB2
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  have hz : Clobbers x1 x2 (callerSaved ++ [1, 8, 18, 19, 22]) := Clobbers.trans (by sd_clob) (hc2.mono (by decide))
  exact sd_scale C _ _ ⟨(B.ro hz).P.mp C (by decide) (by decide) hF2 hK2 ht2, (B.ro hz).y20, (B.ro hz).y9,
    (B.ro hz).y21, hB2, B.D.frame hF2 hK2 (mp_num C)⟩

/-- The `num = num * 10 + dig[i]` loop at `d9d4`. -/
theorem sd_muladd (x₀ f : Nat → BitVec 64) (μ₀ : Mem) (os : OS) (str : List Byte) :
    ∀ n, SdCtx n x₀ f μ₀ os str → ∀ (i k : Nat) (y : Nat → BitVec 64) (ν : Mem), SdSt x₀ μ₀ sdL3 y ν →
      y 20 = numAddr → y 21 = digAddr → BnOk ν numAddr → i < k → k ≤ 801 →
      y 8 = digAddr + BitVec.ofNat 64 i → y 22 = digAddr + BitVec.ofNat 64 k →
      Wp n ⟨&strtod+0x27c#64, y, f, ν, os⟩
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => Wp.zero _
  | m + 1, C, i, k, y, ν, P, h20, h21, hN, hik, hk, h8, h22 => by
    have C' := C.mono (Nat.le_succ m)
    have hy0 := P.x0 C
    have hD' := C.D.keep P.K; unfold dataLo dataLen at hD'
    wp_step_later
    rotate_left
    · rw [h8]; rw_pre hD'
    wp_step; wp_step; wp_step; wp_step
    refine bn_muladd_spec m _ f ν os (by reg_simp; try exact hy0) P.text (by reg_simp; rw [h20]; exact hN)
      fun x1 ν1 hc1 hF1 hK1 hB1 ht1 => ?_
    reg_simp at hF1 hB1 ⊢; rw [h20] at hF1 hB1
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    have P1 := (P.regs (Clobbers.trans (by sd_clob) (hc1.mono (by decide)))
      (by rw [hc1 2 (by decide)]; reg_simp)).bn C (by decide) (by decide) hF1 hK1 ht1
    have e8 : x1 8 = digAddr + BitVec.ofNat 64 (i + 1) := by
      rw [hc1 8 (by decide)]; reg_simp; rw [h8, add_ofNat_add_one]
    have e22 : x1 22 = digAddr + BitVec.ofNat 64 k := by rw [hc1 22 (by decide)]; reg_simp; exact h22
    have e20 : x1 20 = numAddr := by rw [hc1 20 (by decide)]; reg_simp; exact h20
    have e21 : x1 21 = digAddr := by rw [hc1 21 (by decide)]; reg_simp; exact h21
    wp_step
    pc_cases
    · exact sd_muladd x₀ f μ₀ os str m C' (i + 1) k x1 ν1 P1 e20 e21 hB1
        (by
          refine Nat.lt_of_le_of_ne hik fun h => hpc ?_
          rw [e8, e22, h])
        hk e8 e22
    · exact sd_d9ec C' _ _ P1 e20 e21 hB1

/-- `d998`: range checks, then `num = digits`, `den = 1`, and the division. -/
theorem sd_main (C : SdCtx n x₀ f μ₀ os str) (k : Nat) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL2 y ν)
    (hk1 : 1 ≤ k) (hk : k ≤ 801) (h9 : y 9 = BitVec.ofNat 64 k) (h21 : y 21 = digAddr) :
    Wp n ⟨&strtod+0x240#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hy2 := P.sp
  have hy0 := P.x0 C
  have hD0 := C.D
  wp_step; wp_step; wp_step
  pc_cases
  · iterate 6 wp_step
    exact sd_md2 C _ _ (P.regs (by sd_clob) (by reg_simp))
  wp_step; wp_step
  pc_cases
  · iterate 4 wp_step
    exact sd_md2 C _ _ (P.regs (by sd_clob) (by reg_simp))
  have hD' := C.D.keep P.K; unfold dataLo dataLen at hD'
  wp_step; all_goals (try rw [hy2]); all_goals try rw_pre hD'
  have P1 := P.push C.sp C.D 16 20 (by decide) (by decide) (P.c 20 (by decide)) (by decide) (by decide) (y 20) rfl
  have hD1 := C.D.keep P1.K; unfold dataLo dataLen at hD1
  wp_step; wp_step; wp_step; wp_step; all_goals (try rw [hy2]); all_goals try rw_pre hD1
  have P2 := P1.push C.sp C.D 48 8 (by decide) (by decide) (P.c 8 (by decide)) (by decide) (by decide) (y 8) rfl
  have hD2 := C.D.keep P2.K; unfold dataLo dataLen at hD2
  wp_step; all_goals (try rw [hy2]); all_goals try rw_pre hD2
  have P3 := P2.push C.sp C.D 0 22 (by decide) (by decide) (P.c 22 (by decide)) (by decide) (by decide) (y 22) rfl
  rw [show x₀ 2 + 18446744073709551552#64 + BitVec.ofNat 64 0 = x₀ 2 + 18446744073709551552#64 by bv_omega] at P3
  have P3' : SdSt x₀ μ₀ sdL3 y _ := P3
  wp_step; wp_step
  refine bn_set_spec n _ f _ os (by reg_simp; try exact hy0) P3'.text (C.D.keep P3'.K)
    (by reg_simp; rw [h21]; exact numOk (C.D.keep P3'.K)) fun x1 ν1 hc1 hF1 hK1 hB1 ht1 => ?_
  reg_simp at hF1 hB1 ⊢; rw [h21] at hF1 hB1
  rw [show digAddr + 808#64 = numAddr from rfl] at hF1 hB1
  simp only [BitVec.reduceAnd, BitVec.reduceNot]
  have P4 := (P3'.regs (Clobbers.trans (by sd_clob) (hc1.mono (by decide)))
      (by rw [hc1 2 (by decide)]; reg_simp)).bn C (by decide) (by decide) hF1 hK1 ht1
  have e9 : x1 9 = BitVec.ofNat 64 k := by rw [hc1 9 (by decide)]; reg_simp; exact h9
  have e21 : x1 21 = digAddr := by rw [hc1 21 (by decide)]; reg_simp; exact h21
  have e20 : x1 20 = numAddr := by rw [hc1 20 (by decide)]; reg_simp; rw [h21]; rfl
  have e8 : x1 8 = digAddr := by rw [hc1 8 (by decide)]; reg_simp; exact h21
  wp_step; wp_step
  pc_cases
  · exfalso; rw [e9, P4.x0 C] at hpc
    have hv : (BitVec.ofNat 64 k).toNat = k := by simp; omega
    generalize BitVec.ofNat 64 k = v at hpc hv
    have h1 : 1#64 ≤ v := by bv_omega
    have h2 : v ≤ 801#64 := by bv_omega
    bv_decide
  exact sd_muladd x₀ f μ₀ os str n C 0 k _ _ (P4.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact e20)
    (by reg_simp; exact e21) hB1 (by omega) hk (by reg_simp; rw [e8]; rfl) (by reg_simp; rw [e21, e9])

/-- `dig[0] ≠ 0`. -/
def DigOk (ν : Mem) : Prop := ∃ c : Cell, ν digAddr = some c ∧ c.val ≠ 0

/-- The trailing-zero strip loop at `dbf0`, with `a5 = dig + j`. -/
theorem sd_strip (x₀ f : Nat → BitVec 64) (μ₀ : Mem) (os : OS) (str : List Byte) :
    ∀ n, SdCtx n x₀ f μ₀ os str → ∀ (j : Nat) (y : Nat → BitVec 64) (ν : Mem), SdSt x₀ μ₀ sdL2 y ν →
      DigOk ν → 2 ≤ j → j ≤ 801 → y 21 = digAddr → y 15 = digAddr + BitVec.ofNat 64 j →
      y 9 + y 29 - y 18 = BitVec.ofNat 64 (j - 1) →
      Wp n ⟨&strtod+0x498#64, y, f, ν, os⟩
  | 0, _, _, _, _, _, _, _, _, _, _, _ => Wp.zero _
  | m + 1, C, j, y, ν, P, hd, hj2, hj, h21, h15, hs => by
    have C' := C.mono (Nat.le_succ m)
    have hD' := C.D.keep P.K; unfold dataLo dataLen at hD'
    wp_step_later
    rotate_left
    · rw [h15]; rw_pre hD'
    by_cases e2 : j = 2
    · subst e2
      obtain ⟨c, hc, hc0⟩ := hd
      rw [show y 15 + 18446744073709551614#64 = digAddr by rw [h15]; rfl, load_one hc]
      wp_step; wp_step; wp_step; wp_step
      pc_cases
      · exfalso; apply hc0; rw [P.x0 C] at hpc; bv_omega
      wp_step; wp_step; wp_step
      refine sd_main C' 1 _ _ (P.regs (by sd_clob) (by reg_simp)) (by decide) (by decide) ?_ (by reg_simp; exact h21)
      reg_simp
      generalize y 9 = a, y 29 = b, y 18 = d at hs ⊢
      simp only [show 2 - 1 = 1 from rfl] at hs
      bv_decide
    wp_step; wp_step; wp_step; wp_step
    pc_cases
    · exact sd_strip x₀ f μ₀ os str m C' (j - 1) _ ν (P.regs (by sd_clob) (by reg_simp)) hd (by omega) (by omega)
        (by reg_simp; exact h21)
        (by
          reg_simp; rw [h15]
          have : (BitVec.ofNat 64 j).toNat = j := by simp; omega
          have : (BitVec.ofNat 64 (j - 1)).toNat = j - 1 := by simp; omega
          bv_omega)
        (by
          reg_simp
          have : (BitVec.ofNat 64 (j - 1 - 1)).toNat = j - 1 - 1 := by simp; omega
          have : (BitVec.ofNat 64 (j - 1)).toNat = j - 1 := by simp; omega
          bv_omega)
    wp_step; wp_step; wp_step
    refine sd_main C' (j - 1) _ _ (P.regs (by sd_clob) (by reg_simp)) (by omega) (by omega) ?_ (by reg_simp; exact h21)
    reg_simp
    have hv : (BitVec.ofNat 64 (j - 1)).toNat = j - 1 := by simp; omega
    generalize BitVec.ofNat 64 (j - 1) = v at hs hv
    have h1 : v ≤ 800#64 := by bv_omega
    generalize y 9 = a, y 29 = b, y 18 = d at hs ⊢
    subst hs
    bv_decide

theorem DigOk.store {ν : Mem} (h : DigOk ν) {a : Addr} {m : Nat} (v : BitVec (8 * m)) (hm : a.toNat + m ≤ 2 ^ 64)
    (hd : ¬ InR a m digAddr) : DigOk (ν.store a m v) := by
  obtain ⟨c, hc, hc0⟩ := h
  have hF : Frame ν (ν.store a m v) (InR a m) := frame_store _ _ _ fun b h => by
    simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
  exact ⟨c, hF _ _ hc hd, hc0⟩

/-- `d960`: store `*end`, then convert the `nd` collected digits. -/
theorem sd_d960 (C : SdCtx n x₀ f μ₀ os str) (nd : Nat) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL1 y ν)
    (h11 : y 11 = x₀ 11) (h13 : y 13 = BitVec.ofNat 64 nd) (hnd : nd ≤ 800) (hdig : nd ≠ 0 → DigOk ν) :
    Wp n ⟨&strtod+0x208#64, y, f, ν, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hdA : digAddr.toNat = &dig := rfl
  have hndv : (BitVec.ofNat 64 nd).toNat = nd := by simp; omega
  have tail : ∀ ν', SdSt x₀ μ₀ sdL1 y ν' → (nd ≠ 0 → DigOk ν') → Wp n ⟨&strtod+0x210#64, y, f, ν', os⟩ := by
    intro ν P hdig
    have hy2 := P.sp
    have hy0 := P.x0 C
    wp_step
    pc_cases
    · iterate 5 wp_step
      exact sd_md C _ _ (P.regs (by sd_clob) (by reg_simp))
    have hnd0 : nd ≠ 0 := fun h => hpc (by simp [h13, h])
    have hd := hdig hnd0
    have hD' := C.D.keep P.K; unfold dataLo dataLen at hD'
    wp_step; all_goals (try rw [hy2]); all_goals try rw_pre hD'
    have P1 := P.push C.sp C.D 8 21 (by decide) (by decide) (P.c 21 (by decide)) (by decide) (by decide) (y 21) rfl
    have hd1 := hd.store (a := x₀ 2 + 18446744073709551552#64 + BitVec.ofNat 64 8) (m := 8) (y 21) (by bv_omega)
      (by unfold InR; bv_omega)
    have hD1 := C.D.keep P1.K; unfold dataLo dataLen at hD1
    wp_step; all_goals (try rw [hy2]); all_goals try rw_pre hD1
    have P2 := P1.push C.sp C.D 40 9 (by decide) (by decide) (P.c 9 (by decide)) (by decide) (by decide) (y 9) rfl
    have hd2 := hd1.store (a := x₀ 2 + 18446744073709551552#64 + BitVec.ofNat 64 40) (m := 8) (y 9) (by bv_omega)
      (by unfold InR; bv_omega)
    have hD2 := C.D.keep P2.K; unfold dataLo dataLen at hD2
    wp_step; all_goals (try rw [hy2]); all_goals try rw_pre hD2
    have P3 := P2.push C.sp C.D 32 18 (by decide) (by decide) (P.c 18 (by decide)) (by decide) (by decide) (y 18) rfl
    have hd3 := hd2.store (a := x₀ 2 + 18446744073709551552#64 + BitVec.ofNat 64 32) (m := 8) (y 18) (by bv_omega)
      (by unfold InR; bv_omega)
    have P3' : SdSt x₀ μ₀ sdL2 y _ := P3
    have hD3 := C.D.keep P3'.K; unfold dataLo dataLen at hD3
    wp_step; wp_step
    pc_cases
    · -- strip trailing zeros
      have hsx : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 nd + 18446744073709551615#64)) =
          BitVec.ofNat 64 (nd - 1) := by
        have : (BitVec.ofNat 64 (nd - 1)).toNat = nd - 1 := by simp; omega
        have e : BitVec.ofNat 64 nd = BitVec.ofNat 64 (nd - 1) + 1#64 := by bv_omega
        rw [e]
        generalize BitVec.ofNat 64 (nd - 1) = v at this
        have : v ≤ 800#64 := by bv_omega
        bv_decide
      wp_step; wp_step; wp_step; wp_step; wp_step
      rotate_left
      · rw [h13, hsx]; rw_pre hD3
      rw [h13, hsx]
      wp_step; wp_step; wp_step
      pc_cases
      · wp_step; wp_step
        exact sd_main C nd _ _ (P3'.regs (by sd_clob) (by reg_simp)) (by omega) (by omega)
          (by reg_simp; exact h13) (by reg_simp)
      refine sd_strip x₀ f μ₀ os str n C nd _ _ (P3'.regs (by sd_clob) (by reg_simp)) hd3 ?_ (by omega)
        (by reg_simp) (by reg_simp; rw [h13]) (by reg_simp; bv_omega)
      refine Nat.lt_of_le_of_ne (by omega) fun h1 => ?_
      obtain ⟨c, hc, hc0⟩ := hd3
      rw [← h1, show 1073940360#64 + BitVec.ofNat 64 (2 - 1 - 1) = digAddr from rfl, load_one hc] at hpc
      exact hpc fun h => hc0 (by bv_omega)
    -- sticky digit
    have hsx : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 nd + 1#64)) =
        BitVec.ofNat 64 (nd + 1) := by
      have : (BitVec.ofNat 64 (nd + 1)).toNat = nd + 1 := by simp; omega
      have e : BitVec.ofNat 64 (nd + 1) = BitVec.ofNat 64 nd + 1#64 := by bv_omega
      rw [e]
      generalize BitVec.ofNat 64 nd = v at hndv
      have : v ≤ 800#64 := by bv_omega
      bv_decide
    wp_step; wp_step; wp_step; wp_step; wp_step
    rotate_left
    · rw [h13]; rw_pre hD3
    rw [h13]
    have P4 := P3'.store (by decide) C.sp (a := 1073940360#64 + BitVec.ofNat 64 nd) (m := 1) 1#8 (by bv_omega)
      (fun b h => .inr (.inl (by unfold InR at *; bv_omega))) (by bv_omega)
      (RW.access hD3 (b := 1073940360#64 + BitVec.ofNat 64 nd) (m := 1) (by bv_omega) (by bv_omega) (by decide)
        (by bvo)).2.2
    wp_step
    exact sd_main C (nd + 1) _ _ (P4.regs (by sd_clob) (by reg_simp)) (by omega) (by omega)
      (by reg_simp; exact hsx) (by reg_simp)
  wp_step
  pc_cases
  · exact tail ν P hdig
  have h11' : x₀ 11 ≠ 0 := by rw [← h11]; rw [P.x0 C] at hpc; exact hpc
  obtain ⟨hE, hEal, -, hdd⟩ := C.fin.resolve_left h11'
  have hE' := hE.keep P.K
  rw [← h11] at hE' hEal
  wps hE'
  rw [h11]
  have := hE.1.lt
  exact tail _ (P.storeEnd C (by decide) h11' _) fun h => (hdig h).store _ (by omega)
    (by unfold Disjoint at hdd; unfold InR; omega)

/-- Reading byte `j ≤ len` of the string from any memory that still holds it. -/
theorem rdc (C : SdCtx n x₀ f μ₀ os str) {ν : Mem} (hs : ν.cstring (x₀ 10) str) {j : Nat} (hj : j ≤ str.length)
    {a : Addr} (ha : a = x₀ 10 + BitVec.ofNat 64 j) :
    ∃ c : Cell, ν a = some c ∧ (c.val = 0 ↔ j = str.length) ∧
      (DataAddr a 1 ∧ (∃ v, ν.load a 1 = some v) ∧ ν.readable a 1) := by
  subst ha
  obtain ⟨c, hc, hc0⟩ := cstring_byte hs j hj
  exact ⟨c, hc, hc0, cstring_pre hs C.r hj hc⟩

/-- What the exponent parser needs from its continuation at `d960`. -/
def K960 (n : Nat) (f : Nat → BitVec 64) (ν : Mem) (os : OS) (y : Nat → BitVec 64) : Prop :=
  ∀ y', Clobbers y y' callerSaved → y' 11 = y 11 → y' 13 = y 13 → Wp n ⟨&strtod+0x208#64, y', f, ν, os⟩

theorem K960.step {m : Nat} {f : Nat → BitVec 64} {ν : Mem} {os : OS} {y z : Nat → BitVec 64}
    (K : K960 (m + 1) f ν os y) (hz : Clobbers y z callerSaved) (h11 : z 11 = y 11) (h13 : z 13 = y 13) :
    K960 m f ν os z := fun y' hy' e11 e13 =>
  (K y' (hz.trans hy') (e11.trans h11) (e13.trans h13)).mono (Nat.le_succ m)

theorem K960.go {n : Nat} {f : Nat → BitVec 64} {ν : Mem} {os : OS} {y : Nat → BitVec 64}
    (K : K960 n f ν os y) {pc : Addr} (hpc : pc = &strtod+0x208#64) (y' : Nat → BitVec 64)
    (hy' : Clobbers y y' callerSaved) (e11 : y' 11 = y 11) (e13 : y' 13 = y 13) :
    Wp n ⟨pc, y', f, ν, os⟩ := hpc ▸ K y' hy' e11 e13

set_option maxHeartbeats 2000000 in
/-- The exponent digit loop at `d928`, with `a0` at index `j` (a digit). -/
theorem sd_exp_loop (x₀ f : Nat → BitVec 64) (μ₀ : Mem) (os : OS) (str : List Byte) :
    ∀ n, SdCtx n x₀ f μ₀ os str → ∀ (j : Nat) (y : Nat → BitVec 64) (ν : Mem), ν.cstring (x₀ 10) str →
      j < str.length → y 10 = x₀ 10 + BitVec.ofNat 64 j → y 17 = 9#64 → K960 n f ν os y →
      Wp n ⟨&strtod+0x1d0#64, y, f, ν, os⟩
  | 0, _, _, _, _, _, _, _, _, _ => Wp.zero _
  | m + 1, C, j, y, ν, hs, hj, h10, h17, K => by
    have C' := C.mono (Nat.le_succ m)
    obtain ⟨c, hc, hc0, hpre⟩ := rdc C hs (j := j + 1) hj rfl
    have ha : y 10 + 1#64 = x₀ 10 + BitVec.ofNat 64 (j + 1) := by rw [h10, add_ofNat_add_one]
    wp_step_later; wp_step; wp_step; wp_step; wp_step
    pc_cases
    all_goals (try (pc_is 1073797436; wp_step))
    all_goals (wp_step; all_goals (try rw [ha]))
    all_goals try exact hpre
    all_goals (rw [load_one hc]; wp_step; wp_step; wp_step; pc_cases)
    all_goals first
      | (pc_is 1073797416
         have hc1 : c.val ≠ 0 := fun h0 => hpc (by rw [h0]; decide)
         have hlt : j + 1 < str.length := Nat.lt_of_le_of_ne hj fun h => hc1 (hc0.2 h)
         exact sd_exp_loop x₀ f μ₀ os str m C' (j + 1) _ ν hs hlt (by reg_simp) (by reg_simp; exact h17)
           (K.step (by sd_clob) (by reg_simp) (by reg_simp)))
      | (wp_step
         pc_cases
         all_goals (try (pc_is 1073797460; wp_step))
         all_goals (wp_step; wp_step
                    exact (K.step (by sd_clob) (by reg_simp) (by reg_simp)) _ (fun _ _ => rfl) rfl rfl))

/-- `d908`: the first exponent digit `a4 = s[j]`, `a0 = s + j`. -/
theorem sd_exp_first (C : SdCtx n x₀ f μ₀ os str) (j : Nat) (y : Nat → BitVec 64) (ν : Mem)
    (hs : ν.cstring (x₀ 10) str) (hj : j ≤ str.length) (h10 : y 10 = x₀ 10 + BitVec.ofNat 64 j)
    (d : Cell) (hd : ν (x₀ 10 + BitVec.ofNat 64 j) = some d) (hd0 : d.val = 0 ↔ j = str.length)
    (h14 : y 14 = BitVec.setWidth 64 d.val) (hy0 : y 0 = 0) (K : K960 n f ν os y) :
    Wp n ⟨&strtod+0x1b0#64, y, f, ν, os⟩ := by
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · exact K _ (by sd_clob) (by reg_simp) (by reg_simp)
  have hd1 : d.val ≠ 0 := fun h0 => hpc (by rw [h14, h0]; decide)
  have hlt : j < str.length := Nat.lt_of_le_of_ne hj fun h => hd1 (hd0.2 h)
  wp_step; wp_step; wp_step; wp_step
  exact sd_exp_loop x₀ f μ₀ os str n C j _ ν hs hlt (by reg_simp; exact h10) (by reg_simp; try rfl)
    (fun y' hy' e11 e13 => K y' (Clobbers.trans (by sd_clob) hy') (by rw [e11]; reg_simp) (by rw [e13]; reg_simp))

/-- `d8e0`: a non-digit `a2 = s[i]` ends the mantissa; parse an exponent if any. -/
theorem sd_exp (C : SdCtx n x₀ f μ₀ os str) (i : Nat) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL1 y ν)
    (h11 : y 11 = x₀ 11) (hi : i ≤ str.length) (h15 : y 15 = x₀ 10 + BitVec.ofNat 64 i)
    (c : Cell) (hc : ν (x₀ 10 + BitVec.ofNat 64 i) = some c) (hc0 : c.val = 0 ↔ i = str.length)
    (h12 : y 12 = BitVec.setWidth 64 c.val) (K : K960 n f ν os y) :
    Wp n ⟨&strtod+0x188#64, y, f, ν, os⟩ := by
  have hs := P.cstr C
  wp_step
  pc_cases
  · exact sd_none C _ _ P h11
  wp_step; wp_step; wp_step
  pc_cases
  · exact K _ (by sd_clob) (by reg_simp) (by reg_simp)
  have hy0 := P.x0 C
  have hc1 : c.val ≠ 0 := fun h0 => hpc (by rw [h12, h0, hy0]; decide)
  have hlt : i < str.length := Nat.lt_of_le_of_ne hi fun h => hc1 (hc0.2 h)
  obtain ⟨d, hd, hd0, hpre⟩ := rdc C hs (j := i + 1) hlt rfl
  have ha : y 15 + 1#64 = x₀ 10 + BitVec.ofNat 64 (i + 1) := by rw [h15, add_ofNat_add_one]
  wp_step
  rotate_left
  · rw [ha]; exact hpre
  rw [ha, load_one hd]
  wp_step; wp_step; wp_step
  pc_cases
  · -- a sign
    have hd1 : d.val ≠ 0 := fun h0 => by rw [h0] at hpc; exact absurd hpc (by decide)
    have hlt' : i + 1 < str.length := Nat.lt_of_le_of_ne hlt fun h => hd1 (hd0.2 h)
    obtain ⟨e, he, he0, hpre'⟩ := rdc C hs (j := i + 2) hlt' rfl
    have ha' : y 15 + 2#64 = x₀ 10 + BitVec.ofNat 64 (i + 2) := by
      rw [h15, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ofNat_add_ofNat]
    wp_step; wp_step; wp_step
    rotate_left
    · rw [ha']; exact hpre'
    rw [ha', load_one he]
    wp_step; wp_step
    exact sd_exp_first C (i + 2) _ ν hs hlt' (by reg_simp; try exact ha') e he he0 (by reg_simp) (by reg_simp; try exact hy0)
      (fun y' hy' e11 e13 => K y' (Clobbers.trans (by sd_clob) hy') (by rw [e11]; reg_simp) (by rw [e13]; reg_simp))
  wp_step; wp_step
  exact sd_exp_first C (i + 1) _ ν hs hlt (by reg_simp; try exact ha) d hd hd0 (by reg_simp) (by reg_simp; try exact hy0)
    (fun y' hy' e11 e13 => K y' (Clobbers.trans (by sd_clob) hy') (by rw [e11]; reg_simp) (by rw [e13]; reg_simp))

/-- The decimal mantissa loop invariant: `a5` at index `i`, `nd` digits stored. -/
structure SdD (x₀ : Nat → BitVec 64) (μ₀ : Mem) (str : List Byte) (i nd : Nat) (y : Nat → BitVec 64) (ν : Mem) :
    Prop where
  P : SdSt x₀ μ₀ sdL1 y ν
  hi : i ≤ str.length
  h15 : y 15 = x₀ 10 + BitVec.ofNat 64 i
  h11 : y 11 = x₀ 11
  h28 : y 28 = 46#64
  h30 : y 30 = 9#64
  h7 : y 7 = 799#64
  h5 : y 5 = digAddr
  h13 : y 13 = BitVec.ofNat 64 nd
  hnd : nd ≤ 800
  hdig : nd ≠ 0 → DigOk ν

theorem SdD.adv {i nd nd' : Nat} {y z : Nat → BitVec 64} {ν ν' : Mem} (D : SdD x₀ μ₀ str i nd y ν)
    (hlt : i < str.length) (P' : SdSt x₀ μ₀ sdL1 z ν') (e15 : z 15 = y 15 + 1#64) (e11 : z 11 = y 11)
    (e28 : z 28 = y 28) (e30 : z 30 = y 30) (e7 : z 7 = y 7) (e5 : z 5 = y 5) (e13 : z 13 = BitVec.ofNat 64 nd')
    (hnd : nd' ≤ 800) (hdig : nd' ≠ 0 → DigOk ν') : SdD x₀ μ₀ str (i + 1) nd' z ν' :=
  ⟨P', hlt, by rw [e15, D.h15, add_ofNat_add_one], e11.trans D.h11, e28.trans D.h28, e30.trans D.h30,
    e7.trans D.h7, e5.trans D.h5, e13, hnd, hdig⟩

/-- Going round the loop: `a5` advanced by one, the other invariant registers kept. -/
theorem SdD.next {i nd : Nat} {y z : Nat → BitVec 64} {ν : Mem} (D : SdD x₀ μ₀ str i nd y ν)
    (hlt : i < str.length) (hz : Clobbers y z callerSaved) (e15 : z 15 = y 15 + 1#64) (e11 : z 11 = y 11)
    (e28 : z 28 = y 28) (e30 : z 30 = y 30) (e7 : z 7 = y 7) (e5 : z 5 = y 5) (e13 : z 13 = y 13) :
    SdD x₀ μ₀ str (i + 1) nd z ν :=
  ⟨D.P.regs (hz.mono (by simp [callerSaved])) (hz 2 (by decide)), hlt,
    by rw [e15, D.h15, add_ofNat_add_one], e11.trans D.h11, e28.trans D.h28, e30.trans D.h30, e7.trans D.h7,
    e5.trans D.h5, e13.trans D.h13, D.hnd, D.hdig⟩

/-- `d864`: a `.` at index `i`. -/
theorem sd_dot (C : SdCtx n x₀ f μ₀ os str) (i nd : Nat) (y : Nat → BitVec 64) (ν : Mem)
    (D : SdD x₀ μ₀ str i nd y ν)
    (IH : ∀ y', Clobbers y y' callerSaved → y' 15 = y 15 + 1#64 → y' 11 = y 11 → y' 28 = y 28 → y' 30 = y 30 →
      y' 7 = y 7 → y' 5 = y 5 → y' 13 = y 13 → Wp n ⟨&strtod+0x104#64, y', f, ν, os⟩) :
    Wp n ⟨&strtod+0x10c#64, y, f, ν, os⟩ := by
  have hy0 := D.P.x0 C
  wp_step
  pc_cases
  · wp_step; wp_step; wp_step
    exact IH _ (by sd_clob) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp)
      (by reg_simp)
  wp_step
  pc_cases
  · exact sd_d960 C nd y ν D.P D.h11 D.h13 D.hnd D.hdig
  exact sd_none C y ν D.P D.h11

theorem DigOk.store0 {ν : Mem} {c : Cell} (hc : ν digAddr = some c) (v : BitVec (8 * 1)) (hv : v ≠ 0) :
    DigOk (ν.store digAddr 1 v) :=
  ⟨{ c with val := v.extractLsb' 0 8 }, by simp [Mem.store, inRange, hc], by
    simp only; intro h; apply hv; bv_decide⟩

theorem DigOk.storeAt {ν : Mem} (h : DigOk ν) {nd : Nat} (h0 : 0 < nd) (h1 : nd ≤ 799) (v : BitVec (8 * 1)) :
    DigOk (ν.store (digAddr + BitVec.ofNat 64 nd) 1 v) := by
  have ht : (digAddr + BitVec.ofNat 64 nd).toNat = 1073940360 + nd := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hdA : digAddr.toNat = 1073940360 := rfl
  exact h.store v (by rw [ht]; omega) fun h => by unfold InR at h; rw [ht, hdA] at h; omega

/-- `d838`: the byte `a2 = s[i]` (not `.`) in the mantissa. -/
theorem sd_body (C : SdCtx n x₀ f μ₀ os str) (i nd : Nat) (y : Nat → BitVec 64) (ν : Mem)
    (D : SdD x₀ μ₀ str i nd y ν) (c : Cell) (hc : ν (x₀ 10 + BitVec.ofNat 64 i) = some c)
    (hc0 : c.val = 0 ↔ i = str.length) (h12 : y 12 = BitVec.setWidth 64 c.val)
    (IH : ∀ y' ν' nd', SdD x₀ μ₀ str (i + 1) nd' y' ν' → Wp n ⟨&strtod+0x104#64, y', f, ν', os⟩) :
    Wp n ⟨&strtod+0xe0#64, y, f, ν, os⟩ := by
  have hy0 := D.P.x0 C
  wp_step; wp_step; wp_step
  pc_cases
  · exact sd_exp C i _ ν (D.P.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact D.h11) D.hi
      (by reg_simp; exact D.h15) c hc hc0 (by reg_simp; exact h12)
      fun y' hy' e11 e13 => sd_d960 C nd y' ν (D.P.regs (Clobbers.trans (by sd_clob) (hy'.mono (by simp [callerSaved])))
        (by rw [hy' 2 (by decide)]; reg_simp)) (by rw [e11]; reg_simp; exact D.h11) (by rw [e13]; reg_simp; exact D.h13)
        D.hnd D.hdig
  have hc1 : c.val ≠ 0 := fun h0 => hpc (by rw [h12, h0, D.h30]; decide)
  have hlt : i < str.length := Nat.lt_of_le_of_ne D.hi fun h => hc1 (hc0.2 h)
  wp_step; wp_step
  pc_cases
  · wp_step
    pc_cases
    · all_goals repeat' (first
        | (pc_is 1073797212; exact IH _ _ nd (D.next hlt (by sd_clob) (by reg_simp) (by reg_simp) (by reg_simp)
            (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp)))
        | pc_cases
        | wp_step)
    have hnd : nd ≤ 799 := by
      rcases Nat.lt_or_ge nd 800 with h | h
      · omega
      · exfalso; apply hpc; rw [D.h13, D.h7, show nd = 800 by have := D.hnd; omega]; simp
    have hsp' := C.sp; unfold SpOk at hsp'
    rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
    have hD' := C.D.keep D.P.K; unfold dataLo dataLen at hD'
    have hw := (RW.access hD' (b := digAddr + BitVec.ofNat 64 nd) (m := 1) (by bv_omega) (by bv_omega) (by decide)
        (by bvo))
    wp_step; wp_step
    rotate_left
    · rw [D.h5, D.h13]; exact hw
    rw [D.h5, D.h13]
    generalize hv : BitVec.extractLsb' 0 8 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 12 + 18446744073709551568#64)))
      = v
    have P' := D.P.store (by decide) C.sp (a := digAddr + BitVec.ofNat 64 nd) (m := 1) v (by bv_omega)
      (fun b h => .inr (.inl (by unfold InR at *; bv_omega))) (by bv_omega) hw.2.2
    have hdig : DigOk (ν.store (digAddr + BitVec.ofNat 64 nd) 1 v) := by
      rcases Nat.eq_zero_or_pos nd with h0 | h0
      · subst h0
        obtain ⟨c0, hc0', -⟩ := hw.2.1.2 0 (by decide)
        rw [show digAddr + BitVec.ofNat 64 0 = digAddr from rfl] at hc0' ⊢
        refine DigOk.store0 hc0' v ?_
        rw [← hv]
        rw [D.h13, h12, D.h30] at *
        generalize c.val = w at *
        bv_decide
      · exact (D.hdig (Nat.pos_iff_ne_zero.mp h0)).storeAt h0 (by omega) v
    have hsx : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 nd + 1#64)) =
        BitVec.ofNat 64 (nd + 1) := by
      have hndv : (BitVec.ofNat 64 nd).toNat = nd := by simp; omega
      have e : BitVec.ofNat 64 (nd + 1) = BitVec.ofNat 64 nd + 1#64 := by bv_omega
      rw [e]
      generalize BitVec.ofNat 64 nd = w at hndv
      have : w ≤ 800#64 := by bv_omega
      bv_decide
    wp_step; wp_step; wp_step
    pc_cases
    · wp_step
      exact IH _ _ (nd + 1) (D.adv hlt (P'.regs (by sd_clob) (by reg_simp)) (by reg_simp) (by reg_simp)
        (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp; rw [D.h13]; exact hsx) (by omega)
        fun _ => hdig)
    wp_step; wp_step; wp_step; wp_step
    exact IH _ _ (nd + 1) (D.adv hlt (P'.regs (by sd_clob) (by reg_simp)) (by reg_simp) (by reg_simp)
      (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp; rw [D.h13]; exact hsx) (by omega)
      fun _ => hdig)
  wp_step; wp_step; wp_step
  pc_cases
  · wp_step; wp_step; wp_step; wp_step
    exact IH _ _ 0 (D.adv hlt (D.P.regs (by sd_clob) (by reg_simp)) (by reg_simp) (by reg_simp)
      (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp; rfl) (by omega) fun h => absurd rfl h)
  wp_step
  exact IH _ _ 0 (D.adv hlt (D.P.regs (by sd_clob) (by reg_simp)) (by reg_simp) (by reg_simp)
    (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp; rfl) (by omega) fun h => absurd rfl h)

theorem SdD.regs {i nd : Nat} {y z : Nat → BitVec 64} {ν : Mem} (D : SdD x₀ μ₀ str i nd y ν)
    (hz : Clobbers y z callerSaved) (e15 : z 15 = y 15) (e11 : z 11 = y 11)
    (e28 : z 28 = y 28) (e30 : z 30 = y 30) (e7 : z 7 = y 7) (e5 : z 5 = y 5) (e13 : z 13 = y 13) :
    SdD x₀ μ₀ str i nd z ν :=
  ⟨D.P.regs (hz.mono (by simp [callerSaved])) (hz 2 (by decide)), D.hi, e15.trans D.h15, e11.trans D.h11,
    e28.trans D.h28, e30.trans D.h30, e7.trans D.h7, e5.trans D.h5, e13.trans D.h13, D.hnd, D.hdig⟩

/-- The decimal mantissa loop head `d85c`. -/
theorem sd_dec_loop (x₀ f : Nat → BitVec 64) (μ₀ : Mem) (os : OS) (str : List Byte) :
    ∀ n, SdCtx n x₀ f μ₀ os str → ∀ (i nd : Nat) (y : Nat → BitVec 64) (ν : Mem), SdD x₀ μ₀ str i nd y ν →
      Wp n ⟨&strtod+0x104#64, y, f, ν, os⟩
  | 0, _, _, _, _, _, _ => Wp.zero _
  | m + 1, C, i, nd, y, ν, D => by
    have C' := C.mono (Nat.le_succ m)
    obtain ⟨c, hc, hc0, hpre⟩ := D.P.rd C D.hi D.h15
    wp_step_later
    rotate_left
    · exact hpre
    rw [load_one hc]
    wp_step
    pc_cases
    · exact sd_body C' i nd _ ν (D.regs (by sd_clob) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp)
        (by reg_simp) (by reg_simp) (by reg_simp)) c (D.h15 ▸ hc) hc0 (by reg_simp)
        fun y' ν' nd' D' => sd_dec_loop x₀ f μ₀ os str m C' (i + 1) nd' y' ν' D'
    have hc1 : c.val ≠ 0 := fun h0 => by rw [h0, D.h28] at hpc; exact absurd hpc (by decide)
    have hlt : i < str.length := Nat.lt_of_le_of_ne D.hi fun h => hc1 (hc0.2 h)
    have D' := D.regs (z := updX y 12 (BitVec.setWidth 64 c.val)) (by sd_clob) (by reg_simp) (by reg_simp)
      (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp)
    exact sd_dot C' i nd _ ν D' fun y' hz e15 e11 e28 e30 e7 e5 e13 =>
      sd_dec_loop x₀ f μ₀ os str m C' (i + 1) nd y' ν (D'.next hlt hz e15 e11 e28 e30 e7 e5 e13)

/-- `d808`: start of the decimal mantissa, `a5` at index `i`. -/
theorem sd_d808 (C : SdCtx n x₀ f μ₀ os str) (i : Nat) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL1 y ν)
    (h11 : y 11 = x₀ 11) (hi : i ≤ str.length) (h15 : y 15 = x₀ 10 + BitVec.ofNat 64 i) :
    Wp n ⟨&strtod+0xb0#64, y, f, ν, os⟩ := by
  have hy0 := P.x0 C
  obtain ⟨c, hc, hc0, hpre⟩ := P.rd C hi h15
  wp_step
  rotate_left
  · exact hpre
  rw [load_one hc]
  iterate 11 wp_step
  pc_cases
  · have hc1 : c.val ≠ 0 := fun h0 => by rw [h0] at hpc; exact absurd hpc (by decide)
    have hlt : i < str.length := Nat.lt_of_le_of_ne hi fun h => hc1 (hc0.2 h)
    refine sd_dot C i 0 _ ν ?D fun y' hz e15 e11 e28 e30 e7 e5 e13 =>
      sd_dec_loop x₀ f μ₀ os str n C (i + 1) 0 y' ν (SdD.next ?D hlt hz e15 e11 e28 e30 e7 e5 e13)
    exact ⟨P.regs (by sd_clob) (by reg_simp), hi, by reg_simp; exact h15,
      by reg_simp; exact h11, by reg_simp, by reg_simp, by reg_simp, by reg_simp <;> rfl, by reg_simp <;> rfl, by omega,
      fun h => absurd rfl h⟩
  refine sd_body C i 0 _ ν ?_ c (h15 ▸ hc) hc0 (by reg_simp)
    fun y' ν' nd' D' => sd_dec_loop x₀ f μ₀ os str n C (i + 1) nd' y' ν' D'
  exact ⟨P.regs (by sd_clob) (by reg_simp), hi, by reg_simp; exact h15,
    by reg_simp; exact h11, by reg_simp, by reg_simp, by reg_simp, by reg_simp <;> rfl, by reg_simp <;> rfl, by omega,
    fun h => absurd rfl h⟩

theorem inf_nz : ∀ k < 8, postText.getD (2884 + k) 0 ≠ 0 := by decide +kernel

/-- Byte `k` of the `"Infinity"` literal at `&"Infinity"`. -/
theorem inf_cell {μ : Mem} (hs : textSegment.loaded μ) (k : Nat) (hk : k < 8) :
    ∃ b : Byte, μ (&"Infinity"#64 + BitVec.ofNat 64 k) = some ⟨⟨true, false, true⟩, b⟩ ∧ b ≠ 0 ∧
      (DataAddr (&"Infinity"#64 + BitVec.ofNat 64 k) 1 ∧ (∃ v, μ.load (&"Infinity"#64 + BitVec.ofNat 64 k) 1 = some v) ∧
        μ.readable (&"Infinity"#64 + BitVec.ofNat 64 k) 1) := by
  have hb := rodata_byte hs (2884 + k) (by omega)
  have ha : &_etext#64 + BitVec.ofNat 64 (2884 + k) = &"Infinity"#64 + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ha] at hb
  have hat : (&"Infinity"#64 + BitVec.ofNat 64 k).toNat = &"Infinity" + k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨_, hb, inf_nz k hk, by unfold DataAddr; bvo, load_one_some hb, by rw [hat]; omega,
    fun i hi => ?_⟩
  have : i = 0 := by omega
  subst this; exact ⟨_, by simpa using hb, rfl⟩

/-- `d7c8`: `"Infinity"` matched. -/
theorem sd_d7c8 (C : SdCtx n x₀ f μ₀ os str) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL1 y ν)
    (h11 : y 11 = x₀ 11) : Wp n ⟨&strtod+0x70#64, y, f, ν, os⟩ := by
  have tail : ∀ y' ν', SdSt x₀ μ₀ sdL1 y' ν' → Wp n ⟨&strtod+0x7c#64, y', f, ν', os⟩ := fun y' ν' P' => by
    wp_step; wp_step; wp_step; wp_step; wp_step
    exact sd_md C _ _ (P'.regs (by sd_clob) (by reg_simp))
  wp_step
  pc_cases
  · exact tail _ _ P
  have h11' : x₀ 11 ≠ 0 := by rw [← h11]; rw [P.x0 C] at hpc; exact hpc
  obtain ⟨hE, hEal, -⟩ := C.fin.resolve_left h11'
  have hE' := hE.keep P.K
  rw [← h11] at hE' hEal
  wp_step
  wps hE'
  rw [h11]
  exact tail _ _ ((P.storeEnd C (by decide) h11' _).regs (by sd_clob) (by reg_simp))

/-- `db0c`: `s[i] = '0'`; check for a hex prefix. -/
theorem sd_db0c (C : SdCtx n x₀ f μ₀ os str) (i : Nat) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL1 y ν)
    (h11 : y 11 = x₀ 11) (hlt : i < str.length) (h15 : y 15 = x₀ 10 + BitVec.ofNat 64 i) :
    Wp n ⟨&strtod+0x3b4#64, y, f, ν, os⟩ := by
  have hy0 := P.x0 C
  have hs := P.cstr C
  obtain ⟨d, hd, hd0, hpre⟩ := rdc C hs (j := i + 1) hlt rfl
  have ha : y 15 + 1#64 = x₀ 10 + BitVec.ofNat 64 (i + 1) := by rw [h15, add_ofNat_add_one]
  wp_step
  rotate_left
  · rw [ha]; exact hpre
  rw [ha, load_one hd]
  wp_step; wp_step; wp_step
  pc_cases
  · exact sd_d808 C i _ ν (P.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact h11) (Nat.le_of_lt hlt)
      (by reg_simp; exact h15)
  have hd1 : d.val ≠ 0 := fun h0 => by rw [h0] at hpc; exact absurd hpc (by decide)
  have hlt' : i + 1 < str.length := Nat.lt_of_le_of_ne hlt fun h => hd1 (hd0.2 h)
  obtain ⟨e, he, he0, hpre'⟩ := rdc C hs (j := i + 2) hlt' rfl
  have ha' : y 15 + 2#64 = x₀ 10 + BitVec.ofNat 64 (i + 2) := by
    rw [h15, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ofNat_add_ofNat]
  wp_step
  rotate_left
  · rw [ha']; exact hpre'
  rw [ha', load_one he]
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · exact sd_d808 C i _ ν (P.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact h11) (Nat.le_of_lt hlt)
      (by reg_simp; exact h15)
  iterate 8 wp_step
  pc_cases
  · exact sd_d808 C i _ ν (P.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact h11) (Nat.le_of_lt hlt)
      (by reg_simp; exact h15)
  iterate 6 wp_step
  exact sd_hex_loop x₀ f μ₀ os str n C (i + 2) _ ν (P.regs (by sd_clob) (by reg_simp)) (by omega)
    (by reg_simp; exact ha') (by reg_simp; exact h11) (by reg_simp)

/-- `d800`: not `"Infinity"`; `a3 = s[i]`. -/
theorem sd_d800 (C : SdCtx n x₀ f μ₀ os str) (i : Nat) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL1 y ν)
    (h11 : y 11 = x₀ 11) (hi : i ≤ str.length) (h15 : y 15 = x₀ 10 + BitVec.ofNat 64 i)
    (c : Cell) (hc : ν (x₀ 10 + BitVec.ofNat 64 i) = some c) (hc0 : c.val = 0 ↔ i = str.length)
    (h13 : y 13 = BitVec.setWidth 64 c.val) : Wp n ⟨&strtod+0xa8#64, y, f, ν, os⟩ := by
  wp_step; wp_step
  pc_cases
  · have hc1 : c.val ≠ 0 := fun h0 => by rw [h13, h0, P.x0 C] at hpc; exact absurd hpc (by decide)
    have hlt : i < str.length := Nat.lt_of_le_of_ne hi fun h => hc1 (hc0.2 h)
    exact sd_db0c C i _ ν (P.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact h11) hlt (by reg_simp; exact h15)
  exact sd_d808 C i _ ν (P.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact h11) hi (by reg_simp; exact h15)

/-- The `"Infinity"` comparison loop at `d7b0`, at byte `k`. -/
theorem sd_inf (x₀ f : Nat → BitVec 64) (μ₀ : Mem) (os : OS) (str : List Byte) :
    ∀ n, SdCtx n x₀ f μ₀ os str → ∀ (i k : Nat) (y : Nat → BitVec 64) (ν : Mem), SdSt x₀ μ₀ sdL1 y ν →
      y 11 = x₀ 11 → k < 8 → i + k ≤ str.length → y 15 = x₀ 10 + BitVec.ofNat 64 i →
      y 12 = x₀ 10 + BitVec.ofNat 64 (i + k) → y 14 = &"Infinity"#64 + BitVec.ofNat 64 k → y 6 = &"Infinity"+0x8#64 →
      ∀ c : Cell, ν (x₀ 10 + BitVec.ofNat 64 i) = some c → (c.val = 0 ↔ i = str.length) →
      y 13 = BitVec.setWidth 64 c.val → Wp n ⟨&strtod+0x58#64, y, f, ν, os⟩
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Wp.zero _
  | m + 1, C, i, k, y, ν, P, h11, hk, hik, h15, h12, h14, h6, c, hc, hc0, h13 => by
    have C' := C.mono (Nat.le_succ m)
    obtain ⟨d, hd, hd0, hpre⟩ := P.rd C hik h12
    obtain ⟨b, hb, hb0, hpreb⟩ := inf_cell P.text k hk
    wp_step_later
    rotate_left
    · exact hpre
    rw [load_one hd]
    wp_step
    rotate_left
    · rw [h14]; exact hpreb
    rw [h14, load_one hb]
    wp_step; wp_step; wp_step
    pc_cases
    · exact sd_d800 C' i _ ν (P.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact h11) (by omega)
        (by reg_simp; exact h15) c hc hc0 (by reg_simp; exact h13)
    have hdb : d.val = b := by
      revert hpc; generalize d.val = u; intro h; bv_decide
    have hlt : i + k < str.length := Nat.lt_of_le_of_ne hik fun h => hb0 (hdb ▸ hd0.2 h)
    wp_step
    pc_cases
    · have hk' : k + 1 < 8 := by
        rcases Nat.lt_or_ge (k + 1) 8 with h | h
        · exact h
        · exfalso; apply hpc; rw [h14, show k = 7 by omega]; decide
      exact sd_inf x₀ f μ₀ os str m C' i (k + 1) _ ν (P.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact h11)
        hk' (by omega) (by reg_simp; exact h15) (by reg_simp; rw [h12, add_ofNat_add_one]; rfl)
        (by reg_simp; rw [h14, add_ofNat_add_one]) (by reg_simp; exact h6) c hc hc0 (by reg_simp; exact h13)
    exact sd_d7c8 C' _ ν (P.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact h11)

/-- `d7a0`: compare against `"Infinity"`, `a5 = s + i`, `a3 = s[i]`. -/
theorem sd_d7a0 (C : SdCtx n x₀ f μ₀ os str) (i : Nat) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL1 y ν)
    (h11 : y 11 = x₀ 11) (hi : i ≤ str.length) (h15 : y 15 = x₀ 10 + BitVec.ofNat 64 i)
    (c : Cell) (hc : ν (x₀ 10 + BitVec.ofNat 64 i) = some c) (hc0 : c.val = 0 ↔ i = str.length)
    (h13 : y 13 = BitVec.setWidth 64 c.val) : Wp n ⟨&strtod+0x48#64, y, f, ν, os⟩ := by
  wp_step; wp_step; wp_step; wp_step
  exact sd_inf x₀ f μ₀ os str n C i 0 _ ν (P.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact h11) (by decide)
    (by omega) (by reg_simp; exact h15) (by reg_simp; exact h15) (by reg_simp; exact (BitVec.add_zero _).symm) (by reg_simp) c hc hc0
    (by reg_simp; exact h13)

/-- `d780`: an optional sign, `a3 = s[i]`. -/
theorem sd_d780 (C : SdCtx n x₀ f μ₀ os str) (i : Nat) (y : Nat → BitVec 64) (ν : Mem) (P : SdSt x₀ μ₀ sdL1 y ν)
    (h11 : y 11 = x₀ 11) (hi : i ≤ str.length) (h15 : y 15 = x₀ 10 + BitVec.ofNat 64 i)
    (c : Cell) (hc : ν (x₀ 10 + BitVec.ofNat 64 i) = some c) (hc0 : c.val = 0 ↔ i = str.length)
    (h13 : y 13 = BitVec.setWidth 64 c.val) : Wp n ⟨&strtod+0x28#64, y, f, ν, os⟩ := by
  have hy0 := P.x0 C
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · exact sd_d7a0 C i _ ν (P.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact h11) hi
      (by reg_simp; exact h15) c hc hc0 (by reg_simp; exact h13)
  have hc1 : c.val ≠ 0 := fun h0 => by rw [h13, h0] at hpc; exact absurd hpc (by decide)
  have hlt : i < str.length := Nat.lt_of_le_of_ne hi fun h => hc1 (hc0.2 h)
  obtain ⟨d, hd, hd0, hpre⟩ := P.rd C (j := i + 1) hlt rfl
  have ha : y 15 + 1#64 = x₀ 10 + BitVec.ofNat 64 (i + 1) := by rw [h15, add_ofNat_add_one]
  wp_step; wp_step; wp_step; wp_step
  rotate_left
  · rw [ha]; exact hpre
  rw [ha, load_one hd]
  exact sd_d7a0 C (i + 1) _ ν (P.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact h11) hlt
    (by reg_simp <;> exact ha) d hd hd0 (by reg_simp)

/-- The whitespace loop at `d770`. -/
theorem sd_ws (x₀ f : Nat → BitVec 64) (μ₀ : Mem) (os : OS) (str : List Byte) :
    ∀ n, SdCtx n x₀ f μ₀ os str → ∀ (i : Nat) (y : Nat → BitVec 64) (ν : Mem), SdSt x₀ μ₀ sdL1 y ν →
      y 11 = x₀ 11 → i ≤ str.length → y 15 = x₀ 10 + BitVec.ofNat 64 i → y 12 = 32#64 → y 16 = 4#64 →
      Wp n ⟨&strtod+0x18#64, y, f, ν, os⟩
  | 0, _, _, _, _, _, _, _, _, _, _ => Wp.zero _
  | m + 1, C, i, y, ν, P, h11, hi, h15, h12, h16 => by
    have C' := C.mono (Nat.le_succ m)
    obtain ⟨c, hc, hc0, hpre⟩ := P.rd C hi h15
    have back : c.val ≠ 0 → ∀ y', Clobbers y y' callerSaved → y' 11 = y 11 → y' 15 = y 15 + 1#64 →
        y' 12 = y 12 → y' 16 = y 16 → Wp m ⟨&strtod+0x18#64, y', f, ν, os⟩ := fun hc1 y' hy' e11 e15 e12 e16 =>
      sd_ws x₀ f μ₀ os str m C' (i + 1) y' ν (P.regs (hy'.mono (by simp [callerSaved])) (hy' 2 (by decide)))
        (e11.trans h11) (Nat.lt_of_le_of_ne hi fun h => hc1 (hc0.2 h)) (by rw [e15, h15, add_ofNat_add_one])
        (e12.trans h12) (e16.trans h16)
    wp_step_later
    rotate_left
    · exact hpre
    rw [load_one hc]
    wp_step; wp_step
    pc_cases
    · wp_step; wp_step
      exact back (fun h0 => by rw [h0] at hpc; exact absurd hpc (by decide)) _ (by sd_clob) (by reg_simp)
        (by reg_simp) (by reg_simp) (by reg_simp)
    wp_step
    pc_cases
    · wp_step; wp_step
      exact back (fun h0 => by rw [h0] at hpc; exact absurd hpc (by decide)) _ (by sd_clob) (by reg_simp)
        (by reg_simp) (by reg_simp) (by reg_simp)
    exact sd_d780 C' i _ ν (P.regs (by sd_clob) (by reg_simp)) (by reg_simp; exact h11) hi
      (by reg_simp; exact h15) c (h15 ▸ hc) hc0 (by reg_simp)

/-- `strtod` is safe: it only touches its footprint and returns to its caller. -/
theorem strtod_spec (C : SdCtx n x₀ f μ₀ os str) : Wp n ⟨strtodAddr, x₀, f, μ₀, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD := C.D; unfold dataLo dataLen at hD
  unfold strtodAddr
  wp_step
  have P0 : SdSt x₀ μ₀ [] (updX x₀ 2 (x₀ 2 + 18446744073709551552#64)) μ₀ :=
    ⟨by sd_clob, by reg_simp, Frame.refl _ _, KeepPerm.refl _, C.text, by simp⟩
  wp_step; all_goals (try reg_simp); all_goals try rw_pre hD
  have P1 := P0.push C.sp C.D 56 1 (by decide) (by decide) (by reg_simp) (by decide) (by decide) (x₀ 1) rfl
  have hD1 := C.D.keep P1.K; unfold dataLo dataLen at hD1
  wp_step; all_goals (try reg_simp); all_goals try rw_pre hD1
  have P2 := P1.push C.sp C.D 24 19 (by decide) (by decide) (by reg_simp) (by decide) (by decide) (x₀ 19) rfl
  have P2' : SdSt x₀ μ₀ sdL1 _ _ := P2
  wp_step; wp_step; wp_step
  exact sd_ws x₀ f μ₀ os str n C 0 _ _ (P2'.regs (by sd_clob) (by reg_simp)) (by reg_simp) (Nat.zero_le _)
    (by reg_simp; exact (BitVec.add_zero _).symm) (by reg_simp; rw [C.x0]; rfl) (by reg_simp; rw [C.x0]; rfl)

end JuicySteak.Image
