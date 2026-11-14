import SafeJIT.Holds
import SafeJIT.Jit.Intf.IcCheckBin
import SafeJIT.Jit.Intf.JcOps

/-! The interface of `SafeJIT.Jit.ObjOpBin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

open Lean Meta Elab Tactic in
/-- `omega` on the `Nat`/`Int` facts of the context, keeping an equation only if its left-hand side mentions a variable of
the goal (`omega` is exponential in the number of `Sᵢ.buf.length = L + cᵢ` facts). -/
elab "omg" : tactic => do
  liftMetaTactic fun g => g.withContext do
    let tg ← instantiateMVars (← g.getType)
    let isNat (e : Lean.Expr) := e.isConstOf ``Nat || e.isConstOf ``Int
    let mut drop := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      let keep := (t.isAppOfArity ``LT.lt 4 && isNat (t.getArg! 0)) ||
        (t.isAppOfArity ``LE.le 4 && isNat (t.getArg! 0)) ||
        (t.isAppOfArity ``Eq 3 && isNat (t.getArg! 0) &&
          (t.getArg! 1).hasAnyFVar (fun v => tg.containsFVar v))
      unless keep do drop := drop.push d.fvarId
    return [← g.tryClearMany drop]
  evalTactic (← `(tactic| omega))
/-- The registers `gen_obj_op` saves. -/
def ooSaved : List Nat := [1, 2, 8, 9, 18, 19, 20, 21, 22]
/-- The registers in `gen_obj_op`'s body: `sp` moved down 80, `s0 = j`, and the facts `vs`. -/
structure OoR (x y : Nat → BitVec 64) (vs : List (Nat × BitVec 64)) : Prop where
  r0 : y 0 = 0
  r3 : y 3 = gpAddr
  r2 : y 2 = x 2 - 80
  r8 : y 8 = x 10
  vs : ∀ p ∈ vs, y p.1 = p.2
  ro : ∀ j, j ∉ callerSaved → j ∉ ooSaved → y j = x j
theorem OoR.sub {x y : Nat → BitVec 64} {vs vs' : List (Nat × BitVec 64)} (h : OoR x y vs)
    (hv : ∀ p ∈ vs', p ∈ vs) : OoR x y vs' :=
  ⟨h.r0, h.r3, h.r2, h.r8, fun p hp => h.vs p (hv p hp), h.ro⟩
theorem OoR.upd {x y : Nat → BitVec 64} {vs : List (Nat × BitVec 64)} {r : Nat} {v : BitVec 64}
    (hr : r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 8 ∧ (r ∈ callerSaved ∨ r ∈ ooSaved))
    (hv : ∀ p ∈ vs, p.1 = r → p.2 = v) (h : OoR x y (vs.filter (fun p => p.1 ≠ r))) :
    OoR x (updX y r v) vs := by
  obtain ⟨a0, a2, a3, a8, a⟩ := hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [updX, Ne.symm a0, h.r0]
  · simp [updX, Ne.symm a3, h.r3]
  · simp [updX, Ne.symm a2, h.r2]
  · simp [updX, Ne.symm a8, h.r8]
  · intro p hp
    by_cases e : p.1 = r
    · simp [updX, e, a0, hv p hp e]
    · have := h.vs p (List.mem_filter.2 ⟨hp, by simp [e]⟩); simp [updX, e, this]
  · intro j h1 h2
    have : j ≠ r := by rintro rfl; rcases a with a | a <;> contradiction
    simp [updX, this]; exact h.ro j h1 h2
/-- Peel register updates off an `OoR` goal, down to `g`. -/
macro "oor " g:term : tactic => `(tactic| (
  repeat (apply OoR.upd (by decide) (by simp))
  exact OoR.sub $g (by simp)))
variable [G : EngineGS]

/-- The `fn` field, out of `gbW`. -/
theorem gbW_fn {os : OS} {j fp : Addr} {dq : DFrac} {sp : Addr} {s : JS} :
    gbW os j fp dq sp s ⊢ ptsN j dq rwPerm 8 fp ∗ (ptsN j dq rwPerm 8 fp -∗ gbW os j fp dq sp s) := by
  unfold gbW
  iintro ⟨Hs, Hos, HS, He, HA, HC, HX, Hfn⟩
  iframe Hfn; iintro Hfn
  iframe Hs Hos HS He HA HC HX Hfn
/-- The registers the facts of an `OoR` may name: not clobbered by calls. -/
abbrev OoV (vs : List (Nat × BitVec 64)) : Prop := ∀ p ∈ vs, p.1 ∉ callerSaved
/-- What `gen_obj_op`'s body works on. -/
abbrev ooW (x : Nat → BitVec 64) (os : OS) (fp : Addr) (dq : DFrac) (s : JS) : IP :=
  gbW os (x 10) fp dq (x 2 - 80) s
theorem OoR.sp {x y : Nat → BitVec 64} {vs : List (Nat × BitVec 64)} (g : OoR x y vs)
    (hsp : (x 2).toNat % 16 = 0) : (y 2).toNat % 16 = 0 := by rw [g.r2]; bv_omega
spec_theorem w_oput {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {vs : List (Nat × BitVec 64)} {w : W} {P : Addr} (g : OoR x y vs) (hv : OoV vs)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0)
    (h10 : y 10 = x 10) (h11 : (y 11).setWidth 32 = w) (h1 : y 1 = P)
    (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ ooW x os fp dq s -∗
      (∀ z, ⌜OoR x z vs⌝ -∗ ooW x os fp dq (exec (put w) i s).2 -∗ WP (AExpr.run ⟨P, z, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&put#64, y, f⟩) {{ Φ }}

spec_theorem w_opatch {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {vs : List (Nat × BitVec 64)} {at_ t : Nat} {P : Addr} (g : OoR x y vs) (hv : OoV vs)
    (hj : (x 10).toNat % 8 = 0) (h10 : y 10 = x 10) (h11 : y 11 = BitVec.ofNat 64 at_)
    (h12 : y 12 = BitVec.ofNat 64 t) (hat : at_ < s.buf.length) (ht : t < 2 ^ 28) (h1 : y 1 = P)
    (hP : P &&& 18446744073709551614#64 = P) :
    ⊢ textCode -∗ ooW x os fp dq s -∗
      (∀ z, ⌜OoR x z vs⌝ -∗ ooW x os fp dq (exec (patchTo at_ t) i s).2 -∗ WP (AExpr.run ⟨P, z, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&patch_to#64, y, f⟩) {{ Φ }}

spec_theorem w_osdx {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {vs : List (Nat × BitVec 64)} {rd base : Nat} {off : Int} {P : Addr}
    (g : OoR x y vs) (hv : OoV vs)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0)
    (h10 : y 10 = x 10) (h11 : y 11 = BitVec.ofNat 64 rd) (h12 : y 12 = BitVec.ofNat 64 base)
    (h13 : y 13 = BitVec.ofInt 64 off) (hrd : rd < 32) (hb : base < 32) (ho1 : -2 ^ 31 ≤ off) (ho2 : off < 2 ^ 31)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ ooW x os fp dq s -∗
      (∀ z, ⌜OoR x z vs⌝ -∗ ooW x os fp dq (exec (SDX rd base off) i s).2 -∗ WP (AExpr.run ⟨P, z, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&SDX#64, y, f⟩) {{ Φ }}

spec_theorem w_oldst {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {vs : List (Nat × BitVec 64)} {rd k : Nat} {P : Addr}
    (g : OoR x y vs) (hv : OoV vs)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (h10 : y 10 = x 10) (h11 : y 11 = BitVec.ofNat 64 rd)
    (h12 : y 12 = BitVec.ofNat 64 k) (hrd : rd < 32) (hn : i.fc.nlocals + k < 2 ^ 20)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      ooW x os fp dq s -∗
      (∀ z, ⌜OoR x z vs⌝ -∗ ooW x os fp dq (exec (loadStack rd (k : Int)) i s).2 -∗
        WP (AExpr.run ⟨P, z, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&load_stack#64, y, f⟩) {{ Φ }}

spec_theorem w_oli {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {vs : List (Nat × BitVec 64)} {rd : Nat} {P : Addr}
    (g : OoR x y vs) (hv : OoV vs)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0)
    (h10 : y 10 = x 10) (h11 : y 11 = BitVec.ofNat 64 rd) (hrd : rd < 32)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 464) 2 -∗ ooW x os fp dq s -∗
      (∀ z, ⌜OoR x z vs⌝ -∗ slots (x 2 - 464) 2 -∗ ooW x os fp dq (exec (LI rd (y 12).toInt) i s).2 -∗
        WP (AExpr.run ⟨P, z, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&LI#64, y, f⟩) {{ Φ }}

spec_theorem w_oicc {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {s : JS}
    {fp : Addr} {dq : DFrac} {vs : List (Nat × BitVec 64)} {P : Addr}
    (g : OoR x y vs) (hv : OoV vs)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0)
    (h10 : y 10 = x 10) (h11 : y 11 = x 2 - 80)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 12 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ ooW x os fp dq s -∗
      word4 (x 2 - 80) -∗ word4 (x 2 - 76) -∗ word4 (x 2 - 72) -∗
      (∀ z, ⌜OoR x z vs ∧ z 10 = 3#64⌝ -∗ ooW x os fp dq { s with buf := s.buf ++ icW } -∗
        ptsN (x 2 - 80) (.own 1) rwPerm 4 (BitVec.ofNat 32 (s.buf.length + 2)) -∗
        ptsN (x 2 - 76) (.own 1) rwPerm 4 (BitVec.ofNat 32 (s.buf.length + 7)) -∗
        ptsN (x 2 - 72) (.own 1) rwPerm 4 (BitVec.ofNat 32 (s.buf.length + 10)) -∗
        WP (AExpr.run ⟨P, z, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_ic_check#64, y, f⟩) {{ Φ }}

theorem oo_close {a : Addr} : slots (a - 464) 2 ∗ slots (a - 448) 46 ∗ slots (a - 80) 10 ⊢
    slots (a - BitVec.ofNat 64 (8 * 58)) 58 := by
  iintro ⟨H2, H46, H10⟩
  iapply (slots_split (a := a - BitVec.ofNat 64 (8 * 58)) (b := a - 80) 48 10 (by bv_omega)).2
  iframe H10
  iapply (slots_split (a := a - BitVec.ofNat 64 (8 * 58)) (b := a - 448) 2 46 (by bv_omega)).2
  iframe H46
  iapply slots_mv (by bv_omega) $$ H2
/-- `40006d44`: `NEW_OBJECT`. -/
spec_theorem oo_new {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {d : Nat}
    (g : OoR x y [(19, BitVec.ofNat 64 d), (9, x 9), (18, x 18), (20, x 20), (21, x 21), (22, x 22)])
    (h10 : y 10 = x 10)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : d < s.stype.length) (hn : i.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 9 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      ooW x os fp dq s -∗ slots (x 2 - 464) 2 -∗ slots (x 2 - 80) 5 -∗ ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) -∗
      slots (x 2 - 32) 2 -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      gbK x f os fp dq (exec (callHelper H_NEW_OBJECT >>= fun _ => storeStack A0 (d : Int) AT_UNKNOWN) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_obj_op+0x434#64, y, f⟩) {{ Φ }}

theorem miss_open {a b c e : Addr} (hb : b = a + 4) (hc : c = a + 8) (he : e = a + 12) :
    slots a 2 ⊢ word4 a ∗ word4 b ∗ word4 c ∗ word4 e := by
  subst hb hc he
  simp only [slots]
  iintro ⟨H0, H1, -⟩
  ihave ⟨A, B⟩ := (word8_split a).1 $$ H0
  ihave ⟨C, D⟩ := (word8_split (a + 8)).1 $$ H1
  iframe A B C
  rw [show a + 12 = a + 8 + 4 by bv_omega]; iexact D
theorem miss_close {a b c e : Addr} (hb : b = a + 4) (hc : c = a + 8) (he : e = a + 12) :
    word4 a ∗ word4 b ∗ word4 c ∗ word4 e ⊢ slots a 2 := by
  subst hb hc he
  iintro ⟨A, B, C, D⟩
  simp only [slots]
  isplitl [A B]; · iapply (word8_split a).2; iframe A B
  isplitl [C D]; · iapply (word8_split (a + 8)).2; iframe C; rw [show a + 8 + 4 = a + 12 by bv_omega]; iexact D
  iempintro
omit G in
theorem ldst_len {i : JIn} (rd : Nat) (k : Nat) (hrd : rd < 32) (hn : i.fc.nlocals + k < 2 ^ 20) (s : JS) :
    (exec (loadStack rd (k : Int)) i s).2.buf.length ≤ s.buf.length + 4 := by
  rw [loadStack_exec, exec_LDX hrd (by decide) _ (by omg) (by omg)]
  have := ldxCode_le rd S1 (((i.fc.nlocals : Int) + k) * 8) (by omg) (by omg)
  simp; omega
omit G in
theorem li_len {i : JIn} (rd : Nat) (hrd : rd < 32) (v : BitVec 64) (s : JS) :
    (exec (LI rd v.toInt) i s).2.buf.length ≤ s.buf.length + 11 := by
  have h1 := BitVec.le_toInt v; have h2 := BitVec.toInt_lt (x := v)
  rw [exec_LI hrd _ (by simp at h1; omega) (by simp at h2; omega)]
  have := liCode_le (by decide) rd hrd v i s
  simp; omega
omit G in
theorem ldst_st {i : JIn} (rd : Nat) (k : Nat) (hrd : rd < 32) (hn : i.fc.nlocals + k < 2 ^ 20) (s : JS) :
    (exec (loadStack rd (k : Int)) i s).2.stype = s.stype := by
  rw [loadStack_exec, exec_LDX hrd (by decide) _ (by omg) (by omg)]
omit G in
theorem li_st {i : JIn} (rd : Nat) (hrd : rd < 32) (v : BitVec 64) (s : JS) :
    (exec (LI rd v.toInt) i s).2.stype = s.stype := by
  have h1 := BitVec.le_toInt v; have h2 := BitVec.toInt_lt (x := v)
  rw [exec_LI hrd _ (by simp at h1; omega) (by simp at h2; omega)]
omit G in
theorem ic_bv (ics : BitVec 64) (fc : FnCode) (j : Nat) :
    ics + (((BitVec.setWidth 64 (fc.code.getD (j + 1) 0) <<< 8#6 ||| BitVec.setWidth 64 (fc.code.getD j 0)) <<< 1#6 +
      (BitVec.setWidth 64 (fc.code.getD (j + 1) 0) <<< 8#6 ||| BitVec.setWidth 64 (fc.code.getD j 0))) <<< 3#6) =
    ics + BitVec.ofNat 64 (IC_SIZE * fc.u16 j) := by
  rw [u16_bv0]
  have : fc.u16 j < 2 ^ 16 := by
    unfold FnCode.u16 FnCode.byte
    have := (fc.code.getD j 0).isLt; have := (fc.code.getD (j + 1) 0).isLt; omega
  congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, IC_SIZE]; omega
omit G in
theorem m2_val (n : Nat) (h1 : 1 ≤ n) (h : n < 2 ^ 31) :
    BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 n) + 18446744073709551615#64))
      = BitVec.ofNat 64 (n - 1) := by
  have e : ∀ b : BitVec 32,
      BitVec.extractLsb' 0 32 (BitVec.signExtend 64 b + 18446744073709551615#64) = b - 1 := by
    intro b; bv_decide
  rw [e, show BitVec.ofNat 32 n - 1 = BitVec.ofNat 32 (n - 1) by
    apply BitVec.eq_of_toNat_eq; simp; omega, sext_ofNat (by omg)]
/-- `40006b74`: `GET_PROP`. -/
spec_theorem oo_get {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp cp : Addr} {dq : DFrac} {pc k : Nat}
    (g : OoR x y [(9, BitVec.ofNat 64 (pc + 1)), (20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 k), (18, x 18)])
    (h10 : y 10 = x 10)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 64 < 2 ^ 28)
    (hpc : pc + 2 < 2 ^ 31) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      □ ptsN (fp + 32#64) .discard rwPerm 8 cp -∗ □ ptsN (fp + 120#64) .discard rwPerm 8 i.ics -∗
      □ (cp + BitVec.ofNat 64 (pc + 1)) ↦ₘ{.discard} ⟨rwPerm, i.fc.code.getD (pc + 1) 0⟩ -∗
      □ (cp + BitVec.ofNat 64 (pc + 2)) ↦ₘ{.discard} ⟨rwPerm, i.fc.code.getD (pc + 2) 0⟩ -∗
      ooW x os fp dq s -∗ slots (x 2 - 464) 2 -∗ slots (x 2 - 80) 2 -∗
      ptsN (x 2 - 64) (.own 1) rwPerm 8 (x 22) -∗ ptsN (x 2 - 56) (.own 1) rwPerm 8 (x 21) -∗
      ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗ ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) -∗
      slots (x 2 - 32) 1 -∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      gbK x f os fp dq (exec (genGetProp pc ((k + 1 : Nat) : Int)) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_obj_op+0x264#64, y, f⟩) {{ Φ }}

end SafeJIT.Jit
