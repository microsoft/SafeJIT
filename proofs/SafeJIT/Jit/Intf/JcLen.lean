import SafeJIT.Holds
import SafeJIT.Jit.Intf.GuardArrBin
import SafeJIT.Jit.Intf.JcUnopI

/-! The interface of `SafeJIT.Jit.JcLen`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: the `GET_LENGTH` case. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem guardArray_keep (k : Nat) (i : JIn) (s : JS) :
    (exec (guardArray A0 k) i s).2.pcMap = s.pcMap ∧ (exec (guardArray A0 k) i s).2.deoptExit = s.deoptExit ∧
    (exec (guardArray A0 k) i s).2.epilogue = s.epilogue ∧
    (exec (guardArray A0 k) i s).2.stype.length = s.stype.length ∧
    (exec (guardArray A0 k) i s).2.buf.length ≤ s.buf.length + 8 := by
  rw [exec_guardArray']
  unfold gaFin gaT gaTagS gaM deoptRes refineRes refineTy
  repeat' split
  all_goals simp
  all_goals omega
variable [G : EngineGS]

/-- A call of `guard_array(j, k)` from the body. -/
spec_theorem w_garr {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {k : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 k) (hk : k < s.stype.length)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 8 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (guardArray A0 k) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&guard_array#64, y, f⟩) {{ Φ }}

/-- `GET_LENGTH` (`400072e0`). -/
spec_theorem jc_glen {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc k : Nat}
    (h : JcR x y S fp fi.codeP pc Sep.Op.GET_LENGTH (k + 1)) (hfc : i.fc = fi.fc) (hfb : i.fb = fb)
    (hpcl : pc < fi.fc.len) (hpfb : pc < fb.length) (hfz : fbAt i pc ≠ 0)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k + 1 < 2 ^ 20) (hl : s.buf.length + 40 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc Sep.Op.GET_LENGTH (exec (genInsn pc Sep.Op.GET_LENGTH ((k + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xba8#64, y, f⟩) {{ Φ }}
