import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcLen

/-! The interface of `SafeJIT.Jit.JcElem`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# `jit_compile`: `GET_ELEM`
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def geP1 (s : JS) : JS := { s with buf := s.buf ++ [0x456283#32] ++ [0x2059593#32] ++ [0x205d593#32] }
theorem ldx_len (rd b : Nat) (off : Int) (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) :
    (ldxCode rd b off).length ≤ 4 := by
  have := liCode_short T6 off h1 h2
  unfold ldxCode; split <;> simp <;> omega
theorem guardInt_keep' (r k : Nat) (i : JIn) (s : JS) :
    (exec (guardInt r k) i s).2.stype.length = s.stype.length ∧
    (exec (guardInt r k) i s).2.buf.length ≤ s.buf.length + 3 := by
  by_cases h : s.stype.getD k 0 = AT_INT
  · rw [exec_guardInt_triv' _ _ _ _ h]; simp
  · rw [exec_guardInt' _ _ _ _ h]; unfold giRes refineRes deoptRes refineTy
    split <;> simp <;> omega
theorem deoptIf_keep' (f3 a b : Nat) (i : JIn) (s : JS) :
    (exec (deoptIf f3 a b) i s).2.stype.length = s.stype.length ∧
    (exec (deoptIf f3 a b) i s).2.buf.length ≤ s.buf.length + 1 := by
  rw [exec_deoptIf']; unfold deoptRes; split <;> simp
variable [G : EngineGS]

/-- `GET_ELEM` (`400074c0`). -/
spec_theorem jc_gelem {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc k : Nat}
    (h : JcR x y S fp fi.codeP pc Sep.Op.GET_ELEM (k + 2)) (hfc : i.fc = fi.fc) (hfb : i.fb = fb)
    (hpcl : pc < fi.fc.len) (hpfb : pc < fb.length) (hfz : fbAt i pc ≠ 0)
    (hk : k + 1 < s.stype.length) (hn : fi.fc.nlocals + k + 2 < 2 ^ 20) (hl : s.buf.length + 60 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc Sep.Op.GET_ELEM (exec (genInsn pc Sep.Op.GET_ELEM ((k + 2 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xcec#64, y, f⟩) {{ Φ }}
