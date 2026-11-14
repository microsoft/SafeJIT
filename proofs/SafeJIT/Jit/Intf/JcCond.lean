import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcSet

/-! The interface of `SafeJIT.Jit.JcCond`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# `jit_compile`: `JMP_IF_FALSE` / `JMP_IF_TRUE`
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `JMP_IF_FALSE` / `JMP_IF_TRUE` (`4000706c`). -/
spec_theorem jc_cjump {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (h : JcR x y S fp fi.codeP pc op (k + 1)) (hop : op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE)
    (hfc : i.fc = fi.fc) (hfb : i.fb = fb)
    (hpcl : pc + 2 < fi.fc.code.length) (hpfb : pc < fb.length) (hfz : fbAt i pc ≠ 0)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k + 1 < 2 ^ 20) (hl : s.buf.length + 16 < 2 ^ 28)
    (hF : s.fix.length + 1 < 2 ^ 28) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      (∃ w : BitVec 64, ptsN (S + 24#64) (.own 1) rwPerm 8 w) -∗
      jcK24 x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op ((k + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x930#64, y, f⟩) {{ Φ }}

end SafeJIT.Jit
