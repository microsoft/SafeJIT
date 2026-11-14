import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcUnopI

/-! The interface of `SafeJIT.Jit.JcRet`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: the `RETURN` case. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `RETURN` (`40007284`). -/
spec_theorem jc_ret {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc n : Nat}
    (h : JcR x y S fp fi.codeP pc Op.RETURN (n + 1)) (hfc : i.fc = fi.fc)
    (hn : fi.fc.nlocals + n < 2 ^ 20) (hl : s.buf.length + 20 < 2 ^ 28) (he : s.epilogue < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.RETURN (exec (genInsn pc Op.RETURN ((n + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xac4#64, y, f⟩) {{ Φ }}
