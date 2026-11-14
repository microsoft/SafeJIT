import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcCall
import SafeJIT.Jit.Intf.JcOps

/-! The interface of `SafeJIT.Jit.JcNew`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: the `NEW_ARRAY` case. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `NEW_ARRAY n` (`400071f4`). -/
spec_theorem jc_new {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc k u : Nat}
    (h : JcR x y S fp fi.codeP pc Sep.Op.NEW_ARRAY (k + u)) (hfc : i.fc = fi.fc)
    (hpcl : pc + 2 < fi.fc.code.length) (hb : fi.fc.u16 (pc + 1) = u)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k + u < 2 ^ 20) (hl : s.buf.length + 30 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Sep.Op.NEW_ARRAY (exec (genInsn pc Sep.Op.NEW_ARRAY ((k + u : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xa08#64, y, f⟩) {{ Φ }}
