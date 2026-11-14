import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcCase
import SafeJIT.Jit.Intf.IcCheckBin
import SafeJIT.Jit.Intf.ObjOpTop

/-! The interface of `SafeJIT.Jit.JcObj`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: the object instructions, compiled out of line by `gen_obj_op`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `40007ba0`: the case of `NEW_OBJECT`, `GET_PROP` and `SET_PROP`. -/
spec_theorem jc_obj {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op d : Nat}
    (h : JcA x y S fp fi.codeP pc op d) (hfc : i.fc = fi.fc) (hfb : i.fb = fb) (hics : i.ics = fi.icsP) (hwf : fi.fc.CodeWF)
    (hdp : fi.fc.depthAt pc = d) (hpcl : pc < fi.fc.len) (hpfb : pc < fb.length)
    (hop : fi.fc.byte pc = op) (h42 : 42 ≤ op) (h44 : op ≤ 44)
    (hst : s.stype.length = fi.fc.maxStack)
    (hl : s.buf.length + 80 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) (hw : FixW s) (hg : s.guards = [])
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op (d : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x7a4#64, y, f⟩) {{ Φ }}

end SafeJIT.Jit
