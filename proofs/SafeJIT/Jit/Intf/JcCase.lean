import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcDisp
import SafeJIT.Jit.Intf.JcCond
import SafeJIT.Jit.Intf.JcNew
import SafeJIT.Jit.Intf.JcRet

/-! The interface of `SafeJIT.Jit.JcCase`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`: the per-opcode cases of the main loop, combined. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS]

/-- The resource of the slot `24(sp)`. -/
abbrev jS24 (S : Addr) : IP := iprop(∃ w : BitVec 64, ptsN (S + 24#64) (.own 1) rwPerm 8 w)
/-- The case of the instruction `op` at `pc` (at depth `d`), entered via the jump table. -/
spec_theorem jc_case {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op d : Nat}
    (h : JcR x y S fp fi.codeP pc op d) (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hfb : i.fb = fb)
    (hcs : i.consts = fi.consts) (hwf : fi.fc.CodeWF) (hcn : fi.consts.length = fi.fc.nconsts)
    (hdp : fi.fc.depthAt pc = d) (hW : fi.fc.Walk pc) (hpcl : pc < fi.fc.len) (hpfb : pc < fb.length)
    (hop : fi.fc.byte pc = op) (h42 : op < 42) (hfz : ¬(collectsFeedback op ∧ fbAt i pc = 0))
    (hst : s.stype.length = fi.fc.maxStack) (hlt : s.ltype.length = max fi.fc.nlocals 1)
    (hl : s.buf.length + 64 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) (hw : FixW s) (hg : s.guards = [])
    (hpl : s.pcMap.length = fi.fc.len) (he : s.epilogue < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗ jS24 S -∗
      (jS24 S -∗ jcK x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op (d : Int)) i s)) -∗
      WP (AExpr.run ⟨(jcJT op).setWidth 64, y, f⟩) {{ Φ }}

end

end SafeJIT.Jit
