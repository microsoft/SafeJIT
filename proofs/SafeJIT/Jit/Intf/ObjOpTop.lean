import SafeJIT.Holds
import SafeJIT.Jit.Intf.ObjOpSet
import SafeJIT.Jit.Intf.JcBinop

/-! The interface of `SafeJIT.Jit.ObjOpTop`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `gen_obj_op`: the prologue and the dispatch on the opcode. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `40006910`: `gen_obj_op(j, pc, d)`, called with `sp = x 2`: its 58 slots are the 46 of `gbW`, 2 below them and
its own frame of 10. -/
spec_theorem gen_obj_op_bin {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp cp : Addr} {dq : DFrac} {pc d : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0)
    (hfp : fp.toNat % 8 = 0) (h11 : x 11 = BitVec.ofNat 64 pc) (h12 : x 12 = BitVec.ofNat 64 d)
    (hpcl : pc < i.fc.code.length) (h42 : 42 ≤ i.fc.byte pc) (h44 : i.fc.byte pc ≤ 44)
    (hpc2 : i.fc.byte pc ≠ 42 → pc + 2 < i.fc.code.length)
    (hd1 : i.fc.byte pc = 43 → 1 ≤ d) (hd2 : i.fc.byte pc = 44 → 2 ≤ d)
    (hk : d ≤ s.stype.length) (hk42 : i.fc.byte pc = 42 → d < s.stype.length) (hn : i.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 80 < 2 ^ 28)
    (hpc : pc + 2 < 2 ^ 31) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      □ ptsN (fp + 32#64) .discard rwPerm 8 cp -∗ □ ptsN (fp + 120#64) .discard rwPerm 8 i.ics -∗
      □ bytesQ cp .discard rwPerm i.fc.code -∗
      gbW os (x 10) fp dq (x 2 - 80) s -∗ slots (x 2 - 464) 2 -∗ slots (x 2 - 80) 10 -∗
      gbK x f os fp dq (exec (genObjOp pc (d : Int)) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_obj_op#64, x, f⟩) {{ Φ }}

end SafeJIT.Jit
