import SafeJIT.Holds
import SafeJIT.Jit.Intf.ObjOpBin
import SafeJIT.Jit.Intf.GuardBin

/-! The interface of `SafeJIT.Jit.ObjOpSet`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `gen_obj_op`'s `SET_PROP` path. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `40006964`: `SET_PROP`. -/
spec_theorem oo_set {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp cp : Addr} {dq : DFrac} {pc k : Nat}
    (g : OoR x y [(9, BitVec.ofNat 64 (pc + 1)), (20, BitVec.ofNat 64 (k + 1)), (22, BitVec.ofNat 64 (k + 1)),
      (18, x 18)])
    (h10 : y 10 = x 10) (h12 : y 12 = BitVec.ofNat 64 (k + 2))
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k + 1 < s.stype.length) (hn : i.fc.nlocals + k + 1 < 2 ^ 20) (hl : s.buf.length + 80 < 2 ^ 28)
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
      gbK x f os fp dq (exec (genSetProp pc ((k + 2 : Nat) : Int)) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_obj_op+0x54#64, y, f⟩) {{ Φ }}

end SafeJIT.Jit
