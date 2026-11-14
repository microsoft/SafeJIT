import SafeJIT.Holds
import SafeJIT.Jit.Intf.LdxBin

/-! The interface of `SafeJIT.Jit.LoadStackBin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `load_stack(j, rd, k)` (`400056ac`): `LDX(j, rd, S1, (fn->nlocals + k) * 8)`. -/
def LoadStackSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (ws : List W)
  (rd k nl : Nat) (fp : Addr) (dq : DFrac), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true →
  (x 10).toNat % 8 = 0 → fp.toNat % 8 = 0 → rd < 32 → x 11 = BitVec.ofNat 64 rd → x 12 = BitVec.ofNat 64 k →
  nl + k < 2 ^ 20 → ws.length + 7 < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗
    ptsN (x 10) dq rwPerm 8 fp -∗ slots (x 2 - BitVec.ofNat 64 (8 * 40)) 40 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jBuf (x 10) ws -∗
    (ptsN (x 10) dq rwPerm 8 fp -∗ emK x f os 40 7 ws (LDX rd S1 (((nl + k : Nat) : Int) * 8)) Φ) -∗
    WP (AExpr.run ⟨&load_stack#64, x, f⟩) {{ Φ }}
spec_theorem load_stack_bin : LoadStackSpec

end SafeJIT.Jit
