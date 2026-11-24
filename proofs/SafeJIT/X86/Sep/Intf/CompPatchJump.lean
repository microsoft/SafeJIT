import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Call
import SafeJIT.Sep.Model.CompOps

/-! The interface of `SafeJIT.X86.Sep.CompPatchJump`, as on RV64 (`patch_jump_spec` in
`SafeJIT.Sep.Intf.CompOps`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- `patch_jump(c, at)`: the jump operand at `at` (ESI) of the `FnState` `c->fs` (at
`c + 128`, `c` in RDI) targets the next instruction. RDI is preserved (GCC's IPA register allocation relies
on it in `statement_inner`). -/
spec_theorem patch_jump_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {s : Addr} {e : Em} {a : Nat} (hcfg : Cfg f) (hrip : f .RIP = &patch_jump#64) (hpr' : pm'.r = true)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 a) (ha : a + 1 < e.len) :
    ⊢ textCode -∗ ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜(f' .GPR)[7]! = (f .GPR)[7]!⌝ ∗ ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s ∗ emAt s (e.patch a))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
