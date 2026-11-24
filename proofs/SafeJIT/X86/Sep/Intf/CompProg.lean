import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Globals
import SafeJIT.X86.Sep.Intf.ToStr
import SafeJIT.Sep.Model.MainTail

/-! The interface of `SafeJIT.X86.Sep.CompProg`: `compile_program`, the top-level compiler entry,
as on RV64 (`SafeJIT.Sep.Intf.CompProg`, `CP` in `SafeJIT.Sep.Intf.MainTail`).  `CP` is a
persistent proposition so that `main`'s specification can take it as a hypothesis. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `cur_filename` and `cur_line`, used only by the compiler. -/
def cpVars : IP := iprop(word8 &cur_filename#64 ∗ ∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w)

/-- The specification of `compile_program(src, fname)` (proven as `cp_spec`): given the
NUL-terminated source `bs` at RDI (which it may keep) and the file name at RSI (readable
with any permission `pf`), with the
options `opt` (bytes `ob`) read-only, it returns in RAX a pointer `p`
such that `objTag ||| p` is a valid (function) value, or exits on a syntax error.  It uses at
most `cpW` words of native stack below its return address. -/
def CP : IP := iprop(□ ∀ (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (f : Regs)
    (pm pf : Perm) (ob bs fname : List Byte),
  ⌜Cfg f ∧ f .RIP = &compile_program#64 ∧ pm'.r = true ∧ (f .GPR)[4]!.toNat % 16 = 8 ∧
    8 * cpW ≤ (f .GPR)[4]!.toNat ∧ ob.length = 16 ∧ bs.length ≤ 2 ^ 30 ∧
    pf.r = true ∧ fname.length < 2 ^ 47 ∧ (f .GPR)[6]! ≠ 0 ∧ 0 < (f .GPR)[7]!.toNat ∧
    (f .GPR)[7]!.toNat + bs.length < 2 ^ 64⌝ -∗
  □ rtCtx pm -∗ □ Φ 1 -∗ □ bytesQ &opt#64 .discard rwPerm ob -∗
  □ cstrQ (f .GPR)[6]! .discard pf fname -∗ bytesAt (f .GPR)[7]! rwPerm (bs ++ [0]) -∗ cpVars -∗
  slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * cpW)) cpW -∗ rtWorld -∗ globalsInv -∗ joinSt 0 -∗
  bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
  retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(□ valOk (objTag ||| (f' .GPR)[0]!) ∗
    slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * cpW)) cpW ∗ rtWorld ∗ globalsInv ∗ joinSt 0)) -∗
  WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

instance : Persistent (CP (G := G) (J := J) (HG := HG)) := by unfold CP; infer_instance

/-- **`compile_program` meets its specification** `CP`. -/
spec_theorem cp_spec : ⊢ CP (G := G) (J := J) (HG := HG)

end SafeJIT.X86.Sep
