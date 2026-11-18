/-
`gen_binop`, integer path, arithmetic ops (L): statements of the per-group lemmas
(BAND/BOR/BXOR/SHL/SHR and ADD/SUB), from the jump-table target to the tail `0x40a791`.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopI0
import SafeJITX86.Jit.XhGenBinopIS

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

/-- BAND, BOR, BXOR, SHL, SHR: one `emit` and `pop r14; pop r15`. -/
theorem xgbi7_lg [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] {f : Regs} {pm : Perm}
    {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS} {op : Nat}
    (hop : 13 ≤ op ∧ op ≤ 17)
    (hR : xgboR sp j 0 f) (hrip : f .RIP = xgbiTgt op)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40a791#64 ∧ (f' .GPR)[12]! = (f .GPR)[12]!⌝ -∗
        xgboF sp j p pmp dq os [] (Jit.jexec (Jit.genIntArith op) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  sorry

/-- ADD, SUB: one `emit` and the inlined `deopt_if(CC_O)`. -/
theorem xgbi7_as [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
    [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt] {f : Regs} {pm : Perm}
    {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS} {op : Nat}
    (hop : op = 8 ∨ op = 9)
    (hR : xgboR sp j 0 f) (hrip : f .RIP = xgbiTgt op)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40a791#64 ∧ (f' .GPR)[12]! = (f .GPR)[12]!⌝ -∗
        xgboF sp j p pmp dq os [] (Jit.jexec (Jit.genIntArith op) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  sorry

end SafeJIT.X86.Sep
