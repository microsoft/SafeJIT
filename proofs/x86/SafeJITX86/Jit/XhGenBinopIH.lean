/-
`gen_binop`, integer path, MUL/DIV/MOD (`xgbi_arH_spec`): one branch specification per op,
from its jump-table target to the shared tail `0x40dc91`, and the assembly by `op`.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIS

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section main
variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- MUL (`op = 10`), from `0x40e224` to the tail `0x40dc91`. -/
spec_theorem xgbi11_mul_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm}
    {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e224#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40dc91#64 ∧ (f' .GPR)[12]! = (f .GPR)[12]!⌝ -∗
        xgboF sp j p pmp dq os [] (Jit.jexec (Jit.genIntArith 10) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- DIV (`op = 11`), from `0x40df18` to the tail `0x40dc91`. -/
spec_theorem xgbi11_div_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm}
    {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40df18#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40dc91#64 ∧ (f' .GPR)[12]! = (f .GPR)[12]!⌝ -∗
        xgboF sp j p pmp dq os [] (Jit.jexec (Jit.genIntArith 11) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- MOD (`op = 12`), from `0x40dd73` to the tail `0x40dc91`. -/
spec_theorem xgbi11_mod_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm}
    {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40dd73#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40dc91#64 ∧ (f' .GPR)[12]! = (f .GPR)[12]!⌝ -∗
        xgboF sp j p pmp dq os [] (Jit.jexec (Jit.genIntArith 12) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

variable [SafeJIT.Holds xgbi11_mul_spec.Stmt] [SafeJIT.Holds xgbi11_div_spec.Stmt]
variable [SafeJIT.Holds xgbi11_mod_spec.Stmt]

spec_holds xgbi_arH_spec := by
  replace hrip : f .RIP = xgbiTgt op := hrip
  rcases hop with rfl | rfl | rfl
  · exact xgbi11_mul_spec hR hrip hal hsl hl
  · exact xgbi11_div_spec hR hrip hal hsl hl
  · exact xgbi11_mod_spec hR hrip hal hsl hl

end main

end SafeJIT.X86.Sep
