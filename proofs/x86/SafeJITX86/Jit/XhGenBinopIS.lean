/-
`gen_binop`, integer path, arithmetic ops: the per-case split after the jump table at `0x40dc60`
(`jmp *0x4197a0(,%rbp,8)`). Each case runs from its jump-table target to the shared tail
`box_int; storeStack` at `0x40dc91` with the model state `jexec (genIntArith op)`.
(H) MUL, DIV, MOD: `xgbi_arH_spec`; (L) ADD, SUB, BAND, BOR, BXOR, SHL, SHR, USHR: `xgbi_arL_spec`.
The inlined `deopt_if` sites are `xgbi15_dc` in `XhGenBinopI0`.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopN

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The jump-table target (`.rodata` `0x4197a0 + 8 * (op - 8)`) of the arithmetic op `op`. -/
def xgbiTgt : Nat → BitVec 64
  | 8 => 0x40e361#64 | 9 => 0x40e1d1#64 | 10 => 0x40e224#64 | 11 => 0x40df18#64
  | 12 => 0x40dd73#64 | 13 => 0x40dd5c#64 | 14 => 0x40dd45#64 | 15 => 0x40dd2e#64
  | 16 => 0x40dd1c#64 | 17 => 0x40dc6f#64 | 18 => 0x40e15e#64 | _ => 0#64

section main
variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- (H) MUL, DIV, MOD, from the jump-table target to the tail `0x40dc91`. -/
spec_theorem xgbi_arH_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm}
    {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS} {op : Nat}
    (hop : op = 10 ∨ op = 11 ∨ op = 12)
    (hR : xgboR sp j 0 f) (hrip : f .RIP = xgbiTgt op)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40dc91#64 ∧ (f' .GPR)[12]! = (f .GPR)[12]!⌝ -∗
        xgboF sp j p pmp dq os [] (Jit.jexec (Jit.genIntArith op) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- (L) ADD, SUB, BAND, BOR, BXOR, SHL, SHR, USHR, from the jump-table target to the tail `0x40dc91`. -/
spec_theorem xgbi_arL_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm}
    {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS} {op : Nat}
    (hop : op = 8 ∨ op = 9 ∨ 13 ≤ op ∧ op ≤ 18)
    (hR : xgboR sp j 0 f) (hrip : f .RIP = xgbiTgt op)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40dc91#64 ∧ (f' .GPR)[12]! = (f .GPR)[12]!⌝ -∗
        xgboF sp j p pmp dq os [] (Jit.jexec (Jit.genIntArith op) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end main

end SafeJIT.X86.Sep
