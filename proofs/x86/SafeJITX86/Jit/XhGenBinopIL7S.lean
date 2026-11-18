/-
`gen_binop`, integer path, arithmetic ops (L): the per-group lemmas
(BAND/BOR/BXOR/SHL/SHR and ADD/SUB), from the jump-table target to the tail `0x40a791`.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIL7B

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
  have hV : xgbd7V (f .GPR) f := fun _ _ => rfl
  have hc : op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨ op = 17 := by omega
  iintro #Hc #HR #HΦ HF K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · iapply xgbi7_s13 hR hrip hV $$ Hc Hp
    iintro %f1 %⟨hR1, hrip1, hV1, hE1⟩ Hp
    iapply xgbi7_lt (s := s) hR1 hrip1 hV1 hE1 (by decide) (by decide) hal hsl (by omega) $$ Hc HR HΦ [Hp Pj Hos HS]
    · unfold xgboF; iframe
    iintro %f2 %hf2 HF
    simp only [Jit.genIntArith, SafeJIT.Sep.Op.ADD, Jit.Op.SUB, Jit.Op.MUL, Jit.Op.DIV, Jit.Op.MOD, Jit.Op.BAND, Jit.Op.BOR, Jit.Op.BXOR, Jit.Op.SHL, Jit.Op.SHR, Jit.ALU, Jit.SHIFT_CL, Jit.ALU_ADD, Jit.ALU_SUB, Jit.ALU_AND, Jit.ALU_OR, Jit.ALU_XOR, Jit.SH_SHL, Jit.SH_SAR, Jit.RAX, Jit.RCX, Jit.CC_O, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceShiftLeft, Nat.reduceOr, Jit.jexec_bind, Jit.jexec_emit]
    iapply K $$ %f2 %hf2
    unfold xgboF; iexact HF
  · iapply xgbi7_s14 hR hrip hV $$ Hc Hp
    iintro %f1 %⟨hR1, hrip1, hV1, hE1⟩ Hp
    iapply xgbi7_lt (s := s) hR1 hrip1 hV1 hE1 (by decide) (by decide) hal hsl (by omega) $$ Hc HR HΦ [Hp Pj Hos HS]
    · unfold xgboF; iframe
    iintro %f2 %hf2 HF
    simp only [Jit.genIntArith, SafeJIT.Sep.Op.ADD, Jit.Op.SUB, Jit.Op.MUL, Jit.Op.DIV, Jit.Op.MOD, Jit.Op.BAND, Jit.Op.BOR, Jit.Op.BXOR, Jit.Op.SHL, Jit.Op.SHR, Jit.ALU, Jit.SHIFT_CL, Jit.ALU_ADD, Jit.ALU_SUB, Jit.ALU_AND, Jit.ALU_OR, Jit.ALU_XOR, Jit.SH_SHL, Jit.SH_SAR, Jit.RAX, Jit.RCX, Jit.CC_O, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceShiftLeft, Nat.reduceOr, Jit.jexec_bind, Jit.jexec_emit]
    iapply K $$ %f2 %hf2
    unfold xgboF; iexact HF
  · iapply xgbi7_s15 hR hrip hV $$ Hc Hp
    iintro %f1 %⟨hR1, hrip1, hV1, hE1⟩ Hp
    iapply xgbi7_lt (s := s) hR1 hrip1 hV1 hE1 (by decide) (by decide) hal hsl (by omega) $$ Hc HR HΦ [Hp Pj Hos HS]
    · unfold xgboF; iframe
    iintro %f2 %hf2 HF
    simp only [Jit.genIntArith, SafeJIT.Sep.Op.ADD, Jit.Op.SUB, Jit.Op.MUL, Jit.Op.DIV, Jit.Op.MOD, Jit.Op.BAND, Jit.Op.BOR, Jit.Op.BXOR, Jit.Op.SHL, Jit.Op.SHR, Jit.ALU, Jit.SHIFT_CL, Jit.ALU_ADD, Jit.ALU_SUB, Jit.ALU_AND, Jit.ALU_OR, Jit.ALU_XOR, Jit.SH_SHL, Jit.SH_SAR, Jit.RAX, Jit.RCX, Jit.CC_O, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceShiftLeft, Nat.reduceOr, Jit.jexec_bind, Jit.jexec_emit]
    iapply K $$ %f2 %hf2
    unfold xgboF; iexact HF
  · iapply xgbi7_s16 hR hrip hV $$ Hc Hp
    iintro %f1 %⟨hR1, hrip1, hV1, hE1⟩ Hp
    iapply xgbi7_lt (s := s) hR1 hrip1 hV1 hE1 (by decide) (by decide) hal hsl (by omega) $$ Hc HR HΦ [Hp Pj Hos HS]
    · unfold xgboF; iframe
    iintro %f2 %hf2 HF
    simp only [Jit.genIntArith, SafeJIT.Sep.Op.ADD, Jit.Op.SUB, Jit.Op.MUL, Jit.Op.DIV, Jit.Op.MOD, Jit.Op.BAND, Jit.Op.BOR, Jit.Op.BXOR, Jit.Op.SHL, Jit.Op.SHR, Jit.ALU, Jit.SHIFT_CL, Jit.ALU_ADD, Jit.ALU_SUB, Jit.ALU_AND, Jit.ALU_OR, Jit.ALU_XOR, Jit.SH_SHL, Jit.SH_SAR, Jit.RAX, Jit.RCX, Jit.CC_O, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceShiftLeft, Nat.reduceOr, Jit.jexec_bind, Jit.jexec_emit]
    iapply K $$ %f2 %hf2
    unfold xgboF; iexact HF
  · iapply xgbi7_s17 hR hrip hV $$ Hc Hp
    iintro %f1 %⟨hR1, hrip1, hV1, hE1⟩ Hp
    iapply xgbi7_lt (s := s) hR1 hrip1 hV1 hE1 (by decide) (by decide) hal hsl (by omega) $$ Hc HR HΦ [Hp Pj Hos HS]
    · unfold xgboF; iframe
    iintro %f2 %hf2 HF
    simp only [Jit.genIntArith, SafeJIT.Sep.Op.ADD, Jit.Op.SUB, Jit.Op.MUL, Jit.Op.DIV, Jit.Op.MOD, Jit.Op.BAND, Jit.Op.BOR, Jit.Op.BXOR, Jit.Op.SHL, Jit.Op.SHR, Jit.ALU, Jit.SHIFT_CL, Jit.ALU_ADD, Jit.ALU_SUB, Jit.ALU_AND, Jit.ALU_OR, Jit.ALU_XOR, Jit.SH_SHL, Jit.SH_SAR, Jit.RAX, Jit.RCX, Jit.CC_O, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceShiftLeft, Nat.reduceOr, Jit.jexec_bind, Jit.jexec_emit]
    iapply K $$ %f2 %hf2
    unfold xgboF; iexact HF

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
  have hV : xgbd7V (f .GPR) f := fun _ _ => rfl
  iintro #Hc #HR #HΦ HF K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  rcases hop with rfl | rfl
  · iapply xgbi7_s8 hR hrip hV $$ Hc Hp
    iintro %f1 %⟨hR1, hrip1, hV1, hE1⟩ Hp
    iapply xgbi7_at (s := s) (i := i) hR1 hrip1 hV1 hE1 (by decide) hal hsl (by omega) $$ Hc HR HΦ [Hp Pj Hos HS]
    · unfold xgboF; iframe
    iintro %f2 %hf2 HF
    simp only [Jit.genIntArith, SafeJIT.Sep.Op.ADD, Jit.Op.SUB, Jit.Op.MUL, Jit.Op.DIV, Jit.Op.MOD, Jit.Op.BAND, Jit.Op.BOR, Jit.Op.BXOR, Jit.Op.SHL, Jit.Op.SHR, Jit.ALU, Jit.SHIFT_CL, Jit.ALU_ADD, Jit.ALU_SUB, Jit.ALU_AND, Jit.ALU_OR, Jit.ALU_XOR, Jit.SH_SHL, Jit.SH_SAR, Jit.RAX, Jit.RCX, Jit.CC_O, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceShiftLeft, Nat.reduceOr, Jit.jexec_bind, Jit.jexec_emit]
    iapply K $$ %f2 %hf2
    unfold xgboF; iexact HF
  · iapply xgbi7_s9 hR hrip hV $$ Hc Hp
    iintro %f1 %⟨hR1, hrip1, hV1, hE1⟩ Hp
    iapply xgbi7_at (s := s) (i := i) hR1 hrip1 hV1 hE1 (by decide) hal hsl (by omega) $$ Hc HR HΦ [Hp Pj Hos HS]
    · unfold xgboF; iframe
    iintro %f2 %hf2 HF
    simp only [Jit.genIntArith, SafeJIT.Sep.Op.ADD, Jit.Op.SUB, Jit.Op.MUL, Jit.Op.DIV, Jit.Op.MOD, Jit.Op.BAND, Jit.Op.BOR, Jit.Op.BXOR, Jit.Op.SHL, Jit.Op.SHR, Jit.ALU, Jit.SHIFT_CL, Jit.ALU_ADD, Jit.ALU_SUB, Jit.ALU_AND, Jit.ALU_OR, Jit.ALU_XOR, Jit.SH_SHL, Jit.SH_SAR, Jit.RAX, Jit.RCX, Jit.CC_O, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceShiftLeft, Nat.reduceOr, Jit.jexec_bind, Jit.jexec_emit]
    iapply K $$ %f2 %hf2
    unfold xgboF; iexact HF

end SafeJIT.X86.Sep
