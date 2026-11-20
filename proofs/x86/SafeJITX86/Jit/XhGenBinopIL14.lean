/-
`gen_binop`, integer path, arithmetic ops (L): `USHR` (`0x40e15e`) and `spec_holds xgbi_arL_spec`.
BAND/BOR/BXOR/SHL/SHR and ADD/SUB are the assumed `xgbi14_lg_spec` / `xgbi14_as_spec` (w7's
`xgbi7_lg` / `xgbi7_as`).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIS
import SafeJITX86.Jit.XhGenBinopIL14a

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xgbi14_jx (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.genIntArith 18) i s).2 = (Jit.jexec (Jit.deoptIf (some 8)) i
      { { s with buf := s.buf ++ Jit.emitB 0 0 0xd3 5 false 0 0 } with
        buf := s.buf ++ Jit.emitB 0 0 0xd3 5 false 0 0 ++ Jit.emitB 0 0 0x85 0 false 0 0 }).2 := by
  simp only [Jit.genIntArith, Sep.Op.ADD, Jit.Op.SUB, Jit.Op.MUL, Jit.Op.DIV, Jit.Op.MOD, Jit.Op.BAND,
    Jit.Op.BOR, Jit.Op.BXOR, Jit.Op.SHL, Jit.Op.SHR, Jit.Op.USHR, Jit.jexec_bind, Jit.SHIFT_CL, Jit.TEST,
    Jit.jexec_emit, Jit.SH_SHR, Jit.CC_S, Jit.RAX, if_neg (show ¬ (18 = 8) by decide),
    if_neg (show ¬ (18 = 9) by decide), if_neg (show ¬ (18 = 10) by decide), if_neg (show ¬ (18 = 11) by decide),
    if_neg (show ¬ (18 = 12) by decide), if_neg (show ¬ (18 = 13) by decide), if_neg (show ¬ (18 = 14) by decide),
    if_neg (show ¬ (18 = 15) by decide), if_neg (show ¬ (18 = 16) by decide), if_neg (show ¬ (18 = 17) by decide),
    if_pos (show 18 = 18 from rfl), if_pos trivial]

section main
variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- BAND, BOR, BXOR, SHL, SHR (w7's `xgbi7_lg`). -/
spec_theorem xgbi14_lg_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm}
    {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS} {op : Nat}
    (hop : 13 ≤ op ∧ op ≤ 17)
    (hR : xgboR sp j 0 f) (hrip : f .RIP = xgbiTgt op)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40dc91#64 ∧ (f' .GPR)[12]! = (f .GPR)[12]!⌝ -∗
        xgboF sp j p pmp dq os [] (Jit.jexec (Jit.genIntArith op) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- ADD, SUB (w7's `xgbi7_as`). -/
spec_theorem xgbi14_as_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm}
    {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS} {op : Nat}
    (hop : op = 8 ∨ op = 9)
    (hR : xgboR sp j 0 f) (hrip : f .RIP = xgbiTgt op)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40dc91#64 ∧ (f' .GPR)[12]! = (f .GPR)[12]!⌝ -∗
        xgboF sp j p pmp dq os [] (Jit.jexec (Jit.genIntArith op) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- USHR: `SHR eax, cl; TEST eax, eax; deopt_if(S)` (`0x40e15e` to the tail `0x40dc91`). -/
theorem xgbi14_ushr {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm}
    {sp j p pmp : Addr} {dq : DFrac} {os : OS} {i : Jit.JIn} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e15e#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40dc91#64 ∧ (f' .GPR)[12]! = (f .GPR)[12]!⌝ -∗
        xgboF sp j p pmp dq os [] (Jit.jexec (Jit.genIntArith 18) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hE1 := xa8_emitB_len 0 0 0xd3 5 false 0 0
  have hE2 := xa8_emitB_len 0 0 0x85 0 false 0 0
  rw [xgbi14_jx]
  unfold xgboF
  iintro #Hc #HR #HΦ ⟨Hp, Pj, Hos, HS⟩ K
  iapply xgbi14_a hR hrip $$ Hc Hp
  iintro %f1 %⟨hR1, hrip1, hk1, r7, r6, r2, r1, r8, r9⟩ Hp
  iapply xgbo_ec (s := s) (l := []) (va := 0#64) (vd := 0#64) (pfx := 0) (w := 0) (opc := 0xd3) (reg := 5)
    (mem := false) (rm := 0) (disp := 0) (by simp [xgboES]) hR1 hrip1 (Or.inl rfl) hal hsl r7 r6 r2 r1 r8 r9
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f2 %⟨hR2, hrip2, hc2⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbi14_b hR2 (by rw [hrip2]; rfl) $$ Hc Hp
  iintro %f3 %⟨hR3, hrip3, hk3, r7, r6, r2, r1, r8, r9⟩ Hp
  iapply xgbo_ec (s := { s with buf := s.buf ++ Jit.emitB 0 0 0xd3 5 false 0 0 }) (l := [0#64, 0#64]) (va := 0#64) (vd := 0#64) (pfx := 0) (w := 0) (opc := 0x85) (reg := 0)
    (mem := false) (rm := 0) (disp := 0) (by simp [xgboES]) hR3 hrip3 (Or.inr rfl) hal hsl r7 r6 r2 r1 r8 r9
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by simp; omega) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f4 %⟨hR4, hrip4, hc4⟩ HF
  iapply xgbi14_c (l := [0#64, 0#64, 0#64, 0#64]) hR4 (by rw [hrip4]; rfl) rfl $$ Hc HF
  iintro %f5 %⟨hR5, hrip5, r5, hc5⟩ HF
  iapply xgbi15_dc (a0 := 0x40e197#64) (ca := 0x40e1bc#64) (c := 8) (e := 0x40dc91#64)
    (by simp [xgbiDA]) hR5 hrip5 r5 hal hsl (by simp; omega) $$ Hc HR HΦ HF
  iintro %f6 %⟨hR6, hrip6, hc6⟩ HF
  unfold xgboF
  iapply K $$ %f6 %⟨hR6, hrip6, ?_⟩ HF
  rw [hc6 12 (by decide), hc5 12 (by decide) (by decide), hc4 12 (by decide), hk3 12 (by decide),
    hc2 12 (by decide), hk1 12 (by decide)]

set_option maxHeartbeats 8000000 in
variable [SafeJIT.Holds xgbi14_lg_spec.Stmt] [SafeJIT.Holds xgbi14_as_spec.Stmt] in
spec_holds xgbi_arL_spec := by
  rcases hop with rfl | rfl | ⟨h1, h2⟩
  · exact xgbi14_as_spec (Or.inl rfl) hR hrip hal hsl hl
  · exact xgbi14_as_spec (Or.inr rfl) hR hrip hal hsl hl
  · by_cases h18 : op = 18
    · subst h18; exact xgbi14_ushr hR hrip hal hsl hl
    · exact xgbi14_lg_spec ⟨h1, by omega⟩ hR hrip hal hsl hl

end main

end SafeJIT.X86.Sep
