/-
`gen_binop`, `S_DOUBLE` compare branch: the tails after the `MOVZX8` emit (from the `r13`
branches at `0x40e44e` / `0x40e585`), fused and unfused.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopD7B
import SafeJITX86.Jit.XhGenBinopD7C
import SafeJITX86.Jit.XhGenBinopD7F

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std


variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}


set_option maxHeartbeats 8000000 in
theorem xgbd7_c21 [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] {f : Regs} {pm : Perm} {sp j p pmp : Addr}
    {dq : DFrac} {os : OS} {s : Jit.JS} {V : Vector (BitVec 64) 16} 
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e3f0#64) (hV : xgbd7V V f) (h15 : V[15]! = 0x15#64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40e44e#64 ∧ xgbd7V V f'⌝ -∗
        xgboF sp j p pmp dq os [0#64, 0#64] { s with buf := s.buf ++ (xgbdCmpB 21 ++ Jit.emitB 0 0 0xfb6 0 false 0 0) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have L0 := xp_emitB_len 0x66 0 0xf2e 0 false 1 0
  have L1 := xp_emitB_len 0 0 0xf97 0 false 0 0
  have L2 := xp_emitB_len 0 0 0xfb6 0 false 0 0
  iintro #Hc #HR #HΦ HF K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_s21a hR hrip hV h15 $$ Hc Hp
  iintro %f0a %⟨hRf0a, hripf0a, hVf0a, hEf0a⟩ Hp
  iapply xgbd7_ec (s := s) (l := []) (va := 1#64) (vd := 0#64) (rm := 1) (by simp [xgboES]) hRf0a hripf0a
    (Or.inl rfl) hal hsl hVf0a hEf0a rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f0b %⟨hR0b, hrip0b, hV0b⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_s21b hR0b (by rw [hrip0b]; rfl) hV0b $$ Hc Hp
  iintro %f1a %⟨hRf1a, hripf1a, hVf1a, hEf1a⟩ Hp
  iapply xgbd7_ec (s := { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 }) (l := [1#64, 0#64]) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hRf1a hripf1a
    (Or.inr rfl) hal hsl hVf1a hEf1a rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f1b %⟨hR1b, hrip1b, hV1b⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_add hR1b (Or.inl (by rw [hrip1b]; rfl)) hV1b $$ Hc Hp
  iintro %g1 %⟨hRg1, hripg1, hVg1⟩ Hp
  iapply xgbd7_mz hRg1 hripg1 hVg1 $$ Hc Hp
  iintro %g2 %⟨hRfg2, hripfg2, hVfg2, hEfg2⟩ Hp
  iapply xgbd7_ec (s := { { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 } with buf := ({ s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 }).buf ++ Jit.emitB 0 0 0xf97 0 false 0 0 }) (l := []) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hRfg2 hripfg2
    (Or.inl rfl) hal hsl hVfg2 hEfg2 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %g3 %⟨hRg3, hripg3, hVg3⟩ HF
  iapply K $$ %g3 %⟨hRg3, by rw [hripg3]; rfl, hVg3⟩
  simp only [xgbdCmpB, List.append_assoc, ↓reduceIte, Nat.reduceEqDiff]
  unfold xgboF
  iexact HF


set_option maxHeartbeats 8000000 in
theorem xgbd7_c19 [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] {f : Regs} {pm : Perm} {sp j p pmp : Addr}
    {dq : DFrac} {os : OS} {s : Jit.JS} {V : Vector (BitVec 64) 16} 
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e650#64) (hV : xgbd7V V f)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40e44e#64 ∧ xgbd7V V f'⌝ -∗
        xgboF sp j p pmp dq os [0#64, 0#64] { s with buf := s.buf ++ (xgbdCmpB 19 ++ Jit.emitB 0 0 0xfb6 0 false 0 0) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have L0 := xp_emitB_len 0x66 0 0xf2e 1 false 0 0
  have L1 := xp_emitB_len 0 0 0xf97 0 false 0 0
  have L2 := xp_emitB_len 0 0 0xfb6 0 false 0 0
  iintro #Hc #HR #HΦ HF K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_s19a hR hrip hV $$ Hc Hp
  iintro %f0a %⟨hRf0a, hripf0a, hVf0a, hEf0a⟩ Hp
  iapply xgbd7_ec (s := s) (l := []) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hRf0a hripf0a
    (Or.inl rfl) hal hsl hVf0a hEf0a rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f0b %⟨hR0b, hrip0b, hV0b⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_s19b hR0b (by rw [hrip0b]; rfl) hV0b $$ Hc Hp
  iintro %f1a %⟨hRf1a, hripf1a, hVf1a, hEf1a⟩ Hp
  iapply xgbd7_ec (s := { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 1 false 0 0 }) (l := [0#64, 0#64]) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hRf1a hripf1a
    (Or.inr rfl) hal hsl hVf1a hEf1a rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f1b %⟨hR1b, hrip1b, hV1b⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_add hR1b (Or.inr (by rw [hrip1b]; rfl)) hV1b $$ Hc Hp
  iintro %g1 %⟨hRg1, hripg1, hVg1⟩ Hp
  iapply xgbd7_mz hRg1 hripg1 hVg1 $$ Hc Hp
  iintro %g2 %⟨hRfg2, hripfg2, hVfg2, hEfg2⟩ Hp
  iapply xgbd7_ec (s := { { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 1 false 0 0 } with buf := ({ s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 1 false 0 0 }).buf ++ Jit.emitB 0 0 0xf97 0 false 0 0 }) (l := []) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hRfg2 hripfg2
    (Or.inl rfl) hal hsl hVfg2 hEfg2 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %g3 %⟨hRg3, hripg3, hVg3⟩ HF
  iapply K $$ %g3 %⟨hRg3, by rw [hripg3]; rfl, hVg3⟩
  simp only [xgbdCmpB, List.append_assoc, ↓reduceIte, Nat.reduceEqDiff]
  unfold xgboF
  iexact HF


set_option maxHeartbeats 8000000 in
theorem xgbd7_c20 [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] {f : Regs} {pm : Perm} {sp j p pmp : Addr}
    {dq : DFrac} {os : OS} {s : Jit.JS} {V : Vector (BitVec 64) 16} 
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e4a4#64) (hV : xgbd7V V f)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40e44e#64 ∧ xgbd7V V f'⌝ -∗
        xgboF sp j p pmp dq os [0#64, 0#64] { s with buf := s.buf ++ (xgbdCmpB 20 ++ Jit.emitB 0 0 0xfb6 0 false 0 0) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have L0 := xp_emitB_len 0x66 0 0xf2e 1 false 0 0
  have L1 := xp_emitB_len 0 0 0xf93 0 false 0 0
  have L2 := xp_emitB_len 0 0 0xfb6 0 false 0 0
  iintro #Hc #HR #HΦ HF K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_s20a hR hrip hV $$ Hc Hp
  iintro %f0a %⟨hRf0a, hripf0a, hVf0a, hEf0a⟩ Hp
  iapply xgbd7_ec (s := s) (l := []) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hRf0a hripf0a
    (Or.inl rfl) hal hsl hVf0a hEf0a rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f0b %⟨hR0b, hrip0b, hV0b⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_s20b hR0b (by rw [hrip0b]; rfl) hV0b $$ Hc Hp
  iintro %f1a %⟨hRf1a, hripf1a, hVf1a, hEf1a⟩ Hp
  iapply xgbd7_ec (s := { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 1 false 0 0 }) (l := [0#64, 0#64]) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hRf1a hripf1a
    (Or.inr rfl) hal hsl hVf1a hEf1a rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f1b %⟨hR1b, hrip1b, hV1b⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_add hR1b (Or.inr (by rw [hrip1b]; rfl)) hV1b $$ Hc Hp
  iintro %g1 %⟨hRg1, hripg1, hVg1⟩ Hp
  iapply xgbd7_mz hRg1 hripg1 hVg1 $$ Hc Hp
  iintro %g2 %⟨hRfg2, hripfg2, hVfg2, hEfg2⟩ Hp
  iapply xgbd7_ec (s := { { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 1 false 0 0 } with buf := ({ s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 1 false 0 0 }).buf ++ Jit.emitB 0 0 0xf93 0 false 0 0 }) (l := []) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hRfg2 hripfg2
    (Or.inl rfl) hal hsl hVfg2 hEfg2 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %g3 %⟨hRg3, hripg3, hVg3⟩ HF
  iapply K $$ %g3 %⟨hRg3, by rw [hripg3]; rfl, hVg3⟩
  simp only [xgbdCmpB, List.append_assoc, ↓reduceIte, Nat.reduceEqDiff]
  unfold xgboF
  iexact HF


set_option maxHeartbeats 8000000 in
theorem xgbd7_c22 [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] {f : Regs} {pm : Perm} {sp j p pmp : Addr}
    {dq : DFrac} {os : OS} {s : Jit.JS} {V : Vector (BitVec 64) 16} 
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e639#64) (hV : xgbd7V V f)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40e44e#64 ∧ xgbd7V V f'⌝ -∗
        xgboF sp j p pmp dq os [0#64, 0#64] { s with buf := s.buf ++ (xgbdCmpB 22 ++ Jit.emitB 0 0 0xfb6 0 false 0 0) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have L0 := xp_emitB_len 0x66 0 0xf2e 0 false 1 0
  have L1 := xp_emitB_len 0 0 0xf93 0 false 0 0
  have L2 := xp_emitB_len 0 0 0xfb6 0 false 0 0
  iintro #Hc #HR #HΦ HF K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_s22a hR hrip hV $$ Hc Hp
  iintro %f0a %⟨hRf0a, hripf0a, hVf0a, hEf0a⟩ Hp
  iapply xgbd7_ec (s := s) (l := []) (va := 1#64) (vd := 0#64) (rm := 1) (by simp [xgboES]) hRf0a hripf0a
    (Or.inl rfl) hal hsl hVf0a hEf0a rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f0b %⟨hR0b, hrip0b, hV0b⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_s20b hR0b (by rw [hrip0b]; rfl) hV0b $$ Hc Hp
  iintro %f1a %⟨hRf1a, hripf1a, hVf1a, hEf1a⟩ Hp
  iapply xgbd7_ec (s := { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 }) (l := [1#64, 0#64]) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hRf1a hripf1a
    (Or.inr rfl) hal hsl hVf1a hEf1a rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f1b %⟨hR1b, hrip1b, hV1b⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_add hR1b (Or.inr (by rw [hrip1b]; rfl)) hV1b $$ Hc Hp
  iintro %g1 %⟨hRg1, hripg1, hVg1⟩ Hp
  iapply xgbd7_mz hRg1 hripg1 hVg1 $$ Hc Hp
  iintro %g2 %⟨hRfg2, hripfg2, hVfg2, hEfg2⟩ Hp
  iapply xgbd7_ec (s := { { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 } with buf := ({ s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 }).buf ++ Jit.emitB 0 0 0xf93 0 false 0 0 }) (l := []) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hRfg2 hripfg2
    (Or.inl rfl) hal hsl hVfg2 hEfg2 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %g3 %⟨hRg3, hripg3, hVg3⟩ HF
  iapply K $$ %g3 %⟨hRg3, by rw [hripg3]; rfl, hVg3⟩
  simp only [xgbdCmpB, List.append_assoc, ↓reduceIte, Nat.reduceEqDiff]
  unfold xgboF
  iexact HF


set_option maxHeartbeats 8000000 in
theorem xgbd7_ceq [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] {f : Regs} {pm : Perm} {sp j p pmp : Addr}
    {dq : DFrac} {os : OS} {s : Jit.JS} {V : Vector (BitVec 64) 16} {op : Nat} 
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40e4f0#64) (hV : xgbd7V V f) (h19 : op ≠ 19) (h20 : op ≠ 20) (h21 : op ≠ 21) (h22 : op ≠ 22)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ f' .RIP = 0x40e585#64 ∧ xgbd7V V f'⌝ -∗
        xgboF sp j p pmp dq os [0#64, 0#64] { s with buf := s.buf ++ (xgbdCmpB op ++ Jit.emitB 0 0 0xfb6 0 false 0 0) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have L0 := xp_emitB_len 0x66 0 0xf2e 0 false 1 0
  have L1 := xp_emitB_len 0 0 0xf94 0 false 0 0
  have L2 := xp_emitB_len 0 0 0xf9b 0 false 1 0
  have L3 := xp_emitB_len 0 0 0x21 1 false 0 0
  have L4 := xp_emitB_len 0 0 0xfb6 0 false 0 0
  iintro #Hc #HR #HΦ HF K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_seqa hR hrip hV $$ Hc Hp
  iintro %f0a %⟨hRf0a, hripf0a, hVf0a, hEf0a⟩ Hp
  iapply xgbd7_ec (s := s) (l := []) (va := 1#64) (vd := 0#64) (rm := 1) (by simp [xgboES]) hRf0a hripf0a
    (Or.inl rfl) hal hsl hVf0a hEf0a rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f0b %⟨hR0b, hrip0b, hV0b⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_seqb hR0b (by rw [hrip0b]; rfl) hV0b $$ Hc Hp
  iintro %f1a %⟨hRf1a, hripf1a, hVf1a, hEf1a⟩ Hp
  iapply xgbd7_ec (s := { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 }) (l := [1#64, 0#64]) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hRf1a hripf1a
    (Or.inr rfl) hal hsl hVf1a hEf1a rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f1b %⟨hR1b, hrip1b, hV1b⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_seqc hR1b (by rw [hrip1b]; rfl) hV1b $$ Hc Hp
  iintro %f2a %⟨hRf2a, hripf2a, hVf2a, hEf2a⟩ Hp
  iapply xgbd7_ec (s := { { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 } with buf := ({ s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 }).buf ++ Jit.emitB 0 0 0xf94 0 false 0 0 }) (l := []) (va := 1#64) (vd := 0#64) (rm := 1) (by simp [xgboES]) hRf2a hripf2a
    (Or.inl rfl) hal hsl hVf2a hEf2a rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f2b %⟨hR2b, hrip2b, hV2b⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_seqd hR2b (by rw [hrip2b]; rfl) hV2b $$ Hc Hp
  iintro %f3a %⟨hRf3a, hripf3a, hVf3a, hEf3a⟩ Hp
  iapply xgbd7_ec (s := { { { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 } with buf := ({ s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 }).buf ++ Jit.emitB 0 0 0xf94 0 false 0 0 } with buf := ({ { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 } with buf := ({ s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 }).buf ++ Jit.emitB 0 0 0xf94 0 false 0 0 }).buf ++ Jit.emitB 0 0 0xf9b 0 false 1 0 }) (l := [1#64, 0#64]) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hRf3a hripf3a
    (Or.inr rfl) hal hsl hVf3a hEf3a rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f3b %⟨hR3b, hrip3b, hV3b⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_seqe hR3b (by rw [hrip3b]; rfl) hV3b $$ Hc Hp
  iintro %f4a %⟨hRf4a, hripf4a, hVf4a, hEf4a⟩ Hp
  iapply xgbd7_ec (s := { { { { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 } with buf := ({ s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 }).buf ++ Jit.emitB 0 0 0xf94 0 false 0 0 } with buf := ({ { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 } with buf := ({ s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 }).buf ++ Jit.emitB 0 0 0xf94 0 false 0 0 }).buf ++ Jit.emitB 0 0 0xf9b 0 false 1 0 } with buf := ({ { { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 } with buf := ({ s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 }).buf ++ Jit.emitB 0 0 0xf94 0 false 0 0 } with buf := ({ { s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 } with buf := ({ s with buf := (s).buf ++ Jit.emitB 0x66 0 0xf2e 0 false 1 0 }).buf ++ Jit.emitB 0 0 0xf94 0 false 0 0 }).buf ++ Jit.emitB 0 0 0xf9b 0 false 1 0 }).buf ++ Jit.emitB 0 0 0x21 1 false 0 0 }) (l := []) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hRf4a hripf4a
    (Or.inl rfl) hal hsl hVf4a hEf4a rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by first | omega | (simp only [List.length_append] at *; omega)) $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f4b %⟨hR4b, hrip4b, hV4b⟩ HF
  iapply K $$ %f4b %⟨hR4b, by rw [hrip4b]; rfl, hV4b⟩
  simp only [xgbdCmpB, h19, h20, h21, h22, List.append_assoc, ↓reduceIte, Nat.reduceEqDiff]
  unfold xgboF
  iexact HF


end SafeJIT.X86.Sep
