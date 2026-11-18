/-
`gen_binop`, integer path (`0x40a610`): the two guarded operand loads, then the compare ops
(`xgbi_cmp_spec`) or the arithmetic ops (`xgbi_ar_spec`); proves `xgbo_int_spec`.
-/
import SafeJITX86.Jit.XhGenBinop
import SafeJITX86.Jit.XhGenBinopIH
import SafeJITX86.Jit.XhGenBinopI3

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds xh_guard_int_spec.Stmt]
variable [SafeJIT.Holds xgbi_cmp_spec.Stmt] [SafeJIT.Holds xgbi_ar_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds xgbo_int_spec := by
  have L1 := xp_emitB_len 0 1 0x8b 0 true 3 (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int)
  have L2 := xp_emitB_len 0 1 0x8b 1 true 3 (((i.fc.nlocals + (d - 1)) * 8 : Nat) : Int)
  obtain ⟨s1, hs1⟩ : ∃ s1 : Jit.JS, s1 = { s with buf := s.buf ++ Jit.emitB 0 1 0x8b 0 true 3 (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int) ++ Jit.emitB 0 1 0x8b 1 true 3 (((i.fc.nlocals + (d - 1)) * 8 : Nat) : Int) } := ⟨_, rfl⟩
  have hq1 : s1.stype.length = s.stype.length ∧ s1.pcMap = s.pcMap ∧ s1.fix = s.fix := by
    subst hs1; exact ⟨rfl, rfl, rfl⟩
  have hb1 : s1.buf.length ≤ s.buf.length + 20 := by
    subst hs1; simp only [List.length_append]; omega
  have q2 := Jit.xgbi15_gi_q 0 ((d - 2 : Nat) : Int) i s1
  have hb2 := Jit.xgbi15_gi_len 0 ((d - 2 : Nat) : Int) i s1
  have q3 := Jit.xgbi15_gi_q 1 ((d - 1 : Nat) : Int) i (Jit.jexec (Jit.guardInt 0 ((d - 2 : Nat) : Int)) i s1).2
  have hb3 := Jit.xgbi15_gi_len 1 ((d - 1 : Nat) : Int) i (Jit.jexec (Jit.guardInt 0 ((d - 2 : Nat) : Int)) i s1).2
  generalize hs2 : (Jit.jexec (Jit.guardInt 0 ((d - 2 : Nat) : Int)) i s1).2 = s2 at q2 hb2 q3 hb3
  generalize hs3 : (Jit.jexec (Jit.guardInt 1 ((d - 1 : Nat) : Int)) i s2).2 = s3 at q3 hb3
  obtain ⟨q2a, q2b, q2c⟩ := q2
  obtain ⟨q3a, q3b, q3c⟩ := q3
  have hds3 : d ≤ s3.stype.length := by omega
  iintro #Hc #HR #HΦ #Pnl HF Fr K
  rw [xgbi_jexec hst, xgbi15_jld hd]
  iapply xgbi15_la (nl := i.fc.nlocals) (k := d - 2) hR hrip h8 h12 (by omega) hal hsl $$ Hc Pnl HF
  iintro %f1 %w1 %⟨hR1, hrip1, hc1, r7, r6, r2, r1, r8, r9, hw⟩ HF
  iapply xgbo_ec (l := []) (pfx := 0) (w := 1) (opc := 0x8b) (reg := 0) (mem := true) (rm := 3)
    (disp := (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int)) (by simp [xgboES]) hR1 hrip1 (Or.inl rfl) hal hsl
    r7 r6 r2 r1 r8 r9 rfl (by rw [BitVec.ofInt_natCast]; exact hw) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega) $$ Hc HR HΦ HF
  iintro %f2 %⟨hR2, hrip2, hc2⟩ HF
  iapply xgbi15_lb (nl := i.fc.nlocals) (k := d - 1) hR2 (by rw [hrip2]; rfl)
    (by rw [hc2 15 (by decide), hc1 15 (by decide)]; exact h15) (by omega) hal hsl $$ Hc Pnl HF
  iintro %f3 %w2 %⟨hR3, hrip3, hc3, r7, r6, r2, r1, r8, r9, hw⟩ HF
  iapply xgbo_ec (l := [3#64, w1]) (pfx := 0) (w := 1) (opc := 0x8b) (reg := 1) (mem := true) (rm := 3)
    (disp := (((i.fc.nlocals + (d - 1)) * 8 : Nat) : Int)) (by simp [xgboES]) hR3 hrip3 (Or.inr rfl) hal hsl
    r7 r6 r2 r1 r8 r9 rfl (by rw [BitVec.ofInt_natCast]; exact hw) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (by simp only [List.length_append] at *; omega)
    $$ Hc HR HΦ HF
  iintro %f4 %⟨hR4, hrip4, hc4⟩ HF
  have hc : ∀ k ∈ calleeSaved, (f4 .GPR)[k]! = (f .GPR)[k]! := fun k hk => by
    rw [hc4 k hk, hc3 k hk, hc2 k hk, hc1 k hk]
  subst hs1
  iapply xgbi15_gi (s := { s with buf := s.buf ++ Jit.emitB 0 1 0x8b 0 true 3 (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int) ++ Jit.emitB 0 1 0x8b 1 true 3 (((i.fc.nlocals + (d - 1)) * 8 : Nat) : Int) }) (k1 := d - 2) (k2 := d - 1) hR4 (by rw [hrip4]; rfl)
    (by rw [hc 12 (by decide)]; exact h12) (by rw [hc 15 (by decide)]; exact h15) (by omega)
    (by rw [hs2]; omega) (by omega) (by rw [hs2]; omega) hal hsl $$ Hc HR HΦ HF
  iintro %f5 %⟨hR5, hrip5, hc5⟩ HF
  rw [hs2, hs3]
  have hk : ∀ k ∈ calleeSaved, (f5 .GPR)[k]! = (f .GPR)[k]! := fun k hk => by rw [hc5 k hk, hc k hk]
  by_cases hcmp : Jit.isCompare op = true
  · rw [if_pos hcmp]
    iapply xgbi_cmp_spec (i := i) (s := s3) (op := op) (d := d) (br := br) hR5 hrip5
      (by rw [hk 5 (by decide)]; exact h5) (by rw [hk 12 (by decide)]; exact h12)
      (by rw [hk 15 (by decide)]; exact h15)
      (by
        rcases br with _ | ⟨o, t⟩
        · rw [hk 13 (by decide)]; exact h13
        · rw [hk 13 (by decide), hk 14 (by decide)]; exact h13)
      hcmp hd hds3 hnl
      (fun o t hb => by
        obtain ⟨-, h1, h2, h3⟩ := hbr o t hb
        exact ⟨h1, by rw [q3b, q2b, hq1.2.1]; exact h2, h3⟩)
      hal hsl hpr' (by rw [q3c, q2c, hq1.2.2]; exact hF) (by omega) $$ Hc HR HΦ Pnl HF Fr K
  · rw [if_neg hcmp]
    iapply xgbi_ar_spec (i := i) (s := s3) (op := op) (d := d) hR5 hrip5
      (by rw [hk 5 (by decide)]; exact h5) (by rw [hk 12 (by decide)]; exact h12)
      hop (by simpa using hcmp) hd hds3 hnl hal hsl hpr' (by omega) $$ Hc HR HΦ Pnl HF Fr K

end main

end SafeJIT.X86.Sep
