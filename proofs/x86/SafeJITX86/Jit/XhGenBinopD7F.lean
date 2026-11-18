/-
`gen_binop`, `S_DOUBLE` compare branch: the tails after the `MOVZX8` emit (from the `r13`
branches at `0x40af4e` / `0x40b085`), fused and unfused.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopD7E
import SafeJITX86.Jit.XhGenBinopF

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
/-- The fused tail from `0x40af5a`: `TEST` emit, the condition, the tail call of `jump_to_pc_if`. -/
theorem xgbd7_ft [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds xh_jump_to_pc_if_spec.Stmt]
    {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp ra j p pmp : Addr} {dq dq' : DFrac} {pm' : Perm}
    {os : OS} {i : Jit.JIn} {s : Jit.JS} {V : Vector (BitVec 64) 16} {o t : Nat} {ng : Prop} [Decidable ng]
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40af5a#64) (hV : xgbd7V V f)
    (h13 : V[13]!.setWidth 32 = BitVec.ofNat 32 o) (ho : o = 34 ∨ o = 35)
    (h14 : V[14]!.setWidth 32 = BitVec.ofNat 32 t) (hng : V[15]!.setWidth 32 = 0x18#32 ↔ ng)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true)
    (ht : t < s.pcMap.length) (ht' : t < 2 ^ 31)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 1034 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp
        (Jit.jexec (Jit.jumpToPcIf (some (if (o = 35) ≠ ng then 5 else 4)) t) i
          { s with buf := s.buf ++ Jit.emitB 0 0 0x85 0 false 0 0 }).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have L := xp_emitB_len 0 0 0x85 0 false 0 0
  iintro #Hc #HR #HΦ HF Fr K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_sfu hR hrip hV $$ Hc Hp
  iintro %f1 %⟨hR1, hrip1, hV1, hE1⟩ Hp
  iapply xgbd7_ec (s := s) (l := []) (va := 0#64) (vd := 0#64) (rm := 0) (by simp [xgboES]) hR1 hrip1
    (Or.inl rfl) hal hsl hV1 hE1 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    $$ Hc HR HΦ [Hp Pj Hos HS]
  · unfold xgboF; iframe
  iintro %f2 %⟨hR2, hrip2, hV2⟩ HF
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  iapply xgbd7_fb (o := o) (t := t) (ng := ng) hR2 (by rw [hrip2]; rfl) hV2 h13 ho h14 hng $$ Hc Hp
  iintro %f3 %⟨hcfg3, hrip3, h43, r73, r63, r23⟩ Hp
  iapply xgbo_jt (c := if (o = 35) ≠ ng then 5 else 4) (t := t) (i := i)
    (s := { s with buf := s.buf ++ Jit.emitB 0 0 0x85 0 false 0 0 }) hcfg3 hrip3 h43 r73 r63 r23 hal hsl hpr'
    (by split <;> omega) ht ht' hF (by simp only [List.length_append]; omega) $$ Hc HR HΦ [Hp Pj Hos HS] Fr K
  unfold xgboF; iframe

set_option maxHeartbeats 8000000 in
/-- The fused tail from the `r13` branches (`0x40af4e` or `0x40b085`) with `r13 = o`. -/
theorem xgbd7_tfu [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds xh_jump_to_pc_if_spec.Stmt]
    {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp ra j p pmp : Addr} {dq dq' : DFrac} {pm' : Perm}
    {os : OS} {i : Jit.JIn} {s : Jit.JS} {V : Vector (BitVec 64) 16} {va vd : BitVec 64} {o t : Nat}
    {ng : Prop} [Decidable ng]
    (hR : xgboR sp j 2 f) (hrip : f .RIP = 0x40af4e#64 ∨ f .RIP = 0x40b085#64) (hV : xgbd7V V f)
    (h13 : V[13]!.setWidth 32 = BitVec.ofNat 32 o) (ho : o = 34 ∨ o = 35)
    (h14 : V[14]!.setWidth 32 = BitVec.ofNat 32 t) (hng : V[15]!.setWidth 32 = 0x18#32 ↔ ng)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true)
    (ht : t < s.pcMap.length) (ht' : t < 2 ^ 31)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 1034 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [va, vd] s -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp
        (Jit.jexec (Jit.jumpToPcIf (some (if (o = 35) ≠ ng then 5 else 4)) t) i
          { s with buf := s.buf ++ Jit.emitB 0 0 0x85 0 false 0 0 }).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hne : ¬ V[13]!.setWidth 32 = 0xffffffff#32 := by
    rw [h13]; rcases ho with rfl | rfl <;> decide
  iintro #Hc #HR #HΦ HF Fr K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  rcases hrip with hrip | hrip
  · iapply xgbd7_p1 hR hrip hV $$ Hc Hp
    iintro %f1 %⟨hR1, hrip1, hV1⟩ Hp
    rw [if_neg hne] at hrip1
    iapply xgbd7_ft hR1 hrip1 hV1 h13 ho h14 hng hal hsl hpr' ht ht' hF hl $$ Hc HR HΦ [Hp Pj Hos HS] Fr K
    unfold xgboF; iframe
  · iapply xgbd7_p2 hR hrip hV $$ Hc Hp
    iintro %f1 %⟨hR1, hrip1, hV1, -⟩ Hp
    rw [if_neg hne] at hrip1
    iapply xgbd7_ft hR1 hrip1 hV1 h13 ho h14 hng hal hsl hpr' ht ht' hF hl $$ Hc HR HΦ [Hp Pj Hos HS] Fr K
    unfold xgboF; iframe

set_option maxHeartbeats 8000000 in
/-- The unfused tail from the `r13` branches (`0x40af4e` only if not negated, or `0x40b085`). -/
theorem xgbd7_tun [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.aluI8_os_spec.Stmt]
    {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp ra j p pmp : Addr} {dq dq' : DFrac} {pm' : Perm}
    {os : OS} {s : Jit.JS} {V : Vector (BitVec 64) 16} {va vd : BitVec 64} {nl k : Nat}
    {ng : Prop} [Decidable ng]
    (hR : xgboR sp j 2 f) (hrip : (f .RIP = 0x40af4e#64 ∧ ¬ ng) ∨ f .RIP = 0x40b085#64) (hV : xgbd7V V f)
    (h13 : V[13]!.setWidth 32 = 0xffffffff#32) (hng : V[15]!.setWidth 32 = 0x18#32 ↔ ng)
    (h12 : V[12]!.setWidth 32 = BitVec.ofNat 32 k) (hnl : nl + k < 2 ^ 20) (hk : k < s.stype.length)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗ xgboF sp j p pmp dq os [va, vd] s -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp
        { s with buf := s.buf ++ ((if ng then aluI8B 6 0 0 1 else []) ++ Jit.emitB 0 1 9 15 false 0 0 ++
                   xgboStB nl k),
                 stype := s.stype.set k 3, ssrc := s.ssrc.set k (-1) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have La : (aluI8B 6 0 0 1).length ≤ 11 := by
    have := xp_emitB_len 0 0 0x83 6 false 0 0
    simp only [aluI8B, List.length_append, List.length_singleton]; omega
  iintro #Hc #HR #HΦ #Pnl HF Fr K
  unfold xgboF
  icases HF with ⟨Hp, Pj, Hos, HS⟩
  rcases hrip with ⟨hrip, hn⟩ | hrip
  · iapply xgbd7_p1 hR hrip hV $$ Hc Hp
    iintro %f1 %⟨hR1, hrip1, hV1⟩ Hp
    rw [if_pos h13] at hrip1
    rw [if_neg hn, List.nil_append, ← List.append_assoc]
    iapply xgbd7_ut hR1 hrip1 hV1 h12 hnl hk hal hsl hpr' (by omega) $$ Hc HR HΦ Pnl [Hp Pj Hos HS] Fr K
    unfold xgboF; iframe
  · iapply xgbd7_p2 hR hrip hV $$ Hc Hp
    iintro %f1 %⟨hR1, hrip1, hV1, hA⟩ Hp
    rw [if_pos h13] at hrip1
    by_cases hn : ng
    · rw [if_pos (hng.2 hn)] at hrip1
      obtain ⟨a7, a6, a2, a1, a8⟩ := hA hrip1
      rw [if_pos hn, show ∀ x y z : List Byte, s.buf ++ (x ++ y ++ z) = (s.buf ++ x ++ y) ++ z by
        intro x y z; simp only [List.append_assoc]]
      iapply xgbd7_al (s := s) hR1 hrip1 hV1 a7 a6 a2 a1 a8 hal hsl (by omega) $$ Hc HR HΦ [Hp Pj Hos HS]
      · unfold xgboF; iframe
      iintro %f2 %⟨hR2, hrip2, hV2⟩ HF
      iapply xgbd7_ut (s := { s with buf := s.buf ++ aluI8B 6 0 0 1 }) hR2 hrip2 hV2 h12 hnl hk hal hsl hpr'
        (by simp only [List.length_append]; omega) $$ Hc HR HΦ Pnl HF Fr K
    · rw [if_neg (fun h => hn (hng.1 h))] at hrip1
      rw [if_neg hn, List.nil_append, ← List.append_assoc]
      iapply xgbd7_ut hR1 hrip1 hV1 h12 hnl hk hal hsl hpr' (by omega) $$ Hc HR HΦ Pnl [Hp Pj Hos HS] Fr K
      unfold xgboF; iframe

end SafeJIT.X86.Sep
