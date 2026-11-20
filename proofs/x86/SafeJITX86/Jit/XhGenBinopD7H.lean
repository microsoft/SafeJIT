/-
`gen_binop`, `S_DOUBLE` compare branch: the tails after the `MOVZX8` emit (from the `r13`
branches at `0x40e44e` / `0x40e585`), fused and unfused.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopD7G

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std


variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

theorem xgbd7_cmpB_len (op : Nat) : (xgbdCmpB op).length ≤ 40 := by
  have L1 := xp_emitB_len 0x66 0 0xf2e 1 false 0 0
  have L2 := xp_emitB_len 0x66 0 0xf2e 0 false 1 0
  have L3 := xp_emitB_len 0 0 0xf97 0 false 0 0
  have L4 := xp_emitB_len 0 0 0xf93 0 false 0 0
  have L5 := xp_emitB_len 0 0 0xf94 0 false 0 0
  have L6 := xp_emitB_len 0 0 0xf9b 0 false 1 0
  have L7 := xp_emitB_len 0 0 0x21 1 false 0 0
  unfold xgbdCmpB; repeat' split
  all_goals simp only [List.length_append]; omega

/-- From the class entry to the `r13` branch after the compare and `MOVZX8` emits. -/
theorem xgbd7_pre [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] {f : Regs} {pm : Perm} {sp j p pmp : Addr}
    {dq : DFrac} {os : OS} {s : Jit.JS} {V : Vector (BitVec 64) 16} {op : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = xgbd7D op) (hV : xgbd7V V f)
    (h15 : V[15]! = (BitVec.ofNat 32 op &&& 0xfffffffd#32).setWidth 64)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 2 f' ∧ ((f' .RIP = 0x40e44e#64 ∧ ¬ xgbdNeg op) ∨ f' .RIP = 0x40e585#64) ∧
          xgbd7V V f'⌝ -∗
        xgboF sp j p pmp dq os [0#64, 0#64] { s with buf := s.buf ++ (xgbdCmpB op ++ Jit.emitB 0 0 0xfb6 0 false 0 0) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ HF K
  by_cases h21 : op = 21
  · subst h21
    iapply xgbd7_c21 hR (by rw [hrip]; rfl) hV (by rw [h15]; rfl) hal hsl hl $$ Hc HR HΦ HF
    iintro %f' %⟨a, b, c⟩ HF
    iapply K $$ %f' %⟨a, Or.inl ⟨b, by decide⟩, c⟩ HF
  by_cases h19 : op = 19
  · subst h19
    iapply xgbd7_c19 hR (by rw [hrip]; rfl) hV hal hsl hl $$ Hc HR HΦ HF
    iintro %f' %⟨a, b, c⟩ HF
    iapply K $$ %f' %⟨a, Or.inl ⟨b, by decide⟩, c⟩ HF
  by_cases h20 : op = 20
  · subst h20
    iapply xgbd7_c20 hR (by rw [hrip]; rfl) hV hal hsl hl $$ Hc HR HΦ HF
    iintro %f' %⟨a, b, c⟩ HF
    iapply K $$ %f' %⟨a, Or.inl ⟨b, by decide⟩, c⟩ HF
  by_cases h22 : op = 22
  · subst h22
    iapply xgbd7_c22 hR (by rw [hrip]; rfl) hV hal hsl hl $$ Hc HR HΦ HF
    iintro %f' %⟨a, b, c⟩ HF
    iapply K $$ %f' %⟨a, Or.inl ⟨b, by decide⟩, c⟩ HF
  iapply xgbd7_ceq hR (by rw [hrip]; simp [xgbd7D, h19, h20, h21, h22]) hV h19 h20 h21 h22 hal hsl hl
    $$ Hc HR HΦ HF
  iintro %f' %⟨a, b, c⟩ HF
  iapply K $$ %f' %⟨a, Or.inr b, c⟩ HF

variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.aluI8_os_spec.Stmt]
  [SafeJIT.Holds xh_jump_to_pc_if_spec.Stmt]

set_option maxHeartbeats 4000000 in
spec_holds xgbd_cmp_spec := by
  have hr : 12 ≤ op ∧ op ≤ 26 := by
    simp [Jit.isBinop, SafeJIT.Sep.Op.ADD, SafeJIT.Sep.Op.SNE] at hop; omega
  have Lc := xgbd7_cmpB_len op
  have LM := xp_emitB_len 0 0 0xfb6 0 false 0 0
  iintro #Hc #HR #HΦ #Pnl HF Fr K
  iapply xgbd7_dp hR hrip h5 hr.1 hr.2 $$ Hc
  iintro %f1 %⟨hR1, hrip1, hfr, h151⟩
  have hV : xgbd7V (f1 .GPR) f1 := fun _ _ => rfl
  have hng : (f1 .GPR)[15]!.setWidth 32 = 0x18#32 ↔ xgbdNeg op := by
    rw [h151]
    have : op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  iapply xgbd7_pre (s := s2) hR1 hrip1 hV h151 hal hsl (by omega) $$ Hc HR HΦ HF
  iintro %f2 %⟨hR2, hrip2, hV2⟩ HF
  obtain ⟨S, hS⟩ : ∃ S : Jit.JS, S = { s2 with buf := s2.buf ++ (xgbdCmpB op ++ Jit.emitB 0 0 0xfb6 0 false 0 0) } :=
    ⟨_, rfl⟩
  rw [← hS]
  have hSb : S.buf.length ≤ s2.buf.length + 50 := by subst hS; simp only [List.length_append]; omega
  cases br with
  | none =>
    have e : xgbdCmpPost i op d none s2 =
        { S with buf := S.buf ++ ((if xgbdNeg op then aluI8B 6 0 0 1 else []) ++ Jit.emitB 0 1 9 15 false 0 0 ++
                   xgboStB i.fc.nlocals (d - 2)),
                 stype := S.stype.set (d - 2) 3, ssrc := S.ssrc.set (d - 2) (-1) } := by
      subst hS; simp [xgbdCmpPost, xgbdUnB, List.append_assoc]
    rw [e]
    iapply xgbd7_tun (s := S) (nl := i.fc.nlocals) (k := d - 2) hR2
      (by rcases hrip2 with h | h; · exact Or.inl h
          · exact Or.inr h) hV2
      (by rw [hfr 13 (by decide)]; exact h13) hng (by rw [hfr 12 (by decide)]; exact h12) (by omega)
      (by subst hS; show d - 2 < s2.stype.length; omega) hal hsl hpr' (by omega) $$ Hc HR HΦ Pnl HF Fr K
  | some ot =>
    obtain ⟨o, t⟩ := ot
    obtain ⟨-, ho, ht, ht'⟩ := hbr o t rfl
    have e : xgbdCmpPost i op d (some (o, t)) s2 =
        (Jit.jexec (Jit.jumpToPcIf (some (if (o = 35) ≠ xgbdNeg op then 5 else 4)) t) i
          { S with buf := S.buf ++ Jit.emitB 0 0 0x85 0 false 0 0 }).2 := by
      subst hS; unfold xgbdCmpPost; simp only [xgbdTestB, List.append_assoc]
    rw [e]
    iapply xgbd7_tfu (s := S) hR2
      (by rcases hrip2 with h | h; · exact Or.inl h.1
          · exact Or.inr h) hV2
      (by rw [hfr 13 (by decide)]; exact h13.1) ho (by rw [hfr 14 (by decide)]; exact h13.2) hng hal hsl hpr'
      (by subst hS; exact ht) ht' (by subst hS; exact hF) (by omega) $$ Hc HR HΦ HF Fr K

end SafeJIT.X86.Sep
