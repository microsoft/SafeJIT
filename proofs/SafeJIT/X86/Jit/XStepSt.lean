import SafeJIT.X86.Jit.XStepCode
import SafeJIT.X86.Jit.XSnapKeep

/-!
# The compiler states of a step (x86)

As on RV64 (`SafeJIT.Jit.StepSt`): pure facts about the states `XSt.*` of a step of the main
loop: the pending base and snapshot at the start of the op, the stub's materialization, and the
state of the next step.
-/

set_option mvcgen.warning false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep Std.Do

theorem xln_exec {α} {m : JM α} (h : ⦃fun i s => ⌜XLN i s⌝⦄ m ⦃⇓ _ i s => ⌜XLN i s⌝⦄)
    (i : JIn) (s : JS) (hs : XLN i s) : XLN i (jexec m i s).2 := by
  have := h i s hs
  simp [wp] at this
  exact this

theorem xjPreInsn_pb (pc : Nat) (i : JIn) (s : JS) :
    (xjPreInsn pc i s).pb = if i.tgts.getD pc 0 ≠ 0 then (i.fc.depthAt pc).toNat
      else if i.fc.depthAt pc < (s.pb : Int) then (i.fc.depthAt pc).toNat else s.pb := by
  unfold xjPreInsn; dsimp only
  by_cases ht : i.tgts.getD pc 0 ≠ 0
  · rw [if_pos ht, if_pos ht]; rfl
  · rw [if_neg ht, if_neg ht]; split <;> rfl

theorem xjPreInsn_pk (pc : Nat) (i : JIn) (s : JS) :
    (xjPreInsn pc i s).pkind = s.pkind ∧ (xjPreInsn pc i s).parg = s.parg ∧
    (xjPreInsn pc i s).spk = s.spk ∧ (xjPreInsn pc i s).spa = s.spa := by
  unfold xjPreInsn; dsimp only
  by_cases ht : i.tgts.getD pc 0 ≠ 0
  · rw [if_pos ht]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [if_neg ht]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem xjPreInsn_ty (pc : Nat) (i : JIn) (s : JS) (ht : ¬ i.tgts.getD pc 0 ≠ 0) :
    (xjPreInsn pc i s).stype = s.stype ∧ (xjPreInsn pc i s).ssrc = s.ssrc ∧
    (xjPreInsn pc i s).ltype = s.ltype := by
  unfold xjPreInsn; dsimp only
  rw [if_neg ht]; split <;> exact ⟨rfl, rfl, rfl⟩

theorem XLN.preInsn {pc : Nat} {i : JIn} {s : JS} (h : XLN i s) : XLN i (xjPreInsn pc i s) := by
  obtain ⟨e1, e2, e3, e4⟩ := xjPreInsn_pk pc i s
  unfold XLN; rw [e1, e2, e3, e4]; exact h

theorem xjPreChk_pk (pc : Nat) (i : JIn) (s : JS) :
    XPK (xjPreInsn pc i s) (xjPreChk pc i s) := by
  unfold xjPreChk; split
  · exact xjexec_checkFacts_pk _ _ _
  · exact ⟨rfl, rfl, rfl⟩

theorem XLN.preChk {pc : Nat} {i : JIn} {s : JS} (h : XLN i s) : XLN i (xjPreChk pc i s) := by
  unfold xjPreChk; split
  · exact xln_exec (XLN.checkFacts_spec _) _ _ h.preInsn
  · exact h.preInsn

namespace XSt
variable (i : JIn) (p : Nat × JS)

theorem s0_pk : (s0 i p).pb = (sE i p).pb ∧ (s0 i p).pkind = (sE i p).pkind ∧
    (s0 i p).parg = (sE i p).parg := by
  show (xjPreBody _ _ _).pb = _ ∧ _
  rw [xjPreBody_eq]; exact xjPreChk_pk p.1 i p.2

theorem ln_s0 (h : XLN i p.2) : XLN i (s0 i p) := by
  show XLN i (xjPreBody _ _ _); rw [xjPreBody_eq]; exact h.preChk

theorem ln_sP (h : XLN i p.2) : XLN i (sP i p) := by
  obtain ⟨t1, t2, t3, t4⟩ := ln_s0 i p h
  rw [sP_eq]
  exact ⟨t1, t2, by rw [xjSnapL_length]; exact t3, by rw [xjSnapL_length]; exact t4⟩

theorem ln_S1 (h : XLN i p.2) : XLN i (S1 i p) :=
  xln_exec (XLN.genInsn_spec _ _ _) i _ (ln_sP i p h)

/-- The snapshot of the pending slots and the virtual flag are kept by the op. -/
theorem S1_snap : (S1 i p).virt = (sP i p).virt ∧ (S1 i p).spb = (sP i p).spb ∧
    (S1 i p).spk = (sP i p).spk ∧ (S1 i p).spa = (sP i p).spa := by
  have h := xsk_exec (σ := ⟨0, (sP i p).spb, (sP i p).spk, (sP i p).spa, (sP i p).virt⟩)
    (XSK.genInsn_spec p.1 (i.fc.byte p.1) (i.fc.depthAt p.1)) i (sP i p)
    ⟨Nat.zero_le _, rfl, rfl, rfl, rfl⟩ rfl
  exact ⟨h.2.2.2.2, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Ops that keep the pending base (a conditional jump, or a binop below its operands). -/
theorem S1_pb {b : Nat} (hb : b ≤ (sP i p).pb)
    (h : (isBinop (i.fc.byte p.1) ∧ b ≤ (i.fc.depthAt p.1 - 2).toNat) ∨
      i.fc.byte p.1 = Sep.Op.JMP_IF_FALSE ∨ i.fc.byte p.1 = Sep.Op.JMP_IF_TRUE) :
    b ≤ (S1 i p).pb :=
  (xsk_exec' (σ := ⟨b, (sP i p).spb, (sP i p).spk, (sP i p).spa, (sP i p).virt⟩)
    (XSK.genInsn_specB _ _ _ h) i (sP i p) ⟨hb, rfl, rfl, rfl, rfl⟩).1

/-- A non-virtual op keeps any lower bound of the pending base up to its depth. -/
theorem S1_pb_nv {b : Nat} (hb : b ≤ (sP i p).pb) (hv : (sP i p).virt = false)
    (hd : b ≤ (i.fc.depthAt p.1).toNat) : b ≤ (S1 i p).pb :=
  (xsk_exec (σ := ⟨b, (sP i p).spb, (sP i p).spk, (sP i p).spa, false⟩)
    (P := fun _ => (⟨b, (sP i p).spb, (sP i p).spk, (sP i p).spa, false⟩ : XSnapK).virt = false ∧
      (⟨b, (sP i p).spb, (sP i p).spk, (sP i p).spa, false⟩ : XSnapK).b ≤ (i.fc.depthAt p.1).toNat)
    (XSKN.genInsn_spec _ _ _) i (sP i p) ⟨hb, rfl, rfl, rfl, hv⟩ ⟨rfl, hd⟩).1

theorem S2_pb : (S2 i p).pb = if (S1 i p).virt = false then INT_MAX else (S1 i p).pb := by
  rw [S2_eq]; cases (S1 i p).virt <;> rfl

theorem S3_pb :
    (S3 i p).pb = if cnd i p then
      (if ((S2 i p).pb : Int) < i.fc.depthAt (nx i p) then (i.fc.depthAt (nx i p)).toNat else (S2 i p).pb)
      else (S2 i p).pb := by
  rw [S3_eq' i p]; split <;> rfl

theorem S3_ty :
    (S3 i p).pkind = (S1 i p).pkind ∧ (S3 i p).parg = (S1 i p).parg ∧ (S3 i p).stype = (S1 i p).stype ∧
    (S3 i p).ssrc = (S1 i p).ssrc ∧ (S3 i p).ltype = (S1 i p).ltype := by
  rw [S3_eq' i p, S2_eq]; split <;> split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The stub's materialization of the snapshot is the flush of the pending slots at the op's start. -/
theorem stub_eq (h : XLN i p.2) :
    xjStubSB i p.1 (S3 i p) =
    xjFlushB i.fc.nlocals (sP i p).pkind (sP i p).parg (sP i p).pb
      (min (i.fc.depthAt p.1 - (sP i p).pb).toNat NPOOL) := by
  obtain ⟨-, -, -, f4, f5, f6, -, -⟩ := S3_fields i p
  obtain ⟨-, g2, g3, g4⟩ := S1_snap i p
  have hl := ln_s0 i p h
  unfold xjStubSB
  rw [f4, f5, f6, g2, g3, g4, sP_eq]
  dsimp only
  have hc : c2 i p ≤ NPOOL := Nat.min_le_right _ _
  show xjStubMB _ _ _ _ _ (c2 i p) = xjFlushB _ _ _ _ (c2 i p)
  exact xjStubMB_eq_flushB _ _ _ _ _ _ _ _ (Nat.le_refl _)
    (fun j h1 h2 => xjSnapL_getD _ _ _ _ _ _ (Nat.le_refl _) (by rw [hl.2.2.1]; omega) j h1 h2)
    (fun j h1 h2 => xjSnapL_getD _ _ _ _ _ _ (Nat.le_refl _) (by rw [hl.2.2.2]; omega) j h1 h2)

end XSt

/-- The state at the start of step `m + 1`. -/
theorem xjtraj_succ_st' (i : JIn) (m : Nat) (hpc : (xjTraj i m).1 < i.fc.len)
    (hd : ¬i.fc.depthAt (xjTraj i m).1 < 0)
    (hb : ∀ g ∈ (XSt.S3 i (xjTraj i m)).guards, g + 4 ≤ (XSt.S3 i (xjTraj i m)).buf.length) :
    let t := (xjTraj i (m + 1)).2
    let S1 := XSt.S1 i (xjTraj i m)
    (xjTraj i (m + 1)).1 = XSt.nx i (xjTraj i m) ∧ t.pkind = S1.pkind ∧ t.parg = S1.parg ∧
    t.pb = (XSt.S3 i (xjTraj i m)).pb ∧ t.stype = S1.stype ∧ t.ssrc = S1.ssrc ∧
    t.ltype = S1.ltype ∧ t.virt = S1.virt := by
  intro t S1
  have e1 := (xjtraj_succ_st i m hpc hd).2.2.2
  have e2 : ∃ b pm, t = { XSt.S3 i (xjTraj i m) with buf := b, pcMap := pm } := by
    obtain ⟨⟨P, hP⟩, -⟩ := xjexec_clearPcMap i ((xjTraj i m).1 + 1)
      (opSize (i.fc.byte (xjTraj i m).1) + (xjPostStub (xjTraj i m).1 i (xjTraj i m).2).1 - 1)
      (xjPostStub (xjTraj i m).1 i (xjTraj i m).2).2
    show ∃ b pm, (xjTraj i (m + 1)).2 = _
    simp only [xjTraj, if_pos hpc, xjexec_genStep, if_neg hd]
    rw [hP, xjpostStub_eq]
    by_cases hg : (XSt.S3 i (xjTraj i m)).guards = []
    · rw [xjexec_genStub_nil _ _ _ hg]; exact ⟨_, _, rfl⟩
    · rw [xjexec_genStub _ _ _ hg hb]; exact ⟨_, _, rfl⟩
  obtain ⟨b, pm, eG⟩ := e2
  obtain ⟨f1, f2, f3, f4, f5⟩ := XSt.S3_ty i (xjTraj i m)
  have fv : (XSt.S3 i (xjTraj i m)).virt = S1.virt := by
    rw [XSt.S3_eq', XSt.S2_eq]; split <;> split <;> rfl
  rw [eG]
  exact ⟨e1, f1, f2, rfl, f3, f4, f5, fv⟩

end SafeJIT.X86.Jit
