import SafeJIT.RV.Jit.Cd

/-!
# The compiler states of a step

Pure facts about the states `St.*` of a step of the main loop: what `virtKeep` returns, the
pending base and snapshot at the start of the op, and the state of the next step.
-/

set_option mvcgen.warning false

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image

/-- `virtKeep` as a function of the type state `sty`. -/
def vkF (i : JIn) (sty : List Nat) (pc op : Nat) (d : Int) : Int :=
  if collectsFeedback op ∧ fbAt i pc = 0 then -1
  else if op = Sep.Op.CONST ∨ op = Sep.Op.POP ∨ op = Sep.Op.DUP ∨ op = Sep.Op.DUP2 ∨
      op = Sep.Op.GET_LOCAL ∨ op = Sep.Op.SET_LOCAL ∨ op = Sep.Op.GET_GLOBAL ∨
      op = Sep.Op.SET_GLOBAL then d
  else if op = Sep.Op.JMP_IF_FALSE ∨ op = Sep.Op.JMP_IF_TRUE then
    (if strategy i pc = S_BOOL ∨ strategy i pc = S_INT ∨ sty.getD (d - 1).toNat 0 = AT_BOOL then 1 else -1)
  else if op = Sep.Op.GET_ELEM ∨ op = Sep.Op.SET_ELEM ∨ op = Sep.Op.GET_LENGTH then
    (if strategy i pc = S_ARRAY then d else -1)
  else if op = Sep.Op.JMP ∨ op = Sep.Op.CALL ∨ op = Sep.Op.RETURN ∨ op = Sep.Op.NEW_ARRAY ∨
      (42 ≤ op ∧ op ≤ 44) then -1
  else if isBinop op then
    (if strategy i pc ≠ S_INT ∧ strategy i pc ≠ S_DOUBLE then -1
     else if isCompare op ∧ pc + opSize op < i.fc.len ∧
        (i.fc.byte (pc + opSize op) = Sep.Op.JMP_IF_FALSE ∨ i.fc.byte (pc + opSize op) = Sep.Op.JMP_IF_TRUE) ∧
        i.tgts.getD (pc + opSize op) 0 = 0 then 2
     else d)
  else if strategy i pc = S_INT ∨ strategy i pc = S_BOOL ∨ strategy i pc = S_DOUBLE then d else -1

theorem exec_virtKeep_fst (pc op : Nat) (d : Int) (i : JIn) (s : JS) :
    (exec (virtKeep pc op d) i s).1 = vkF i s.stype pc op d := by
  simp only [virtKeep, vkF, exec_bind, exec_read, exec_get, exec_ite, exec_pure, stypeAt, exec_map_get]
  repeat' split
  all_goals first | rfl | (simp_all [exec_bind, exec_get, exec_pure, exec_map_get]) | skip

theorem keepC_le (k : Int) : keepC k ≤ 6 := by
  unfold keepC; simp only [NPOOL]; repeat' split
  all_goals omega
theorem keepC_neg {k : Int} (h : k < 0) : keepC k = 0 := by
  unfold keepC; simp only [NPOOL]; repeat' split
  all_goals omega
theorem keepC_of {k : Int} (h0 : 0 ≤ k) (h : k ≤ 6) : keepC k = k := by
  unfold keepC; simp only [NPOOL]; repeat' split
  all_goals omega

theorem clearPcMap_keep (i : JIn) (a n : Nat) (s : JS) :
    (exec (clearPcMap a n) i s).2 = { s with pcMap := (exec (clearPcMap a n) i s).2.pcMap } := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    simp only [clearPcMap, exec_bind, exec_setPcMap]
    rw [ih (a + 1)]

theorem preInsn_pb (pc : Nat) (i : JIn) (s : JS) :
    (preInsn pc i s).pb = if i.tgts.getD pc 0 ≠ 0 then (i.fc.depthAt pc).toNat
      else if i.fc.depthAt pc < (s.pb : Int) then (i.fc.depthAt pc).toNat else s.pb := by
  unfold preInsn; dsimp only
  by_cases ht : i.tgts.getD pc 0 ≠ 0
  · rw [if_pos ht, if_pos ht]; rfl
  · rw [if_neg ht, if_neg ht]; split <;> rfl

theorem preInsn_pk (pc : Nat) (i : JIn) (s : JS) :
    (preInsn pc i s).pkind = s.pkind ∧ (preInsn pc i s).parg = s.parg := by
  unfold preInsn; dsimp only
  by_cases ht : i.tgts.getD pc 0 ≠ 0
  · rw [if_pos ht]; split <;> exact ⟨rfl, rfl⟩
  · rw [if_neg ht]; split <;> exact ⟨rfl, rfl⟩

theorem preInsn_ty (pc : Nat) (i : JIn) (s : JS) (ht : ¬ i.tgts.getD pc 0 ≠ 0) :
    (preInsn pc i s).stype = s.stype ∧ (preInsn pc i s).ssrc = s.ssrc ∧ (preInsn pc i s).ltype = s.ltype := by
  unfold preInsn; dsimp only
  rw [if_neg ht]; split <;> exact ⟨rfl, rfl, rfl⟩

namespace St
variable (i : JIn) (m : Nat)

theorem keep_eq : keep i m = vkF i (s0 i m).stype (traj i m).1 (i.fc.byte (traj i m).1)
    (i.fc.depthAt (traj i m).1) := exec_virtKeep_fst ..

theorem pb1_ge : i.fc.depthAt (traj i m).1 - keepC (keep i m) ≤ (pb1 i m : Int) := by
  unfold pb1; split <;> omega

theorem sP_fields (hnl : i.fc.nlocals < 2 ^ 20) :
    (sP i m).virt = decide (0 ≤ keep i m) ∧ (sP i m).pb = pb1 i m ∧ (sP i m).spb = pb1 i m ∧
    (sP i m).pkind = (s0 i m).pkind ∧ (sP i m).parg = (s0 i m).parg ∧
    (sP i m).stype = (s0 i m).stype ∧ (sP i m).ssrc = (s0 i m).ssrc ∧ (sP i m).ltype = (s0 i m).ltype ∧
    (sP i m).buf = (s0 i m).buf ++ fw1 i m ∧
    (sP i m).spk = snapL (s0 i m).pkind 0 (pb1 i m) (pb1 i m) (c2 i m) (s0 i m).spk ∧
    (sP i m).spa = snapL (s0 i m).parg 0 (pb1 i m) (pb1 i m) (c2 i m) (s0 i m).spa := by
  rw [sP_eq i m hnl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TL_sE : TL i (sE i m) := (traj_TL i m).preInsn _

theorem TL_s0 : TL i (s0 i m) :=
  preBody_inv (P := TL) (fun f => TL.checkFacts_spec f) (fun pc v => TL.setHead_spec pc v) (TL_sE i m)

theorem TL_sP (hnl : i.fc.nlocals < 2 ^ 20) : TL i (sP i m) := by
  obtain ⟨-, -, -, e4, e5, e6, e7, e8, -, e10, e11⟩ := sP_fields i m hnl
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := TL_s0 i m
  refine ⟨by rw [e6]; exact t1, by rw [e7]; exact t2, by rw [e8]; exact t3, by rw [e4]; exact t4,
    by rw [e5]; exact t5, ?_, ?_⟩
  · rw [e10, snapL_length]; exact t6
  · rw [e11, snapL_length]; exact t7

/-- The snapshot of the pending slots and the virtual flag are kept by the op. -/
theorem S1_snap : (S1 i m).virt = (sP i m).virt ∧ (S1 i m).spb = (sP i m).spb ∧
    (S1 i m).spk = (sP i m).spk ∧ (S1 i m).spa = (sP i m).spa := by
  have h := triple_exec (SK.genInsn_spec (σ := ⟨0, (sP i m).spb, (sP i m).spk, (sP i m).spa, (sP i m).virt⟩)
    (traj i m).1 (i.fc.byte (traj i m).1) (i.fc.depthAt (traj i m).1)) i (sP i m)
    ⟨⟨Nat.zero_le _, rfl, rfl, rfl, rfl⟩, rfl⟩
  exact ⟨h.2.2.2.2, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Ops that keep the pending base (a conditional jump, or a binop below its operands). -/
theorem S1_pb {b : Nat} (hb : b ≤ (sP i m).pb)
    (h : (isBinop (i.fc.byte (traj i m).1) ∧ b ≤ (i.fc.depthAt (traj i m).1 - 2).toNat) ∨
      i.fc.byte (traj i m).1 = Sep.Op.JMP_IF_FALSE ∨ i.fc.byte (traj i m).1 = Sep.Op.JMP_IF_TRUE) :
    b ≤ (S1 i m).pb :=
  (SK.exec (σ := ⟨b, (sP i m).spb, (sP i m).spk, (sP i m).spa, (sP i m).virt⟩)
    (fun h => SK.genInsn_specB _ _ _ h) h i (sP i m) ⟨hb, rfl, rfl, rfl, rfl⟩).1

theorem S3_pb (hnl : i.fc.nlocals < 2 ^ 20) :
    (S3 i m).pb = if cnd i m then
      (if ((S2 i m).pb : Int) < i.fc.depthAt (nx i m) then (i.fc.depthAt (nx i m)).toNat else (S2 i m).pb)
      else (S2 i m).pb := by
  rw [S3_eq' i m hnl]; split <;> rfl

theorem S2_pb : (S2 i m).pb = if (S1 i m).virt = false then INT_MAX else (S1 i m).pb := by
  rw [S2_eq]; cases (S1 i m).virt <;> rfl

theorem S3_ty (hnl : i.fc.nlocals < 2 ^ 20) :
    (S3 i m).pkind = (S1 i m).pkind ∧ (S3 i m).parg = (S1 i m).parg ∧ (S3 i m).stype = (S1 i m).stype ∧
    (S3 i m).ssrc = (S1 i m).ssrc ∧ (S3 i m).ltype = (S1 i m).ltype := by
  rw [S3_eq' i m hnl, S2_eq]; split <;> split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The stub's materialization of the snapshot is the flush of the pending slots at the op's start. -/
theorem stub_eq (hnl : i.fc.nlocals < 2 ^ 20) :
    stubW i.fc.nlocals (S3 i m).spb (S3 i m).spk (S3 i m).spa (S3 i m).spb
      (min (i.fc.depthAt (traj i m).1 - (S3 i m).spb).toNat NPOOL) =
    flushW i.fc.nlocals (sP i m).pkind (sP i m).parg (sP i m).pb
      (min (i.fc.depthAt (traj i m).1 - (sP i m).pb).toNat NPOOL) := by
  obtain ⟨-, -, -, f4, f5, f6, -, -⟩ := S3_fields i m hnl
  obtain ⟨-, g2, g3, g4⟩ := S1_snap i m
  obtain ⟨-, e2, e3, e4, e5, -, -, -, -, e10, e11⟩ := sP_fields i m hnl
  rw [f4, f5, f6, g2, g3, g4, e2, e3, e4, e5, e10, e11]
  have hl := (TL_s0 i m).2.2.2.2.2
  have hc : c2 i m ≤ NPOOL := Nat.min_le_right _ _
  show stubW _ _ _ _ _ (c2 i m) = flushW _ _ _ _ (c2 i m)
  exact stubW_eq_flushW _ _ _ _ _ _ _ _ (Nat.le_refl _)
    (fun j h1 h2 => snapL_getD _ _ _ _ _ _ (Nat.le_refl _) (by rw [hl.1]; omega) j h1 h2)
    (fun j h1 h2 => snapL_getD _ _ _ _ _ _ (Nat.le_refl _) (by rw [hl.2]; omega) j h1 h2)

end St

/-- The state at the start of step `m + 1`. -/
theorem traj_succ_st {i : JIn} (hwf : i.fc.CodeWF) (m : Nat) (hpc : (traj i m).1 < i.fc.len)
    (hd : ¬i.fc.depthAt (traj i m).1 < 0) (hs3 : StW (St.S3 i m)) :
    let t := (traj i (m + 1)).2
    (traj i (m + 1)).1 = St.nx i m ∧ t.pkind = (St.S1 i m).pkind ∧ t.parg = (St.S1 i m).parg ∧
    t.pb = (St.S3 i m).pb ∧ t.stype = (St.S1 i m).stype ∧ t.ssrc = (St.S1 i m).ssrc ∧
    t.ltype = (St.S1 i m).ltype := by
  intro t
  have hnl : i.fc.nlocals < 2 ^ 20 := by have := hwf.2.2.1; omega
  have hp' : (traj i m).1 < 2 ^ 31 := by have := hwf.2.1; omega
  have hdb := depthAt_lt i.fc (traj i m).1
  have e1 : (traj i (m + 1)).1 = St.nx i m := by
    rw [(traj_succ_eq i m hpc hd).2.2.2, postStub_eq]; rfl
  have e2 : ∃ b fl pm, t = { St.S3 i m with buf := b, failed := fl, pcMap := pm } := by
    show ∃ b fl pm, (traj i (m + 1)).2 = _
    simp only [traj, if_pos hpc, genStep_exec, if_neg hd]
    rw [clearPcMap_keep, postStub_eq]
    by_cases hg : (St.S3 i m).guards = []
    · rw [genStub_nil _ _ _ hg]
      exact ⟨_, _, _, rfl⟩
    · rw [(genStub_exec (traj i m).1 i (St.S3 i m) hg hs3.2 (by omega) (by omega) (by omega) hnl).1]
      exact ⟨_, _, _, rfl⟩
  obtain ⟨b, fl, pm, eG⟩ := e2
  obtain ⟨f1, f2, f3, f4, f5⟩ := St.S3_ty i m hnl
  rw [eG]
  exact ⟨e1, f1, f2, rfl, f3, f4, f5⟩

end SafeJIT.Jit
