import JuicySteak.Jit.JcStep

/-! `jit_compile`: the main loop, by induction over the trajectory `traj`. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- How far a step advances: one instruction, or a compare fused with the following branch. -/
theorem genStep_size (pc : Nat) (i : JIn) (t : JS) :
    (exec (genStep pc) i t).1.1 = opSize (i.fc.byte pc) ∨
    (opSize (i.fc.byte pc) = 1 ∧ pc + 1 < i.fc.len ∧
      (exec (genStep pc) i t).1.1 = 1 + opSize (i.fc.byte (pc + 1))) := by
  rw [genStep_exec]; split
  · left; rfl
  · simp only [postStub]
    by_cases hc : isBinop (i.fc.byte pc) ∧ fbAt i pc ≠ 0 ∧ binFused i pc (i.fc.byte pc)
    · obtain ⟨hb, hf, hbf⟩ := hc
      have hb' := hb; simp [isBinop, Op.ADD, Op.SNE] at hb'
      have h1 : opSize (i.fc.byte pc) = 1 := by
        unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]
      have hfu : fused i pc (i.fc.byte pc) := by
        unfold binFused at hbf; unfold fused; simpa [Op.JMP_IF_FALSE, Op.JMP_IF_TRUE] using hbf
      right
      rw [exec_BINOP hb'.1 hb'.2 hf, if_pos hfu, h1]
      exact ⟨rfl, hfu.2.1, rfl⟩
    · left; rw [genInsn_ret0 hc]; rfl

/-- Steps stay on the linear decoding and within the code. -/
theorem genStep_walk {i : JIn} (hW : i.fc.WalkWF) {pc : Nat} (t : JS) (hwk : i.fc.Walk pc)
    (hpc : pc < i.fc.len) :
    pc + (exec (genStep pc) i t).1.1 ≤ i.fc.len ∧
      (pc + (exec (genStep pc) i t).1.1 < i.fc.len → i.fc.Walk (pc + (exec (genStep pc) i t).1.1)) := by
  rcases genStep_size pc i t with e | ⟨h1, h2, e⟩ <;> rw [e]
  · exact ⟨(hW pc hwk hpc).2, fun _ => hwk.step hpc⟩
  · have w1 : i.fc.Walk (pc + 1) := by have := hwk.step hpc; rwa [h1] at this
    have := (hW _ w1 h2).2
    refine ⟨by omega, fun _ => ?_⟩
    have := w1.step h2; rwa [Nat.add_assoc] at this

theorem traj_walk {i : JIn} (hW : i.fc.WalkWF) (n : Nat) (h : (traj i n).1 < i.fc.len) :
    i.fc.Walk (traj i n).1 := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    simp only [traj] at h ⊢
    by_cases hc : (traj i n).1 < i.fc.len
    · rw [if_pos hc] at h ⊢; exact (genStep_walk hW _ (ih hc) hc).2 h
    · rw [if_neg hc] at h ⊢; exact ih h

theorem TL.startState (i : JIn) : TL i (startState i) := by
  rw [startState_eq]; simp [TL, faState]

theorem traj_TL (i : JIn) (n : Nat) : TL i (traj i n).2 := by
  induction n with
  | zero => exact TL.startState i
  | succ n ih =>
    simp only [traj]; split
    · exact TL.genStep_exec _ i _ ih
    · exact ih

theorem traj_bounds {i : JIn} (hwf : i.fc.CodeWF) (n : Nat) :
    (traj i n).2.buf.length + 200 < 2 ^ 28 ∧ (traj i n).2.deoptExit < 2 ^ 28 ∧
      (traj i n).2.epilogue < 2 ^ 28 := by
  have h1 := compile_len i n
  have h0 := compile_len i 0
  have hs := compile_size i hwf.2.2.1 (by have := hwf.2.1; omega)
  have hl := hwf.2.1
  obtain ⟨e1, e2⟩ := traj_exits i n
  have hb : (startState i).deoptExit + 3 ≤ (traj i 0).2.buf.length + 3 ∧
      (startState i).epilogue ≤ (traj i 0).2.buf.length + 3 := by
    simp only [traj]; rw [startState_eq]; simp
  omega

theorem traj_succ_pair (i : JIn) (n : Nat) (h : (traj i n).1 < i.fc.len) :
    traj i (n + 1) = ((traj i n).1 + (exec (genStep (traj i n).1) i (traj i n).2).1.1,
      (exec (genStep (traj i n).1) i (traj i n).2).2) := by
  simp only [traj, if_pos h]

theorem traj_end (i : JIn) (n : Nat) (h : i.fc.len ≤ (traj i n).1) : (traj i n).2 = loopEnd i := by
  rw [← traj_loopEnd i n, genFrom_exec, if_neg (by omega)]

section
variable [G : JuicyGS]

set_option maxHeartbeats 4000000 in
theorem jc_loop_aux {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo}
    (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hfb : i.fb = fb)
    (hcs : i.consts = fi.consts) (hics : i.ics = fi.icsP) (hwf : fi.fc.CodeWF) (hcn : fi.consts.length = fi.fc.nconsts)
    (hWW : fi.fc.WalkWF) (hfbl : fi.fc.len ≤ fb.length)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) (k : Nat) :
    ∀ n y, fi.fc.len - (traj i n).1 ≤ k → (traj i n).1 < fi.fc.len → JcH x y S fp (traj i n).1 →
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jTbl S -∗ jS24 S -∗
      jcW os S fp fi.fbP fb (traj i n).2 -∗
      (∀ y', ⌜JcH x y' S fp fi.fc.len⌝ -∗ jTbl S -∗ jS24 S -∗ jcW os S fp fi.fbP fb (loopEnd i) -∗
        WP (AExpr.run ⟨&jit_compile+0x3b0#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x288#64, y, f⟩) {{ Φ }} := by
  have hWW' : i.fc.WalkWF := hfc ▸ hWW
  have hwf' : i.fc.CodeWF := hfc ▸ hwf
  induction k with
  | zero => intro n y hk hpc; omega
  | succ k ih =>
    intro n y hk hpc h
    have hpc' : (traj i n).1 < i.fc.len := by rw [hfc]; exact hpc
    have hwk := traj_walk hWW' n hpc'
    obtain ⟨hnx, hnw⟩ := genStep_walk hWW' (traj i n).2 hwk hpc'
    obtain ⟨b1, b2, b3⟩ := traj_bounds hwf' n
    have e := traj_succ_pair i n hpc'
    have hpos := (exec (genStep (traj i n).1) i (traj i n).2).1.2
    iintro #Hc #HR #HI #HΦ #Hfn HT H24 HW K
    iapply jc_step h hfc hti hfb hcs hics hwf hcn hpc (hfc ▸ hwk) hfbl
      (by rw [(traj_pcMapOK i n).1, hfc]) (traj_TL i n) (traj_fixW i n) b1 b2 b3
      (by rw [← hfc]; exact hnx) hS hpm hfp $$ Hc HR HI HΦ Hfn HT H24 HW
    iintro %y' %hH HT H24 HW
    by_cases hlt : (traj i n).1 + (exec (genStep (traj i n).1) i (traj i n).2).1.1 < fi.fc.len
    · rw [if_pos hlt]
      have hn1 : (traj i (n + 1)).1 < fi.fc.len := by rw [e]; exact hlt
      have hh1 : JcH x y' S fp (traj i (n + 1)).1 := by rw [e]; exact hH
      have := ih (n + 1) y' (by rw [e]; omega) hn1 hh1
      rw [e] at this
      iapply this $$ Hc HR HI HΦ Hfn HT H24 HW K
    · rw [if_neg hlt]
      have heq : (traj i n).1 + (exec (genStep (traj i n).1) i (traj i n).2).1.1 = fi.fc.len := by
        rw [hfc] at hnx; omega
      have hle := traj_end i (n + 1) (by rw [e, hfc, heq]; exact Nat.le_refl _)
      rw [e] at hle
      simp only at hle
      rw [hle]
      rw [heq] at hH
      iapply K $$ %y' %hH HT H24 HW
/-- **The main loop** of `jit_compile`: from the loop head at `pc = 0` with the state after the
prologue, the code of every instruction is emitted, reaching the loop exit with `loopEnd i`. -/
theorem jc_loop {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo}
    (h : JcH x y S fp 0) (hl0 : 0 < fi.fc.len)
    (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hfb : i.fb = fb)
    (hcs : i.consts = fi.consts) (hics : i.ics = fi.icsP) (hwf : fi.fc.CodeWF) (hcn : fi.consts.length = fi.fc.nconsts)
    (hWW : fi.fc.WalkWF) (hfbl : fi.fc.len ≤ fb.length)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jTbl S -∗ jS24 S -∗
      jcW os S fp fi.fbP fb (startState i) -∗
      (∀ y', ⌜JcH x y' S fp fi.fc.len⌝ -∗ jTbl S -∗ jS24 S -∗ jcW os S fp fi.fbP fb (loopEnd i) -∗
        WP (AExpr.run ⟨&jit_compile+0x3b0#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x288#64, y, f⟩) {{ Φ }} :=
  jc_loop_aux hfc hti hfb hcs hics hwf hcn hWW hfbl hS hpm hfp fi.fc.len 0 y (Nat.sub_le _ _) hl0 h
end

end JuicySteak.Jit
