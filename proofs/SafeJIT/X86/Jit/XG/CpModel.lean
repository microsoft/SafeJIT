import SafeJIT.X86.Jit.XG.StepModel
import SafeJIT.X86.Jit.XSize

/-! # `compile_pass`: the model of its main loop

The pcs the main loop of `compile_pass` visits are the steps of the trajectory `xjTraj`: points
of the linear decoding (`Walk`) within the code, with bounded code buffer and fixup list (what
`gen_step_spec` needs), and the loop ends in `xjLoopEnd`. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

theorem cp_fix_aux : ∀ (F : List (Nat × Nat)) (a L : Nat), a ≤ L → (∀ f ∈ F, a ≤ f.1) →
    (∀ f ∈ F, f.1 + 4 ≤ L) → (F.map Prod.fst).Pairwise (· + 4 ≤ ·) → a + 4 * F.length ≤ L
  | [], a, L, h, _, _, _ => by simpa using h
  | f :: F, a, L, _, ha, hl, hp => by
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hp
    have h1 := ha f List.mem_cons_self
    have h2 := hl f List.mem_cons_self
    have := cp_fix_aux F (f.1 + 4) L h2 (fun g hg => hp.1 g.1 ⟨g, hg, rfl⟩)
      (fun g hg => hl g (List.mem_cons_of_mem _ hg)) hp.2
    simp only [List.length_cons]; omega

theorem cp_fix_len {s : JS} (h : XFixOK s) : 4 * s.fix.length ≤ s.buf.length := by
  have := cp_fix_aux s.fix 0 s.buf.length (Nat.zero_le _) (fun _ _ => Nat.zero_le _) h.1 h.2.1
  omega

/-- The code buffer and fixups along the trajectory are small. -/
theorem cp_traj_bnd (i : JIn) (hL : i.fc.len ≤ 65535) (m : Nat) :
    (xjTraj i m).2.buf.length < 2 ^ 28 ∧ 4 * (xjTraj i m).2.fix.length < 2 ^ 28 := by
  have h1 := xj_traj_buf_le i m
  have h2 := xjc_compile_size_lt i hL
  have h3 := cp_fix_len (xjtraj_ok i m)
  omega

/-- The result of a reachable step is the size of the instruction, plus that of a fused
conditional jump. -/
theorem cp_step_res (i : JIn) (pc : Nat) (s : JS) (hop : i.fc.byte pc < 45) (hd : 0 ≤ i.fc.depthAt pc) :
    (jexec (genStep pc) i s).1.1 = opSize (i.fc.byte pc) ∨
      (pc + opSize (i.fc.byte pc) < i.fc.len ∧ (jexec (genStep pc) i s).1.1 =
        opSize (i.fc.byte pc) + opSize (i.fc.byte (pc + opSize (i.fc.byte pc)))) := by
  rw [xjexec_genStep, if_neg (by omega)]
  simp only [xjPostStub, xjPostStubG]
  obtain ⟨t, ht⟩ := xgs_body_res pc (i.fc.byte pc) (i.fc.depthAt pc) i (xjPreBody pc i s)
  rcases xgs_insn_res pc (i.fc.byte pc) (i.fc.depthAt pc) i t hop with h | ⟨h1, h2⟩
  · left; rw [ht, h]; rfl
  · right; exact ⟨h1, by rw [ht, h2]⟩

/-- The pcs of the trajectory are points of the linear decoding, within the code. -/
theorem cp_traj_walk (i : JIn) (hw : i.fc.WalkWF) :
    ∀ m, i.fc.Walk (xjTraj i m).1 ∧ (xjTraj i m).1 ≤ i.fc.len := by
  intro m
  induction m with
  | zero => exact ⟨.zero, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨hW, hle⟩ := ih
    simp only [xjTraj]
    split
    · rename_i hlt
      obtain ⟨hop, hsz, hd⟩ := hw _ hW hlt
      have hW1 := FnCode.Walk.step hW hlt
      rcases cp_step_res i _ (xjTraj i m).2 hop hd with h | ⟨h1, h2⟩
      · rw [h]; exact ⟨hW1, hsz⟩
      · rw [h2, ← Nat.add_assoc]
        obtain ⟨-, hsz2, -⟩ := hw _ hW1 h1
        exact ⟨FnCode.Walk.step hW1 h1, hsz2⟩
    · exact ⟨hW, hle⟩

theorem cp_traj_succ (i : JIn) (m : Nat) (h : (xjTraj i m).1 < i.fc.len) :
    xjTraj i (m + 1) = ((xjTraj i m).1 + (jexec (genStep (xjTraj i m).1) i (xjTraj i m).2).1.1,
      (jexec (genStep (xjTraj i m).1) i (xjTraj i m).2).2) := by
  simp only [xjTraj, if_pos h]

/-- Once past the end, the trajectory is at the end of the main loop. -/
theorem cp_traj_end (i : JIn) (m : Nat) (h : i.fc.len ≤ (xjTraj i m).1) :
    (xjTraj i m).2 = xjLoopEnd i := by
  rw [← xjtraj_loopEnd i m, xjexec_genFrom, if_neg (by omega)]

end SafeJIT.X86.Jit
