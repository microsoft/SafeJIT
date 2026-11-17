import SafeJITX86.Jit.Frame
import SafeJITX86.Jit.XPcMap

/-! # The main loop's `pc` stays small

`genInsn` returns at most `3` (the size of a fused branch), so a step advances the `pc` by at
most `6` and the trajectory's `pc` stays below `len + 6`. -/

open Std.Do

namespace SafeJIT.X86.Jit

theorem xj_opSize_le (op : Nat) : Sep.opSize op ≤ 3 := by
  simp only [Sep.opSize, Sep.opArgBytes]; split <;> (try split) <;> omega

set_option maxRecDepth 10000 in
theorem xj_genInsn_res_spec (pc op d σ) (h : σ.P.length ≤ pc + 1) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ genInsn pc op d ⦃⇓ r _ s => ⌜XPre σ s ∧ r ≤ 3⌝⦄ := by
  mvcgen [genInsn, -xgenInsn_spec]
  all_goals first
    | (simp_all only [XPre, XPfx]; done)
    | (simp +zetaDelta only [Sep.opSize]; omega)
    | (refine ⟨?_, ?_⟩ <;> first | (simp_all only [XPre, XPfx]; done) | omega | exact xj_opSize_le _)
    | skip

theorem xj_genStep_res (pc : Nat) (i : JIn) (s : JS) (hw : XFixOK s) :
    (jexec (genStep pc) i s).1.1 ≤ 6 := by
  have h3 := xj_opSize_le (i.fc.byte pc)
  rw [xjexec_genStep]
  split
  · exact Nat.le_trans h3 (by omega)
  · obtain ⟨hf, hb, hfl, hg, hl, -, -⟩ := xjPreInsn_facts pc i s
    have h0 : XPre (xjSnap (xjPreInsn pc i s) (pc + 1)) (xjPreInsn pc i s) :=
      ⟨xj_pfx_snap _ _ (by unfold XFixOK; rw [hf, hb]; exact hw), by simp [xjSnap], by simp [hg],
        by simp [hg, XGuardW]⟩
    have := (xj_triple_jexec (xj_genInsn_res_spec pc (i.fc.byte pc) (i.fc.depthAt pc) _
      (by simp [xjSnap]; omega)) i _ h0).2
    dsimp only [xjPostStub, xjPostStubG]; omega

theorem xjtraj_pc_le (i : JIn) (n : Nat) : (xjTraj i n).1 < i.fc.len + 6 := by
  induction n with
  | zero => simp [xjTraj]
  | succ n ih =>
    simp only [xjTraj]; split
    · have := xj_genStep_res (xjTraj i n).1 i (xjTraj i n).2 (xjtraj_ok i n); omega
    · exact ih

end SafeJIT.X86.Jit
