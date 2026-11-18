import SafeJITX86.Jit.XJcIterModel
import SafeJITX86.Jit.XBinOps
import SafeJITX86.Jit.XJcPc
import SafeJITX86.Jit.XSize

/-! # One iteration of `jit_compile`'s main loop: the next point of the trajectory

The step `xjTraj i n → xjTraj i (n + 1)` in the shapes the machine proof produces it. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- `s` with the pc map `P`. -/
abbrev xjiPm (s : JS) (P : List Int) : JS := { s with pcMap := P }

/-- `s` after an unconditional guard. -/
abbrev xjiG (s : JS) : JS :=
  { s with buf := s.buf ++ [0xe9, 0, 0, 0, 0], guards := s.guards ++ [s.buf.length + 1], nguardsTotal := s.nguardsTotal + 1 }

/-- A step at an unreachable `pc` (`depth[pc] < 0`). -/
theorem xji_traj_neg (i : JIn) (n : Nat) (hn : (xjTraj i n).1 < i.fc.len)
    (hd : i.fc.depthAt (xjTraj i n).1 < 0) :
    xjTraj i (n + 1) = ((xjTraj i n).1 + opSize (i.fc.byte (xjTraj i n).1),
      xjiPm (xjTraj i n).2 (xjiClr ((xjTraj i n).2.pcMap.set (xjTraj i n).1 (-1))
          ((xjTraj i n).1 + 1) (opSize (i.fc.byte (xjTraj i n).1) - 1))) := by
  simp only [xjTraj]
  generalize xjTraj i n = q at *
  rw [if_pos hn, xjexec_genStep, if_pos hd]
  simp only [xjexec_clearPcMap_eq]

/-- A step at a reachable `pc` (`depth[pc] = d`). -/
theorem xji_traj_pos (i : JIn) (n d : Nat) (hn : (xjTraj i n).1 < i.fc.len)
    (hd : i.fc.depthAt (xjTraj i n).1 = (d : Int)) :
    xjTraj i (n + 1) =
      ((xjTraj i n).1 + opSize (i.fc.byte (xjTraj i n).1) + (jexec (genInsn (xjTraj i n).1
          (i.fc.byte (xjTraj i n).1) d) i (xjPreInsn (xjTraj i n).1 i (xjTraj i n).2)).1,
        let T := (jexec (genStub (xjTraj i n).1) i (jexec (genInsn (xjTraj i n).1
          (i.fc.byte (xjTraj i n).1) d) i (xjPreInsn (xjTraj i n).1 i (xjTraj i n).2)).2).2
        xjiPm T (xjiClr T.pcMap ((xjTraj i n).1 + 1)
            ((xjTraj i n).1 + opSize (i.fc.byte (xjTraj i n).1) + (jexec (genInsn (xjTraj i n).1
              (i.fc.byte (xjTraj i n).1) d) i (xjPreInsn (xjTraj i n).1 i (xjTraj i n).2)).1 -
              ((xjTraj i n).1 + 1)))) := by
  simp only [xjTraj]
  generalize xjTraj i n = q at *
  have h1 : 1 ≤ opSize (i.fc.byte q.1) := by simp only [opSize]; omega
  rw [if_pos hn, xjexec_genStep, if_neg (by omega)]
  simp only [xjexec_clearPcMap_eq, xjPostStubG, hd]
  congr 1
  · omega
  · congr 2; omega

/-- The code before a step's stub is within the bound of `jit_compile`'s code. -/
theorem xji_insn_buf (i : JIn) (n : Nat) (pc op : Nat) (d : Int) (hL : i.fc.len ≤ 65535) :
    (jexec (genInsn pc op d) i (xjPreInsn pc i (xjTraj i n).2)).2.buf.length < 2 ^ 27 := by
  have h1 := (xg_genInsn pc op d).le i (xjPreInsn pc i (xjTraj i n).2)
  have h2 := xj_traj_buf_le i n
  have h3 := xjc_compile_size i
  rw [(xjPreInsn_facts pc i (xjTraj i n).2).2.1] at h1
  omega

theorem xji_traj_buf (i : JIn) (n : Nat) (hL : i.fc.len ≤ 65535) :
    (xjTraj i n).2.buf.length + 1100 < 2 ^ 27 := by
  have h2 := xj_traj_buf_le i n
  have h3 := xjc_compile_size i
  omega

/-- An instruction that collects type feedback but has none compiles to an unconditional guard. -/
theorem xji_insn_nofb {i : JIn} {pc op : Nat} {d : Int} {s : JS} (h : collectsFeedback op ∧ fbAt i pc = 0)
    (hg : s.guards = []) :
    jexec (genInsn pc op d) i s = (0, xjiG s) := by
  rw [jexec_genInsn_nofb h, jexec_deoptIf_none i s (by simp [hg])]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- `genInsn` keeps the length of the pc map. -/
theorem xji_insn_pml (pc op : Nat) (d : Int) (i : JIn) (s : JS) (hw : XFixOK s) :
    (jexec (genInsn pc op d) i (xjPreInsn pc i s)).2.pcMap.length = s.pcMap.length := by
  obtain ⟨hf, hb, hfl, hg, hl, -, -⟩ := xjPreInsn_facts pc i s
  have h0 : XPre (xjSnap (xjPreInsn pc i s) (pc + 1)) (xjPreInsn pc i s) :=
    ⟨xj_pfx_snap _ _ (by unfold XFixOK; rw [hf, hb]; exact hw), by simp [xjSnap], by simp [hg],
      by simp [hg, XGuardW]⟩
  have h1 := xj_triple_jexec (xgenInsn_spec pc op d _ (by simp [xjSnap]; omega)) i _ h0
  exact h1.1.2.2.1.trans hl

end SafeJIT.X86.Jit
