import SafeJITX86.Jit.XStepCode
import SafeJITX86.Jit.XFinal
import SafeJITX86.Jit.XBinSeq

/-! # Invariants of an instruction's code (`genInsn`) within a step of the main loop

The code emitted by `genInsn` from the step's prefix state (`xjPreInsn`) extends it, so the
pending guards' and fixups' `rel32` fields lie inside the code. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep

/-- `genInsn` from the state after a step's prefix extends it (`XExt`). -/
theorem xjo5_ext (pc op : Nat) (d : Int) (i : JIn) (n : Nat) :
    XExt (xjPreInsn pc i (xjTraj i n).2)
      (jexec (genInsn pc op d) i (xjPreInsn pc i (xjTraj i n).2)).2 := by
  obtain ⟨hf0, hb0, -, hg0, -, -, -⟩ := xjPreInsn_facts pc i (xjTraj i n).2
  have hw0 : XFixOK (xjPreInsn pc i (xjTraj i n).2) := by
    unfold XFixOK; rw [hf0, hb0]; exact xjtraj_ok i n
  exact (xj_triple_jexec (xgenInsn_spec pc op d _ (by simp [xjSnapE])) i _
    (xj_pre_snapE hw0 hg0)).xext

/-- **The guards' and fixups' `rel32` fields lie inside the code** after `genInsn`. -/
theorem xjo5_stB (pc op : Nat) (d : Int) (i : JIn) (n : Nat) :
    XStB (jexec (genInsn pc op d) i (xjPreInsn pc i (xjTraj i n).2)).2 := by
  obtain ⟨hf0, hb0, -, hg0, -, -, -⟩ := xjPreInsn_facts pc i (xjTraj i n).2
  have hw := xjtraj_ok i n
  refine (xjo5_ext pc op d i n).stB ⟨?_, by simp [hg0]⟩
  rw [hf0, hb0]; exact hw.1

/-- Every guard offset `g` after `genInsn` has its `rel32` field inside the code. -/
theorem xjo5_guard_le (pc op : Nat) (d : Int) (i : JIn) (n : Nat) :
    ∀ g ∈ (jexec (genInsn pc op d) i (xjPreInsn pc i (xjTraj i n).2)).2.guards,
      g + 4 ≤ (jexec (genInsn pc op d) i (xjPreInsn pc i (xjTraj i n).2)).2.buf.length :=
  (xjo5_stB pc op d i n).2

end SafeJIT.X86.Jit
