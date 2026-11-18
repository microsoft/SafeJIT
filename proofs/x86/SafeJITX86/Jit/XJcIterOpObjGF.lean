import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjGE1
import SafeJITX86.Jit.XJcIterOpObjGE2

/-! # `xji_case` for `GET_PROP`: buffer-length facts of the code generator's segments -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep

/-- The lengths of the buffers between the segments of `GET_PROP`'s code generator: the miss
branches lie inside the buffer, and the buffer only grows. -/
theorem xjo10_g43_facts {pc : Nat} {d : Int} {i : Jit.JIn} {s sA sC : Jit.JS} {rB rD : Nat × Jit.JS}
    (hA : (Jit.jexec (Jit.xo10GpA pc d) i s).2 = sA) (hB : Jit.jexec Jit.xo10GpB i sA = rB)
    (hC : (Jit.jexec Jit.xo10GpC i rB.2).2 = sC)
    (hD : Jit.jexec Jit.xo10GpD i { sC with buf := sC.buf ++ [3] } = rD) :
    ∃ a0 a1 a2 : Nat, (Jit.jexec (Jit.xo10GpA pc d) i s).1 = [a0, a1, a2] ∧
      a0 + 4 ≤ rD.2.buf.length ∧ a1 + 4 ≤ rD.2.buf.length ∧ a2 + 4 ≤ rD.2.buf.length ∧
      rB.1 + 4 ≤ rD.2.buf.length ∧ rD.1 + 4 ≤ rD.2.buf.length ∧
      s.buf.length ≤ sA.buf.length ∧ sA.buf.length ≤ rB.2.buf.length ∧
      rB.2.buf.length ≤ sC.buf.length ∧ 0 < sC.buf.length ∧ sC.buf.length + 1 ≤ rD.2.buf.length ∧
      rD.2.stype = s.stype := by
  subst hA hB hC hD
  rw [Jit.xjo10_gpA_model, xic_model]
  refine ⟨_, _, _, rfl, ?_⟩
  simp only [Jit.xjo10_gpD_model, Jit.xjo10_gpC_model, Jit.xjo10_gpB_model, xic_model, xicB3, xicB2,
    xicB1, xicL0, Jit.branchFwdB, List.length_append, List.length_cons, List.length_nil, Jit.le32]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | exact True.intro | rfl

end SafeJIT.X86.Sep
