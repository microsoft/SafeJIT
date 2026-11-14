import SafeJIT.Jit.GInsn

/-! `gen_insn`: the arithmetic target of the jump table (unary and binary operators, and the
fusion of a comparison with the following conditional jump). -/

set_option linter.unusedSimpArgs false

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option maxHeartbeats 64000000 in
theorem gi_tBin {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc op d : Nat}
    (h : GiH e n y x s pc op d) (h8 : 8 ≤ op) (h32 : op ≤ 32) :
    ⊢ giWP e Φ n y x f s pc op d &gen_insn+0xdc#64 := by
  sorry

end SafeJIT.Jit
