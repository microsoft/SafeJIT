import SafeJIT.Holds
import SafeJIT.RV.Sep.BootData
import SafeJIT.RV.Prog.Start
import SafeJIT.RV.Jit.Intf.JcSpec
import SafeJIT.RV.Sep.Intf.MainSpec
import SafeJIT.Sep.Model.Boot

/-! The interface of `SafeJIT.Sep.Boot`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-! ## `.bss` -/

section heap
variable [HG : HeapGS]

end heap

/-! ## The initial stack -/

/-! ## The initial owned cells -/

/-! ## The top-level theorem -/

omit G in
/-- **Memory safety of `safejit`.**  Started on any arguments (including the debugging options
`--trace-jit`, `--dump-jit` and `--dump-bytecode`) and on any file system, the `safejit`
executable never gets stuck: it never executes an invalid instruction, never accesses memory
outside the mappings it is allowed to access, and only makes well-formed system calls —
including in the code its JIT compiler generates.
The hypothesis `hCP` is the specification of the bytecode compiler `compile_program`. -/
spec_theorem memory_safe_of_cp (hCP : ∀ [EngineGS] [HeapGS], ⊢ CP) : BinarySafe

end SafeJIT.Sep
