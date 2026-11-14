import SafeJIT.Holds
import SafeJIT.Sep.BootData
import SafeJIT.Prog.Start
import SafeJIT.Jit.Intf.JcSpec
import SafeJIT.Sep.Intf.MainSpec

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

/-! ## Calling `main` -/

section main
variable [HG : HeapGS]

/-- No debugging option is given. -/
def NoDbg (argv : List (List Byte)) : Prop := ∀ a ∈ argv.drop 1, ¬ Dbg a
end main

/-! ## The top-level theorem -/

omit G in
/-- **Memory safety of `safejit`.**  Started on any arguments without the debugging options
and on any file system, the `safejit` executable never gets stuck: it never executes an
invalid instruction, never accesses memory outside the mappings it is allowed to access, and
only makes well-formed system calls — including in the code its JIT compiler generates.
The hypothesis `hCP` is the specification of the bytecode compiler `compile_program`. -/
spec_theorem memory_safe_of_cp (hCP : ∀ [EngineGS] [HeapGS], ⊢ CP) : BinarySafeOn NoDbg

end SafeJIT.Sep
