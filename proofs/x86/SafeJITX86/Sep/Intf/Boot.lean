import SafeJITX86.SpecParam
import SafeJIT.Holds
import SafeJITX86.StartOn
import SafeJITX86.Sep.Intf.Main
import SafeJIT.Sep.Model.Boot

/-! The interface of `SafeJITX86.Sep.BootMain`: the top-level theorem, as on RV64
(`SafeJIT.Sep.Intf.Boot`). -/

namespace SafeJIT.X86.Sep

variable [J : SafeJIT.Sep.JitModel]
open SafeJIT.Sep
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- **Memory safety of `safejit`** (x86-64).  Started on any arguments without the debugging
options and on any file system, the `safejit-x86_64` executable never gets stuck: it never
executes an invalid instruction, never accesses memory outside the mappings it is allowed to
access, and only makes well-formed system calls — including in the code its JIT compiler
generates (modelled by `J`).  The hypothesis `hCP` is the specification of the bytecode
compiler `compile_program`. -/
spec_theorem memory_safe_of_cp
    (hCP : ∀ [EngineGS] [HeapGS], ⊢ CP (J := J)) : BinarySafeOn NoDbg

end SafeJIT.X86.Sep
