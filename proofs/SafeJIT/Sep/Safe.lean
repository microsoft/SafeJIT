import SafeJIT.Sep.Boot
import SafeJIT.Sep.CompProg

/-! # The main theorem, unconditionally -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image

/-- **Memory safety of `safejit`.**  Started on any arguments without the debugging options
and on any file system, the `safejit` executable never gets stuck: it never executes an
invalid instruction, never accesses memory outside the mappings it is allowed to access, and
only makes well-formed system calls — including in the code its JIT compiler generates. -/
theorem memory_safe : BinarySafeOn NoDbg := memory_safe_of_cp (by intro _ _; exact cp_spec)

end SafeJIT.Sep
