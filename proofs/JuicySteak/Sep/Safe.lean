import JuicySteak.Sep.Boot
import JuicySteak.Sep.CompProg

/-! # The main theorem, unconditionally -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image

/-- **Memory safety of `juicy`.**  Started on any arguments without the debugging options
and on any file system, the `juicy` executable never gets stuck: it never executes an
invalid instruction, never accesses memory outside the mappings it is allowed to access, and
only makes well-formed system calls — including in the code its JIT compiler generates. -/
theorem juicy_memory_safe : JuicySafeOn NoDbg := juicy_safe (by intro _ _; exact cp_spec)

end JuicySteak.Sep
