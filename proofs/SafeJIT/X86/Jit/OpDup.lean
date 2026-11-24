import SafeJIT.X86.Jit.Emit

/-! # Running compiler actions: `map` and `modify`

(This module used to hold the first opcode proved end to end, `DUP`; with the virtual operand
stack `DUP` only records a pending slot, see `SafeJIT.X86.Jit.XOpSimple`.) -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem jexec_map {α β} (g : α → β) (m : JM α) (i : JIn) (s : JS) :
    jexec (g <$> m) i s = (g (jexec m i s).1, (jexec m i s).2) := rfl

@[simp] theorem jexec_modify (g : JS → JS) (i : JIn) (s : JS) :
    jexec (modify g : JM PUnit) i s = ((), g s) := rfl

end SafeJIT.X86.Jit
