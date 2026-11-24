/-
The System V calling convention in the separation logic.

A function specification starts at `&f#64` with the return address `ra` at
`(f .GPR)[4]!` (`bytesQ sp dq pm (qword ra)`).  It returns to `ra` with the stack
pointer popped and the callee-saved registers `calleeSaved` (RBX, RBP, R12–R15)
unchanged (`XRet`); every other general-purpose register may be clobbered.  A
function whose deepest call chain needs `d` bytes of stack (`proofs/tools/x86_stack.py`)
below the return address takes `slots (sp - d) (d / 8)` and gives it back.
-/
import SafeJIT.X86.Sep.Text

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The callee-saved general-purpose registers: RBX, RBP, R12–R15. -/
abbrev calleeSaved : List Nat := [3, 5, 12, 13, 14, 15]

/-- The registers `f'` on return to `ra` from a call made with registers `Gr` and
stack pointer `sp`: RSP popped and the callee-saved registers restored. -/
def XRet (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (f' : Regs) : Prop :=
  Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = sp + 8 ∧ ∀ i ∈ calleeSaved, (f' .GPR)[i]! = Gr[i]!

theorem XRet.mono {G Gr : Vector (BitVec 64) 16} {sp ra : Addr} {f' : Regs}
    (h : XRet G sp ra f') (hg : ∀ i ∈ calleeSaved, G[i]! = Gr[i]!) : XRet Gr sp ra f' :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi => (h.2.2.2 i hi).trans (hg i hi)⟩

variable [G : EngineGS]

/-- The generic return continuation: on return to `ra` (`XRet`), with `Q f'` and the
return-address slot given back, the caller continues with `Φ`. -/
abbrev retK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq : DFrac) (pm : Perm)
    (Gr : Vector (BitVec 64) 16) (Q : Regs → IP) : IP :=
  iprop(∀ f', ⌜XRet Gr sp ra f'⌝ -∗ Q f' -∗ bytesQ sp dq pm (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

end SafeJIT.X86.Sep
