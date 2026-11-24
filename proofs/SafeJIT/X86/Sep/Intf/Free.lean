import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Malloc

/-! The interface of `SafeJIT.X86.Sep.Free`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `free`'s registers on return to `ra`: RSP popped, RAX, RCX and RDX clobbered. -/
def FRet (Gr : Vector (BitVec 64) 16) (ra : Addr) (f' : Regs) : Prop :=
  Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = Gr[4]! + 8 ∧
    ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → (f' .GPR)[i]! = Gr[i]!

variable [G : EngineGS]

variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

/-- **`free`.** Called with a `malloc` block (or `0`) at RDI and the return address `ra`
on the stack, `free` pushes the block onto the free list of its class and returns to
`ra`, clobbering only RAX, RCX and RDX. -/
spec_theorem free_spec (hpr' : pm'.r = true) {f : Regs} {n : Nat} {bs : List Byte} (hcfg : Cfg f)
    (hrip : f .RIP = &free#64) :
    ⊢ textCode -∗ allocInv -∗ (⌜(f .GPR)[7]! = 0⌝ ∨ mblock (f .GPR)[7]! n bs) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      (∀ f', ⌜FRet (f .GPR) ra f'⌝ -∗ allocInv -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
