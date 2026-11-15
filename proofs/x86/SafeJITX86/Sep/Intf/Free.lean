import SafeJIT.Holds
import SafeJITX86.Sep.Intf.Malloc

/-! The interface of `SafeJITX86.Sep.Free`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def freeCode : List Byte :=
  [0x48, 0x85, 0xff, 0x74, 0x43, 0x48, 0x8b, 0x4f, 0xf0, 0x48, 0x81, 0xf9, 0x00, 0x04, 0x00, 0x00,
   0x76, 0x3e, 0xba, 0x41, 0x00, 0x00, 0x00, 0xb8, 0x00, 0x08, 0x00, 0x00, 0x48, 0x81, 0xf9, 0x00,
   0x08, 0x00, 0x00, 0x76, 0x0f, 0x0f, 0x1f, 0x00, 0x48, 0x01, 0xc0, 0x48, 0x83, 0xc2, 0x01, 0x48,
   0x39, 0xc8, 0x72, 0xf4, 0x48, 0x8b, 0x04, 0xd5, 0x00, 0xc8, 0x43, 0x00, 0x48, 0x89, 0x3c, 0xd5,
   0x00, 0xc8, 0x43, 0x00, 0x48, 0x89, 0x47, 0xf0, 0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x8d, 0x51, 0x0f, 0x48, 0xc1, 0xea, 0x04, 0xeb, 0xda]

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
    (hrip : f .RIP = 0x40f9d0#64) :
    ⊢ codeAt 0x40f9d0#64 freeCode -∗ allocInv -∗ (⌜(f .GPR)[7]! = 0⌝ ∨ mblock (f .GPR)[7]! n bs) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      (∀ f', ⌜FRet (f .GPR) ra f'⌝ -∗ allocInv -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
