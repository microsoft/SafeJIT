import SafeJIT.Holds
import SafeJITX86.Sep.Intf.Malloc

/-! The interface of `SafeJITX86.Sep.Calloc`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def callocCode : List Byte :=
  [0x48, 0x85, 0xf6, 0x74, 0x08, 0x48, 0x89, 0xf0, 0x48, 0xf7, 0xe7, 0x70, 0x09, 0x48, 0x0f, 0xaf,
   0xfe, 0xe9, 0x2a, 0xfe, 0xff, 0xff, 0x31, 0xc0, 0xc3]

variable [G : EngineGS]

variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

/-- **`calloc(n, m)`** (`0x40f9b0`): `malloc(n * m)`, or `0` on overflow. -/
spec_theorem calloc_spec {f : Regs} {os : OS} (hcfg : Cfg f) (hrip : f .RIP = 0x40f9b0#64)
    (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40f9b0#64 callocCode -∗ codeAt 0x40f7f0#64 mallocCode -∗
      codeAt 0x40f7a0#64 sizeClassCode -∗ codeAt 0x411080#64 mmapCode -∗ allocInv -∗ osIs os -∗
      errno -∗ slots ((f .GPR)[4]! - 32) 4 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      mallocK E Φ (f .GPR)[4]! ra ((f .GPR)[7]!.toNat * (f .GPR)[6]!.toNat) os dq' pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
