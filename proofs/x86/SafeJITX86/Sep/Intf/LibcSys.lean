import SafeJIT.Holds
import SafeJITX86.Sep.Sys
import SafeJITX86.Sep.Layout
import SafeJIT.Sep.Model.Errno

/-! The interface of `SafeJITX86.Sep.LibcSys`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS pageSize)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def mmapCode : List Byte :=
  [0x48, 0x63, 0xd2, 0xb8, 0x09, 0x00, 0x00, 0x00, 0x4c, 0x63, 0xd1, 0x4d, 0x63, 0xc0, 0x0f, 0x05,
   0x48, 0x89, 0xc7, 0x48, 0x3d, 0x01, 0xf0, 0xff, 0xff, 0x73, 0x3d, 0x48, 0xb9, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x80, 0x00, 0x00, 0x48, 0x8d, 0x14, 0x30, 0x48, 0x39, 0xd1, 0x72, 0x02, 0xc3, 0x90,
   0xb8, 0x0b, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9,
   0x0f, 0x05, 0xc7, 0x05, 0xb8, 0xc1, 0x02, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x48, 0xc7, 0xc0, 0xff,
   0xff, 0xff, 0xff, 0xc3, 0x0f, 0x1f, 0x40, 0x00, 0xf7, 0xdf, 0x89, 0x3d, 0xa4, 0xc1, 0x02, 0x00,
   0xeb, 0xea]

/-- The callee-saved registers, and `rsi`/`r9`, which `mmap` leaves alone. -/
def mmapKept : List Nat := [3, 5, 6, 9, 12, 13, 14, 15]

variable [G : EngineGS]

/-- `mmap`'s continuation: at `ra` with RSP popped and RAX = `v`, either `-1` or
fresh zero pages. -/
abbrev mmapK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (len : Nat) (p : Perm) (os : OS)
    (dq' : DFrac) (pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f' v L, ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[0]! = v ∧ (f' .GPR)[4]! = sp + 8 ∧
      (∀ i ∈ mmapKept, (f' .GPR)[i]! = Gr[i]!) ∧
      ((v = -1 ∧ L = 0) ∨ (MmapOk v L ∧ L = pageUp len))⌝ -∗
    bytesAt v p (List.replicate L 0) -∗ osIs os -∗ errno -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- **`mmap(NULL, len, prot, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)`.** -/
spec_theorem mmap_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {sp ra : Addr} {dq' : DFrac}
    {pm' : Perm} (hcfg : Cfg f) (hrip : f .RIP = 0x411080#64) (hsp : (f .GPR)[4]! = sp)
    (ha : (f .GPR)[7]! = 0) (hlen : 0 < (f .GPR)[6]!.toNat)
    (hfl : ((f .GPR)[1]!.setWidth 32).signExtend 64 = 0x22#64)
    (hfd : ((f .GPR)[8]!.setWidth 32).signExtend 64 = -1) (h9 : (f .GPR)[9]! = 0)
    (hpr' : pm'.r = true) :
    ⊢ codeAt 0x411080#64 mmapCode -∗ osIs os -∗ errno -∗ bytesQ sp dq' pm' (qword ra) -∗
      mmapK E Φ sp ra (f .GPR)[6]!.toNat
        (Perm.ofProt (((f .GPR)[2]!.setWidth 32).signExtend 64)) os dq' pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
