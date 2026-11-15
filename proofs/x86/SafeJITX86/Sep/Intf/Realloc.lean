import SafeJIT.Holds
import SafeJITX86.Sep.Intf.Malloc
import SafeJITX86.Sep.Intf.Memcpy
import SafeJITX86.Sep.Intf.Free

/-! The interface of `SafeJITX86.Sep.Realloc`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def reallocCode : List Byte :=
  [0x48, 0x85, 0xff, 0x74, 0x4b, 0x41, 0x54, 0x55, 0x48, 0x89, 0xfd, 0x53, 0x4c, 0x8b, 0x67, 0xf0,
   0x48, 0x89, 0xfb, 0x49, 0x39, 0xf4, 0x72, 0x08, 0x48, 0x89, 0xe8, 0x5b, 0x5d, 0x41, 0x5c, 0xc3,
   0x48, 0x89, 0xf7, 0xe8, 0x98, 0xfd, 0xff, 0xff, 0x48, 0x89, 0xc5, 0x48, 0x85, 0xc0, 0x74, 0xe8,
   0x4c, 0x89, 0xe2, 0x48, 0x89, 0xde, 0x48, 0x89, 0xc7, 0xe8, 0xf2, 0x0b, 0x00, 0x00, 0x48, 0x89,
   0xdf, 0xe8, 0x5a, 0xff, 0xff, 0xff, 0x48, 0x89, 0xe8, 0x5b, 0x5d, 0x41, 0x5c, 0xc3, 0x66, 0x90,
   0x48, 0x89, 0xf7, 0xe9, 0x68, 0xfd, 0xff, 0xff]

variable [G : EngineGS]

variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}

/-- `realloc`'s result: `0` or `p` with the old block kept, or a fresh grown block. -/
abbrev RR (p v : Addr) (n : Nat) (bs : List Byte) : IP :=
  iprop(((⌜v = 0⌝ ∨ ⌜v = p ∧ n ≤ bs.length⌝) ∗ (⌜p = 0 ∧ bs = []⌝ ∨ mblock p bs.length bs)) ∨
    mblock v n (bs ++ List.replicate (n - bs.length) 0))

/-- `realloc(p, n)`'s continuation. -/
abbrev reallocK (E : CoPset) (Φ : Byte → IP) (sp ra p : Addr) (n : Nat) (bs : List Byte) (os : OS)
    (dq' : DFrac) (pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f' v, ⌜MRet Gr sp ra f' v⌝ -∗ RR p v n bs -∗ allocInv -∗ slots (sp - 64) 8 -∗
    osIs os -∗ errno -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- **`realloc(p, n)`** (`0x40fa30`) for a block `p` holding `bs` (or `p = 0`): returns `0` or
`p` itself if `n` fits (keeping the old block), or a fresh block holding `bs` padded with zeros
(freeing the old one). -/
spec_theorem realloc_spec (hpr' : pm'.r = true) {f : Regs} {os : OS} {bs : List Byte} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40fa30#64) :
    ⊢ codeAt 0x40fa30#64 reallocCode -∗ codeAt 0x40f7f0#64 mallocCode -∗
      codeAt 0x40f7a0#64 sizeClassCode -∗ codeAt 0x411080#64 mmapCode -∗
      codeAt 0x410660#64 memcpyCode -∗ codeAt 0x40f9d0#64 freeCode -∗
      allocInv -∗ osIs os -∗ errno -∗ slots ((f .GPR)[4]! - 64) 8 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      (⌜(f .GPR)[7]! = 0 ∧ bs = []⌝ ∨ mblock (f .GPR)[7]! bs.length bs) -∗
      reallocK E Φ (f .GPR)[4]! ra (f .GPR)[7]! (f .GPR)[6]!.toNat bs os dq' pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
