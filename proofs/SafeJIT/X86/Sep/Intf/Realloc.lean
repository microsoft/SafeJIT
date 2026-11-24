import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Malloc
import SafeJIT.X86.Sep.Intf.Memcpy
import SafeJIT.X86.Sep.Intf.Free

/-! The interface of `SafeJIT.X86.Sep.Realloc`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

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

/-- **`realloc(p, n)`** (`0x40a090`) for a block `p` holding `bs` (or `p = 0`): returns `0` or
`p` itself if `n` fits (keeping the old block), or a fresh block holding `bs` padded with zeros
(freeing the old one). -/
spec_theorem realloc_spec (hpr' : pm'.r = true) {f : Regs} {os : OS} {bs : List Byte} (hcfg : Cfg f)
    (hrip : f .RIP = &realloc#64) :
    ⊢ textCode -∗
      allocInv -∗ osIs os -∗ errno -∗ slots ((f .GPR)[4]! - 64) 8 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      (⌜(f .GPR)[7]! = 0 ∧ bs = []⌝ ∨ mblock (f .GPR)[7]! bs.length bs) -∗
      reallocK E Φ (f .GPR)[4]! ra (f .GPR)[7]! (f .GPR)[6]!.toNat bs os dq' pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
