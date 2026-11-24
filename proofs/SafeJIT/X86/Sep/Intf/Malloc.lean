import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Text
import SafeJIT.X86.Sep.Layout
import SafeJIT.Sep.Model.Malloc
import SafeJIT.Sep.Model.Errno
import SafeJIT.Sep.Slots
import SafeJIT.X86.Sep.Intf.LibcSys

/-! The interface of `SafeJIT.X86.Sep.Malloc`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). 
`size_class_spec` is proved in `Malloc`, `malloc_spec` in `MallocMain` (with
`MallocReuse` and `MallocBump`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `malloc`'s registers on return to `ra` with RAX = `v`: RSP popped and the
callee-saved registers restored. -/
def MRet (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (f' : Regs) (v : Addr) : Prop :=
  Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[0]! = v ∧ (f' .GPR)[4]! = sp + 8 ∧
    ∀ i ∈ [3, 5, 12, 13, 14, 15], (f' .GPR)[i]! = Gr[i]!

theorem MRet_mono {G Gr : Vector (BitVec 64) 16} {sp ra : Addr} {f' : Regs} {v : Addr}
    (h : MRet G sp ra f' v) (hg : ∀ i ∈ [3, 5, 12, 13, 14, 15], G[i]! = Gr[i]!) :
    MRet Gr sp ra f' v :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i hi => (h.2.2.2.2 i hi).trans (hg i hi)⟩

theorem binsAddr_x86 : (binsAddr : Addr) = 4487168#64 := rfl

theorem bins_slot {k : Nat} (hk : k ≤ 94) :
    BitVec.ofNat 64 k <<< 3#2 + 4487168#64 = binsAddr + BitVec.ofNat 64 (8 * k) := by
  rw [binsAddr_x86, show ∀ x : BitVec 64, x <<< 3#2 = x <<< (3 : Nat) from fun _ => rfl,
    BitVec.shiftLeft_eq_mul_twoPow]
  have : k < 2 ^ 64 := by omega
  change BitVec.ofNat 64 k * 8#64 + _ = _
  bv_omega

variable [G : EngineGS]

/-- `size_class_out`'s continuation: at `ra` with RAX = `n`'s class, RDX clobbered,
RSP popped and the other general-purpose registers unchanged. -/
abbrev sizeClassK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (n : Nat) (dq' : DFrac)
    (pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f' rdx, ⌜Cfg f' ∧ f' .RIP = ra ∧
      f' .GPR = ((Gr.set! 0 (BitVec.ofNat 64 (mclass n))).set! 2 rdx).set! 4 (sp + 8)⌝ -∗
    bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- **`size_class_out(n)`.** With `n ≤ 2^40` in RDI and the return address on the
stack, returns `mclass n` in RAX (RDX clobbered, RSP popped). -/
spec_theorem size_class_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = &size_class_out#64) (hn : (f .GPR)[7]!.toNat ≤ 2 ^ 40)
    (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      sizeClassK E Φ (f .GPR)[4]! ra (f .GPR)[7]!.toNat dq' pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `malloc(n)`'s continuation: `0`, or a fresh zero-filled block of `n` bytes. -/
abbrev mallocK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (n : Nat) (os : OS) (dq' : DFrac)
    (pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f' v, ⌜MRet Gr sp ra f' v⌝ -∗ (⌜v = 0⌝ ∨ mblock v n (List.replicate n 0)) -∗
    allocInv -∗ slots (sp - 32) 4 -∗ osIs os -∗ errno -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- `malloc(n)` (`0x409e50`). -/
spec_theorem malloc_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {ra : Addr} {dq' : DFrac}
    {pm' : Perm} (hcfg : Cfg f) (hrip : f .RIP = &malloc#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ allocInv -∗ osIs os -∗ errno -∗
      slots ((f .GPR)[4]! - 32) 4 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      mallocK E Φ (f .GPR)[4]! ra (f .GPR)[7]!.toNat os dq' pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
