import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.Sep.Model.GcInv
import SafeJIT.Sep.Model.GcEpoch
import SafeJIT.Sep.Model.Epoch
import SafeJIT.Sep.Model.Interp

/-! The interface of `SafeJIT.X86.Sep.GcMark` and `SafeJIT.X86.Sep.Gc`, as on RV64
(`SafeJIT.Sep.Intf.GcMark`, `SafeJIT.Sep.Intf.GcSpec`): the collector `gc` and its marking
function `gc_mark`.  The specifications stay parametric in the `JitModel`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- What allocating needs: the kernel, the standard streams, `errno` and the allocator. -/
def allocW : IP := iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv)

section gc
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- **`gc_mark(v)`** (`0x404e70`): mark the object of `v` (if it is an unmarked string, array or
object), pushing a newly marked array or object on the mark stack, which may grow by
`xrealloc`. -/
spec_theorem gc_mark_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {M : MemF Kind} {L FS S T : List Addr} {C : Option Addr} {pm : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = &gc_mark#64) (hpr' : pm'.r = true) (hok : GcOk M L FS) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗ slots ((f .GPR)[4]! - 160) 20 -∗ allocW -∗
      markSt M L S T C -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(∃ S' T',
        ⌜(∀ p ∈ S, p ∈ S') ∧ MarkedV M S' (f .GPR)[7]!⌝ ∗ slots ((f .GPR)[4]! - 160) 20 ∗ allocW ∗
        markSt M L S' T' C)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- **The collector** `gc(extra, top)` (`0x404f60`): the roots are `extra` (RDI), the values
`R` on the VM stack from `vm_stack` (`B`) up to `top` (RSI), the `4096` globals `vals` and the
constants of all functions.  It ends the heap epoch, keeping the objects of the roots. -/
spec_theorem gc_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {B : Addr} {R vals : List (BitVec 64)}
    (hcfg : Cfg f) (hrip : f .RIP = &gc#64) (hpr' : pm'.r = true)
    (hR : B.toNat + 8 * R.length = (f .GPR)[6]!.toNat) (hvl : vals.length = 4096) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &vm_stack#64 .discard rwPerm 8 B -∗ □ valOk (f .GPR)[7]! -∗
      vstk B R -∗ vstk &vm_globals#64 vals -∗ slots ((f .GPR)[4]! - 208) 26 -∗ rtWorld -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(∃ HG' : HeapGS,
        epT HG HG' ((f .GPR)[7]! :: R) ∗ vstk (HG := HG') B R ∗
        vstk (HG := HG') &vm_globals#64 vals ∗ slots ((f .GPR)[4]! - 208) 26 ∗
        rtWorld (HG := HG'))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end gc

end SafeJIT.X86.Sep
