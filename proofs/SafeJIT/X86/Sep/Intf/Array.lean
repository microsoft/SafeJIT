import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.Sep.Model.Array

/-! The interface of `SafeJIT.X86.Sep.Array`, as on RV64 (`SafeJIT.Sep.Intf.Array`):
`array_new` and `rt_new_array`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `array_new(len)` (`0x405f20`): the raw parts of a fresh array of `len` `undefined`s,
not yet in the heap. -/
spec_theorem array_new_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} (hcfg : Cfg f) (hrip : f .RIP = &array_new#64) (hpr' : pm'.r = true)
    (hlen : (f .GPR)[7]!.toNat ≤ 100000000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 144) 18 -∗ rtWorld -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜(f' .GPR)[0]!.toNat % 16 = 0 ∧ 16 ≤ (f' .GPR)[0]!.toNat ∧ (f' .GPR)[0]!.toNat < 2 ^ 47⌝ ∗
        ptsN (f' .GPR)[0]! (.own 1) rwPerm 4 1#32 ∗
        arrRaw (f' .GPR)[0]! (List.replicate (f .GPR)[7]!.toNat undefV) ∗ newBlk (f' .GPR)[0]! .arr ∗
        slots ((f .GPR)[4]! - 144) 18 ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `rt_new_array(elems, n)` (`0x407f50`): a new array holding the `n` valid values at
`elems` (`n` is an `int`: only ESI is read). -/
spec_theorem rt_new_array_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm ps : Perm} {dq : DFrac} {vs : List (BitVec 64)} (hcfg : Cfg f)
    (hrip : f .RIP = &rt_new_array#64) (hpr' : pm'.r = true) (hps : ps.r = true)
    (hN : vs.length ≤ 100000000) (hn : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 vs.length) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗ slots ((f .GPR)[4]! - 176) 22 -∗ rtWorld -∗
      bytesQ (f .GPR)[7]! dq ps (wordsBytes vs) -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ p, ⌜(f' .GPR)[0]! = objTag ||| p⌝ ∗
        objAt p .arr ∗ bytesQ (f .GPR)[7]! dq ps (wordsBytes vs) ∗ slots ((f .GPR)[4]! - 176) 22 ∗
        rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
