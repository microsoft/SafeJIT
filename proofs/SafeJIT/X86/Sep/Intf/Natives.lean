import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.SetElem
import SafeJIT.X86.Sep.Intf.ToNum
import SafeJIT.X86.Sep.Intf.ToStr

/-! The interface of the natives (`nat_print`, `nat_sqrt`, `nat_floor`, `nat_array`, `nat_push`,
`nat_clock`), as on RV64 (`nativeFns_spec` in `SafeJIT.Sep.Intf.Natives`): a uniform
specification `NatSpec` of every native function pointer, which `vm_call_body` tail-calls with
`args` (RDI) and `argc` (RSI). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

/-- The stack words a native may use below its return address (a generous bound covering
`nat_print` (`to_string`), `nat_array`/`nat_sqrt`/`nat_floor` (`to_number`) and `nat_push`
(`rt_set_elem`)). -/
def natWx (nj : Nat) : Nat := seWx nj + tnWx nj + tsWx nj + 64

/-- The function pointer `fp` behaves as a native: called with the `argc = vs.length` valid
values `vs` at `args` (RDI), it returns a valid value in RAX. -/
def NatSpec (fp : Addr) : Prop :=
  ∀ [HeapGS] {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {nj : Nat} {pm ps : Perm} {dq : DFrac} {vs : List (BitVec 64)},
    Cfg f → f .RIP = fp → pm'.r = true → (f .GPR)[4]!.toNat % 16 = 8 →
    8 * natWx nj ≤ (f .GPR)[4]!.toNat → nj ≤ 1000 → vs.length < 2 ^ 31 →
    (f .GPR)[6]! = BitVec.ofNat 64 vs.length → (f .GPR)[7]!.toNat % 8 = 0 → ps.r = true →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗ bytesQ (f .GPR)[7]! dq ps (wordsBytes vs) -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(□ valOk (f' .GPR)[0]! ∗
        bytesQ (f .GPR)[7]! dq ps (wordsBytes vs) ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj) ∗ rtWorld ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- Every native function pointer meets `NatSpec`. -/
spec_theorem nativeFns_spec {fp : Addr} (h : fp ∈ nativeFns) : NatSpec fp

end SafeJIT.X86.Sep
