import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.X86.Sep.Intf.Strcmp
import SafeJIT.Sep.Model.Globals

/-! The interface of `SafeJIT.X86.Sep.Globals`: `global_index` and `install_natives`, as on RV64
(`SafeJIT.Sep.Intf.Globals`), with the globals' invariant `globalsInv`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `vm_nglobals`. -/
abbrev gCount : Addr := &vm_nglobals#64
/-- `vm_global_names`. -/
abbrev gNames : Addr := &vm_global_names#64
/-- `vm_globals`. -/
abbrev gVals : Addr := &vm_globals#64

/-- The globals: the names `ns` of the `ns.length ≤ 4096` globals defined so far, the
unused name slots `rest` (all `NULL`), and `4096` valid values. -/
def globalsAt (ns rest vals : List (BitVec 64)) : IP := iprop(
  ⌜ns.length + rest.length = 4096 ∧ vals.length = 4096⌝ ∗
  ptsN gCount (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) ∗
  bytesQ gNames (.own 1) rwPerm (wordsBytes (ns ++ rest.map fun _ => 0)) ∗ bytesQ gVals (.own 1) rwPerm (wordsBytes vals) ∗
  □ ([∗list] a ∈ ns, gName a) ∗ □ ([∗list] v ∈ vals, valOk v) ∗ propsInv ∗ shapesInv ∗ icLoans)
def globalsInv : IP := iprop(∃ ns rest vals, globalsAt ns rest vals)

/-- Write a valid value to global `i`. -/
theorem globalsInv_set (i : Nat) (hi : i < 4096) :
    globalsInv ⊢ ∃ w0, ptsN (gVals + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w0 ∗
      ∀ w, □ valOk w -∗ ptsN (gVals + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w -∗ globalsInv := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %hl, Hc, Hn, Hv, #Hns, #Hvs, HPo⟩
  have h' : i < vals.length := by omega
  have e := arr_set (dq := .own 1) (p := rwPerm) vals [] i gVals h'
  simp only [List.append_nil] at e
  ihave ⟨Hp, Hcl⟩ := e $$ Hv
  iexists _; iframe Hp
  iintro %w #Hw Hp
  ihave Hv := Hcl $$ Hp
  iexists ns, rest, vals.set i w
  isplitl []; · ipureintro; simp [hl.1, hl.2]
  iframe Hc Hn Hv HPo
  isplit
  · imodintro; iexact Hns
  · imodintro; iapply valOks_set vals i w h'; isplit
    · iexact Hvs
    · imodintro; iexact Hw

/-- `global_index(name)` (`0x405290`): the index of the global `name`, added if new. -/
spec_theorem global_index_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} (hcfg : Cfg f) (hrip : f .RIP = &global_index#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1616 ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ gName (f .GPR)[7]! -∗ slots ((f .GPR)[4]! - 1616) 202 -∗ globalsInv -∗
      rtWorld -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ i : Nat,
        ⌜(f' .GPR)[0]! = BitVec.ofNat 64 i ∧ i < 4096⌝ ∗
        slots ((f .GPR)[4]! - 1616) 202 ∗ globalsInv ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `install_natives()` (`0x4083b0`): bind each native's global to a fresh native-function object. -/
spec_theorem install_natives_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} (hcfg : Cfg f) (hrip : f .RIP = &install_natives#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1648 ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 1648) 206 -∗ globalsInv -∗ rtWorld -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 1648) 206 ∗ globalsInv ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
