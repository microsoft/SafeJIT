import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.Sep.Model.ToStr

/-! The interface of `to_string` (`0x406350`), as on RV64 (`to_string_spec` in
`SafeJIT.Sep.Intf.ToStrArr`), stated here for its callers (`to_number`).

`to_string` is recursive through array joins: `njoining` counts the arrays being joined
(at most 1000, else `js_error`), and every level of nesting takes another 224-byte frame. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `njoining = nj` and the `joining` stack. -/
def joinSt (nj : Nat) : IP :=
  iprop(⌜nj ≤ 1000⌝ ∗ ptsN &njoining#64 (.own 1) rwPerm 4 (BitVec.ofNat 32 nj) ∗ slots &joining#64 1000)

/-- The stack words `to_string` needs below its return address at join depth `nj`. -/
def tsWx (nj : Nat) : Nat := 230 + 28 * (1000 - nj)

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `to_string(v)` (`0x406350`) at join depth `nj`: a string object (untagged pointer in RAX). -/
spec_theorem to_string_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {nj : Nat} (hcfg : Cfg f) (hrip : f .RIP = &to_string#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * tsWx nj ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * tsWx nj)) (tsWx nj) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ cs, objAt (f' .GPR)[0]! (.str cs) ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * tsWx nj)) (tsWx nj) ∗ rtWorld ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
