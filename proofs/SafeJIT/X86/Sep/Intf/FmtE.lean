import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Fmt
import SafeJIT.X86.Sep.Intf.Bignum
import SafeJIT.Sep.Model.FmtE

/-! The interface of `SafeJIT.X86.Sep.FmtE`, as on RV64 (`SafeJIT.Sep.Intf.FmtE`): `%e`'s
`fmt_e`.  The double arrives in the low 64 bits of XMM0. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `fmt_e`'s static big integer `x`. -/
abbrev eBn : Addr := &x#64
/-- `fmt_e`'s static digit buffer `edig` (780 bytes). -/
abbrev eDig : Addr := &edig#64

/-- The double argument of `fmt_e`: the low 64 bits of XMM0. -/
abbrev xmm0d (f : Regs) : BitVec 64 := (f .ZMM)[0]!.extractLsb' 0 64

/-- `fmt_e`'s output contains an `e`: lowercase (EDX = 0) and a finite argument. -/
def EWant (f : Regs) : Prop :=
  (f .GPR)[2]!.setWidth 32 = 0 ∧ xmm0d f >>> 52#6 &&& 2047#64 ≠ 2047#64

/-- `fmt_e`'s NaN/infinity strings `"nan"`, `"inf"`, `"INF"`, `"NAN"`. -/
abbrev eStrs (pm : Perm) : IP :=
  iprop(bytesQ &"nan"#64 .discard pm [110, 97, 110] ∗ bytesQ &"inf"#64 .discard pm [105, 110, 102] ∗
    bytesQ &"INF"#64 .discard pm [73, 78, 70] ∗ bytesQ &"NAN"#64 .discard pm [78, 65, 78])

/-- `fmt_e(o, spec, v, upper)`: `%e`, emitting at most `eMax width prec` bytes, including an
`e` when lowercase and finite. -/
spec_theorem fmt_e_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {acc : List Byte} {r : Nat} {left zero : BitVec 32} {width : BitVec 64} {prec : BitVec 32}
    {pm : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = &fmt_e#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hpm : pm.r = true) (hr : eMax width prec ≤ r) (hr64 : r < 2 ^ 64) :
    ⊢ textCode -∗ □ bytesQ &"."#64 .discard pm [46] -∗ □ bytesQ &"--"+0x1#64 .discard pm [45] -∗
      □ eStrs pm -∗ □ padRo pm -∗ slots ((f .GPR)[4]! - 1200) 150 -∗ osIs os -∗
      sinkAt os (f .GPR)[7]! acc r -∗ specAt (f .GPR)[6]! left zero width -∗
      ptsN ((f .GPR)[6]! + 16) (.own 1) rwPerm 4 prec -∗ bnAt eBn -∗ anyBytes eDig 780 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(∃ os' out zero',
        ⌜SameFds os os' ∧ out.length ≤ eMax width prec ∧ (EWant f → (101#8 : Byte) ∈ out)⌝ ∗
        slots ((f .GPR)[4]! - 1200) 150 ∗ osIs os' ∗ sinkAt os' (f .GPR)[7]! (acc ++ out) (r - out.length) ∗
        specAt (f .GPR)[6]! left zero' width ∗ ptsN ((f .GPR)[6]! + 16) (.own 1) rwPerm 4 prec ∗
        bnAt eBn ∗ anyBytes eDig 780)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
