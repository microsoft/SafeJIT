import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Call
import SafeJIT.Sep.Model.Bignum

/-! The interface of `SafeJIT.X86.Sep.Bignum` (`strtod`'s bignum helpers), as on RV64
(`SafeJIT.Sep.Intf.Bignum`): each routine keeps its (separate) bignums well formed. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `__bn_set(a, v)`. -/
spec_theorem bn_set_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &__bn_set#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bnAt (f .GPR)[7]! -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(bnAt (f .GPR)[7]!)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `__bn_muladd(a, m, add)`: `a = a*m + add`, or `-1` on overflow. It also keeps `rdi` and
`r11`: `__bn_mulpow` (compiled with interprocedural register allocation) relies on that. -/
spec_theorem bn_muladd_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &__bn_muladd#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bnAt (f .GPR)[7]! -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(bnAt (f .GPR)[7]! ∗
        ⌜(f' .GPR)[7]! = (f .GPR)[7]! ∧ (f' .GPR)[11]! = (f .GPR)[11]!⌝)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `__bn_mulpow(a, base, k)`: `a *= base^k`, or `-1` on overflow. -/
spec_theorem bn_mulpow_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &__bn_mulpow#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bnAt (f .GPR)[7]! -∗ slots ((f .GPR)[4]! - 32) 4 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(bnAt (f .GPR)[7]! ∗ slots ((f .GPR)[4]! - 32) 4)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `__bn_shl(a, s)`: `a <<= s`, or `-1` on overflow. -/
spec_theorem bn_shl_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &__bn_shl#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bnAt (f .GPR)[7]! -∗ slots ((f .GPR)[4]! - 16) 2 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(bnAt (f .GPR)[7]! ∗ slots ((f .GPR)[4]! - 16) 2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `__bn_shr1(a)`: `a >>= 1`. -/
spec_theorem bn_shr1_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &__bn_shr1#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bnAt (f .GPR)[7]! -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(bnAt (f .GPR)[7]!)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `__bn_divsmall(a, d)`: `a /= d`, returning the remainder.  `d ≠ 0` (else `div` traps). -/
spec_theorem bn_divsmall_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &__bn_divsmall#64) (hpr' : pm'.r = true)
    (hd : BitVec.setWidth 32 (f .GPR)[6]! ≠ 0) :
    ⊢ textCode -∗ bnAt (f .GPR)[7]! -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(bnAt (f .GPR)[7]!)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `__bn_bitlen(a)`: the bit length of `a`. -/
spec_theorem bn_bitlen_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &__bn_bitlen#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bnAt (f .GPR)[7]! -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(bnAt (f .GPR)[7]!)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `__bn_cmp(a, b)`: three-way comparison of two separate bignums. -/
spec_theorem bn_cmp_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &__bn_cmp#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bnAt (f .GPR)[7]! -∗ bnAt (f .GPR)[6]! -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(bnAt (f .GPR)[7]! ∗ bnAt (f .GPR)[6]!)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `__bn_sub(a, b)`: `a -= b` for separate bignums. -/
spec_theorem bn_sub_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &__bn_sub#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bnAt (f .GPR)[7]! -∗ bnAt (f .GPR)[6]! -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(bnAt (f .GPR)[7]! ∗ bnAt (f .GPR)[6]!)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
