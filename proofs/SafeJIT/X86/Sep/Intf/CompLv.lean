import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompState
import SafeJIT.Sep.Model.CompLv

/-! The interface of `SafeJIT.X86.Sep.CompLv`, as on RV64 (`SafeJIT.Sep.Intf.CompLv`): `load_lv`
and `store_lv`.  The lvalue (kind in the low, index in the high 32 bits) is passed in RSI. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `load_lv(c, lv)` (`0x4023e0`), with `lv` of kind `kd` and index `i`. -/
spec_theorem load_lv_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {fa : Addr} {fn : List Byte} {s : Addr} {e : Em} {kd : BitVec 32} {i : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &load_lv#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1936 ≤ (f .GPR)[4]!.toNat)
    (hk : (f .GPR)[6]!.extractLsb' 0 32 = kd) (hi : (f .GPR)[6]!.extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hi16 : i < 2 ^ 16) (hpo : kd = 3#32 → 2 ≤ e.sp) (hp4 : kd = 4#32 → 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ lvCs s e -∗ cpVarsF fa -∗
      slots ((f .GPR)[4]! - 1928) 241 -∗ rtWorld -∗
      ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        slots ((f .GPR)[4]! - 1928) 241 ∗ rtWorld ∗ cpVarsF fa ∗
        ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s ∗ emAt s (lvLoad e kd i) ∗ lvCs s (lvLoad e kd i))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `store_lv(c, lv)` (`0x402230`), with `lv` of kind `kd` and index `i`: a syntax error unless
`kd` is `1` to `4` (and for `.length`). -/
spec_theorem store_lv_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {fa : Addr} {fn : List Byte} {s : Addr} {e : Em} {kd : BitVec 32} {i : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &store_lv#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1936 ≤ (f .GPR)[4]!.toNat)
    (hk : (f .GPR)[6]!.extractLsb' 0 32 = kd) (hi : (f .GPR)[6]!.extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hi16 : i < 2 ^ 16)
    (h1 : 1 ≤ e.sp) (h3 : kd = 3#32 → 3 ≤ e.sp) (h4 : kd = 4#32 → 2 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ lvCs s e -∗ cpVarsF fa -∗
      slots ((f .GPR)[4]! - 1928) 241 -∗ rtWorld -∗
      ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        slots ((f .GPR)[4]! - 1928) 241 ∗ rtWorld ∗ cpVarsF fa ∗
        ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s ∗ emAt s (lvStore e kd i) ∗ lvCs s (lvStore e kd i))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
