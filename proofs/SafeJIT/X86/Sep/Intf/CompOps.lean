import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompState
import SafeJIT.Sep.Model.CompOps

/-! The interface of `SafeJIT.X86.Sep.CompOps`, as on RV64 (`SafeJIT.Sep.Intf.CompOps`):
`emit_op` (the IPA clone `emit_op.isra.0(c, op)`), `emit_byte` on the whole emitter state,
`emit_jump` and `emit_jump_back` (`patch_jump` is in `SafeJIT.X86.Sep.Intf.CompPatchJump`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `emit_op.isra.0(c, op)` (`0x401b00`): `emit_op_effect` with `op`'s stack effect. -/
spec_theorem emit_op_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {fa : Addr} {fn : List Byte} {s : Addr} {e : Em} {op : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &emit_op#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1872 ≤ (f .GPR)[4]!.toNat)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots ((f .GPR)[4]! - 1864) 233 -∗ rtWorld -∗
      ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜e.sp - cPops op + cPushes op ≤ 30000⌝ ∗ slots ((f .GPR)[4]! - 1864) 233 ∗ rtWorld ∗ cpVarsF fa ∗ ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s ∗
        emAt s (e.emitOpEffect op (cPops op) (cPushes op)))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `emit_byte.isra.0(fs, b)` (`0x4019c0`) on the whole emitter state. -/
spec_theorem emit_byte_em {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {fa : Addr} {fn : List Byte} {e : Em}
    (hcfg : Cfg f) (hrip : f .RIP = &emit_byte#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1832 ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots ((f .GPR)[4]! - 1824) 228 -∗ rtWorld -∗
      emAt (f .GPR)[7]! e -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 1824) 228 ∗ rtWorld ∗ cpVarsF fa ∗
        emAt (f .GPR)[7]! (e.emitByte ((f .GPR)[6]!.setWidth 8)))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `emit_jump(c, op)` (`0x401be0`): a jump with a placeholder operand; returns the operand's
position. -/
spec_theorem emit_jump_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {fa : Addr} {fn : List Byte} {s : Addr} {e : Em} {op : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &emit_jump#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1888 ≤ (f .GPR)[4]!.toNat)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots ((f .GPR)[4]! - 1880) 235 -∗ rtWorld -∗
      ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜(f' .GPR)[0]! = BitVec.ofNat 64 (e.len + 1) ∧ e.sp - cPops op + cPushes op ≤ 30000⌝ ∗ slots ((f .GPR)[4]! - 1880) 235 ∗ rtWorld ∗ cpVarsF fa ∗ ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s ∗
        emAt s (e.emitIns op (cPops op) (cPushes op) (Em.u16b 65535)))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `emit_jump_back(c, t)` (`0x401d20`): a jump to `t`, which becomes a jump target. -/
spec_theorem emit_jump_back_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {fa : Addr} {fn : List Byte} {s : Addr} {e : Em} {tg : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &emit_jump_back#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1896 ≤ (f .GPR)[4]!.toNat)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 tg) (ht : tg < e.len + 3) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots ((f .GPR)[4]! - 1888) 236 -∗ rtWorld -∗
      ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜e.sp ≤ 30000⌝ ∗ slots ((f .GPR)[4]! - 1888) 236 ∗ rtWorld ∗ cpVarsF fa ∗
        ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s ∗ emAt s (e.jumpBack tg))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
