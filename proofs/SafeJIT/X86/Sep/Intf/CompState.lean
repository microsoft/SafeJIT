import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompErr
import SafeJIT.Sep.CompEm
import SafeJIT.Sep.Model.CompState

/-! The interface of `SafeJIT.X86.Sep.CompState`, as on RV64 (`SafeJIT.Sep.Intf.CompState`):
`xrealloc` on a growable buffer, `emit_byte` and `emit_op_effect`.

On x86 `emit_byte` and `emit_op_effect` are the IPA clones `emit_byte.isra.0(fs, b)` (the
`FnState` in RDI, the byte in SIL) and `emit_op_effect.isra.0(c, op, pops, pushes)` (`c` in RDI,
`c->fs` at `c + 128`, and `op`, `pops`, `pushes` in ESI, EDX, ECX). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `xrealloc(p, n)` (`0x4061b0`) on a growable buffer, `0 < n`. -/
spec_theorem xrealloc_gbuf {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {cap n : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &xrealloc#64) (hpr' : pm'.r = true)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 n) (hn : bs.length ≤ n) (hn0 : 0 < n) (hn1 : n < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 144) 18 -∗ rtWorld -∗ gbuf (f .GPR)[7]! cap bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        slots ((f .GPR)[4]! - 144) 18 ∗ rtWorld ∗ gbuf (f' .GPR)[0]! n bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `emit_byte.isra.0(fs, b)` (`0x4019c0`): append `b` to the code (with an unknown depth and no
jump target), growing the buffers if full; a syntax error once the function has `0xffff` bytes. -/
spec_theorem emit_byte_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {fa : Addr} {fn : List Byte} {code tgt : List Byte} {depth : List (BitVec 16)}
    (hcfg : Cfg f) (hrip : f .RIP = &emit_byte#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1832 ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots ((f .GPR)[4]! - 1824) 228 -∗ rtWorld -∗
      bufAt (f .GPR)[7]! code depth tgt -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 1824) 228 ∗ rtWorld ∗ cpVarsF fa ∗
        bufAt (f .GPR)[7]! (code ++ [(f .GPR)[6]!.setWidth 8]) (depth ++ [-1]) (tgt ++ [0]))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `emit_op_effect.isra.0(c, op, pops, pushes)` (`0x401a80`): emit `op`, recording the depth
before it and the pending jump target; a syntax error if the depth after it exceeds `30000`. -/
spec_theorem emit_op_effect_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {s : Addr} {e : Em} {op pops pushes : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &emit_op_effect#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1864 ≤ (f .GPR)[4]!.toNat)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pops)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 pushes) (hop : op < 256) (hpo : pops ≤ e.sp)
    (hpu : pushes ≤ 4) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots ((f .GPR)[4]! - 1856) 232 -∗ rtWorld -∗
      ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        ⌜e.sp - pops + pushes ≤ 30000⌝ ∗ slots ((f .GPR)[4]! - 1856) 232 ∗ rtWorld ∗ cpVarsF fa ∗
        ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s ∗ emAt s (e.emitOpEffect op pops pushes))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
