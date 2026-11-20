import SafeJITX86.SpecParam
import SafeJIT.Holds
import SafeJITX86.Jit.Intf.XJc
import SafeJITX86.Sep.Intf.Disasm

/-! # `jit_compile`'s debugging output (`opt.trace_jit`, `opt.dump_jit`)

The interface of `SafeJITX86.Jit.XJcDbg`, as on RV64 (`SafeJIT.Jit.Intf.JcDbg`):

* `xjc_ftr` (`0x40ed26` → `0x40ed33`): a failed compilation's `trace_jit` line
  `[jit] failed to compile %s`;
* `xjc_dbg` (`0x40ffa1` → `0x40ed36`): a successful compilation's `trace_jit` line and the
  `dump_jit` listing (`dump_jit` in `src/x86_64/jit.c`, inlined): the header, then for every
  instruction start the bytes of its machine code (16 per line), the instruction
  (`disasm_insn`), its type feedback and code-generation strategy (`strategy_names`), and
  finally the code of the shared exits.

Both print to `stderr` and only need the runtime's world; the dump reads the mapped code `C`
(at `v`, the `JitCode`'s `code` at `R`), `pc_map` (`P`, at `pmp`), the function's bytecode and
type feedback, and the frame slots of `xjdFr`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The frame slots of `jit_compile` the dump uses (`S` is its `rsp`): the spills at `S`,
`S + 8`, `S + 0x18` … `S + 0x30` and `S + 0x40` … `S + 0x58`, the code length `n` at `S + 0x3c`,
`j.fn = p` at `S + 0x60` and `j.nguards_total = gt` at `S + 0x19c`. -/
def xjdFr (S p : Addr) (n : Nat) (gt : BitVec 32) : IP := iprop(
  slots S 1 ∗ slots (S + 8#64) 1 ∗ slots (S + 0x18#64) 4 ∗
  ptsN (S + 0x3c#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) ∗ slots (S + 0x40#64) 4 ∗
  ptsN (S + 0x60#64) (.own 1) rwPerm 8 p ∗ ptsN (S + 0x19c#64) (.own 1) rwPerm 4 gt)

/-- The registers the debugging output keeps: `rsp` and the callee-saved ones but `rbx`, `r13`,
`r14` (which `jit_compile`'s epilogue restores). -/
def XjdK (G0 G1 : Vector (BitVec 64) 16) : Prop :=
  G1[4]! = G0[4]! ∧ G1[5]! = G0[5]! ∧ G1[12]! = G0[12]! ∧ G1[15]! = G0[15]!

variable [HG : HeapGS]

/-- `0x40ed26` → `0x40ed33`: if `opt.trace_jit`, print `[jit] failed to compile <name>` to
`stderr`; `rsp = S` (16-aligned), `r14 = fn`. -/
spec_theorem xjc_ftr {E : CoPset} {Φ : Byte → IP} {g : Regs} {pm : Perm} {Ee : Addr} {ob : List Byte}
    {S p : Addr} {fi : FnInfo}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ed26#64) (hS : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (hal : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) :
    ⊢ □ rtCtx pm -∗ □ vmRo Ee ob -∗ □ objAt p (.fn fi) -∗ slots (S - 2056#64) 257 -∗ rtWorld -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40ed33#64 ∧ XjdK (g .GPR) (g' .GPR)⌝ -∗
        slots (S - 2056#64) 257 -∗ rtWorld -∗ WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}

/-- `0x40ffa1` → `0x40ed36`: `opt.trace_jit`'s line and `opt.dump_jit`'s listing of the
compiled function `p`, whose machine code `C` is mapped at `v` (`*R = v`) and whose `pc_map`
`P` is at `pmp`; `rsp = S`, `rbp = pmp`, `r10d = 0`, `r12 = R`, `r14 = fn`. The `K` words of
native stack below `S` cover `disasm_insn`'s. -/
spec_theorem xjc_dbg {E : CoPset} {Φ : Byte → IP} {g : Regs} {pm : Perm} {Ee : Addr} {ob : List Byte}
    {S p pmp R v : Addr} {fi : FnInfo} {pc : Perm} {C : List Byte} {P : List Int} {gt : BitVec 32}
    {nj K : Nat}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ffa1#64) (hS : (g .GPR)[4]! = S) (h5 : (g .GPR)[5]! = pmp)
    (h10 : (g .GPR)[10]!.setWidth 32 = 0#32) (h12 : (g .GPR)[12]! = R) (h14 : (g .GPR)[14]! = p)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hKd : diWx nj + 1 ≤ K) (hK1 : 197 ≤ K)
    (hpc : pc.r = true) (hC : C.length < 2 ^ 29) (hP : P.length = fi.fc.len) (hL : fi.fc.len ≤ 65535)
    (hPv : ∀ (t : Nat) (w : Int), P[t]? = some w → 0 ≤ w → w ≤ C.length ∧ 0 ≤ fi.fc.depthAt t)
    (hP1 : ∀ w ∈ P, -1 ≤ w ∧ w < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ □ objAt p (.fn fi) -∗ □ ptsN R .discard rwPerm 8 v -∗
      □ bytesQ v .discard pc C -∗ bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
      xjdFr S p C.length gt -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗
      joinSt nj -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40ed36#64 ∧ XjdK (g .GPR) (g' .GPR)⌝ -∗
        bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗ xjdFr S p C.length gt -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
