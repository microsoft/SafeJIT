import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Jit.Intf.XGenTop
import SafeJIT.X86.Sep.Intf.Disasm

/-! # `compile_pass`'s debugging output (`opt.trace_jit`, `opt.dump_jit`)

The interface of `compile_pass`'s (inlined) debugging output, as on RV64
(`SafeJIT.Jit.Intf.JcDbg`), for the current binary:

* `xcp_ftr` (`0x4119f8` → `0x411960`): a failed compilation's `trace_jit` line
  `[jit] failed to compile %s`;
* `xcp_dbg` (`0x4117f0`, after `install_code` returned `R` → `0x411963` with `r15 = R`, or
  `0x411960`): the `trace_jit` line and the `dump_jit` listing (`dump_jit` in
  `src/x86_64/jit.c`): the header, then for every instruction start the bytes of its machine
  code (16 per line), the instruction (`disasm_insn`), its type feedback and code-generation
  strategy, and the code of the shared exits.

Both print to `stderr` and only need the runtime's world; the dump reads the mapped code `C`
(`xicOut R C`), `pc_map` (`P`, at `pmp`), the function's bytecode and type feedback, and the
frame slots of `xcpDbgFr`. `C` and `P` are those of the model's compilation of some `i` with
`i.fc = fi.fc` (the facts the dump needs about them are model lemmas). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The frame slots of `compile_pass` the dump uses (`S` is its `rsp`): the spills at
`S … S + 0x30`, and of the `struct J` at `S + 0x30`: `fn = p`, `len = n` (`S + 0x40`),
`pc_map = pmp` (`S + 0x48`) and `nguards_total = gt` (`S + 0x16c`). -/
def xcpDbgFr (S p pmp : Addr) (n : Nat) (gt : BitVec 32) : IP := iprop(
  slots S 6 ∗ ptsN (S + 0x30#64) (.own 1) rwPerm 8 p ∗
  ptsN (S + 0x40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) ∗
  ptsN (S + 0x48#64) (.own 1) rwPerm 8 pmp ∗ ptsN (S + 0x16c#64) (.own 1) rwPerm 4 gt)

variable [HG : HeapGS]

/-- `0x4119f8` → `0x411960`: if `opt.trace_jit`, print `[jit] failed to compile <name>` to
`stderr`; `rsp = S` (16-aligned), `rbp = fn`. -/
spec_theorem xcp_ftr {E : CoPset} {Φ : Byte → IP} {g : Regs} {pm : Perm} {Ee : Addr} {ob : List Byte}
    {S p : Addr} {fi : FnInfo}
    (hcfg : Cfg g) (hrip : g .RIP = 0x4119f8#64) (hS : (g .GPR)[4]! = S) (h5 : (g .GPR)[5]! = p)
    (hal : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) :
    ⊢ □ rtCtx pm -∗ □ vmRo Ee ob -∗ □ objAt p (.fn fi) -∗ slots (S - 2056#64) 257 -∗ rtWorld -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x411960#64 ∧ (g' .GPR)[4]! = S⌝ -∗
        slots (S - 2056#64) 257 -∗ rtWorld -∗ WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}

/-- `0x4117f0` → `0x411963` (with `r15 = R`) or `0x411960`: `opt.trace_jit`'s line and
`opt.dump_jit`'s listing of the compiled function `p`, `install_code`'s result `R` in `rax`;
`rsp = S`, `rbp = fn`. The `K` words of native stack below `S` cover `disasm_insn`'s. -/
spec_theorem xcp_dbg {E : CoPset} {Φ : Byte → IP} {g : Regs} {pm : Perm} {Ee : Addr} {ob : List Byte}
    {S p pmp R : Addr} {fi : FnInfo} {i : Jit.JIn} {gt : BitVec 32} {nj K : Nat}
    (hcfg : Cfg g) (hrip : g .RIP = 0x4117f0#64) (hS : (g .GPR)[4]! = S) (h5 : (g .GPR)[5]! = p)
    (h0 : (g .GPR)[0]! = R)
    (hal : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hKd : diWx nj + 1 ≤ K) (hK1 : 197 ≤ K)
    (hi : i.fc = fi.fc) (hfl : (Jit.compile i).failed = false)
    (hC : (Jit.compile i).buf.length < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ □ objAt p (.fn fi) -∗ □ xicOut R (Jit.compile i).buf -∗
      mblock pmp (4 * (Jit.compile i).pcMap.length) (xjI32 ((Jit.compile i).pcMap.map (BitVec.ofInt 32))) -∗
      xcpDbgFr S p pmp (Jit.compile i).buf.length gt -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗
      rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ g', ⌜Cfg g' ∧ (g' .RIP = 0x411963#64 ∧ (g' .GPR)[15]! = R ∨ g' .RIP = 0x411960#64) ∧
          (g' .GPR)[4]! = S⌝ -∗
        mblock pmp (4 * (Jit.compile i).pcMap.length) (xjI32 ((Jit.compile i).pcMap.map (BitVec.ofInt 32))) -∗
        xcpDbgFr S p pmp (Jit.compile i).buf.length gt -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗
        rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
