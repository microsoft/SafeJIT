import SafeJIT.Holds
import SafeJITX86.Jit.Intf.XJState
import SafeJITX86.Jit.Intf.Model
import SafeJITX86.Jit.Traj
import SafeJITX86.Sep.Intf.VmCall
import SafeJITX86.Sep.Intf.LibcSys

/-! # `jit_compile` (`0x40b280`): its two halves

`jit_compile(fn)` is proved in two segments, as on RV64 (`SafeJIT.Jit.Intf.JcEntry`,
`JcExit`, `JcFin`):

* `xjc_main`: from the entry to `0x40b799` (the main loop is done): the frame is set up, the
  `struct J` is initialized, the prologue emitted and every bytecode instruction compiled; the
  compiler state is `xjLoopEnd i`.
* `xjc_end`: from `0x40b799` to the return: the jump fixups (giving `compile i`), and then either
  `NULL` (if the compilation failed) or the `mmap`ed code and its `JitCode`.

Unlike RV64 the x86 code stores `fn` in the `struct J` and caches `pc_map` in a register.

The frame: `T` is the entry `rsp` (the return address is at `T`); `jit_compile` pushes six
registers and allocates `0x1c8` bytes, so its `rsp` is `S = T - 504`.

| `[S, S + 0x60)` | spills (`pc` at `S`) |
| `[S + 0x60, S + 0x1c0)` | `struct J` (`fn` at `+0`, `xjSt`, padding at `+345`) |
| `[S + 0x1c0, S + 0x1c8)` | unused |
| `[S + 0x1c8, T)` | `rbx`, `rbp`, `r12` … `r15` of the caller |

Its callees use at most `2440 - 504` bytes below `S`; we give them `257` words. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The words of native stack `jit_compile` uses below its return address. -/
def xjcN : Nat := 320

/-- The `rsp` of `jit_compile`'s body, for the entry `rsp` `T`. -/
def xjcS (T : Addr) : Addr := T - 504#64

/-- `jit_compile`'s input for `fi` with the type feedback `fb`. -/
def xjcIn (fi : FnInfo) (fb : List Byte) : Jit.JIn :=
  { fc := fi.fc, consts := fi.consts, tgts := fi.tgts, fb := fb, ics := fi.icsP }

variable [G : EngineGS]

/-- The callee-saved registers `jit_compile` pushes, with the values of the caller's `f`. -/
def xjcSv (S : Addr) (f : Regs) : IP := iprop(
  ptsN (S + 0x1c8#64) (.own 1) rwPerm 8 (f .GPR)[3]! ∗ ptsN (S + 0x1d0#64) (.own 1) rwPerm 8 (f .GPR)[5]! ∗
  ptsN (S + 0x1d8#64) (.own 1) rwPerm 8 (f .GPR)[12]! ∗ ptsN (S + 0x1e0#64) (.own 1) rwPerm 8 (f .GPR)[13]! ∗
  ptsN (S + 0x1e8#64) (.own 1) rwPerm 8 (f .GPR)[14]! ∗ ptsN (S + 0x1f0#64) (.own 1) rwPerm 8 (f .GPR)[15]!)

/-- `jit_compile`'s frame, apart from the compiler state: the callee stack below `S`, the
spills, `j.fn = p`, the padding of the `struct J`, and the saved registers. -/
def xjcFr (S : Addr) (f : Regs) (p : Addr) : IP := iprop(
  slots (S - 2056#64) 257 ∗ slots S 12 ∗ ptsN (S + 0x60#64) (.own 1) rwPerm 8 p ∗
  anyBytes (S + 0x60#64 + 345#64) 7 ∗ slots (S + 0x1c0#64) 1 ∗ xjcSv S f)

variable [HG : HeapGS]

/-- **`jit_compile`, the first half** (entry → `0x40b799`): set up the frame and the
`struct J`, emit the prologue and compile every instruction. At `0x40b799`, `rsp = S`,
`r14 = fn` and `rcx` is the `pc_map`. -/
spec_theorem xjc_main {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {p : Addr}
    {fi : FnInfo} {fb : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &jit_compile#64) (hal : (f .GPR)[4]!.toNat % 16 = 8)
    (hsl : 8 * xjcN ≤ (f .GPR)[4]!.toNat) (hp : (f .GPR)[7]! = p) (hfb : fb.length = fi.fc.len) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * xjcN)) xjcN -∗ xjOs os -∗
      bytesQ fi.fbP (.own 1) rwPerm fb -∗
      (∀ g pmp, ⌜Cfg g ∧ g .RIP = 0x40b799#64 ∧ (g .GPR)[4]! = xjcS (f .GPR)[4]! ∧ (g .GPR)[14]! = p ∧
          (g .GPR)[1]! = pmp⌝ -∗
        xjcFr (xjcS (f .GPR)[4]!) f p -∗ xjOs os -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
        xjSt (xjcS (f .GPR)[4]! + 0x60#64) pmp (Jit.xjLoopEnd (xjcIn fi fb)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- **`jit_compile`, the second half** (`0x40b799` → return): the fixups, then `NULL` or the
JIT code. `hmm` is the one fact about `mmap` the proof cannot get from its specification: a
mapping ends below the bound of the step bridges (`x86JitFits`). It is false as long as
`x86JitFits` is stricter than `MmapOk` (the bridges' `TextPC` bound `0x7fff00000000` is below
`userTop`); once `TextPC` is relaxed to `userTop` it is provable and is to be discharged. -/
spec_theorem xjc_end {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f g : Regs}
    {os : OS} {pm : Perm} {Ee : Addr} {ob : List Byte} {p pmp : Addr} {fi : FnInfo} {fb : List Byte}
    (hmm : ∀ (mem : Addr) (n : Nat), MmapOk mem n → x86JitFits mem n)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40b799#64) (hal : (f .GPR)[4]!.toNat % 16 = 8)
    (hsl : 8 * xjcN ≤ (f .GPR)[4]!.toNat) (hS : (g .GPR)[4]! = xjcS (f .GPR)[4]!)
    (h14 : (g .GPR)[14]! = p) (h1 : (g .GPR)[1]! = pmp) (hpr' : pm'.r = true) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ □ vmRo Ee ob -∗
      xjcFr (xjcS (f .GPR)[4]!) f p -∗ xjOs os -∗
      xjSt (xjcS (f .GPR)[4]! + 0x60#64) pmp (Jit.xjLoopEnd (xjcIn fi fb)) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(jitOk p fi (f' .GPR)[0]! ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * xjcN)) xjcN ∗ xjOs os)) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
