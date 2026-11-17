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

/-- `jit_compile`'s frame, apart from the compiler state and the spill slot at `S` (which holds
the `pc` in the main loop): the callee stack below `S`, the other spills, `j.fn = p`, the
padding of the `struct J`, and the saved registers. -/
def xjcFr0 (S : Addr) (f : Regs) (p : Addr) : IP := iprop(
  slots (S - 2056#64) 257 ∗ slots (S + 8#64) 11 ∗ ptsN (S + 0x60#64) (.own 1) rwPerm 8 p ∗
  anyBytes (S + 0x60#64 + 345#64) 7 ∗ slots (S + 0x1c0#64) 1 ∗ xjcSv S f)

/-- `jit_compile`'s frame, apart from the compiler state. -/
def xjcFr (S : Addr) (f : Regs) (p : Addr) : IP := iprop(slots S 1 ∗ xjcFr0 S f p)

/-- The main loop's `int pc` at `S`. -/
def xjcPc (S : Addr) (pc : Nat) : IP :=
  iprop(ptsN S (.own 1) rwPerm 4 (BitVec.ofNat 32 pc) ∗ anyBytes (S + 4#64) 4)

/-- The registers at the main loop's head (`0x40b650`) and test (`0x40b78c`): `rsp = S`,
`r14 = fn`, `rcx = pc_map`. -/
def XJcL (g : Regs) (S p pmp : Addr) : Prop :=
  Cfg g ∧ (g .GPR)[4]! = S ∧ (g .GPR)[14]! = p ∧ (g .GPR)[1]! = pmp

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

/-- `jit_compile`'s entry (→ `0x40b650`, the main loop's head at `pc = 0`): the frame, the
`struct J` (zeroed, `pc_map`, `stype`, `ssrc`, `ltype` allocated, the types forgotten) and the
prologue. -/
spec_theorem xjc_entry {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {p : Addr}
    {fi : FnInfo} {fb : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &jit_compile#64) (hal : (f .GPR)[4]!.toNat % 16 = 8)
    (hsl : 8 * xjcN ≤ (f .GPR)[4]!.toNat) (hp : (f .GPR)[7]! = p) (hfb : fb.length = fi.fc.len) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * xjcN)) xjcN -∗ xjOs os -∗
      (∀ g pmp, ⌜XJcL g (xjcS (f .GPR)[4]!) p pmp ∧ g .RIP = 0x40b650#64⌝ -∗
        xjcPc (xjcS (f .GPR)[4]!) 0 -∗ xjcFr0 (xjcS (f .GPR)[4]!) f p -∗ xjOs os -∗
        xjSt (xjcS (f .GPR)[4]! + 0x60#64) pmp (Jit.xjStart (xjcIn fi fb)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- One iteration of the main loop (`0x40b650` → `0x40b78c`): compile the instruction at the
`pc` of the `n`-th step (`genStep`). -/
spec_theorem xjc_iter {E : CoPset} {Φ : Byte → IP} {f g : Regs} {os : OS} {pm : Perm} {S p pmp : Addr}
    {fi : FnInfo} {fb : List Byte} {n : Nat}
    (hg : XJcL g S p pmp) (hrip : g .RIP = 0x40b650#64) (hS : S.toNat % 16 = 0)
    (hsl : 2056 ≤ S.toNat) (hfb : fb.length = fi.fc.len)
    (hn : (Jit.xjTraj (xjcIn fi fb) n).1 < fi.fc.len) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      xjcPc S (Jit.xjTraj (xjcIn fi fb) n).1 -∗ xjcFr0 S f p -∗ xjOs os -∗
      bytesQ fi.fbP (.own 1) rwPerm fb -∗ xjSt (S + 0x60#64) pmp (Jit.xjTraj (xjcIn fi fb) n).2 -∗
      (∀ g', ⌜XJcL g' S p pmp ∧ g' .RIP = 0x40b78c#64⌝ -∗
        xjcPc S (Jit.xjTraj (xjcIn fi fb) (n + 1)).1 -∗ xjcFr0 S f p -∗ xjOs os -∗
        bytesQ fi.fbP (.own 1) rwPerm fb -∗ xjSt (S + 0x60#64) pmp (Jit.xjTraj (xjcIn fi fb) (n + 1)).2 -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}

/-- The main loop's test (`0x40b78c`): `pc < fn->len`. -/
spec_theorem xjc_test {E : CoPset} {Φ : Byte → IP} {g : Regs} {pm : Perm} {S p pmp : Addr} {fi : FnInfo}
    {pc : Nat} (hg : XJcL g S p pmp) (hrip : g .RIP = 0x40b78c#64) (hpc : pc < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ fnRo p fi -∗ xjcPc S pc -∗
      (∀ g', ⌜XJcL g' S p pmp ∧ g' .RIP = (if pc < fi.fc.len then 0x40b650#64 else 0x40b799#64)⌝ -∗
        xjcPc S pc -∗ WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}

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
