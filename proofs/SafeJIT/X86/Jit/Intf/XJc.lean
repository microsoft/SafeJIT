import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Jit.Intf.XJState
import SafeJIT.X86.Jit.Intf.Model
import SafeJIT.X86.Jit.Traj
import SafeJIT.X86.Sep.Intf.VmCall
import SafeJIT.X86.Sep.Intf.LibcSys

/-! # `jit_compile` (`0x40e780`): its two halves

`jit_compile(fn)` is proved in two segments, as on RV64 (`SafeJIT.Jit.Intf.JcEntry`,
`JcExit`, `JcFin`):

* `xjc_main`: from the entry to `0x40ec99` (the main loop is done): the frame is set up, the
  `struct J` is initialized, the prologue emitted and every bytecode instruction compiled; the
  compiler state is `xjLoopEnd i`.
* `xjc_end`: from `0x40ec99` to the return: the jump fixups (giving `compile i`), and then either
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

/-- The part of `jit_compile`'s frame that is not a spill: the callee stack below `S`, `j.fn = p`,
the padding of the `struct J`, and the saved registers. -/
def xjcFr1 (S : Addr) (f : Regs) (p : Addr) : IP := iprop(
  slots (S - 2056#64) 257 ∗ ptsN (S + 0x60#64) (.own 1) rwPerm 8 p ∗
  anyBytes (S + 0x60#64 + 345#64) 7 ∗ slots (S + 0x1c0#64) 1 ∗ xjcSv S f)

/-- `jit_compile`'s frame, apart from the compiler state and the spill slot at `S` (which holds
the `pc` in the main loop). -/
def xjcFr0 (S : Addr) (f : Regs) (p : Addr) : IP := iprop(slots (S + 8#64) 11 ∗ xjcFr1 S f p)

/-- `jit_compile`'s frame, apart from the compiler state. -/
def xjcFr (S : Addr) (f : Regs) (p : Addr) : IP := iprop(slots S 1 ∗ xjcFr0 S f p)

/-- The main loop's `int pc` at `S`. -/
def xjcPc (S : Addr) (pc : Nat) : IP :=
  iprop(ptsN S (.own 1) rwPerm 4 (BitVec.ofNat 32 pc) ∗ anyBytes (S + 4#64) 4)

/-- The registers at the main loop's head (`0x40eb50`) and test (`0x40ec8c`): `rsp = S`,
`r14 = fn`, `rcx = pc_map`. -/
def XJcL (g : Regs) (S p pmp : Addr) : Prop :=
  Cfg g ∧ (g .GPR)[4]! = S ∧ (g .GPR)[14]! = p ∧ (g .GPR)[1]! = pmp

/-- `j.buf`, `j.len`, `j.cap` with the buffer at `b`. -/
def xjBufAt (j b : Addr) (bs : List Byte) : IP := iprop(∃ cap : Nat,
  ⌜cap ≤ max 4096 (2 * bs.length) ∧ bs.length < 2 ^ 29⌝ ∗
  ptsN (j + 8#64) (.own 1) rwPerm 8 b ∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) ∗
  ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf b cap bs)

/-- `j.fix`, `j.nfix`, `j.cap_fix` with the array at `fx`. -/
def xjFixAt (j fx : Addr) (F : List (Nat × Nat)) : IP := iprop(∃ cap : Nat,
  ⌜cap ≤ max 64 (2 * F.length) ∧ F.length < 2 ^ 27 ∧ ∀ f ∈ F, f.1 < 2 ^ 31 ∧ f.2 < 2 ^ 31⌝ ∗
  ptsN (j + 32#64) (.own 1) rwPerm 8 fx ∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) ∗
  ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf fx (8 * cap) (xjI32 (xjFixW F)))

/-- `xjSt` with the code buffer at `b` and the fixups at `fx`. -/
def xjStP (j pmp b fx : Addr) (s : Jit.JS) : IP :=
  iprop(xjBufAt j b s.buf ∗ xjPcMap j pmp s.pcMap ∗ xjFixAt j fx s.fix ∗ xjDE j s.deoptExit s.epilogue ∗
    xjGuards j s.guards s.nguardsTotal ∗ xjTypes j s.stype s.ssrc s.ltype ∗ xjFailed j s.failed)

/-- `jit_compile`'s frame after the fixups: the code buffer `b` is spilled at `S + 0x10`. -/
def xjcFrE (S : Addr) (f : Regs) (p b : Addr) : IP := iprop(slots S 1 ∗ slots (S + 8#64) 1 ∗
  ptsN (S + 0x10#64) (.own 1) rwPerm 8 b ∗ slots (S + 0x18#64) 9 ∗ xjcFr1 S f p)

variable [HG : HeapGS]

theorem xjc_objAt_fnRo {p : Addr} {fi : FnInfo} : objAt p (.fn fi) ⊢ fnRo p fi := by
  unfold objAt objRo
  simp only [objRest]
  iintro ⟨-, -, -, -, H, -⟩
  iexact H

/-- **`jit_compile`, the first half** (entry → `0x40ec99`): set up the frame and the
`struct J`, emit the prologue and compile every instruction. At `0x40ec99`, `rsp = S`,
`r14 = fn` and `rcx` is the `pc_map`. -/
spec_theorem xjc_main {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {p : Addr}
    {fi : FnInfo} {fb : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &jit_compile#64) (hal : (f .GPR)[4]!.toNat % 16 = 8)
    (hsl : 8 * xjcN ≤ (f .GPR)[4]!.toNat) (hp : (f .GPR)[7]! = p) (hfb : fb.length = fi.fc.len) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * xjcN)) xjcN -∗ xjOs os -∗
      bytesQ fi.fbP (.own 1) rwPerm fb -∗
      (∀ g pmp, ⌜Cfg g ∧ g .RIP = 0x40ec99#64 ∧ (g .GPR)[4]! = xjcS (f .GPR)[4]! ∧ (g .GPR)[14]! = p ∧
          (g .GPR)[1]! = pmp⌝ -∗
        xjcFr (xjcS (f .GPR)[4]!) f p -∗ xjOs os -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
        xjSt (xjcS (f .GPR)[4]! + 0x60#64) pmp (Jit.xjLoopEnd (xjcIn fi fb)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `jit_compile`'s entry (→ `0x40eb50`, the main loop's head at `pc = 0`): the frame, the
`struct J` (zeroed, `pc_map`, `stype`, `ssrc`, `ltype` allocated, the types forgotten) and the
prologue. -/
spec_theorem xjc_entry {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {p : Addr}
    {fi : FnInfo} {fb : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &jit_compile#64) (hal : (f .GPR)[4]!.toNat % 16 = 8)
    (hsl : 8 * xjcN ≤ (f .GPR)[4]!.toNat) (hp : (f .GPR)[7]! = p) (hfb : fb.length = fi.fc.len) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * xjcN)) xjcN -∗ xjOs os -∗
      (∀ g pmp, ⌜XJcL g (xjcS (f .GPR)[4]!) p pmp ∧ g .RIP = 0x40eb50#64⌝ -∗
        xjcPc (xjcS (f .GPR)[4]!) 0 -∗ xjcFr0 (xjcS (f .GPR)[4]!) f p -∗ xjOs os -∗
        xjSt (xjcS (f .GPR)[4]! + 0x60#64) pmp (Jit.xjStart (xjcIn fi fb)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- One iteration of the main loop (`0x40eb50` → `0x40ec8c`): compile the instruction at the
`pc` of the `n`-th step (`genStep`). -/
spec_theorem xjc_iter {E : CoPset} {Φ : Byte → IP} {f g : Regs} {os : OS} {pm : Perm} {S p pmp : Addr}
    {fi : FnInfo} {fb : List Byte} {n : Nat}
    (hg : XJcL g S p pmp) (hrip : g .RIP = 0x40eb50#64) (hS : S.toNat % 16 = 0)
    (hsl : 2056 ≤ S.toNat) (hfb : fb.length = fi.fc.len)
    (hn : (Jit.xjTraj (xjcIn fi fb) n).1 < fi.fc.len) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      xjcPc S (Jit.xjTraj (xjcIn fi fb) n).1 -∗ xjcFr0 S f p -∗ xjOs os -∗
      bytesQ fi.fbP (.own 1) rwPerm fb -∗ xjSt (S + 0x60#64) pmp (Jit.xjTraj (xjcIn fi fb) n).2 -∗
      (∀ g', ⌜XJcL g' S p pmp ∧ g' .RIP = 0x40ec8c#64⌝ -∗
        xjcPc S (Jit.xjTraj (xjcIn fi fb) (n + 1)).1 -∗ xjcFr0 S f p -∗ xjOs os -∗
        bytesQ fi.fbP (.own 1) rwPerm fb -∗ xjSt (S + 0x60#64) pmp (Jit.xjTraj (xjcIn fi fb) (n + 1)).2 -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}

/-- The main loop's test (`0x40ec8c`): `pc < fn->len`. -/
spec_theorem xjc_test {E : CoPset} {Φ : Byte → IP} {g : Regs} {pm : Perm} {S p pmp : Addr} {fi : FnInfo}
    {pc : Nat} (hg : XJcL g S p pmp) (hrip : g .RIP = 0x40ec8c#64) (hpc : pc < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ fnRo p fi -∗ xjcPc S pc -∗
      (∀ g', ⌜XJcL g' S p pmp ∧ g' .RIP = (if pc < fi.fc.len then 0x40eb50#64 else 0x40ec99#64)⌝ -∗
        xjcPc S pc -∗ WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}

/-- The jump fixups (`0x40ec99` → `0x40fece`, or `0x40ed26` if one failed): patch the `rel32` of
every `(at, target_pc)` in `j.fix` with `pc_map[target_pc]`, giving `compile i`. -/
spec_theorem xjc_fix {E : CoPset} {Φ : Byte → IP} {f g : Regs} {pm : Perm} {p pmp : Addr} {fi : FnInfo}
    {fb : List Byte} (hcfg : Cfg g) (hrip : g .RIP = 0x40ec99#64) (hS : (g .GPR)[4]! = xjcS (f .GPR)[4]!)
    (h14 : (g .GPR)[14]! = p) (h1 : (g .GPR)[1]! = pmp) :
    ⊢ □ rtCtx pm -∗ □ fnRo p fi -∗ xjcFr (xjcS (f .GPR)[4]!) f p -∗
      xjSt (xjcS (f .GPR)[4]! + 0x60#64) pmp (Jit.xjLoopEnd (xjcIn fi fb)) -∗
      (∀ g' b fx, ⌜Cfg g' ∧ (g' .GPR)[4]! = xjcS (f .GPR)[4]! ∧ (g' .GPR)[14]! = p ∧ (g' .GPR)[5]! = pmp ∧
          (g' .GPR)[15]! = fx ∧
          (g' .RIP = 0x40fece#64 ∨ (g' .RIP = 0x40ed26#64 ∧ (Jit.compile (xjcIn fi fb)).failed = true))⌝ -∗
        xjcFrE (xjcS (f .GPR)[4]!) f p b -∗
        xjStP (xjcS (f .GPR)[4]! + 0x60#64) pmp b fx (Jit.compile (xjcIn fi fb)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}

/-- The end of `jit_compile` (`0x40fece`, or the failure path `0x40ed26`): `NULL` if the
compilation failed, else `mmap` the code and build its `JitCode`; the debugging output
(`opt.trace_jit`, `opt.dump_jit`); free the compiler state. The native stack below the frame
(`jcW - xjcN` words) is for the debugging output. -/
spec_theorem xjc_fin {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f g : Regs}
    {nj : Nat} {pm : Perm} {Ee : Addr} {ob : List Byte} {p pmp b fx : Addr} {fi : FnInfo} {fb : List Byte}
    (hcfg : Cfg g) (hal : (f .GPR)[4]!.toNat % 16 = 8)
    (hsl : 8 * jcW ≤ (f .GPR)[4]!.toNat) (hS : (g .GPR)[4]! = xjcS (f .GPR)[4]!)
    (h14 : (g .GPR)[14]! = p) (h5 : (g .GPR)[5]! = pmp) (h15 : (g .GPR)[15]! = fx)
    (hrip : g .RIP = 0x40fece#64 ∨ (g .RIP = 0x40ed26#64 ∧ (Jit.compile (xjcIn fi fb)).failed = true))
    (hpr' : pm'.r = true) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt p (.fn fi) -∗ □ vmRo Ee ob -∗
      xjcFrE (xjcS (f .GPR)[4]!) f p b -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * jcW)) (jcW - xjcN) -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      xjStP (xjcS (f .GPR)[4]! + 0x60#64) pmp b fx (Jit.compile (xjcIn fi fb)) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(jitOk p fi (f' .GPR)[0]! ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * xjcN)) xjcN ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * jcW)) (jcW - xjcN) ∗ rtWorld ∗ globalsInv ∗ joinSt nj)) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}

/-- **`jit_compile`, the second half** (`0x40ec99` → return): the fixups, then `NULL` or the
JIT code, and the debugging output. -/
spec_theorem xjc_end {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f g : Regs}
    {nj : Nat} {pm : Perm} {Ee : Addr} {ob : List Byte} {p pmp : Addr} {fi : FnInfo} {fb : List Byte}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ec99#64) (hal : (f .GPR)[4]!.toNat % 16 = 8)
    (hsl : 8 * jcW ≤ (f .GPR)[4]!.toNat) (hS : (g .GPR)[4]! = xjcS (f .GPR)[4]!)
    (h14 : (g .GPR)[14]! = p) (h1 : (g .GPR)[1]! = pmp) (hpr' : pm'.r = true) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt p (.fn fi) -∗ □ vmRo Ee ob -∗
      xjcFr (xjcS (f .GPR)[4]!) f p -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * jcW)) (jcW - xjcN) -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      xjSt (xjcS (f .GPR)[4]! + 0x60#64) pmp (Jit.xjLoopEnd (xjcIn fi fb)) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(jitOk p fi (f' .GPR)[0]! ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * xjcN)) xjcN ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * jcW)) (jcW - xjcN) ∗ rtWorld ∗ globalsInv ∗ joinSt nj)) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
