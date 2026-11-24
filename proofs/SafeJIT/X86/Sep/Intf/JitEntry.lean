import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.VmCall

/-! The JIT's entry points as the interpreter uses them: `jit_compile` (`0x411bc0`),
`jit_has_entry` (`0x411cc0`) and `jit_enter` (`0x411cd0`), ported from RV64
(`SafeJIT.Jit.JcSpec.jit_compile_spec`, `SafeJIT.Jit.Intf.Enter`).

These are proof obligations of the x86 JIT backend; the interpreter (`vm_call_body`) assumes
them. The JIT is abstracted by the `JitModel` `J` (its compiler's inputs, the code it emits and
its `pc_map`), as on RV64.

* `jit_compile(fn)` returns `NULL` or JIT code for `fn`.
* `jit_has_entry(jc, pc)` returns nonzero (in AL) only if `jc` can be entered at `pc`.
* `jit_enter(jc, f, pc)` runs the JIT code `jc` of the frame `f` from `pc` (`0`, or an entry at
  a jump target). It returns `0` (in EAX) with a valid value in `f->ret`, or deoptimizes:
  returns `1` with `f->pc` and `f->sp` describing a consistent interpreter state. It may call
  `vm_call` one level deeper (`▷ VC`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- **`jit_compile(fn)`** (`0x411bc0`): `NULL` or JIT code for `fn`. -/
spec_theorem jit_compile_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {nj : Nat} {pm : Perm} {Ee : Addr} {ob : List Byte} {p : Addr} {fi : FnInfo}
    (hcfg : Cfg f) (hrip : f .RIP = &jit_compile#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * jcW ≤ (f .GPR)[4]!.toNat)
    (hp : (f .GPR)[7]! = p) (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ objAt p (.fn fi) -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * jcW)) jcW -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(jitOk p fi (f' .GPR)[0]! ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * jcW)) jcW ∗ rtWorld ∗ globalsInv ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

omit HG in
/-- **`jit_has_entry(jc, pc)`** (`0x411cc0`): nonzero (in AL) only at an entry. -/
spec_theorem jit_has_entry_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {p : Addr} {fi : FnInfo} {pc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &jit_has_entry#64) (hpr' : pm'.r = true)
    (hpc : (f .GPR)[6]! = BitVec.ofNat 64 pc) (hl : pc < fi.fc.len) (hl' : pc < 2 ^ 31) :
    ⊢ textCode -∗ jitCode p fi (f .GPR)[7]! -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' =>
        iprop(⌜(f' .GPR)[0]!.setWidth 8 = 0⌝ ∨ jitEntry p fi (f .GPR)[7]! pc)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- The pure preconditions of `jit_enter(jc, fr, pc)` at the registers `f`: the frame of
`p` at `fr` (RSI) has locals and operand stack at `a`, followed by free VM stack up to
`vm_stack_end = Ee`; its lower roots `rs` start at `B = vm_stack`. -/
structure JePre (f : Regs) (nj d : Nat) (Ee : Addr) (fi : FnInfo) (a : Addr) (pc : Nat)
    (ls st : List (BitVec 64)) (n : Nat) (B : Addr) (rs : List (BitVec 64)) : Prop where
  cfg : Cfg f
  al : (f .GPR)[4]!.toNat % 16 = 8
  sl : 8 * (jeW + vcW nj (d + 1)) ≤ (f .GPR)[4]!.toNat
  nj : nj ≤ 1000
  d : d < 20000
  pc : (f .GPR)[2]! = BitVec.ofNat 64 pc
  aal : a.toNat % 8 = 0
  fal : (f .GPR)[6]!.toNat % 8 = 0
  top : a.toNat + 8 * (ls.length + st.length + n) = Ee.toNat
  fit : fi.fc.nlocals + fi.fc.maxStack ≤ ls.length + st.length + n
  bal : B.toNat % 8 = 0
  blo : B.toNat + 8 * rs.length = a.toNat
  bsz : B.toNat + 0x800000 = Ee.toNat

/-- What `jit_enter(jc, fr, pc)` hands back, in a later heap epoch `HG'` that kept the lower
roots: either `0` with a valid value in `fr->ret`, or `1` with a consistent interpreter
state in the frame. -/
def jeQ (fr sp : Addr) (nj d : Nat) (p : Addr) (fi : FnInfo) (a : Addr) (m : Nat) (B : Addr)
    (rs : List (BitVec 64)) (f' : Regs) : IP :=
  iprop(∃ HG' : HeapGS, epT HG HG' rs ∗ vstk (HG := HG') B rs ∗
    slots (sp - BitVec.ofNat 64 (8 * (jeW + vcW nj (d + 1)))) (jeW + vcW nj (d + 1)) ∗
    vmWorld (HG := HG') nj (d + 1) ∗
    ((⌜(f' .GPR)[0]!.setWidth 32 = 0⌝ ∗ ptsN fr (.own 1) rwPerm 8 p ∗
        ptsN (fr + 8) (.own 1) rwPerm 8 a ∗ anyBytes (fr + 16) 8 ∗
        (∃ r : BitVec 64, ptsN (fr + 24) (.own 1) rwPerm 8 r ∗ □ valOk (HG := HG') r) ∗
        slots a m) ∨
      (⌜(f' .GPR)[0]!.setWidth 32 = 1⌝ ∗ ∃ pc' ls' st' n', ⌜pc' < fi.fc.len ∧
        ls'.length + st'.length + n' = m⌝ ∗ frameAt (HG := HG') fr p fi a pc' ls' st' n')))

/-- **`jit_enter(jc, fr, pc)`** (`0x411cd0`): run the JIT code `jc` of the frame `fr` from
`pc`. -/
spec_theorem jit_enter_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {nj d : Nat} {pm : Perm} {Ee : Addr} {ob : List Byte} {p : Addr} {fi : FnInfo}
    {a : Addr} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat} {B : Addr} {rs : List (BitVec 64)}
    (hrip : f .RIP = &jit_enter#64) (hpr' : pm'.r = true)
    (hpre : JePre f nj d Ee fi a pc ls st n B rs) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ ▷ VC (G := G) (J := J) -∗ objAt p (.fn fi) -∗
      jitCode p fi (f .GPR)[7]! -∗
      (⌜pc = 0⌝ ∨ (jitEntry p fi (f .GPR)[7]! pc ∗ ⌜fi.tgts.getD pc 0 ≠ 0⌝)) -∗
      frameAt (f .GPR)[6]! p fi a pc ls st n -∗ vstk B rs -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * (jeW + vcW nj (d + 1)))) (jeW + vcW nj (d + 1)) -∗
      vmWorld nj (d + 1) -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR)
        (jeQ (f .GPR)[6]! (f .GPR)[4]! nj d p fi a (ls.length + st.length + n) B rs) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
