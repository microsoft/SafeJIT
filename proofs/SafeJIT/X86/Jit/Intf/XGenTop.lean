import SafeJIT.X86.Jit.Intf.XGenW
import SafeJIT.X86.Jit.Intf.Model
import SafeJIT.X86.Sep.Intf.VmCall

/-! # The generators of the x86 JIT: the main loop and the passes (interfaces)

* `gen_insn`, `virt_keep`, `gen_stub`, `gen_step`, `apply_fixups` in the calling convention `XGSpec`
  (`Intf/XGenW`, conventions in `Intf/XGenLeaf`);
* `install_code(j)`: `mmap` the code of a successful compilation and build its `JitCode`. It
  changes the world (`mmap`), so it is stated directly with `retK`: the world `os` of the
  environment becomes some `os'`;
* `compile_pass(fn, lf, nf, install)`: one compilation pass with the loop facts `lf` (an
  `n`-word array; `nf` is the facts the pass finds at jumps, for the next one, not modelled).

## `jit_compile` and the loop facts

`jit_compile(fn)` (external specification `jit_compile_spec`, `Sep/Intf/JitEntry`, unchanged)
runs `compile_pass(fn, lf, nf, false)` with `lf = 0`, computes new facts `lf` from `nf`, then
`compile_pass(fn, lf, nf, true)`, and if that fails `compile_pass(fn, 0, nf, true)`. The facts
of the second pass are arbitrary from the model's point of view. This needs no existential in
the interface: `compile_pass_spec`'s result `jitOk p fi rax` (`J := x86Jit`) quantifies over the
model input `i` (`x86JitIn fi i`, which does not constrain `i.lf` nor `i.fb`). Internally,
`compile_pass` compiles `{ fc := fi.fc, consts := fi.consts, tgts := fi.tgts, fb := fb,
ics := fi.icsP, lf := lf }` (`xjcInL fi fb lf`) for the feedback `fb` in the function's body
and the facts `lf` it is given; every `lf` is sound (`Jit.compile`'s docstring; the model-level
proofs are for all `JIn`).

The proof of `jit_compile_spec` (`Jit/XG/JitCompile*`, `xjt_main`) composes
`compile_pass_spec` (three calls), `xmalloc`, `memset` and `free`. `compile_pass_spec` is proved
in `Jit/XG/CompilePass*`; its debugging output (`opt.trace_jit`, `opt.dump_jit`) is the separate
interface `Jit/Intf/XCpDbg`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `compile_pass`'s model input for `fi`, with the type feedback `fb` and loop facts `lf`. -/
def xjcInL (fi : FnInfo) (fb : List Byte) (lf : List (BitVec 64)) : Jit.JIn :=
  { fc := fi.fc, consts := fi.consts, tgts := fi.tgts, fb := fb, ics := fi.icsP, lf := lf }

variable [G : EngineGS]

/-- **`gen_insn(j, pc, op, d)`**: `Jit.genInsn` (the instruction `op` at `pc`, entered with
depth `d`), returning the size of a fused conditional jump in `eax`. -/
spec_theorem gen_insn_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {pc op : Nat} {d : Int}
    (hc : XGC e f &gen_insn#64) (hn : 64 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 d)
    (hpc : pc < e.fi.fc.len) (hop : op = e.fi.fc.byte pc) (hd : d = e.fi.fc.depthAt pc) (hd0 : 0 ≤ d)
    (hl : s.buf.length + 8192 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) :
    ⊢ XGSpec e Φ E n f s (Jit.genInsn pc op d) eaxRes

/-- **`virt_keep(j, pc, op, d)`**: `Jit.virtKeep` (how many of the top slots the op at `pc` can
take pending, or `-1`), returned as an `int` in `eax`. -/
spec_theorem virt_keep_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {pc op : Nat} {d : Int}
    (hc : XGC e f &virt_keep#64) (hn : 4 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 d)
    (hpc : pc < e.fi.fc.len) (hop : op = e.fi.fc.byte pc) (hd : d = e.fi.fc.depthAt pc) (hd0 : 0 ≤ d) :
    ⊢ XGSpec e Φ E n f s (Jit.virtKeep pc op d)
        (fun x f' => (f' .GPR)[0]!.setWidth 32 = BitVec.ofInt 32 x)

/-- **`gen_stub(j, guard_pc)`**: `Jit.genStub` (with the materialization of the slots pending in
the snapshot `spb`/`spk`/`spa`). `hd0`: the C computes `depth[pc] - spb` in 32 bits, which
could wrap for a negative depth and a large `spb`. -/
spec_theorem gen_stub_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {pc : Nat}
    (hc : XGC e f &gen_stub#64) (hn : 50 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc) (hpc : pc < e.fi.fc.len)
    (hd0 : 0 ≤ e.fi.fc.depthAt pc) (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genStub pc) noRes

/-- **`gen_step(j, pc)`**: `Jit.genStep` (the code of the instruction at `pc`, a point of the
linear decoding), returning the number of bytecode bytes consumed in `eax`. -/
spec_theorem gen_step_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {pc : Nat}
    (hc : XGC e f &gen_step#64) (hn : 76 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc)
    (hw : e.fi.fc.Walk pc) (hpc : pc < e.fi.fc.len)
    (hl : s.buf.length + 32768 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) :
    ⊢ XGSpec e Φ E n f s (Jit.genStep pc) (fun k => eaxRes k.1)

/-- **`apply_fixups(j)`**: `Jit.genFixups` of the state's fixups. -/
spec_theorem apply_fixups_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    (hc : XGC e f &apply_fixups#64) (hn : 4 ≤ n) (hpv : ∀ v ∈ s.pcMap, -2 ^ 31 ≤ v ∧ v < 2 ^ 31) :
    ⊢ XGSpec e Φ E n f s (Jit.genFixups s.fix) noRes

/-- `install_code`'s result `R`, for the dump (`opt.dump_jit`): `NULL`, or a `JitCode` whose
`code` field (at `R`) points to the code `C`. -/
def xicOut (R : Addr) (C : List Byte) : IP :=
  iprop(⌜R = 0⌝ ∨ ∃ v : Addr, □ ptsN R .discard rwPerm 8 v ∗ □ codeAt v C)

instance {R : Addr} {C : List Byte} : Persistent (xicOut R C) := by unfold xicOut; infer_instance

section
variable [HG : HeapGS]

/-- **`install_code(j)`**: for the final state `s` of a successful compilation of `e.i`, the
JIT code (`jitOk`, of the x86 JIT model), or `NULL`; the world changes (`os'`). `xicOut` gives
the code's address for the dump. -/
spec_theorem install_code_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {e : XGEnv} {n : Nat} {f : Regs} {s : Jit.JS}
    (hc : XGC e f &install_code#64) (hn : 26 ≤ n) (hpr' : pm'.r = true)
    (hbuf : s.buf = (Jit.compile e.i).buf) (hpm : s.pcMap = (Jit.compile e.i).pcMap)
    (hfl : (Jit.compile e.i).failed = false) (hb : s.buf.length < 2 ^ 31) :
    ⊢ gP e Φ -∗ xgW e n (f .GPR)[4]! s -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        jitOk (J := x86Jit) e.fp e.fi (f' .GPR)[0]! ∗ xicOut (f' .GPR)[0]! (Jit.compile e.i).buf ∗
        ∃ os' : OS, xgW { e with os := os' } n (f .GPR)[4]! s)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- **`compile_pass(fn, lf, nf, install)`**: one pass of the compiler with the loop facts `lf`
(any): if `install`, `NULL` or JIT code for `fn` (of the x86 JIT model, see the module doc),
else `NULL`. `lf` is unchanged, `nf` overwritten. -/
spec_theorem compile_pass_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {nj : Nat} {pm : Perm} {Ee : Addr} {ob : List Byte} {p : Addr} {fi : FnInfo}
    {lfp nfp : Addr} {lf nf : List (BitVec 64)} {inst : Bool}
    (hcfg : Cfg f) (hrip : f .RIP = &compile_pass#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * (jcW - 16) ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = p) (h6 : (f .GPR)[6]! = lfp) (h2 : (f .GPR)[2]! = nfp)
    (h1 : (f .GPR)[1]!.setWidth 8 = if inst then 1#8 else 0#8)
    (hlf : lf.length = fi.fc.len) (hnf : nf.length = fi.fc.len) (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ □ objAt p (.fn fi) -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * (jcW - 16))) (jcW - 16) -∗
      rtWorld -∗ globalsInv -∗ joinSt nj -∗
      mblock lfp (8 * lf.length) (wordsBytes lf) -∗ mblock nfp (8 * nf.length) (wordsBytes nf) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        jitOk (J := x86Jit) p fi (f' .GPR)[0]! ∗ ⌜inst = false → (f' .GPR)[0]! = 0⌝ ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * (jcW - 16))) (jcW - 16) ∗
        rtWorld ∗ globalsInv ∗ joinSt nj ∗ mblock lfp (8 * lf.length) (wordsBytes lf) ∗
        ∃ nf' : List (BitVec 64), ⌜nf'.length = nf.length⌝ ∗ mblock nfp (8 * nf'.length) (wordsBytes nf'))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end

end SafeJIT.X86.Sep
