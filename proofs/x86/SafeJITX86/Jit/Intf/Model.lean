import SafeJITX86.Jit.Model
import SafeJITX86.Sep.Rules
import SafeJIT.Sep.Model.Heap

/-! # The x86-64 JIT as a `JitModel`

`x86Jit` instantiates the interpreter's JIT abstraction (`SafeJIT.Sep.JitModel`) with the x86
backend `src/x86_64/jit.c`, modelled by `SafeJIT.X86.Jit.compile`:

* an input is a `Jit.JIn` agreeing with the function's code, constants, jump targets and inline
  caches (the type feedback is arbitrary), from which the compiler did not fail;
* the code is the compiler's byte buffer, owned read-execute (`codeAt`), at an address low
  enough for the step bridges (`x86JitFits`);
* `pc_map` holds **byte** offsets (unlike RV64, whose `pc_map` counts bytes of 4-byte words). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Byte)

/-- The JIT code at `mem`, `n` bytes long, lies below `0x7fff00000000`, where the step bridges
(`TextPC`) can execute it. Not implied by `MmapOk` (which only bounds by `2^47`); see the
JIT notes in the worker report. -/
def x86JitFits (mem : Addr) (n : Nat) : Prop := mem.toNat + n ≤ 0x7fff00000000

/-- `i` is an input of `jit_compile` for `fi` from which it compiled without failing. -/
def x86JitIn (fi : FnInfo) (i : Jit.JIn) : Prop :=
  i.fc = fi.fc ∧ i.consts = fi.consts ∧ i.tgts = fi.tgts ∧ i.helpers = Jit.helpersAddr ∧
    i.globals = Jit.globalsAddr ∧ i.ics = fi.icsP ∧ (Jit.compile i).failed = false ∧
    (Jit.compile i).buf.length < 2 ^ 31

/-- The `pc_map` entry of the JIT code of `i` at `pc`: the byte offset of its code, or `-1`. -/
def x86JcMap (i : Jit.JIn) (pc : Nat) : BitVec 32 :=
  BitVec.ofInt 32 (if 0 ≤ (Jit.compile i).pcMap.getD pc (-1) then (Jit.compile i).pcMap.getD pc (-1) else -1)

/-- The code `jit_compile` emits for `i`, at `mem`. -/
def x86JitCode [EngineGS] (mem : Addr) (i : Jit.JIn) : IP :=
  iprop(codeAt mem (Jit.compile i).buf ∗ ⌜x86JitFits mem (Jit.compile i).buf.length⌝)

instance x86JitCode_persist [EngineGS] (mem : Addr) (i : Jit.JIn) : Iris.BI.Persistent (x86JitCode mem i) := by
  unfold x86JitCode; infer_instance

/-- The x86-64 JIT (`src/x86_64/jit.c`), modelled by `Jit.compile`. -/
instance x86Jit : JitModel where
  In := Jit.JIn
  ok := x86JitIn
  pcMap := x86JcMap
  code mem i := x86JitCode mem i
  code_persist _ _ := inferInstance

theorem jitCode_x86 [EngineGS] {p : Addr} {fi : FnInfo} {j : Addr} : @jitCode _ x86Jit p fi j =
    iprop(∃ (i : Jit.JIn) (mem pmA : Addr),
      ⌜x86JitIn fi i ∧ j.toNat % 8 = 0 ∧ pmA.toNat % 4 = 0⌝ ∗ ptsN j .discard rwPerm 8 mem ∗
      ptsN (j + 16#64) .discard rwPerm 8 pmA ∗ x86JitCode mem i ∗
      □ (∀ pc, ⌜pc < fi.fc.len⌝ → ptsN (pmA + BitVec.ofNat 64 (4 * pc)) .discard rwPerm 4 (x86JcMap i pc))) := rfl

end SafeJIT.X86.Sep
