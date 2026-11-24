import SafeJIT.X86.SpecParam
import SafeJIT.X86.Jit.Intf.Inv

/-! The interface of the code of the arithmetic instructions in x86 JIT code
(`SafeJIT.X86.Jit.XBinOps`): the binary operators (`ADD` … `SNE`), fused with a following
conditional jump or not, the unary operators (`NEG` … `DEC`), and instructions collecting
feedback that have none (`genInsn`'s leading `deoptIf none`).

These are the per-opcode obligations of `Intf.Inv` for these opcodes, with `d = st.length`
(`XSS` gives `depthAt pc = st.length`). The stack-effect facts (`2 ≤ st.length` at a binary,
`1 ≤ st.length` at a unary operator, the depth at a fused jump's target) come from the bytecode's
well-formedness, and `q < 2 ^ 31` from the step's code facts (`xj_step_code`). -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `genInsn` fuses the comparison at `pc` with the conditional jump after it. -/
def xbFused (i : JIn) (pc op : Nat) : Prop :=
  isCompare op ∧ pc + opSize op < i.fc.len ∧
    (i.fc.byte (pc + opSize op) = Sep.Op.JMP_IF_FALSE ∨ i.fc.byte (pc + opSize op) = Sep.Op.JMP_IF_TRUE) ∧
    i.tgts.getD (pc + opSize op) 0 = 0

section
variable [G : EngineGS] [HG : HeapGS]

/-- **An instruction collecting feedback that has none** deoptimizes (with everything
flushed). -/
spec_theorem xwp_NOFB {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q pc op : Nat}
    {d : Int} {s : JS} (h : collectsFeedback op ∧ fbAt ε.i pc = 0) (hq : q < 2 ^ 31)
    (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length) (hs : XStW s)
    (hc : XCF ε.i q s (jexec (genInsn pc op d) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKD ε Φ q (jexec (genInsn pc op d) ε.i s).2 ls st -∗ xjRes ε Φ ls st -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `genBinop`/`genUnop` at `pc` take their operands pending only with the `S_INT`/`S_DOUBLE`
(or, for unary operators, `S_BOOL`) strategies (`virtKeep`). -/
def xbVirtOk (i : JIn) (pc op : Nat) (s : JS) : Prop :=
  strategy i pc ≠ S_INT → strategy i pc ≠ S_DOUBLE → (isBinop op ∨ strategy i pc ≠ S_BOOL) → s.virt = false

/-- **A binary operator not fused with a conditional jump**, whatever the strategy. -/
spec_theorem xwp_BinN {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q pc op : Nat}
    {s : JS} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0) (hn : ¬ xbFused ε.i pc op)
    (h2 : 2 ≤ st.length) (hms : st.length ≤ ε.i.fc.maxStack) (hq : q < 2 ^ 31) (hr : XRegsOk ε f ls)
    (hrip : f .RIP = jpc ε.B s.buf.length) (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s)
    (hV : XVOk ε.i s st.length) (hvs : xbVirtOk ε.i pc op s)
    (hc : XCF ε.i q s (jexec (genInsn pc op st.length) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (genInsn pc op st.length) ε.i s).2 (st.length - 1) -∗
      xjKDP ε Φ q (jexec (genInsn pc op st.length) ε.i s).2 s ls st -∗ xtyOk s ls st -∗
      xjResP ε Φ s.pkind s.parg s.pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- **A comparison fused with the conditional jump after it** (to `u16 (pc + 2)`), whatever the
strategy: falls through past the jump or jumps with the operands popped (the slots below them
are in the frame). -/
spec_theorem xwp_BinF {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q pc op : Nat}
    {s : JS} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0) (hu : xbFused ε.i pc op)
    (h2 : 2 ≤ st.length) (hms : st.length ≤ ε.i.fc.maxStack)
    (hdep : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 2)) = ((st.length - 2 : Nat) : Int))
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s) (hV : XVOk ε.i s st.length) (hvs : xbVirtOk ε.i pc op s)
    (hc : XCF ε.i q s (jexec (genInsn pc op st.length) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKF ε Φ (jexec (genInsn pc op st.length) ε.i s).2 (st.length - 2) -∗
      ▷ xjKJ ε Φ (ε.i.fc.u16 (pc + 2)) s.head -∗
      xjKDP ε Φ q (jexec (genInsn pc op st.length) ε.i s).2 s ls st -∗ xtyOk s ls st -∗
      xjResP ε Φ s.pkind s.parg s.pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- **A unary operator**, whatever the strategy. -/
spec_theorem xwp_Un {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q pc op : Nat}
    {s : JS} (ho1 : Sep.Op.NEG ≤ op) (ho2 : op ≤ Sep.Op.DEC) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : 1 ≤ st.length) (hms : st.length ≤ ε.i.fc.maxStack) (hq : q < 2 ^ 31) (hr : XRegsOk ε f ls)
    (hrip : f .RIP = jpc ε.B s.buf.length) (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s)
    (hV : XVOk ε.i s st.length) (hvs : xbVirtOk ε.i pc op s)
    (hc : XCF ε.i q s (jexec (genInsn pc op st.length) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (genInsn pc op st.length) ε.i s).2 st.length -∗
      xjKDP ε Φ q (jexec (genInsn pc op st.length) ε.i s).2 s ls st -∗ xtyOk s ls st -∗
      xjResP ε Φ s.pkind s.parg s.pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

end

end SafeJIT.X86.Jit
