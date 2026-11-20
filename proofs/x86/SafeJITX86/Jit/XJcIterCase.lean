import SafeJITX86.SpecParam
import SafeJITX86.Jit.Intf.XJc
import SafeJITX86.Jit.XJcIterBase

/-! # One iteration of `jit_compile`'s main loop: the instructions' code

`xjc_iter` (`0x40eb50` → `0x40ec8c`) is proved from the loop's head and tail
(`XJcIterHead`, `XJcIterTail`) and `xji_case`: the `switch` on the opcode, i.e. the
`genInsn` part of a step, from the jump table's target to the tail. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The registers at the `switch`'s target (`xjiTgt op`) for the instruction `op` at `pc` (operand
stack depth `d`) of a function with its code at `code`: `rsp = S`, `r14 = fn`, `r13 = pc`,
`rbx = pc + 1`, `r12 = next`, `rbp = rax = d`, `rcx = pc_map`, `rsi = code`, `r10 = r15 = op`;
for `op < 42` also `r11 = code + pc + 1` (the operand), `rdx = op` and `rdi` the feedback mask. -/
def XJiC (g : Regs) (S p pmp code : Addr) (pc op d : Nat) : Prop :=
  Cfg g ∧ g .RIP = xjiTgt op ∧ (g .GPR)[4]! = S ∧ (g .GPR)[14]! = p ∧
  (g .GPR)[13]! = BitVec.ofNat 64 pc ∧ (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1) ∧
  (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op) ∧ (g .GPR)[5]! = BitVec.ofNat 64 d ∧
  (g .GPR)[0]! = BitVec.ofNat 64 d ∧ (g .GPR)[1]! = pmp ∧ (g .GPR)[6]! = code ∧
  (g .GPR)[10]! = BitVec.ofNat 64 op ∧ (g .GPR)[15]! = BitVec.ofNat 64 op ∧
  (op < 42 → (g .GPR)[11]! = code + BitVec.ofNat 64 (pc + 1) ∧ (g .GPR)[2]! = BitVec.ofNat 64 op ∧
    (g .GPR)[7]! = 0x38dffffff00#64)

/-- The registers where an instruction's code rejoins the loop's tail, with the state `s` and the
next `pc` `nx`: `rsp = S`, `r14 = fn`, `r13 = pc`, `rbx = pc + 1`, `r12 = nx`, at

* `0x40ec18` (`if (j->nguards)`, reloading `nguards`),
* `0x40ec20` with `eax = nguards`,
* `0x40ec28` or `0x40ec2d` (with `rcx = pc_map`) if there are no guards,
* `0x40f1e0` (the deopt stub) if there are. -/
def XJiT (g : Regs) (S p pmp : Addr) (pc nx : Nat) (s : Jit.JS) : Prop :=
  Cfg g ∧ (g .GPR)[4]! = S ∧ (g .GPR)[14]! = p ∧ (g .GPR)[13]! = BitVec.ofNat 64 pc ∧
  (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1) ∧ (g .GPR)[12]! = BitVec.ofNat 64 nx ∧
  (g .RIP = 0x40ec18#64 ∨ (g .RIP = 0x40ec20#64 ∧ gpr32 g 0 = BitVec.ofNat 32 s.guards.length) ∨
    (g .RIP = 0x40ec28#64 ∧ s.guards = []) ∨ (g .RIP = 0x40ec2d#64 ∧ (g .GPR)[1]! = pmp ∧ s.guards = []) ∨
    (g .RIP = 0x40f1e0#64 ∧ s.guards ≠ []))

variable [G : EngineGS] [HG : HeapGS]

/-- **The code of one instruction** (`genInsn`): the instruction `op` at `pc` (depth `d`) in the
`n`-th step, which is reachable and (if it collects type feedback) has feedback, from the
`switch`'s target to the loop's tail. The state is the one after the step's prefix
(`xjPreInsn`); `hbuf` bounds the code (it is a prefix of the final code). -/
spec_theorem xji_case {E : CoPset} {Φ : Byte → IP} {f g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc op d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hfb : fb.length = fi.fc.len)
    (hpc : (Jit.xjTraj (xjcIn fi fb) n).1 = pc) (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = op)
    (hd : fi.fc.depthAt pc = (d : Int))
    (hfk : ¬ (Jit.collectsFeedback op = true ∧ Jit.fbAt (xjcIn fi fb) pc = 0))
    (hbuf : (Jit.jexec (Jit.genInsn pc op d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc op d) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      xjcPc S pc -∗ xjcFr0 S f p -∗ xjOs os -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
      xjSt (S + 0x60#64) pmp (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2) -∗
      (∀ g', ⌜XJiT g' S p pmp pc (pc + opSize op + (Jit.jexec (Jit.genInsn pc op d) (xjcIn fi fb)
            (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).1)
          (Jit.jexec (Jit.genInsn pc op d) (xjcIn fi fb)
            (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2⌝ -∗
        xjcPc S pc -∗ xjcFr0 S f p -∗ xjOs os -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
        xjSt (S + 0x60#64) pmp (Jit.jexec (Jit.genInsn pc op d) (xjcIn fi fb)
          (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2 -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
