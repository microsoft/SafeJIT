/-
The interpreter `vm_call_body` (`0x4053c0`, its cold part `0x40100d`, `handle_deopt` and
`run_prop_op`): its code, the activation's invariants and the loop's dispatch and advance.

The loop state at the dispatch `0x405570`: R15 = the function `p`, R14 = its code, R13 = `pc`,
R12 = the VM stack's top, RSP = `S - 0x78` (`S` the entry RSP). The frame:
`[rsp]` the base `a`, `[rsp+8]` the feedback array, `[rsp+0x10]`, `[rsp+0x18]` scratch,
`[rsp+0x20]` the `struct Frame` (fn, base, pc/sp, ret) handed to `jit_enter` and
`handle_deopt`, then the six callee-saved registers.
-/
import SafeJITX86.Sep.VmCall
import SafeJITX86.Sep.InterpCode
import SafeJITX86.Sep.Intf.JitEntry
import SafeJITX86.Sep.Lemmas
import SafeJITX86.Bridges
import SafeJITX86.Sep.LeafPtsN
import SafeJIT.Sep.Model.InterpRun

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

/-! ## The activation -/

/-- The parameters of an activation of `vm_call_body`, fixed by its entry: the entry registers
`Gr` (RSP = `S`, RSI = the base `a`), the return address and its slot's fraction and
permission, the read-only globals, the budgets `nj`, `d`, the frame size `m`, and the lower
roots `rs` at `B`. -/
structure VbAct where
  Gr : Vector (BitVec 64) 16
  ra : Addr
  dq : DFrac
  pm' : Perm
  pm : Perm
  Ee : Addr
  ob : List Byte
  nj : Nat
  d : Nat
  m : Nat
  B : Addr
  rs : List (BitVec 64)

/-- The entry RSP. -/
abbrev VbAct.S (A : VbAct) : Addr := A.Gr[4]!
/-- The frame's base. -/
abbrev VbAct.a (A : VbAct) : Addr := A.Gr[6]!

/-- The pure facts of an activation running the function `p`. -/
structure VbFx (A : VbAct) (p : Addr) (fi : FnInfo) : Prop where
  fx : Fix fi A.a A.Ee A.m
  al : A.S.toNat % 16 = 8
  sl : 8 * vcW A.nj A.d ≤ A.S.toNat
  nj : A.nj ≤ 1000
  d : A.d < 20000
  bal : A.B.toNat % 8 = 0
  blo : A.B.toNat + 8 * A.rs.length = A.a.toNat
  bsz : A.rs.length + A.m = 0x100000
  pr' : A.pm'.r = true
  pr : A.pm.r = true
  pal : p.toNat % 16 = 0
  p47 : p.toNat < 2 ^ 47
  ob : A.ob.length = 16 ∧ A.ob.getD 12 0 = 0 ∧ A.ob.getD 13 0 = 0

section
variable [HG : HeapGS]

/-- The caller's callee-saved registers, pushed by the prologue. -/
def vbSaved (A : VbAct) : IP := iprop(
  ptsN (A.S - 0x30) (.own 1) rwPerm 8 A.Gr[3]! ∗ ptsN (A.S - 0x28) (.own 1) rwPerm 8 A.Gr[5]! ∗
  ptsN (A.S - 0x20) (.own 1) rwPerm 8 A.Gr[12]! ∗ ptsN (A.S - 0x18) (.own 1) rwPerm 8 A.Gr[13]! ∗
  ptsN (A.S - 0x10) (.own 1) rwPerm 8 A.Gr[14]! ∗ ptsN (A.S - 8) (.own 1) rwPerm 8 A.Gr[15]!)

/-- The loop's resources besides the VM stack, in the current heap epoch `HG` (which follows
the entry epoch `HG0` with the lower roots): the lower roots, the function, the native frame,
the stack below it, the world (`call_depth = d + 1`) and the return. -/
def vbFr (HG0 : HeapGS) (E : CoPset) (Φ : Byte → IP) (A : VbAct) (p : Addr) (fi : FnInfo) : IP :=
  iprop(
  epT HG0 HG A.rs ∗ vstk (HG := HG) A.B A.rs ∗ □ objAt (HG := HG) p (.fn fi) ∗ □ ([∗list] v ∈ fi.consts, valOk (HG := HG) v) ∗
  ptsN (A.S - 0x78) (.own 1) rwPerm 8 A.a ∗ ptsN (A.S - 0x70) (.own 1) rwPerm 8 fi.fbP ∗
  slots (A.S - 0x68) 2 ∗ ptsN (A.S - 0x58) (.own 1) rwPerm 8 p ∗
  ptsN (A.S - 0x50) (.own 1) rwPerm 8 A.a ∗ slots (A.S - 0x48) 3 ∗ vbSaved A ∗
  slots (A.S - BitVec.ofNat 64 (8 * vcW A.nj A.d)) (vcW A.nj A.d - 15) ∗ vmWorld (HG := HG) A.nj (A.d + 1) ∗
  bytesQ A.S A.dq A.pm' (qword A.ra) ∗
  retK E Φ A.S A.ra A.dq A.pm' A.Gr (vcQ (HG := HG0) A.S A.a A.nj A.d A.m A.B A.rs))

include HG in
/-- The loop's resources at `pc`, with the locals `ls`, the operand stack `st` and `n` free
words of VM stack. -/
def vbRes (HG0 : HeapGS) (E : CoPset) (Φ : Byte → IP) (A : VbAct) (p : Addr) (fi : FnInfo)
    (pc : Nat) (ls st : List (BitVec 64)) (n : Nat) : IP := iprop(
  ⌜ls.length = fi.fc.nlocals ∧ fi.fc.depthAt pc = st.length ∧ st.length ≤ fi.fc.maxStack ∧
    ls.length + st.length + n = A.m⌝ ∗
  vstk (HG := HG) A.a (ls ++ st) ∗ slots (A.a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n ∗
  vbFr (HG := HG) HG0 E Φ A p fi)

end

/-- The interpreter's persistent context. -/
def vbCx (Φ : Byte → IP) (A : VbAct) : IP := iprop(
  □ rtCtx A.pm ∗ □ Φ 1 ∗ □ vmRo A.Ee A.ob ∗ □ ▷ VC (G := G) (J := J))

instance {Φ A} : Persistent (vbCx (G := G) (J := J) Φ A) := by unfold vbCx; infer_instance

/-- The loop's registers at `pc`, with `sl` values on the VM stack. -/
structure VbRS (A : VbAct) (p : Addr) (fi : FnInfo) (f : Regs) (pc sl : Nat) : Prop where
  cfg : Cfg f
  r4 : (f .GPR)[4]! = A.S - 0x78
  r12 : (f .GPR)[12]! = A.a + BitVec.ofNat 64 (8 * sl)
  r13 : (f .GPR)[13]! = BitVec.ofNat 64 pc
  r14 : (f .GPR)[14]! = fi.codeP
  r15 : (f .GPR)[15]! = p

/-- `vbRes` in the epoch `HG1`. -/
abbrev vbResE (HG1 HG0 : HeapGS) (E : CoPset) (Φ : Byte → IP) (A : VbAct) (p : Addr) (fi : FnInfo)
    (pc : Nat) (ls st : List (BitVec 64)) (n : Nat) : IP :=
  vbRes (HG := HG1) HG0 E Φ A p fi pc ls st n

/-- The interpreter loop at its dispatch `0x405570`, in any heap epoch. -/
def vbLoop (HG0 : HeapGS) (E : CoPset) (Φ : Byte → IP) (A : VbAct) (p : Addr) (fi : FnInfo) : IP :=
  iprop(∀ (HG1 : HeapGS) (f : Regs) (pc : Nat) (ls st : List (BitVec 64)) (n : Nat),
    ⌜VbRS A p fi f pc (ls.length + st.length) ∧ f .RIP = 0x405570#64⌝ -∗
    vbResE HG1 HG0 E Φ A p fi pc ls st n -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

/-- The handler of the opcode `op`, entered with RBP = `pc` and RBX = `op`. -/
def vbH (HG0 : HeapGS) (E : CoPset) (Φ : Byte → IP) (A : VbAct) (p : Addr) (fi : FnInfo) (op : Nat) :
    IP :=
  iprop(∀ (HG1 : HeapGS) (f : Regs) (pc : Nat) (ls st : List (BitVec 64)) (n : Nat),
    ⌜VbRS A p fi f pc (ls.length + st.length) ∧ fi.fc.byte pc = op ∧
      (f .GPR)[3]! = BitVec.ofNat 64 op ∧ (f .GPR)[5]! = BitVec.ofNat 64 pc ∧
      (f .GPR)[0]! = BitVec.ofNat 64 op ∧ f .RIP = vbEntry op⌝ -∗
    vbResE HG1 HG0 E Φ A p fi pc ls st n -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

end SafeJIT.X86.Sep
