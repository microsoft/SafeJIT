import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Natives
import SafeJIT.X86.Sep.Intf.Binop
import SafeJIT.X86.Sep.Intf.UnOp
import SafeJIT.X86.Sep.Intf.GetElem
import SafeJIT.X86.Sep.Intf.SetElem
import SafeJIT.X86.Sep.Intf.Globals
import SafeJIT.X86.Sep.Intf.Gc
import SafeJIT.Sep.Model.Epoch
import SafeJIT.Sep.Model.Interp
import SafeJIT.Sep.Model.InterpRun

/-! The interface of `SafeJIT.X86.Sep.VmCall`: the bytecode interpreter's state and stack budget,
and its specification `VC` (as on RV64, `SafeJIT.Sep.Interp`), which `vm_call` meets given the
specifications of `vm_call_body`, the natives and the JIT's entry points
(`SafeJIT.X86.Sep.Intf.JitEntry`; JIT code calls back into `vm_call` through `rt_call`, so
`jit_enter`'s specification assumes `▷ VC`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

/-- `call_depth`. -/
abbrev cdA : Addr := &call_depth#64

/-- The deepest native stack `jit_compile` may use: its frame and, for `opt.dump_jit`,
`disasm_insn`'s (at any join depth). -/
def jcW : Nat := 30000
/-- Enough native stack for any runtime function the interpreter calls. -/
def vcR (nj : Nat) : Nat := natWx nj + boWx nj + uoWx nj + geWx nj + seWx nj + 512 + jcW
/-- The native stack `vm_call` needs below its return address at `call_depth = d`. -/
def vcW (nj d : Nat) : Nat := vcF + vcR nj + (20000 - d) * vcL

section
variable [HG : HeapGS]

/-- `call_depth = d`. -/
def cdIs (d : Nat) : IP := ptsN cdA (.own 1) rwPerm 4 (BitVec.ofNat 32 d)

/-- The interpreter's read-only globals: `vm_stack_end = E`, the options `opt`, whose
bytes are `ob`, and `vm_stack = E - 8 MiB`. `opt.trace_jit` and `opt.dump_jit` are off. -/
def vmRo (E : Addr) (ob : List Byte) : IP := iprop(
  ⌜ob.length = 16 ∧ E.toNat % 8 = 0 ∧ E.toNat ≤ 2 ^ 47⌝ ∗
  ptsN &vm_stack_end#64 .discard rwPerm 8 E ∗ bytesQ &opt#64 .discard rwPerm ob ∗
  ptsN &vm_stack#64 .discard rwPerm 8 (E - 0x800000#64))

instance {E ob} : Persistent (vmRo E ob) := by unfold vmRo; infer_instance

/-- The interpreter's view of the world, besides the VM stack: the runtime's world, the
globals, the join state of `to_string`, and `call_depth`. -/
abbrev vmWorld (nj d : Nat) : IP := iprop(rtWorld ∗ globalsInv ∗ joinSt nj ∗ cdIs d)

/-- What `vm_call(callee, args, argc)` hands back on return, in a later heap epoch `HG'` that
kept the objects of the lower roots `rs` at `B`: a valid value in RAX, the lower roots, the
`m` words of VM stack from `args` on, its native stack and the world. -/
def vcQ (sp args : Addr) (nj d m : Nat) (B : Addr) (rs : List (BitVec 64)) (f' : Regs) : IP :=
  iprop(∃ HG' : HeapGS, epT HG HG' rs ∗ □ valOk (HG := HG') (f' .GPR)[0]! ∗ vstk (HG := HG') B rs ∗
    slots args m ∗ slots (sp - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d) ∗ vmWorld (HG := HG') nj d)

end

/-- The pure preconditions of `vm_call(callee, args, argc)` at the registers `f`: the `argc`
arguments `vs` at `args` are followed by `n` free words up to `vm_stack_end = E`, and
preceded by the lower roots `rs`, which start at `B = vm_stack`. -/
structure VcPre (f : Regs) (nj d n : Nat) (E B : Addr) (vs rs : List (BitVec 64)) : Prop where
  cfg : Cfg f
  al : (f .GPR)[4]!.toNat % 16 = 8
  sl : 8 * vcW nj d ≤ (f .GPR)[4]!.toNat
  nj : nj ≤ 1000
  d : d ≤ 20000
  argc : (f .GPR)[2]! = BitVec.ofNat 64 vs.length
  vl : vs.length < 2 ^ 31
  aal : (f .GPR)[6]!.toNat % 8 = 0
  top : (f .GPR)[6]!.toNat + 8 * (vs.length + n) = E.toNat
  bal : B.toNat % 8 = 0
  blo : B.toNat + 8 * rs.length = (f .GPR)[6]!.toNat
  bsz : rs.length + vs.length + n = 0x100000

/-- The specification of `vm_call(callee, args, argc)` (or of the code at `pc0`, as for
`vm_call_body`). -/
def VCAt (pc0 : Addr) : IP := iprop(□ ∀ (HG : HeapGS) (E : CoPset) (Φ : Byte → IP) (ra : Addr)
    (dq' : DFrac) (pm' : Perm) (f : Regs) (nj d n : Nat) (pm : Perm) (Ee : Addr) (ob : List Byte)
    (vs rs : List (BitVec 64)) (B : Addr),
  ⌜VcPre f nj d n Ee B vs rs ∧ f .RIP = pc0 ∧ pm'.r = true⌝ -∗
  □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ □ valOk (f .GPR)[7]! -∗ vstk B rs -∗ vstk (f .GPR)[6]! vs -∗
  slots ((f .GPR)[6]! + BitVec.ofNat 64 (8 * vs.length)) n -∗
  slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d) -∗ vmWorld nj d -∗
  bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
  retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR)
    (vcQ (f .GPR)[4]! (f .GPR)[6]! nj d (vs.length + n) B rs) -∗
  WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

instance {pc0 : Addr} : Persistent (VCAt (G := G) (J := J) pc0) := by unfold VCAt; infer_instance

/-- The specification of `vm_call`. -/
abbrev VC : IP := VCAt (G := G) (J := J) &vm_call#64
/-- The specification of `vm_call_body`: the same as `VC`, past the safepoint. -/
abbrev VCB : IP := VCAt (G := G) (J := J) &vm_call_body#64

/-- **`vm_call` meets its specification** `VC`. -/
spec_theorem vm_call_spec : ⊢ VC (G := G) (J := J)

end SafeJIT.X86.Sep
