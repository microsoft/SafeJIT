import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.ToStr
import SafeJIT.X86.Sep.Intf.Globals
import SafeJIT.X86.Sep.Intf.Vfprintf
import SafeJIT.X86.Sep.Intf.Stdio
import SafeJIT.Sep.Model.Natives

/-! The interface of the debugging output, as on RV64 (`SafeJIT.Sep.Intf.Disasm`):
`print_value` (`0x406c50`), `disasm_insn` (`0x403b20`) and `disasm_function` (`0x403c80`)
(proved in `SafeJIT.X86.Sep.Disasm`), and the opcode names `op_names`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-! ## `op_names` -/

/-- Opcode `i`'s name: the C string `op_names[i]` points to in `.rodata`. -/
def opName (i : Nat) : List Byte :=
  ((List.range 16).map fun k => roByte ((opPtrs.getD i 0).toNat - 0x418000 + k)).takeWhile (· ≠ 0)

omit G in
theorem opNames_ok : ∀ i < 45, RoHas (opPtrs.getD i 0) (opName i ++ [0]) ∧ (opName i).length < 16 := by
  decide +kernel

omit G in
theorem opName_nz (i : Nat) : 0 ∉ opName i := by
  unfold opName
  generalize (List.range 16).map _ = l
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases hb : b = 0
    · simp [hb]
    · rw [List.takeWhile_cons_of_pos (by simpa using hb)]
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hb h.symm, ih⟩

omit G in
theorem opPtrs_length : opPtrs.length = 45 := rfl

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `op_names[i]` (`i < 45`) points to the C string `opName i` in `.rodata`. -/
theorem rtCtx_opName {pm : Perm} (i : Nat) (hi : i < 45) :
    rtCtx pm ⊢ ptsN (&op_names#64 + BitVec.ofNat 64 (8 * i)) .discard rwPerm 8 (opPtrs.getD i 0) ∗
      cstrQ (opPtrs.getD i 0) .discard pm (opName i) := by
  iintro #HC
  obtain ⟨h1, -⟩ := opNames_ok i hi
  have hl : i < opPtrs.length := by rw [opPtrs_length]; exact hi
  isplitl []
  · ihave #Hd := rtCtx_dbg $$ HC
    unfold dbgRo
    ihave ⟨Hw, -⟩ := args_elem opPtrs i &op_names#64 hl $$ Hd
    rw [show opPtrs.getD i 0 = opPtrs[i] by simp [hl]]; iexact Hw
  · have hz := opName_nz i
    generalize opName i = s at *
    unfold cstrQ; isplitl []; · ipureintro; exact hz
    iapply (@SafeJIT.X86.Sep.rtCtx_ro G pm).trans (SafeJIT.X86.Sep.roImg_bytes h1)
    iexact HC


/-! ## `stderr` -/

/-- `stderr`'s pointer, which never changes. -/
theorem rtWorld_errP : rtWorld ⊢ ∃ pe : Addr, ptsN &stderr#64 .discard rwPerm 8 pe ∗ rtWorld := by
  iintro HW
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  icases HS with ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %hs⟩
  iexists pe; iframe Hpe
  iexists os; iframe
  iexists po, pe, fo, uo, ao, fe, ue, ae, qo, qe; iframe; iframe Hpe; ipureintro; exact hs

/-- `stderr` (whose pointer is `pe`) out of the world, with `printf`'s scratch, and the wand
putting them back after writes. -/
theorem rtWorld_err {pe : Addr} : ⊢ ptsN &stderr#64 .discard rwPerm 8 pe -∗ rtWorld -∗
    ∃ os fe ue ae qe, osIs os ∗ fileAt pe fe ue ae qe ∗ ⌜OutFd os fe ∧ pe ≠ 0⌝ ∗ bnAt &x#64 ∗
      anyBytes &edig#64 780 ∗
      (∀ os' q', ⌜SameFds os os'⌝ -∗ osIs os' -∗ fileAt pe fe ue ae q' -∗ bnAt &x#64 -∗
        anyBytes &edig#64 780 -∗ rtWorld) := by
  iintro #Hp HW
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  icases HS with ⟨%po, %pe', %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %⟨ho, he, hpo, hpe⟩⟩
  ihave %e := (ptsN_agree (p := rwPerm) (dq1 := .discard) (dq2 := .discard) 8 &stderr#64 pe pe') $$ [$Hp $Hpe]
  subst e
  iexists os, fe, ue, ae, qe
  iframe Hos HFe Hbn Hd
  isplitr; · ipureintro; exact ⟨he, hpe⟩
  iintro %os' %q' %hs Hos HFe Hbn Hd
  iexists os'; iframe
  iexists po, pe, fo, uo, ao, fe, ue, ae, qo, q'; iframe; iframe Hp
  ipureintro; exact ⟨ho.of_same hs, he.of_same hs, hpo, hpe⟩

/-! ## `print_value`, `disasm_insn` and `disasm_function` -/

/-- `print_value`'s stack (in words below its return address) at join depth `nj`. -/
def pvWx (nj : Nat) : Nat := tsWx nj + 8
/-- `disasm_insn`'s stack at join depth `nj`. -/
def diWx (nj : Nat) : Nat := tsWx nj + 16
/-- `disasm_function`'s stack at join depth `nj`. -/
def dfWx (nj : Nat) : Nat := tsWx nj + 24

/-- `print_value(out, v)` (`0x406c50`) prints the valid value `v` (RSI) to `out = stderr` (RDI). -/
spec_theorem print_value_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {nj : Nat} (hcfg : Cfg f) (hrip : f .RIP = &print_value#64)
    (hpr' : pm'.r = true) (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * pvWx nj ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 (f .GPR)[7]! -∗ □ valOk (f .GPR)[6]! -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * pvWx nj)) (pvWx nj) -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * pvWx nj)) (pvWx nj) ∗ rtWorld ∗ globalsInv ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `disasm_insn(out, fn, pc)` (`0x403b20`) prints the instruction of the live function `p` (RSI)
at the instruction start `pc` (EDX) to `out = stderr` (RDI), and returns the next `pc` (EAX). -/
spec_theorem disasm_insn_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {nj : Nat} {p : Addr} {fi : FnInfo} {pc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &disasm_insn#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * diWx nj ≤ (f .GPR)[4]!.toNat)
    (hp : (f .GPR)[6]! = p) (hpc : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc) (hpcl : pc < fi.fc.len)
    (hd : 0 ≤ fi.fc.depthAt pc) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 (f .GPR)[7]! -∗ □ objAt p (.fn fi) -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * diWx nj)) (diWx nj) -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜(f' .GPR)[0]! = BitVec.ofNat 64 (pc + opSize (fi.fc.byte pc))⌝ ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * diWx nj)) (diWx nj) ∗ rtWorld ∗ globalsInv ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `disasm_function(out, fn)` (`0x403c80`) prints the bytecode of the live function `p` (RSI)
to `out = stderr` (RDI). -/
spec_theorem disasm_function_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {nj : Nat} {p : Addr} {fi : FnInfo}
    (hcfg : Cfg f) (hrip : f .RIP = &disasm_function#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * dfWx nj ≤ (f .GPR)[4]!.toNat)
    (hp : (f .GPR)[6]! = p) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 (f .GPR)[7]! -∗ □ objAt p (.fn fi) -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * dfWx nj)) (dfWx nj) -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * dfWx nj)) (dfWx nj) ∗ rtWorld ∗ globalsInv ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
