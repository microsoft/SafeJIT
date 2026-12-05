/-
ISA bridge: one Sail `cycle` on a single instruction, with symbolic register
indices and immediates, stated over the abstract register view `gpr`/`setGpr`.

Each lemma is proved by `twalk` through fetch, decode and execute of the
real Sail model.
-/
import SafeJIT.RV.Proc.TWalkTac
import SafeJIT.RV.Proc.WalkLemmas
import SafeJIT.RV.Proc.InitRegs

namespace SafeJIT.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

@[simp, twalk_simp] theorem encdec_freg_backwards_eq (r : BitVec 5) :
    encdec_freg_backwards r = .Fregidx r := rfl

attribute [twalk_simp] fidx_Fregidx

@[simp, twalk_simp] theorem ridx_Regidx (i : BitVec 5) : ridx (.Regidx i) = i.toNat := rfl

/-- `fcsr` with rounding mode RNE and accrued exception flags `fl`. -/
def fcsrOf (fl : BitVec 5) : BitVec 32 := fl.setWidth 32

@[simp, twalk_simp] theorem get_FRM_fcsrOf (fl : BitVec 5) : _get_Fcsr_FRM (fcsrOf fl) = 0#3 := by
  simp only [_get_Fcsr_FRM, fcsrOf, Sail.BitVec.extractLsb]; bv_decide

@[simp, twalk_simp] theorem get_FFLAGS_fcsrOf (fl : BitVec 5) : _get_Fcsr_FFLAGS (fcsrOf fl) = fl := by
  simp only [_get_Fcsr_FFLAGS, fcsrOf, Sail.BitVec.extractLsb]; bv_decide

@[simp, twalk_simp] theorem updateSubrange_fcsrOf (fl x : BitVec 5) :
    Sail.BitVec.updateSubrange (fcsrOf fl) 4 0 x = fcsrOf x := by
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', fcsrOf]; bv_decide

@[simp, twalk_simp] theorem csr_access_type_CSRRS_true (b : Bool) :
    csr_access_type .CSRRS b true = .CSRRead := by cases b <;> rfl
@[simp, twalk_simp] theorem csr_access_type_CSRRW_true (b : Bool) :
    csr_access_type .CSRRW true b = .CSRWrite := by cases b <;> rfl
@[simp, twalk_simp] theorem csr_access_type_CSRRW_false (b : Bool) :
    csr_access_type .CSRRW false b = .CSRReadWrite := by cases b <;> rfl

/-- `fflags` is a user read-write CSR: every access type is permitted. -/
@[simp, twalk_simp] theorem check_CSR_access_fflags (t : CSRAccessType) :
    check_CSR_access 0x001#12 t = true := by
  cases t <;> rfl

@[simp, twalk_simp] theorem csr_access_type_CSRRW_beq_read (b c : Bool) :
    (csr_access_type .CSRRW b c == .CSRRead) = false := by cases b <;> rfl
@[simp, twalk_simp] theorem csr_access_type_CSRRW_bne_write (b c : Bool) :
    (csr_access_type .CSRRW b c != .CSRWrite) = !b := by cases b <;> rfl

@[simp] theorem Regidx_beq_zreg (r : BitVec 5) : (regidx.Regidx r == zreg) = (r == 0#5) := by
  have : zreg = .Regidx 0#5 := rfl
  rw [this]; rfl

@[simp] theorem zero_extend_eq_setWidth {n : Nat} (m : Nat) (x : BitVec n) :
    zero_extend (m := m) x = x.setWidth m := by
  simp [zero_extend, Sail.BitVec.zeroExtend]

@[simp] theorem nan_box_self {m n : Nat} (x : BitVec n) (h : n = m) :
    nan_box (n := m) x = x.cast h := by
  subst h
  simp only [nan_box, Sail.BitVec.length, BitVec.cast_eq]
  ext i hi; simp [BitVec.getElem_append, hi]

/-- `fsflags` (a write of the `fflags` CSR) after twalk has unfolded `updateSubrange`. -/
@[simp, twalk_simp] theorem fcsr_write_fflags (fl x : BitVec 5) :
    0xFFFFFFE0#32 &&& (0xFFFFFF1F#32 &&& fcsrOf fl ||| 0#32) ||| x.setWidth 32 = fcsrOf x := by
  simp only [fcsrOf]; bv_decide

/-- `accrue_fflags` after twalk has unfolded `updateSubrange`. -/
@[simp, twalk_simp] theorem fcsr_accrue (fl x : BitVec 5) :
    0xFFFFFFE0#32 &&& fcsrOf fl ||| x.setWidth 32 = fcsrOf x := by
  simp only [fcsrOf]; bv_decide

/-- The machine configuration that every user-mode cycle preserves: everything
`ExecPost` pins except the pc pair, the integer and FP registers, and the
accrued FP exception flags. -/
structure Cfg (f : BootRegs) : Prop where
  priv : f .cur_privilege = Privilege.User
  hart : f .hart_state = HartState.HART_ACTIVE ()
  mhartid : f .mhartid = 0#64
  mstatus : f .mstatus = 0x8000000A00006000#64
  misa : f .misa = 0x800000000014112D#64
  mseccfg : f .mseccfg = 0#64
  menvcfg : f .menvcfg = 0#64
  senvcfg : f .senvcfg = 0#64
  htif : f .htif_tohost_base = none
  elp : f .elp = landing_pad_bits_backwards landing_pad_expectation.NO_LP_EXPECTED
  pma : f .pma_regions = userPMA
  mie : f .mie = 0#64
  mip : f .mip = 0#64
  sig_meip : f .sig_meip = 0#1
  sig_seip : f .sig_seip = 0#1
  msip : f .msip = 0#32
  mtime : f .mtime = 0#64
  mtimecmp : f .mtimecmp = BitVec.allOnes 64
  written_trigger_index : f .written_trigger_index = none
  mcountinhibit : f .mcountinhibit = 0#32
  minstretcfg : f .minstretcfg = 0#64
  mideleg : f .mideleg = 0#64
  mstateen0 : f .mstateen0 = 0#64
  sstateen0 : f .sstateen0 = 0#32
  satp : f .satp = 0#64
  /-- rounding mode RNE; the accrued exception flags are arbitrary -/
  fcsr : ∃ fl : BitVec 5, f .fcsr = fcsrOf fl
  pmpcfg : f .pmpcfg_n = pmpcfgUser
  pmpaddr : f .pmpaddr_n = pmpaddrUser

theorem ExecPost.cfg {pc sp : BitVec 64} {f : BootRegs} (h : ExecPost pc sp f) : Cfg f :=
  ⟨h.priv, h.hart, h.mhartid, h.mstatus, h.misa, h.mseccfg, h.menvcfg, h.senvcfg, h.htif, h.elp,
    h.pma, h.mie, h.mip, h.sig_meip, h.sig_seip, h.msip, h.mtime, h.mtimecmp, h.written_trigger_index, h.mcountinhibit, h.minstretcfg, h.mideleg,
    h.mstateen0, h.sstateen0, h.satp, ⟨0, h.fcsr⟩, h.pmpcfg, h.pmpaddr⟩

/-- Close `Cfg f'` for a post-state `f'` built by `BootRegs.set`/`setGpr` over `f`. -/
macro "cfg_post" : tactic => `(tactic| (
  constructor <;>
  simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, setFpr_apply_notFpr,
    reduceCtorEq, dite_false, dite_true, fcsr_accrue, fcsr_write_fflags] <;>
  first | assumption | exact ⟨_, rfl⟩ | exact ⟨_, by assumption⟩))

@[simp] theorem zero_extend_bool_to_bit (b : Bool) :
    (zero_extend (m := 64) (bool_to_bit b) : BitVec 64) = if b then 1 else 0 := by
  cases b <;> rfl

@[simp] theorem zopz0zI_u_eq {n : Nat} (x y : BitVec n) : zopz0zI_u x y = decide (x < y) := by
  simp [zopz0zI_u, BitVec.toNatInt, BitVec.lt_def]

@[simp] theorem zopz0zI_s_eq {n : Nat} (x y : BitVec n) : zopz0zI_s x y = x.slt y := by
  simp [zopz0zI_s, BitVec.slt]

@[simp] theorem zopz0zKzJ_s_eq {n : Nat} (x y : BitVec n) : zopz0zKzJ_s x y = !x.slt y := by
  simp only [zopz0zKzJ_s, BitVec.slt]
  rw [Bool.eq_iff_iff]; simp

@[simp] theorem zopz0zKzJ_u_eq {n : Nat} (x y : BitVec n) :
    zopz0zKzJ_u x y = !decide (x < y) := by
  simp only [zopz0zKzJ_u, Sail.BitVec.toNatInt, BitVec.lt_def]
  rw [Bool.eq_iff_iff]; simp

theorem extractLsb'_extractLsb'_zero {n a b : Nat} (x : BitVec n) (h : a ≤ b) :
    (x.extractLsb' 0 b).extractLsb' 0 a = x.extractLsb' 0 a := by
  ext i hi; simp [BitVec.getElem_extractLsb']; omega

/-- `∀ j, fpr f' j = fpr f j` for a post-state built from `f` without FP writes. -/
macro "fpr_pres" : tactic => `(tactic|
  simp (disch := decide) only [fpr_set_notFpr, fpr_setGpr])

/-- Close the leaves of an ALU instruction walk (post: fetch event, `Cfg`, pc pair
`pc + 4`, register file `setGpr f rd v`). In hint encodings (`rd = 0`) the
model writes nothing; `rd = 0` then follows from the split hypotheses. -/
macro "alu_leaf" rd:term : tactic => `(tactic| (
  all_goals (try twalk_fold)
  all_goals (try twalk_norm)
  all_goals (try twalk_fold)
  all_goals (try simp only [ridx_Regidx])
  all_goals (
    refine ⟨by simp only [BitVec.add_zero, Sail.ArchSem.Mem_request.toArchSem, Sail.ArchSem.MemRequest.pa, MachCSL.akFetch], by cfg_post,
      by simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, reduceCtorEq,
        dite_false, dite_true]; rfl,
      by simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, reduceCtorEq,
        dite_false, dite_true]; rfl, fun j => ?_, fun j => by fpr_pres⟩
    simp (disch := first | decide | bv_omega) only [gpr_set_notGpr, gpr_setGpr,
      zero_extend_bool_to_bit, zopz0zI_u_eq, zopz0zI_s_eq, extractLsb'_extractLsb'_zero] <;>
    first
      | rfl
      | (split <;> simp_all <;> done)
      | (have hrd : $rd = 0#5 := by bv_decide
         subst hrd; simp))))

/-- Close the leaves of a control-transfer walk (post: fetch event, `Cfg`,
`PC = target` (an `if` on the branch condition for branches), `nextPC = PC`, and the
register file `setGpr f rd link` or unchanged). -/
macro "ctl_leaf" : tactic => `(tactic| (
  all_goals (try twalk_fold)
  all_goals (try twalk_norm)
  all_goals (try twalk_fold)
  all_goals (try simp only [ridx_Regidx, zopz0zI_u_eq, zopz0zI_s_eq, zopz0zKzJ_s_eq,
    zopz0zKzJ_u_eq] at *)
  all_goals (
    refine ⟨by simp only [BitVec.add_zero, Sail.ArchSem.Mem_request.toArchSem, Sail.ArchSem.MemRequest.pa, MachCSL.akFetch], by cfg_post, ?_, ?_, fun j => ?_, fun j => by fpr_pres⟩
    · simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, reduceCtorEq,
        dite_false, dite_true]
      try split
      all_goals first | rfl | (exfalso; simp_all; done) | bv_decide
    · simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, reduceCtorEq,
        dite_false, dite_true]
    · simp (disch := first | decide | bv_omega) only [gpr_set_notGpr, gpr_setGpr] <;>
      first
        | rfl
        | (split <;> simp_all <;> done))))

/-- A data access of `n` bytes at `a`: naturally aligned, in one of the two
main-memory PMA regions of `userPMA` (below the CLINT, or above it and below
2^56). -/
def DataAddr (a : BitVec 64) (n : Nat) : Prop :=
  a % BitVec.ofNat 64 n = 0 ∧
  ((a < 0x2000000#64 ∧ a + BitVec.ofNat 64 n ≤ 0x2000000#64) ∨
   (0x20C0000#64 ≤ a ∧ a < 0x00F0000000000000#64))

/-- The access kind of an ordinary data load. -/
abbrev akData : AK := .AK_Read (.Read_plain, .Load .Data)

/-- Close the leaves of a load/store walk (post: fetch and data events, `Cfg`,
`PC = nextPC = pc + 4`, and the register file). -/
macro "mem_leaf" : tactic => `(tactic| (
  all_goals (try twalk_fold)
  all_goals (try twalk_norm)
  all_goals (try twalk_fold)
  all_goals (try simp only [ridx_Regidx] at *)
  all_goals (
    refine ⟨by simp only [BitVec.add_zero, Sail.ArchSem.Mem_request.toArchSem, Sail.ArchSem.MemRequest.pa, MachCSL.akFetch], by cfg_post,
      by simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, reduceCtorEq,
        dite_false, dite_true]; rfl,
      by simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, reduceCtorEq,
        dite_false, dite_true]; rfl, fun j => ?_, fun j => by fpr_pres⟩
    simp (disch := first | decide | bv_omega) only [gpr_set_notGpr, gpr_setGpr] <;>
    first
      | rfl
      | (split <;> simp_all [extend_value] <;>
          first | done | (simp only [sign_extend, zero_extend, Sail.BitVec.signExtend,
            Sail.BitVec.zeroExtend] at *; bv_decide)))))

/-! Sign injection (`fsgnj.d`/`fsgnjn.d`/`fsgnjx.d`) as bit operations. -/
@[simp] theorem fsgnj_eq (a b : BitVec 64) :
    fmake_D (b.extractLsb' 63 1) (a.extractLsb' 52 11) (a.extractLsb' 0 52) =
      b &&& 0x8000000000000000#64 ||| a &&& 0x7FFFFFFFFFFFFFFF#64 := by
  simp only [fmake_D]; bv_decide
@[simp] theorem fsgnjn_eq (a b : BitVec 64) :
    fmake_D (1#1 ^^^ b.extractLsb' 63 1) (a.extractLsb' 52 11) (a.extractLsb' 0 52) =
      ~~~b &&& 0x8000000000000000#64 ||| a &&& 0x7FFFFFFFFFFFFFFF#64 := by
  simp only [fmake_D]; bv_decide
@[simp] theorem fsgnjx_eq (a b : BitVec 64) :
    fmake_D (a.extractLsb' 63 1 ^^^ b.extractLsb' 63 1) (a.extractLsb' 52 11) (a.extractLsb' 0 52) =
      (a ^^^ b) &&& 0x8000000000000000#64 ||| a &&& 0x7FFFFFFFFFFFFFFF#64 := by
  simp only [fmake_D]; bv_decide

/-- Close the leaves of a floating-point walk (post: fetch event, `Cfg`,
`PC = nextPC = pc + 4`, integer registers unchanged, FP registers as given). -/
macro "fp_leaf" rd:term : tactic => `(tactic| (
  all_goals (try twalk_fold)
  all_goals (try twalk_norm)
  all_goals (try twalk_fold)
  all_goals (try simp only [ridx_Regidx, fidx_Fregidx, encdec_freg_backwards_eq,
    Regidx_beq_zreg] at *)
  all_goals (
    refine ⟨by simp only [BitVec.add_zero, Sail.ArchSem.Mem_request.toArchSem, Sail.ArchSem.MemRequest.pa, MachCSL.akFetch], by cfg_post,
      by simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, setFpr_apply_notFpr,
        reduceCtorEq, dite_false, dite_true]; rfl,
      by simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, setFpr_apply_notFpr,
        reduceCtorEq, dite_false, dite_true]; rfl, fun j => ?_, fun j => ?_⟩
    · simp (disch := first | decide | bv_omega) only [gpr_set_notGpr, gpr_setGpr, gpr_setFpr,
        zero_extend_bool_to_bit, extractLsb'_extractLsb'_zero] <;>
      (try simp only [zero_extend_eq_setWidth]) <;>
      first
        | rfl
        | (split <;> simp_all <;> done)
        | (have hrd : $rd = 0#5 := by bv_decide
           subst hrd; simp)
    · simp (disch := first | decide | bv_omega) only [fpr_set_notFpr, fpr_setFpr, fpr_setGpr,
        fsgnj_eq, fsgnjn_eq, fsgnjx_eq, nan_box_self, BitVec.cast_eq] <;>
      first
        | rfl
        | (split <;> simp_all <;> done))))

/-- An instruction fetch at `pc`: aligned, in one of the two main-memory PMA regions (which are
executable). This covers `.text` and JIT code in pages from `mmap`. -/
def TextPC (pc : BitVec 64) : Prop := DataAddr pc 4

set_option maxHeartbeats 0 in
/-- `addi rd, rs1, imm`, for all `rd`, `rs1`, `imm`. -/
theorem cycle_addi (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 : BitVec 5) (imm : BitVec 12) :
    TFin (fun _ f' _ evs => evs = [.read MachCSL.akFetch pc 4 (imm ++ rs1 ++ 0#3 ++ rd ++ 0x13#7)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat + imm.signExtend 64)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (imm ++ rs1 ++ 0#3 ++ rd ++ 0x13#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmsip, hmtime, hmtcmp, hwti, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  (
    twalk
    alu_leaf rd)

set_option maxHeartbeats 0 in
theorem cycle_add (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read MachCSL.akFetch pc 4 (0#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x33#7)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat + gpr f rs2.toNat)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmsip, hmtime, hmtcmp, hwti, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  (
    twalk
    alu_leaf rd)

end SafeJIT.Proc
