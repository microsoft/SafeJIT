/-
ISA bridge: one Sail `cycle` on a single instruction, with symbolic register
indices and immediates, stated over the abstract register view `gpr`/`setGpr`.

Each lemma is proved by `twalk` through fetch, decode and execute of the
real Sail model.
-/
import JuicySteak.Proc.TWalkTac
import JuicySteak.Proc.WalkLemmas
import JuicySteak.Proc.InitRegs

namespace JuicySteak.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

@[simp, twalk_simp] theorem ridx_Regidx (i : BitVec 5) : ridx (.Regidx i) = i.toNat := rfl

/-- The machine configuration that every user-mode cycle preserves: everything
`ExecPost` pins except the pc pair and the integer registers. -/
structure Cfg (f : BootRegs) : Prop where
  priv : f .cur_privilege = Privilege.User
  hart : f .hart_state = HartState.HART_ACTIVE ()
  mhartid : f .mhartid = 0#64
  mstatus : f .mstatus = 0xA00002000#64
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
  mcountinhibit : f .mcountinhibit = 0#32
  minstretcfg : f .minstretcfg = 0#64
  mideleg : f .mideleg = 0#64
  mstateen0 : f .mstateen0 = 0#64
  sstateen0 : f .sstateen0 = 0#32
  satp : f .satp = 0#64
  fcsr : f .fcsr = 0#32
  pmpcfg : f .pmpcfg_n = pmpcfgUser
  pmpaddr : f .pmpaddr_n = pmpaddrUser

theorem ExecPost.cfg {pc sp : BitVec 64} {f : BootRegs} (h : ExecPost pc sp f) : Cfg f :=
  ⟨h.priv, h.hart, h.mhartid, h.mstatus, h.misa, h.mseccfg, h.menvcfg, h.senvcfg, h.htif, h.elp,
    h.pma, h.mie, h.mip, h.sig_meip, h.sig_seip, h.mcountinhibit, h.minstretcfg, h.mideleg,
    h.mstateen0, h.sstateen0, h.satp, h.fcsr, h.pmpcfg, h.pmpaddr⟩

/-- Close `Cfg f'` for a post-state `f'` built by `BootRegs.set`/`setGpr` over `f`. -/
macro "cfg_post" : tactic => `(tactic| (
  constructor <;>
  simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, reduceCtorEq, dite_false,
    dite_true] <;>
  assumption))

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

/-- Close the leaves of an ALU instruction walk (post: fetch event, `Cfg`, pc pair
`pc + 4`, register file `setGpr f rd v`). In hint encodings (`rd = 0`) the
model writes nothing; `rd = 0` then follows from the split hypotheses. -/
macro "alu_leaf" rd:term : tactic => `(tactic| (
  all_goals (try twalk_fold)
  all_goals (try twalk_norm)
  all_goals (try twalk_fold)
  all_goals (try simp only [ridx_Regidx])
  all_goals (
    refine ⟨by simp only [BitVec.add_zero], by cfg_post,
      by simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, reduceCtorEq,
        dite_false, dite_true]; rfl,
      by simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, reduceCtorEq,
        dite_false, dite_true]; rfl, fun j => ?_⟩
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
    refine ⟨by simp only [BitVec.add_zero], by cfg_post, ?_, ?_, fun j => ?_⟩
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

/-- A data access of `n` bytes at `a`: naturally aligned, in main memory (above the
text base and below the top of the user address space, so outside the CLINT). -/
def DataAddr (a : BitVec 64) (n : Nat) : Prop :=
  a % BitVec.ofNat 64 n = 0 ∧ 0x40000000#64 ≤ a ∧ a < 0x00F0000000000000#64

/-- The access kind of an ordinary data load. -/
abbrev akData : AK := .AK_explicit { variety := .AV_plain, strength := .AS_normal }

/-- Close the leaves of a load/store walk (post: fetch and data events, `Cfg`,
`PC = nextPC = pc + 4`, and the register file). -/
macro "mem_leaf" : tactic => `(tactic| (
  all_goals (try twalk_fold)
  all_goals (try twalk_norm)
  all_goals (try twalk_fold)
  all_goals (try simp only [ridx_Regidx] at *)
  all_goals (
    refine ⟨by simp only [BitVec.add_zero], by cfg_post,
      by simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, reduceCtorEq,
        dite_false, dite_true]; rfl,
      by simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, reduceCtorEq,
        dite_false, dite_true]; rfl, fun j => ?_⟩
    simp (disch := first | decide | bv_omega) only [gpr_set_notGpr, gpr_setGpr] <;>
    first
      | rfl
      | (split <;> simp_all [extend_value] <;>
          first | done | (simp only [sign_extend, zero_extend, Sail.BitVec.signExtend,
            Sail.BitVec.zeroExtend] at *; bv_decide)))))

/-- An instruction word `w` at `pc` in the text region. -/
def TextPC (pc : BitVec 64) : Prop :=
  pc % 4 = 0 ∧ 0x40000000#64 ≤ pc ∧ pc < 0x50000000#64

set_option maxHeartbeats 0 in
/-- `addi rd, rs1, imm`, for all `rd`, `rs1`, `imm`. -/
theorem cycle_addi (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 : BitVec 5) (imm : BitVec 12) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (imm ++ rs1 ++ 0#3 ++ rd ++ 0x13#7)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat + imm.signExtend 64)) j) default
      [⟨4, (imm ++ rs1 ++ 0#3 ++ rd ++ 0x13#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_add (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x33#7)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat + gpr f rs2.toNat)) j) default
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

end JuicySteak.Proc
