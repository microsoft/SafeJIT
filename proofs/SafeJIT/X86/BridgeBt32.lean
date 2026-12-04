import SafeJIT.X86.BridgeAluBase
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

/-! `bt r/m32, r32` (`REX 0F A3`), register form. -/

/-- `bt`'s 32-bit register-form bit index. -/
theorem access_tmod32 (a c : BitVec 32) :
    BitVec.access a ((BitVec.toNatInt c).tmod 32).toNat = (a >>> (c &&& 31#32)).setWidth 1 := by
  have h1 : ((BitVec.toNatInt c).tmod 32).toNat = c.toNat % 32 := by
    simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
    rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
  have h2 : (c &&& 31#32).toNat = c.toNat % 32 := by
    rw [BitVec.toNat_and, show (31#32).toNat = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [h1]
  ext j hj
  simp at hj; subst hj
  simp [BitVec.access, BitVec.getElem_ushiftRight, h2]
  have : c.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [getElem!_pos a _ this, BitVec.getLsbD_eq_getElem this]

set_option maxHeartbeats 0 in
/-- `REX 0F A3 /r` with `mod = 11`: `bt r/m32, r32` (`REX.W = 0`, any `REX.R`/`REX.B`). Only `CF` is specified (the bit of `r/m` selected by `r mod 32`); `ZF` and the registers are unchanged, and `OF`/`SF`/`AF`/`PF` are undefined. -/
theorem cycle_bt_rr32_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x b : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    let a := gpr32 f m
    let c := gpr32 f r
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = f .ZF ∧ f' .CF = (a >>> (c &&& 31#32)).setWidth 1 ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x0f#8, .read (.AK_ifetch ()) (pc + 2) 1 0xa3#8, .read (.AK_ifetch ()) (pc + 3) 1 b]) orc
      [⟨1, x⟩, ⟨1, 0x0f#8⟩, ⟨1, 0xa3#8⟩, ⟨1, b⟩] f cycle := by
  intro m r a c
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, r, a, c]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [BitVec.setWidth_eq, access_tmod32]; first | done | alu_close) | alu_close

end SafeJIT.X86
