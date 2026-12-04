import SafeJIT.X86.BridgeCcBase
import SafeJIT.X86.BridgeMemImmBase

/-! `SETcc` to memory (`0F 90+cc /0`), `[base + disp32]`. -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 0 in
/-- `0F 90+cc /0` with `mod = 10`: `setcc byte [base + disp32]`. -/
theorem cycle_setcc_m8_d32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (o : BitVec 8) (ho : o.extractLsb' 4 4 = 9#4) (b : BitVec 8)
    (hb : b.extractLsb' 6 2 = 2#2) (hb4 : b.extractLsb' 0 3 ≠ 4#3) (d : BitVec 32)
    (hea : Canonical ((f .GPR)[(0#1 ++ b.extractLsb' 0 3).toNat]! + d.signExtend 64)) :
    let m := (b.extractLsb' 0 3).toNat
    let ea := (f .GPR)[m]! + d.signExtend 64
    let v : BitVec 8 := if ccHolds f (o.extractLsb' 0 4) then 1 else 0
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 7 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x0f#8, .read (.AK_ifetch ()) (pc + 1) 1 o,
        .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 4 d, .write ea 1 v]) orc
      [⟨1, 0x0f#8⟩, ⟨1, o⟩, ⟨1, b⟩, ⟨4, d⟩] f cycle := by
  intro m ea v
  unfold TextPC at htx
  unfold Canonical at hea
  have hcc := cc_toNat o 144 ho (by decide) (by decide)
  push_cast at hcc
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, ea, v, hcc])
    all_goals (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
  all_goals
    simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
      Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate,
      Functions.juicy_access_kind, List.cons.injEq, MemEv.read.injEq, MemEv.write.injEq,
      Sail.BitVec.length]
    (try twalk_fold)
    (try twalk_norm)
    (try twalk_fold)
    (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    and_intros
    all_goals try (first | trivial | exact HEq.rfl | bv_decide)
  all_goals
    apply heq_of_eq
    rw [hcc]
    have key : ∀ x : BitVec 1, x = (ccTable f).extractLsb' (o.extractLsb' 0 4).toNat 1 →
        x.setWidth 8 = if ccHolds f (o.extractLsb' 0 4) then 1 else 0 := by
      intro x hx; subst hx; unfold ccHolds
      generalize (ccTable f).extractLsb' (o.extractLsb' 0 4).toNat 1 = y
      split <;> bv_decide
    exact key _ rfl

end SafeJIT.X86
