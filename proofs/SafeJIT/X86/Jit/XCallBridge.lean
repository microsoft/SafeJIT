import SafeJIT.X86.BridgeMemBase

/-! The bridge of the JIT code's helper calls: `call [base + disp8]` with a REX prefix (`REX FF /2`,
as `CALL_M R_HELPERS (8h)` emits it: `41 ff 55 8h`). -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 0 in
/-- `REX FF /2`: `call [base + disp8]` (indirect, 64-bit target). -/
theorem cycle_xjcall_m_d8_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) (b : BitVec 8)
    (hr : b.extractLsb' 3 3 = 2#3) (hb : b.extractLsb' 6 2 = 1#2) (hb4 : b.extractLsb' 0 3 ≠ 4#3)
    (d : BitVec 8) (v : BitVec 64)
    (hea : Canonical ((f .GPR)[(x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat]! + d.signExtend 64)) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let ea := (f .GPR)[m]! + d.signExtend 64
    let sp := (f .GPR)[4]!
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = v ∧
      f' .GPR = (f .GPR).set! 4 (sp - 8) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0xff#8,
        .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 d, .read akData ea 8 v,
        .write (sp - 8) 8 (pc + 4)]) orc
      [⟨1, x⟩, ⟨1, 0xff#8⟩, ⟨1, b⟩, ⟨1, d⟩, ⟨8, v⟩] f cycle := by
  intro m ea sp
  unfold TextPC at htx
  unfold Canonical at hea
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    all_goals (try twalk_fold) <;> (try simp only [Functions.zero_extend, zero_extend_eq, Int.reduceToNat, BitVec.setWidth_eq, idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, ea, sp, Functions.RSP])
    all_goals (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; mem_close) | mem_close | skip
    all_goals
      simp only [Functions.juicy_access_kind, BitVec.subInt, BitVec.addInt, List.cons.injEq,
        MemEv.read.injEq, MemEv.write.injEq, Functions.zero_extend, Sail.BitVec.zeroExtend, sp, ea, m]
      simp [Sail.BitVec.length, Sail.BitVec.truncate, Functions.sail_mask]
      all_goals (try twalk_fold)
      all_goals (first | done | trivial | exact HEq.rfl | bv_decide | idx_close | mem_close | skip)
      all_goals first
        | (refine ⟨by bv_omega, by bv_omega, sign_extend_eq _, ?_⟩
           show (pc + 1#64 + 1#64 + 1#64 + 1#64).extractLsb' 0 64 = _
           simp only [BitVec.extractLsb'_eq_self]; bv_omega)
        | mem_close

set_option maxHeartbeats 0 in
/-- `FF /2` with a SIB byte without base and index: `call [disp32]` (indirect, 64-bit target), as
`CALL_ABS` emits it: `ff 14 25 disp32`. -/
theorem cycle_xjcall_abs (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hr : b.extractLsb' 3 3 = 2#3) (hb : b.extractLsb' 6 2 = 0#2)
    (hb4 : b.extractLsb' 0 3 = 4#3) (s : BitVec 8) (hs : s.extractLsb' 3 3 = 4#3)
    (hs5 : s.extractLsb' 0 3 = 5#3) (d : BitVec 32) (v : BitVec 64) (hea : Canonical (d.signExtend 64)) :
    let ea := d.signExtend 64
    let sp := (f .GPR)[4]!
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = v ∧
      f' .GPR = (f .GPR).set! 4 (sp - 8) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0xff#8, .read (.AK_ifetch ()) (pc + 1) 1 b,
        .read (.AK_ifetch ()) (pc + 2) 1 s, .read (.AK_ifetch ()) (pc + 3) 4 d, .read akData ea 8 v,
        .write (sp - 8) 8 (pc + 7)]) orc
      [⟨1, 0xff#8⟩, ⟨1, b⟩, ⟨1, s⟩, ⟨4, d⟩, ⟨8, v⟩] f cycle := by
  intro ea sp
  unfold TextPC at htx
  unfold Canonical at hea
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    all_goals (try twalk_fold) <;> (try simp only [Functions.zero_extend, zero_extend_eq, Int.reduceToNat, BitVec.setWidth_eq, idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, ea, sp, Functions.RSP])
    all_goals (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; mem_close) | mem_close | skip
    all_goals
      simp only [Functions.juicy_access_kind, BitVec.subInt, BitVec.addInt, List.cons.injEq,
        MemEv.read.injEq, MemEv.write.injEq, Functions.zero_extend, Sail.BitVec.zeroExtend, sp, ea]
      simp [Sail.BitVec.length, Sail.BitVec.truncate, Functions.sail_mask]
      all_goals (try twalk_fold)
      all_goals (first | done | trivial | exact HEq.rfl | bv_decide | idx_close | mem_close | skip)
      all_goals first
        | (refine ⟨by bv_omega, by bv_omega, sign_extend_eq _, ?_⟩
           show (pc + 1#64 + 1#64 + 1#64 + 4#64).extractLsb' 0 64 = _
           simp only [BitVec.extractLsb'_eq_self]; bv_omega)
        | mem_close

end SafeJIT.X86
