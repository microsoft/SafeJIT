import SafeJIT.X86.BridgeAluImm8
import SafeJIT.X86.BridgeBtImm
import SafeJIT.X86.BridgeSseCvt
import SafeJIT.X86.BridgeSseFp

/-! Bridge lemmas for instructions emitted by the JIT's binop/unop code that the shared bridge
files lack: `mulsd xmm, xmm`, `cvtsi2sd xmm, r32` with a `REX.B` prefix, `btc r64, imm8` and
`xor r64, imm8`. -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

theorem xjb_update_not {w : Nat} (x : BitVec w) (k : Nat) (hk : k < w) :
    Sail.BitVec.update x k (~~~(x.extractLsb' k 1)) = x ^^^ 1#w <<< k := by
  simp only [update_eq, updateSubrange'_eq]
  ext j hj
  simp [BitVec.getElem_shiftLeft]
  by_cases hk : j < k
  · simp [hk]
  · have : j - k = 0 ↔ j = k := by omega
    simp [hk, this]; by_cases hjk : j = k
    · subst hjk; simp [BitVec.getLsbD_eq_getElem hj]
    · simp [hjk]

theorem xjb_update_not64 (x : BitVec 64) (n : Nat) :
    Sail.BitVec.update x (n % 64) (~~~(Sail.BitVec.access x (n % 64))) = x ^^^ 1#64 <<< (n % 64) := by
  rw [access_eq_extractLsb']; exact xjb_update_not x _ (Nat.mod_lt _ (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `F2 0F 59 /r`: `mulsd xmm, xmm` (rr). -/
theorem cycle_mulsd_rr_rr_xj (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (b.extractLsb' 0 3).toNat
    let r := (b.extractLsb' 3 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = (f .ZMM).set! r (setXmm (f .ZMM)[r]! ((f .ZMM)[r]!.extractLsb' 64 64 ++ Functions.__f64_mul ((f .ZMM)[r]!.extractLsb' 0 64) ((f .ZMM)[m]!.extractLsb' 0 64))) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 0xf2#8, .read (.AK_ifetch ()) (pc + 1) 1 0x0f#8, .read (.AK_ifetch ()) (pc + 2) 1 0x59#8, .read (.AK_ifetch ()) (pc + 3) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 b]) orc
      [⟨1, 0xf2#8⟩, ⟨1, 0x0f#8⟩, ⟨1, 0x59#8⟩, ⟨1, b⟩, ⟨1, b⟩] f cycle := by
  intro m r
  unfold TextPC at htx
  cases h
  set_option twalk.stop "Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run.match_1" in twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt, BitVec.subInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, r])
    all_goals (try simp only [BitVec.subInt, idx_xreg0, idx_xreg])
    all_goals first | fp_close | sse_mem_close

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `F2 REX 0F 2A /r (no `REX.W`)`: `cvtsi2sd xmm, r` (rr). -/
theorem cycle_cvtsi2sd_rr_rr_rex_xj (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 5 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = (f .ZMM).set! r (setXmm (f .ZMM)[r]! ((f .ZMM)[r]!.extractLsb' 64 64 ++ Functions.__int32_to_f64 ((f .GPR)[m]!.extractLsb' 0 32))) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 0xf2#8, .read (.AK_ifetch ()) (pc + 1) 1 x, .read (.AK_ifetch ()) (pc + 2) 1 0x0f#8, .read (.AK_ifetch ()) (pc + 3) 1 0x2a#8, .read (.AK_ifetch ()) (pc + 4) 1 b, .read (.AK_ifetch ()) (pc + 4) 1 b]) orc
      [⟨1, 0xf2#8⟩, ⟨1, x⟩, ⟨1, 0x0f#8⟩, ⟨1, 0x2a#8⟩, ⟨1, b⟩, ⟨1, b⟩] f cycle := by
  intro m r
  unfold TextPC at htx
  cases h
  set_option twalk.stop "Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run.match_1" in twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt, BitVec.subInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, r])
    all_goals (try simp only [BitVec.subInt, idx_xreg0, idx_xreg])
    have hw : (Sail.BitVec.access (Functions.sail_mask 8 x) 3 == 1#1) = false := by
      simp only [sail_mask_self, access_eq_extractLsb']; bv_decide
    all_goals (try rw [hw])
    all_goals (try simp only [ite_false, Bool.false_eq_true, Int.reduceSub, Int.reduceAdd, Int.reduceToNat])
    all_goals (try simp only [ext32_setWidth])
    all_goals first | with_reducible rfl | fp_close | cmp_close | sse_mem_close

set_option maxHeartbeats 0 in
/-- `REX.W 0F BA /7 ib` with `mod = 11`: `btc r/m64, imm8` (any `REX.B`). `CF` receives bit `imm mod 64`
of `r/m`, which is then complemented; `OF`/`SF`/`AF`/`PF` are undefined and `ZF` is unchanged. -/
theorem cycle_btc_ri64_xj (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (b : BitVec 8)
    (hb : b.extractLsb' 3 5 = 0b11111#5) (i : BitVec 8) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let a := (f .GPR)[m]!
    let k := i.toNat % 64
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 5 ∧
      f' .GPR = (f .GPR).set! m (a ^^^ 1#64 <<< k) ∧
      f' .ZF = f .ZF ∧ f' .CF = a.extractLsb' k 1 ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x0f#8,
        .read (.AK_ifetch ()) (pc + 2) 1 0xba#8, .read (.AK_ifetch ()) (pc + 3) 1 b,
        .read (.AK_ifetch ()) (pc + 4) 1 i]) orc
      [⟨1, x⟩, ⟨1, 0x0f#8⟩, ⟨1, 0xba#8⟩, ⟨1, b⟩, ⟨1, i⟩] f cycle := by
  intro m a k
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, a, k]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · simp only [BitVec.setWidth_eq, sail_mask8, toNatInt_eq, toNat_tmod64, xjb_update_not64, vectorUpdate]
    · simp only [BitVec.setWidth_eq, sail_mask8, toNatInt_eq, toNat_tmod64, access_eq_extractLsb']
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide
set_option maxHeartbeats 0 in
/-- `REX.W 83 /6 ib` with `mod = 11`: `xor r/m64, imm8` (any `REX.B`). -/
theorem cycle_xor_r64_imm8_xj (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x b : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (hb : b.extractLsb' 3 5 = 30#5) (i : BitVec 8) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let a := (f .GPR)[m]!
    let c := i.signExtend 64
    let v := a ^^^ c
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = (f .GPR).set! m v ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = 0 ∧ f' .OF = 0 ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x83#8, .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 i]) orc
      [⟨1, x⟩, ⟨1, 0x83#8⟩, ⟨1, b⟩, ⟨1, i⟩] f cycle := by
  intro m a c v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_rm_rex, access_mask, Nat.reduceLT, gpr32, m, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

end SafeJIT.X86
