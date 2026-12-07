import SafeJIT.X86.TWalkTac
import SafeJIT.X86.ExecPost

/-! # ISA bridge: one `cycle` per instruction encoding

`Cfg f` is the part of `ExecPost` that user-mode code never changes (mode,
control registers, segments, system flags, debug registers, MXCSR exception
masks).  A bridge lemma
walks `cycle` with symbolic `RIP` and operand registers and shows that one
instruction updates `RIP`, the GPRs and the arithmetic flags as expected and
keeps `Cfg`.  `TextPC pc` says `pc` is in the lower canonical half.  `bv_decide`
uses it to rule out the `#GP` canonical-address branch of `fetch`. -/

namespace SafeJIT.X86
open LeanX86 Sail Sail.ArchSem Register TWalk

structure Cfg (f : Regs) : Prop where
  system_mode : f .system_mode = false
  system_state : f .system_state = .SysRunning
  fault_pending : f .fault_pending = false
  exception_depth : f .exception_depth = 0
  CR0 : f .CR0 = cr0User
  CR4 : f .CR4 = cr4User
  EFER : f .EFER = eferUser
  cur_mode : f .cur_mode = .LongMode
  cur_cpl : f .cur_cpl = 3
  SegReg : f .SegReg = #v[0#16, 0x33#16, 0x2b#16, 0#16, 0#16, 0#16]
  SegCache : f .SegCache = #v[nullSeg, userCS, userDS, nullSeg, nullSeg, nullSeg]
  DF : f .DF = 0#1
  IF_flag : f .IF_flag = 1#1
  TF : f .TF = 0#1
  IOPL : f .IOPL = 0#2
  NT : f .NT = 0#1
  RF : f .RF = 0#1
  AC_flag : f .AC_flag = 0#1
  ID : f .ID = 0#1
  VIF : f .VIF = 0#1
  VIP : f .VIP = 0#1
  ss_shadow : f .ss_shadow = 0
  sti_shadow : f .sti_shadow = 0
  DR0 : f .DR0 = 0#64
  DR1 : f .DR1 = 0#64
  DR2 : f .DR2 = 0#64
  DR3 : f .DR3 = 0#64
  DR7 : f .DR7 = 0x0000000000000400#64
  in_vmx_non_root : f .in_vmx_non_root = false
  vmx_mtf_pending : f .vmx_mtf_pending = false
  ept_active : f .ept_active = false
  in_smm : f .in_smm = false
  /-- All SIMD FP exceptions masked: user code never writes the mask bits
  (raised exceptions only set MXCSR's sticky status bits). -/
  MXCSR_masks : (f .MXCSR).extractLsb' 7 6 = 0x3f#6
  /-- All x87 FP exceptions masked: user code never writes the control word
  (FLDCW, FRSTOR, FXRSTOR, XRSTOR). -/
  x87_masks : (f .x87_cw).extractLsb' 0 6 = 0x3f#6
  /-- No unmasked x87 exception pending (FSW.ES clear), so waiting x87
  instructions do not raise #MF. -/
  x87_ES : (f .x87_sw).extractLsb' 7 1 = 0#1

/-- `simd_fp_end` ORs the raised (masked) exceptions into MXCSR's status bits,
which keeps `Cfg.MXCSR_masks`. -/
theorem mxcsr_masks_or (x : BitVec 32) (r : BitVec 6) (h : x.extractLsb' 7 6 = 0x3f#6) :
    (x ||| Functions.zero_extend (m := 32) r).extractLsb' 7 6 = 0x3f#6 := by
  simp only [Functions.zero_extend, Sail.BitVec.zeroExtend]
  bv_decide

theorem ExecPost.cfg {entry sp : BitVec 64} {f : Regs} (h : ExecPost entry sp f) : Cfg f := by
  cases h; constructor <;> first | assumption | simp only [*]; decide

/-- Instruction addresses: below `userTop` (`2^47 - 4096`, the top of user space), which
leaves room for a 15-byte instruction below the canonical hole. -/
def TextPC (pc : BitVec 64) : Prop := pc < 0x7ffffffff000#64

/-- Low 32 bits of GPR `i`. -/
def gpr32 (f : Regs) (i : Nat) : BitVec 32 := ((f .GPR)[i]!).setWidth 32

/-! The decoder's register indices for a ModRM byte, as twalk leaves them
(the widths are folded to literals, hence the explicit `HAppend`). -/

theorem idx_rm (b : BitVec 8) :
    (BitVec.toNatInt (@HAppend.hAppend (BitVec 1) (BitVec 3) (BitVec 4) _ 0#1
      (Sail.BitVec.extractLsb (Functions.sail_mask 8 b) 2 0))).toNat = (b.extractLsb' 0 3).toNat := by
  simp [Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate, Sail.BitVec.length,
    BitVec.toNatInt, BitVec.extractLsb]
  (try erw [BitVec.toNat_append]); (try simp [Nat.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]); omega

theorem idx_reg (b : BitVec 8) :
    (Functions.modrm_reg (Functions.sail_mask 8 b) (Functions.default_prefixes ())).gpr_idx = (b.extractLsb' 3 3).toNat := by
  simp [Functions.modrm_reg, Functions.default_prefixes, Sail.BitVec.extractLsb, Functions.sail_mask,
    Sail.BitVec.truncate, BitVec.toNatInt, BitVec.extractLsb]
  (try erw [BitVec.toNat_append]); (try simp [Nat.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow])
  show (_ : Nat) = _; omega

set_option maxHeartbeats 0 in
/-- `31 /r` with `mod = 11`: `xor r/m32, r32` (no prefixes).  Writes the
zero-extended result to `rm`, sets `ZF`/`SF`/`PF`, clears `CF`/`OF`; `AF` is
undefined (an oracle answer). -/
theorem cycle_xor_r32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (b.extractLsb' 0 3).toNat
    let r := (b.extractLsb' 3 3).toNat
    let v := gpr32 f m ^^^ gpr32 f r
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .GPR = (f .GPR).set! m (v.setWidth 64) ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧
      f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = 0 ∧ f' .OF = 0 ∧
      f' .ZMM = f .ZMM ∧ evs = [.read akFetch pc 1 0x31#8, .read akFetch (pc + 1) 1 b]) orc
      [⟨1, 0x31#8⟩, ⟨1, b⟩] f cycle := by
  intro m r v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, v, gpr32, m, r])
    · simp [vectorUpdate, Functions.zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb]
      congr 1
    all_goals
      try simp [Functions.acc_ifetch, BitVec.addInt]
      try simp only [Functions.compute_PF]
      try twalk_fold
      try twalk_norm
      try bv_decide

/-- A bit of an opcode byte, as the decoder reads REX fields. -/
theorem access_mask (x : BitVec 8) (i : Nat) (hi : i < 8) :
    BitVec.access (Functions.sail_mask 8 x) i = x.extractLsb' i 1 := by
  simp [BitVec.access, Functions.sail_mask, Sail.BitVec.truncate]
  ext j hj; simp at hj; subst hj; simp [hi]

/-- `rm` index with a REX.B bit. -/
theorem idx_rm_rex (rb : BitVec 1) (b : BitVec 8) :
    (BitVec.toNatInt (@HAppend.hAppend (BitVec 1) (BitVec 3) (BitVec 4) _ rb
      (Sail.BitVec.extractLsb (Functions.sail_mask 8 b) 2 0))).toNat =
      (rb ++ b.extractLsb' 0 3).toNat := by
  simp [Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate, Sail.BitVec.length,
    BitVec.toNatInt, BitVec.extractLsb]

/-- `reg` index for any prefix record. -/
theorem idx_reg_rex (b : BitVec 8) (p : LeanX86.Prefixes) :
    (Functions.modrm_reg (Functions.sail_mask 8 b) p).gpr_idx = (p.rex_r ++ b.extractLsb' 3 3).toNat := by
  simp [Functions.modrm_reg, Sail.BitVec.extractLsb, Functions.sail_mask,
    Sail.BitVec.truncate, BitVec.toNatInt, BitVec.extractLsb]

set_option maxHeartbeats 0 in
/-- `REX.W 89 /r` with `mod = 11`: `mov r/m64, r64`, any `REX.R`/`REX.B`
(`REX.X` is ignored).  Flags are unchanged. -/
theorem cycle_mov_rr64 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x b : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5)
    (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 3 ∧
      f' .GPR = (f .GPR).set! m (f .GPR)[r]! ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read akFetch pc 1 x, .read akFetch (pc + 1) 1 0x89#8,
        .read akFetch (pc + 2) 1 b]) orc
      [⟨1, x⟩, ⟨1, 0x89#8⟩, ⟨1, b⟩] f cycle := by
  intro m r
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, m, r])
    · simp [vectorUpdate]
    · simp only [Functions.acc_ifetch, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

/-- `eval_cc`'s table: bit `cc` says whether condition `cc` holds. -/
def ccTab (zf sf o pf cf : BitVec 1) : BitVec 16 :=
  (~~~zf &&& ~~~(sf ^^^ o)) ++ ((zf ||| (sf ^^^ o)) ++ (~~~(sf ^^^ o) ++ ((sf ^^^ o) ++
    (~~~pf ++ (pf ++ (~~~sf ++ (sf ++ ((~~~cf &&& ~~~zf) ++ ((cf ||| zf) ++
    (~~~zf ++ (zf ++ (~~~cf ++ (cf ++ (~~~o ++ o))))))))))))))

def ccTable (f : Regs) : BitVec 16 := ccTab (f .ZF) (f .SF) (f .OF) (f .PF) (f .CF)

/-- Condition code `cc` (the low nibble of `Jcc`/`SETcc`/`CMOVcc`) holds. -/
abbrev ccHolds (f : Regs) (cc : BitVec 4) : Prop := (ccTable f).extractLsb' cc.toNat 1 = 1#1

theorem cc_toNat (o : BitVec 8) (n : Nat) (ho : o.extractLsb' 4 4 = BitVec.ofNat 4 (n / 16))
    (hn : n % 16 = 0) (hn' : n < 256) :
    ((o.toNat : Int) - n).toNat = (o.extractLsb' 0 4).toNat := by
  have := congrArg BitVec.toNat ho
  simp [BitVec.extractLsb'_toNat] at this ⊢; omega

/-! What each condition code means (`ccHolds`). -/

theorem ccHolds_o (f : Regs) : ccHolds f 0#4 ↔ f .OF = 1#1 := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_no (f : Regs) : ccHolds f 1#4 ↔ f .OF = 0#1 := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_b (f : Regs) : ccHolds f 2#4 ↔ f .CF = 1#1 := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_ae (f : Regs) : ccHolds f 3#4 ↔ f .CF = 0#1 := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_e (f : Regs) : ccHolds f 4#4 ↔ f .ZF = 1#1 := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_ne (f : Regs) : ccHolds f 5#4 ↔ f .ZF = 0#1 := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_be (f : Regs) : ccHolds f 6#4 ↔ f .CF = 1#1 ∨ f .ZF = 1#1 := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_a (f : Regs) : ccHolds f 7#4 ↔ f .CF = 0#1 ∧ f .ZF = 0#1 := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_s (f : Regs) : ccHolds f 8#4 ↔ f .SF = 1#1 := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_ns (f : Regs) : ccHolds f 9#4 ↔ f .SF = 0#1 := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_p (f : Regs) : ccHolds f 10#4 ↔ f .PF = 1#1 := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_np (f : Regs) : ccHolds f 11#4 ↔ f .PF = 0#1 := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_l (f : Regs) : ccHolds f 12#4 ↔ f .SF ≠ f .OF := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_ge (f : Regs) : ccHolds f 13#4 ↔ f .SF = f .OF := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_le (f : Regs) : ccHolds f 14#4 ↔ f .ZF = 1#1 ∨ f .SF ≠ f .OF := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

theorem ccHolds_g (f : Regs) : ccHolds f 15#4 ↔ f .ZF = 0#1 ∧ f .SF = f .OF := by
  unfold ccHolds ccTable
  generalize f .ZF = zf, f .SF = sf, f .OF = o, f .PF = pf, f .CF = cf
  revert zf sf o pf cf; dsimp only [RegisterType]; intro zf sf o pf cf
  unfold ccTab; bv_decide

set_option maxHeartbeats 0 in
/-- `0F 80+cc rel32`: `Jcc`, any condition code. -/
theorem cycle_jcc_rel32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (o : BitVec 8) (ho : o.extractLsb' 4 4 = 8#4) (d : BitVec 32) :
    TFin (fun _ f' _ evs => Cfg f' ∧
      f' .RIP = (if ccHolds f (o.extractLsb' 0 4) then pc + 6 + d.signExtend 64 else pc + 6) ∧
      f' .GPR = f .GPR ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read akFetch pc 1 0x0f#8, .read akFetch (pc + 1) 1 o,
        .read akFetch (pc + 2) 4 d]) orc
      [⟨1, 0x0f#8⟩, ⟨1, o⟩, ⟨4, d⟩] f cycle := by
  unfold TextPC at htx
  have hcc := cc_toNat o 128 ho (by decide) (by decide)
  push_cast at hcc
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hcc] at hsplit
    first
      | rw [if_pos (show ccHolds f (o.extractLsb' 0 4) from hsplit)]
      | rw [if_neg (show ¬ccHolds f (o.extractLsb' 0 4) from hsplit)]
    refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]
      (try twalk_fold)
      (try simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
        Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate])
      (try twalk_fold)
      bv_decide
    · simp only [Functions.acc_ifetch, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `70+cc rel8`: short `Jcc`, any condition code. -/
theorem cycle_jcc_rel8 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (o : BitVec 8) (ho : o.extractLsb' 4 4 = 7#4) (d : BitVec 8) :
    TFin (fun _ f' _ evs => Cfg f' ∧
      f' .RIP = (if ccHolds f (o.extractLsb' 0 4) then pc + 2 + d.signExtend 64 else pc + 2) ∧
      f' .GPR = f .GPR ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read akFetch pc 1 o, .read akFetch (pc + 1) 1 d]) orc
      [⟨1, o⟩, ⟨1, d⟩] f cycle := by
  unfold TextPC at htx
  have hcc := cc_toNat o 112 ho (by decide) (by decide)
  push_cast at hcc
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hcc] at hsplit
    first
      | rw [if_pos (show ccHolds f (o.extractLsb' 0 4) from hsplit)]
      | rw [if_neg (show ¬ccHolds f (o.extractLsb' 0 4) from hsplit)]
    refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]
      (try twalk_fold)
      (try simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
        Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate])
      (try twalk_fold)
      bv_decide
    · simp only [Functions.acc_ifetch, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `E9 rel32`: `jmp`. -/
theorem cycle_jmp_rel32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (d : BitVec 32) :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 5 + d.signExtend 64 ∧ f' .GPR = f .GPR ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read akFetch pc 1 0xe9#8, .read akFetch (pc + 1) 4 d]) orc
      [⟨1, 0xe9#8⟩, ⟨4, d⟩] f cycle := by
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]
      (try twalk_fold)
      (try simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
        Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate])
      (try twalk_fold)
      bv_decide
    · simp only [Functions.acc_ifetch, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `EB rel8`: short `jmp`. -/
theorem cycle_jmp_rel8 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (d : BitVec 8) :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 + d.signExtend 64 ∧ f' .GPR = f .GPR ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read akFetch pc 1 0xeb#8, .read akFetch (pc + 1) 1 d]) orc
      [⟨1, 0xeb#8⟩, ⟨1, d⟩] f cycle := by
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]
      (try twalk_fold)
      (try simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
        Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate])
      (try twalk_fold)
      bv_decide
    · simp only [Functions.acc_ifetch, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide


/-- Close a leaf side goal: bit-vector arithmetic, or a register-index equation. -/
macro "idx_close" : tactic => `(tactic| first
  | done | bv_decide | (congr 1; erw [BitVec.toNat_append]; try simp) | (congr 1; try simp))

/-- The register in the low three bits of an opcode byte (`50+r`, `58+r`, `B8+r`). -/
theorem idx_op (rb : BitVec 1) (o : BitVec 8) (k : Nat) (hk : k % 8 = 0) (hk' : k < 256)
    (ho : o.extractLsb' 3 5 = BitVec.ofNat 5 (k / 8)) :
    (BitVec.toNatInt (@HAppend.hAppend (BitVec 1) (BitVec 3) (BitVec 4) _ rb
      (Functions.to_bits (l := 3) ((↑(BitVec.toNatInt (Functions.sail_mask 8 o)).toNat - (k : Int)).toNat)))).toNat =
      (rb ++ o.extractLsb' 0 3).toNat := by
  have := congrArg BitVec.toNat ho
  simp [BitVec.extractLsb'_toNat] at this
  simp [Functions.to_bits, Functions.sail_mask, Sail.BitVec.truncate, BitVec.toNatInt,
    Sail.get_slice_int, BitVec.toNat_append]
  congr 1
  simp [Nat.shiftRight_eq_div_pow] at this; omega

end SafeJIT.X86
