/-
`emit_pop` on x86: the peephole checks.
-/
import SafeJIT.X86.Sep.CompPop

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xpp_slt {p b : Nat} (hp : p < 2^16) (hb : b < 2^16) :
    (BitVec.ofBool (BitVec.ofNat 32 p - BitVec.ofNat 32 b).msb ≠
      BitVec.ofBool ((BitVec.ofNat 32 p).ssubOverflow (BitVec.ofNat 32 b))) ↔ p < b := by
  have h1 : (BitVec.ofNat 32 p).ssubOverflow (BitVec.ofNat 32 b) = false := by
    simp only [BitVec.ssubOverflow, BitVec.toInt, BitVec.toNat_ofNat]
    simp; omega
  have h2 : (BitVec.ofNat 32 p - BitVec.ofNat 32 b).msb = decide (p < b) := by
    rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_sub]; omega
  rw [h1, h2]; by_cases h : p < b <;> simp [h]

theorem xpp_set8 (b : BitVec 8) :
    (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 b &&& 4294967293#32)) - 5#8 == 0) = true ↔
      Em.IsSet b.toNat := by
  have : (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 b &&& 4294967293#32)) - 5#8 == 0) = true ↔
      (b = 5#8 ∨ b = 7#8) := by simp only [beq_iff_eq]; bv_decide
  rw [this, Em.IsSet, Op.SET_LOCAL, Op.SET_GLOBAL]
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro (h | h)
    · left; apply BitVec.eq_of_toNat_eq; simpa using h
    · right; apply BitVec.eq_of_toNat_eq; simpa using h

theorem xpp_sle {a b : Nat} (ha : a < 2^16) (hb : b < 2^16) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠
      BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ a ≤ b := by
  have h1 : (BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b) = false := by
    simp only [BitVec.ssubOverflow, BitVec.toInt, BitVec.toNat_ofNat]
    simp; omega
  have h2 : (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb = decide (a < b) := by
    rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_sub]; omega
  have h3 : (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = decide (a = b) := by
    by_cases h : a = b
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]; intro h'
      have := congrArg BitVec.toNat h'; simp [BitVec.toNat_sub] at this; omega
  rw [h1, h2, h3]; by_cases h : a = b <;> by_cases h' : a < b <;> simp [h, h'] <;> omega

theorem xpp_lm2 {l : Nat} (h : 2 < l) (hl : l < 2 ^ 16) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 l + 18446744073709551614#64))) =
      BitVec.ofNat 32 (l - 2) := by
  have e1 : BitVec.ofNat 64 l = BitVec.ofNat 64 (l - 2) + 2#64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e1, BitVec.add_assoc, show (2#64 + 18446744073709551614#64) = 0#64 by decide, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq; simp

theorem xpp_lm2' {l : Nat} (h : 2 < l) (hl : l < 2 ^ 16) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 l + 18446744073709551614#64)) =
      BitVec.ofNat 64 (l - 2) := by
  have e1 : BitVec.ofNat 64 l = BitVec.ofNat 64 (l - 2) + 2#64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e1, BitVec.add_assoc, show (2#64 + 18446744073709551614#64) = 0#64 by decide, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem xpp_am {pc : BitVec 64} {l k : Nat} (c : BitVec 64) (h : k ≤ l)
    (hc : BitVec.ofNat 64 k + c = 0#64) : pc + BitVec.ofNat 64 l + c = pc + BitVec.ofNat 64 (l - k) := by
  have e1 : BitVec.ofNat 64 l = BitVec.ofNat 64 (l - k) + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e1, BitVec.add_assoc, BitVec.add_assoc, hc, BitVec.add_zero]

theorem xpp_am0 {l k : Nat} (c : BitVec 64) (h : k ≤ l)
    (hc : BitVec.ofNat 64 k + c = 0#64) : BitVec.ofNat 64 l + c = BitVec.ofNat 64 (l - k) := by
  have e1 : BitVec.ofNat 64 l = BitVec.ofNat 64 (l - k) + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e1, BitVec.add_assoc, hc, BitVec.add_zero]

theorem xpp_id (b : BitVec 8) :
    (BitVec.ofBool ((BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 b + 18446744073709551585#64)))).usubOverflow 1#8) = 0#1 ∧
      BitVec.ofBool (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 b + 18446744073709551585#64))) - 1#8 == 0) = 0#1) ↔
      ¬ (b.toNat = 31 ∨ b.toNat = 32) := by
  have : (BitVec.ofBool ((BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 b + 18446744073709551585#64)))).usubOverflow 1#8) = 0#1 ∧
      BitVec.ofBool (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 b + 18446744073709551585#64))) - 1#8 == 0) = 0#1) ↔
      ¬ (b = 31#8 ∨ b = 32#8) := by bv_decide
  rw [this]
  constructor
  · intro h h'; apply h; rcases h' with h' | h'
    · left; apply BitVec.eq_of_toNat_eq; simpa using h'
    · right; apply BitVec.eq_of_toNat_eq; simpa using h'
  · rintro h (rfl | rfl) <;> simp at h

variable [G : EngineGS]

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

theorem xpp_tail' {Gr G0 : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp c s : Addr} {e : Em}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x402069#64)
    (hk : ∀ i ∈ [4, 7, 13, 14, 15], (f .GPR)[i]! = G0[i]!)
    (h4 : G0[4]! = sp - 24) (h7 : G0[7]! = c) (hr : ∀ i ∈ [13, 14, 15], G0[i]! = Gr[i]!)
    (hal : sp.toNat % 16 = 8) (hsl : 1880 ≤ sp.toNat) (hs1 : 1 ≤ e.sp) :
    ⊢ codeAt 0x402010#64 popCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1872) 231 -∗
      rtWorld -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(slots (sp - 1872) 234 ∗ rtWorld ∗
        cpVarsF fa ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s (e.emitIns Op.POP 1 0 []))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} :=
  xpp_tail hpr' hcfg hrip (by rw [hk 4 (by decide), h4]) (by rw [hk 7 (by decide), h7])
    (fun i hi => by
      rw [hk i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega), hr i hi])
    hal hsl hs1

set_option hygiene false in
/-- Registers `4, 7, 13, 14, 15` are unchanged since the entry state `G0` (from `hgpr`). -/
macro "xpp_keep" : tactic => `(tactic| (
  intro i hi
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])))

set_option maxHeartbeats 8000000 in
/-- `emit_pop` from the second peephole check (`0x402058`, `rax = last_op = l ≥ 0`, first peephole
not applicable). -/
theorem xpp_p2 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp c s : Addr} {e : Em} {opn : List (Nat × Nat)} {l : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x402058#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = s) (h7 : (f .GPR)[7]! = c)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 l) (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hal : sp.toNat % 16 = 8) (hsl : 1880 ≤ sp.toNat) (hs1 : 1 ≤ e.sp)
    (hI : e.Inv opn) (hl : e.lastOp = (l : Int)) (hn1 : ¬ e.P1) :
    ⊢ codeAt 0x402010#64 popCode -∗ codeAt 0x40acf0#64 mmoveCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      cpVarsF fa -∗ slots (sp - 1872) 231 -∗
      rtWorld -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(slots (sp - 1872) 234 ∗ rtWorld ∗
        cpVarsF fa ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e.emitPop)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Hm #HC #HΦ HV Hs HW S1 S2 S3 Hfs HE Hra K
  ihave ⟨%pc, %pd, %pt, %cap, %hok, HU⟩ := emAt_open $$ HE
  ihave ⟨Hpo, KU⟩ := xpp_emAtU_prevOp $$ HU
  rw [ptsN_eq_bytes 4 (s + 24684#64)]
  xstep Hc with Hpo (v := BitVec.ofInt 32 e.prevOp)
  all_goals try (rw [h3])
  all_goals try pside
  have hd : gpr32 f 2 = BitVec.ofInt 32 e.prevOp := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have e1 := hgpr
  xstep Hc
  xstep Hc
  rw [hd] at hrip
  rcases hI.2.2.2.2.2.2.2.2.2.2.1 with hp | ⟨p, hp, hpl, hpd, hps⟩
  · rw [hp, if_pos (by decide)] at hrip
    rw [hp]
    ihave HE := emAt_close hok $$ (KU $$ Hpo)
    rw [xemitPop_pop hn1 (by rintro ⟨p', hp', -⟩; rw [hp] at hp'; omega)]
    iapply xpp_tail' hpr' hcfg hrip (by xpp_keep) h4 h7 hr hal hsl hs1 $$ Hc HC HΦ HV Hs HW S1 S2 S3 Hfs HE Hra K
  have hp16 : p < 2 ^ 16 := by have := hok.1.2.2.2.2.2.1; omega
  have hl16 : l < 2 ^ 16 := by have := hok.1.2.2.2.1; omega
  have hmsb : (BitVec.ofInt 32 (p : Int)).msb = false := by
    rw [BitVec.ofInt_natCast, BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp; omega
  rw [hp, hmsb, if_neg (by decide)] at hrip
  rw [hp] at hgpr
  clear e1 hd
  xstep Hc
  have hc1 : gpr32 f 1 = BitVec.ofNat 32 (p + 1) := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hc0 : gpr32 f 0 = BitVec.ofNat 32 l := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h0]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  rw [hc1, hc0] at hrip
  by_cases hpl1 : p + 1 = l
  rotate_left
  · have : (BitVec.ofNat 32 (p + 1) - BitVec.ofNat 32 l == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h; apply hpl1
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [this, if_neg (by decide)] at hrip
    ihave HE := emAt_close hok $$ (KU $$ Hpo)
    rw [xemitPop_pop hn1 (by rintro ⟨p', hp', hl', -⟩; rw [hp] at hp'; rw [hl] at hl'; omega)]
    iapply xpp_tail' hpr' hcfg hrip (by xpp_keep) h4 h7 hr hal hsl hs1 $$ Hc HC HΦ HV Hs HW S1 S2 S3 Hfs HE Hra K
  subst hpl1
  rw [show (BitVec.ofNat 32 (p + 1) - BitVec.ofNat 32 (p + 1) == 0) = true by simp, if_pos (by decide)] at hrip
  ihave HU := KU $$ Hpo
  ihave ⟨Hpc, KU⟩ := xpp_emAtU_pc $$ HU
  rw [ptsN_eq_bytes 8 (s + 16#64)]
  xstep Hc with Hpc (v := pc)
  all_goals try (simp only [h3])
  all_goals try mside
  have hd2 : gpr32 f 2 = BitVec.ofNat 32 p := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hd2] at hgpr
  clear hd2
  xstep Hc
  have hlen := hok.2.1
  ihave HU := KU $$ Hpc
  ihave ⟨%⟨hpa, hpo⟩, Hb, KU⟩ := xpp_emAtU_byte p (by unfold Em.len at hpl; omega) $$ HU
  have hrcx : BitVec.signExtend 64 (BitVec.ofNat 32 p) + pc = pc + BitVec.ofNat 64 p := by
    rw [← xcs_sext_ofNat32 hp16, BitVec.add_comm]; simp
  xstep Hc with Hb (v := e.code.getD p 0)
  all_goals try (rw [hrcx])
  all_goals try pside
  xstep Hc
  ihave HU := KU $$ Hb
  by_cases hdup : (e.code.getD p 0).toNat = 2
  rotate_left
  · have : (e.code.getD p 0 - 2#8 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h; apply hdup; bv_omega
    rw [this, if_pos (by decide)] at hrip
    ihave HE := emAt_close hok $$ HU
    rw [xemitPop_pop hn1 (by rintro ⟨p', hp', -, hd', -⟩; rw [hp] at hp'; cases hp'; exact hdup hd')]
    iapply xpp_tail' hpr' hcfg hrip (by xpp_keep) h4 h7 hr hal hsl hs1 $$ Hc HC HΦ HV Hs HW S1 S2 S3 Hfs HE Hra K
  have : (e.code.getD p 0 - 2#8 == 0) = true := by
    simp only [beq_iff_eq]; bv_omega
  rw [this, if_neg (by decide)] at hrip
  ihave ⟨Hbar, KU⟩ := xpp_emAtU_barrier $$ HU
  rw [ptsN_eq_bytes 4 (s + 24688#64)]
  have hd2 : gpr32 f 2 = BitVec.ofNat 32 p := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hbar (v := BitVec.ofNat 32 e.barrier)
  all_goals try (simp only [h3])
  all_goals try pside
  xstep Hc
  rw [hd2] at hrip
  have hb16 : e.barrier < 2 ^ 16 := hok.1.2.2.2.2.2.2
  ihave HU := KU $$ Hbar
  by_cases hbp : p < e.barrier
  · rw [if_pos ((xpp_slt hp16 hb16).2 hbp)] at hrip
    ihave HE := emAt_close hok $$ HU
    rw [xemitPop_pop hn1 (by rintro ⟨p', hp', -, -, hb', -⟩; rw [hp] at hp'; cases hp'; omega)]
    iapply xpp_tail' hpr' hcfg hrip (by xpp_keep) h4 h7 hr hal hsl hs1 $$ Hc HC HΦ HV Hs HW S1 S2 S3 Hfs HE Hra K
  rw [if_neg (fun h => hbp ((xpp_slt hp16 hb16).1 h))] at hrip
  have hll : p + 1 < e.code.length := by
    rcases hI.2.2.2.2.2.2.2.2.2.1 with ⟨hl', -⟩ | ⟨l', hl', hll', -⟩
    · rw [hl] at hl'; omega
    · rw [hl] at hl'; unfold Em.len at hll'; omega
  xstep Hc
  ihave ⟨%⟨hpa1, hpo1⟩, Hb, KU⟩ := xpp_emAtU_byte (p + 1) hll $$ HU
  xstep Hc with Hb (v := e.code.getD (p + 1) 0)
  all_goals try (simp only [h0])
  all_goals try pside
  have hb0 : gpr32 f 0 = BitVec.setWidth 32 (e.code.getD (p + 1) 0) := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    bv_omega
  xstep Hc
  xstep Hc
  xstep Hc
  simp (disch := decide) only [Functions.RAX, vector_set!_getElem!_self] at hrip
  rw [hb0] at hrip
  ihave HU := KU $$ Hb
  by_cases hset : Em.IsSet (e.code.getD (p + 1) 0).toNat
  rotate_left
  · have hne : (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (e.code.getD (p + 1) 0) &&&
        4294967293#32)) - 5#8 == 0) = false := Bool.eq_false_iff.2 (fun h => hset ((xpp_set8 _).1 h))
    rw [hne] at hrip
    rw [if_pos (by decide)] at hrip
    ihave HE := emAt_close hok $$ HU
    rw [xemitPop_pop hn1 (by rintro ⟨p', hp', -, -, -, hs'⟩; rw [hp] at hp'; cases hp'; exact hset hs')]
    iapply xpp_tail' hpr' hcfg hrip (by xpp_keep) h4 h7 hr hal hsl hs1 $$ Hc HC HΦ HV Hs HW S1 S2 S3 Hfs HE Hra K
  rw [(xpp_set8 _).2 hset, if_neg (by decide)] at hrip
  have hlen : e.code.length = p + 4 := by
    rcases hI.2.2.2.2.2.2.2.2.2.1 with ⟨hl', -⟩ | ⟨l', hl', -, -, hls⟩
    · rw [hl] at hl'; omega
    · rw [hl] at hl'
      have hl'' : l' = p + 1 := by omega
      subst hl''
      unfold Em.len at hls; rw [Em.byte, xpp_size hset] at hls; omega
  have hP2 : e.P2 := ⟨p, hp, hl, hdup, by omega, hset⟩
  rw [emitPop_p2 hn1 hP2 hp]
  iapply xpp_body2 hpr' hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact hrcx)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0])
    (by xpp_keep <;> exact hr _ (by simp)) hok hp hl hlen hs1
    $$ Hc Hm Hs S1 S2 S3 HU Hra
  iintro %f' %hret Hs HE Hra
  iapply K $$ %f' %hret [Hs HW HV Hfs HE] Hra
  simp only []
  iframe

set_option hygiene false in
/-- Jump to `xpp_p2` at `0x402058` (with `hn1 : ¬ e.P1`). -/
macro "xpp_go2" : tactic => `(tactic| (
  ihave HE := emAt_close hok $$ HU
  try rw [← ptsN_eq_bytes 8 (c + 128#64) s]
  iapply xpp_p2 hpr' hcfg hrip
    (by rw [hgpr]; try simp (disch := decide) only [vector_set!_getElem!_ne, h4])
    (by rw [hgpr]; try simp (disch := decide) only [vector_set!_getElem!_ne, h3])
    (by rw [hgpr]; try simp (disch := decide) only [vector_set!_getElem!_ne, h7])
    (by rw [hgpr]; try simp (disch := decide) only [vector_set!_getElem!_ne, h0])
    (by
      intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl <;>
        (rw [hgpr]; try simp (disch := decide) only [vector_set!_getElem!_ne]
         try exact hr _ (by simp)))
    hal hsl hs1 hI hl hn1 $$ Hc Hm HC HΦ HV Hs HW S1 S2 S3 Hfs HE Hra K))

set_option maxHeartbeats 8000000 in
/-- `emit_pop` from `0x402032`: `l = last_op > 2`, `barrier < l - 2`; the first peephole's byte checks. -/
theorem xpp_m3 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp c s pc pd pt : Addr} {cap : Nat} {e : Em} {opn : List (Nat × Nat)} {l : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x402032#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = s) (h7 : (f .GPR)[7]! = c)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (l - 2))
    (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hal : sp.toNat % 16 = 8) (hsl : 1880 ≤ sp.toNat) (hs1 : 1 ≤ e.sp)
    (hI : e.Inv opn) (hok : emOk e cap) (hl : e.lastOp = (l : Int)) (hl16 : l < 2 ^ 16)
    (hl2 : 2 < l) (hbl : e.barrier < l - 2) :
    ⊢ codeAt 0x402010#64 popCode -∗ codeAt 0x40acf0#64 mmoveCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      cpVarsF fa -∗ slots (sp - 1872) 231 -∗ rtWorld -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAtU s e pc pd pt cap -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(slots (sp - 1872) 234 ∗ rtWorld ∗
        cpVarsF fa ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e.emitPop)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Hm #HC #HΦ HV Hs HW S1 S2 S3 Hfs HU Hra K
  have hll : l < e.code.length := by
    rcases hI.2.2.2.2.2.2.2.2.2.1 with ⟨hl', -⟩ | ⟨l', hl', hll', -⟩
    · rw [hl] at hl'; omega
    · rw [hl] at hl'; unfold Em.len at hll'; omega
  ihave ⟨Hpc, KU⟩ := xpp_emAtU_pc $$ HU
  rw [ptsN_eq_bytes 8 (s + 16#64)]
  xstep Hc with Hpc (v := pc)
  all_goals try (simp only [h3])
  all_goals try mside
  ihave HU := KU $$ Hpc
  have hc0 : gpr32 f 0 = BitVec.ofNat 32 l := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h0]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 l) = BitVec.ofNat 64 l := by
    rw [← xcs_sext_ofNat32 hl16]; simp
  rw [hc0, hsx] at hgpr
  ihave ⟨%⟨hpa, hpo⟩, Hb, KU⟩ := xpp_emAtU_byte l hll $$ HU
  xstep Hc with Hb (v := e.code.getD l 0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have hb2 : gpr32 f 2 = BitVec.setWidth 32 (e.code.getD l 0) := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    bv_omega
  xstep Hc
  xstep Hc
  xstep Hc
  rw [hb2] at hrip
  ihave HU := KU $$ Hb
  by_cases hset : Em.IsSet (e.code.getD l 0).toNat
  rotate_left
  · have hne : (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (e.code.getD l 0) &&&
        4294967293#32)) - 5#8 == 0) = false := Bool.eq_false_iff.2 (fun h => hset ((xpp_set8 _).1 h))
    rw [hne, if_pos (by decide)] at hrip
    have hn1 : ¬ e.P1 := by
      rintro ⟨l', hl', -, -, hs', -⟩
      have : l' = l := by omega
      subst this; exact hset hs'
    xpp_go2
  rw [(xpp_set8 _).2 hset, if_neg (by decide)] at hrip
  xstep Hc
  rw [xpp_am (k := 3) _ (by omega) (by decide)] at hgpr
  ihave ⟨%⟨hpa3, hpo3⟩, Hb, KU⟩ := xpp_emAtU_byte (l - 3) (by omega) $$ HU
  xstep Hc with Hb (v := e.code.getD (l - 3) 0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  xstep Hc
  ihave HU := KU $$ Hb
  by_cases htn : (e.code.getD (l - 3) 0).toNat = Op.TONUM
  rotate_left
  · have hne : (e.code.getD (l - 3) 0 - 30#8 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h; apply htn; rw [Op.TONUM]; bv_omega
    rw [hne, if_neg (by decide)] at hrip
    xstep Hc
    have hn1 : ¬ e.P1 := by
      rintro ⟨l', hl', -, -, -, ht', -⟩
      have : l' = l := by omega
      subst this; exact htn ht'
    xpp_go2
  have heq : (e.code.getD (l - 3) 0 - 30#8 == 0) = true := by
    simp only [beq_iff_eq]; rw [Op.TONUM] at htn; bv_omega
  rw [heq, if_pos (by decide)] at hrip
  ihave ⟨%⟨hpa2, hpo2⟩, Hb, KU⟩ := xpp_emAtU_byte (l - 2) (by omega) $$ HU
  xstep Hc with Hb (v := e.code.getD (l - 2) 0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [xpp_am (k := 2) _ (by omega) (by decide)])
  all_goals try pside
  xstep Hc
  rw [xpp_am0 (k := 2) _ (by omega) (by decide)] at hgpr
  xstep Hc
  ihave HU := KU $$ Hb
  by_cases hdp : (e.code.getD (l - 2) 0).toNat = Op.DUP
  rotate_left
  · have hne : (e.code.getD (l - 2) 0 - 2#8 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h; apply hdp; rw [Op.DUP]; bv_omega
    rw [hne, if_pos (by decide)] at hrip
    have hn1 : ¬ e.P1 := by
      rintro ⟨l', hl', -, -, -, -, hd', -⟩
      have : l' = l := by omega
      subst this; exact hdp hd'
    xpp_go2
  have heq : (e.code.getD (l - 2) 0 - 2#8 == 0) = true := by
    simp only [beq_iff_eq]; rw [Op.DUP] at hdp; bv_omega
  rw [heq, if_neg (by decide)] at hrip
  ihave ⟨%⟨hpa1, hpo1⟩, Hb, KU⟩ := xpp_emAtU_byte (l - 1) (by omega) $$ HU
  xstep Hc with Hb (v := e.code.getD (l - 1) 0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [xpp_am (k := 1) _ (by omega) (by decide)])
  all_goals try pside
  have hc1 : gpr32 f 1 = BitVec.setWidth 32 (e.code.getD (l - 1) 0) := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    bv_omega
  xstep Hc
  xstep Hc
  xstep Hc
  ihave HU := KU $$ Hb
  by_cases hid : (e.code.getD (l - 1) 0).toNat = Op.INC ∨ (e.code.getD (l - 1) 0).toNat = Op.DEC
  rotate_left
  · rw [if_pos ((xpp_id _).2 (by rw [Op.INC, Op.DEC] at hid; exact hid))] at hrip
    have hn1 : ¬ e.P1 := by
      rintro ⟨l', hl', -, -, -, -, -, hd'⟩
      have : l' = l := by omega
      subst this; exact hid hd'
    xpp_go2
  rw [if_neg (fun h => (xpp_id _).1 h (by rw [Op.INC, Op.DEC] at hid; exact hid))] at hrip
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 3 := ⟨l - 3, by omega⟩
  have hP1 : e.P1 := ⟨n + 3, hl, by omega, by omega, hset, htn, hdp, hid⟩
  have hpop : e.emitPop = e.peep1 (n + 3) := by unfold Em.emitPop; rw [if_pos hP1, hl]; rfl
  have hlen : e.code.length = n + 6 := by
    rcases hI.2.2.2.2.2.2.2.2.2.1 with ⟨hl', -⟩ | ⟨l', hl', -, -, hls⟩
    · rw [hl] at hl'; omega
    · rw [hl] at hl'
      have hl'' : l' = n + 3 := by omega
      subst hl''
      unfold Em.len at hls; rw [Em.byte, xpp_size hset] at hls; omega
  rw [show n + 3 - 3 = n by omega, show n + 3 - 2 = n + 1 by omega, show n + 3 - 1 = n + 2 by omega] at hgpr
  rw [show n + 3 - 2 = n + 1 by omega] at h5
  rw [hpop]
  iapply xpp_body1 hpr' hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5])
    (by
      intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl <;>
        (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hr _ (by simp)))
    hok hl hlen hs1 $$ Hc Hm Hs S1 S2 S3 HU Hra
  iintro %f' %hret Hs HE Hra
  iapply K $$ %f' %hret [Hs HW HV Hfs HE] Hra
  simp only []
  iframe

end main

end SafeJIT.X86.Sep
