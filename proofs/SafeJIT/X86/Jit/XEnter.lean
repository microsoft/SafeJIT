import SafeJIT.X86.Jit.XPro
import SafeJIT.X86.Jit.XPcMap
import SafeJIT.X86.Jit.XBinRun
import SafeJIT.X86.Jit.XOpCallVM
import SafeJIT.X86.Sep.Intf.JitEntry
import SafeJIT.X86.Sep.BignumLemmas
import SafeJIT.X86.Sep.Text

/-! # Entering x86 JIT code: `jit_has_entry` and `jit_enter`

`jit_has_entry(jc, pc)` (`0x411cc0`) tests the sign of `jc->pc_map[pc]`; `jit_enter(jc, fr, pc)`
(`0x411cd0`) tail-jumps to the prologue with `rdi = fr` and `rsi = jc->mem + jc->pc_map[pc]`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ArchSem LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86

def xjHasEntryCode : List Byte :=
  [0x48, 0x8b, 0x47, 0x10, 0x48, 0x63, 0xf6, 0x8b, 0x04, 0xb0, 0xf7, 0xd0, 0xc1, 0xe8, 0x1f, 0xc3]
def xjEnterCode : List Byte :=
  [0x48, 0x89, 0xf8, 0x48, 0x63, 0xd2, 0x48, 0x89, 0xf7, 0x48, 0x8b, 0x08, 0x48, 0x8b, 0x40, 0x10,
   0x48, 0x63, 0x34, 0x90, 0x48, 0x01, 0xce, 0xff, 0xe1]

section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]

theorem xj_has_entry_code : textCode ⊢ codeAt 0x411cc0#64 xjHasEntryCode := textCode_code (by decide +kernel)
theorem xj_enter_code : textCode ⊢ codeAt 0x411cd0#64 xjEnterCode := textCode_code (by decide +kernel)

/-- The `pc_map` address of `pc` as `jit_has_entry`/`jit_enter` compute it. -/
theorem xj_pm_addr (pmA : Addr) {pc : Nat} (h : pc < 2 ^ 31) :
    pmA + BitVec.signExtend 64 ((BitVec.ofNat 64 pc).setWidth 32) <<< 2#2 = pmA + BitVec.ofNat 64 (4 * pc) := by
  congr 1
  have e : BitVec.signExtend 64 ((BitVec.ofNat 64 pc).setWidth 32) = BitVec.ofNat 64 pc := by
    have hm : ((BitVec.ofNat 64 pc).setWidth 32).msb = false := by
      rw [BitVec.msb_eq_decide]; simp; omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e, shl2_ofNat (by omega)]

set_option maxHeartbeats 4000000 in
/-- **`jit_has_entry(jc, pc)`**, for any JIT model: nonzero in `al` only at an entry. -/
theorem xjit_has_entry [J : JitModel] {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {p : Addr} {fi : FnInfo} {pc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x411cc0#64) (hpr' : pm'.r = true)
    (hpc : (f .GPR)[6]! = BitVec.ofNat 64 pc) (hl : pc < fi.fc.len) (h31 : pc < 2 ^ 31) :
    ⊢ textCode -∗ jitCode p fi (f .GPR)[7]! -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' =>
        iprop(⌜(f' .GPR)[0]!.setWidth 8 = 0⌝ ∨ jitEntry p fi (f .GPR)[7]! pc)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Ht HJ Hr K
  ihave #Hc := xj_has_entry_code $$ Ht
  have hcs := keep_refl Gr
  unfold jitCode
  icases HJ with ⟨%i, %mem, %pmA, %⟨-, hj, hpm⟩, -, #Hp, -, #Hmap⟩
  ihave #He : ptsN (pmA + BitVec.ofNat 64 (4 * pc)) .discard rwPerm 4 (J.pcMap i pc) $$ []
  · iapply Hmap; ipureintro; exact hl
  rw [ptsN_eq_bytes 8 (Gr[7]! + 16#64) pmA]
  xstep Hc with Hp (v := pmA)
  all_goals try (simpa using (huser 0 (by simp)).canonical)
  all_goals try (exact hdat.load8' hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  have e1 := hgpr
  have hs6 : BitVec.signExtend 64 (gpr32 f 6) <<< 2#2 = BitVec.ofNat 64 (4 * pc) := by
    have := xj_pm_addr 0#64 h31
    simp only [gpr32]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hpc]; simpa using this
  xstep Hc
  have e2 := hgpr
  rw [ptsN_eq_bytes 4 _ (J.pcMap i pc)]
  xstep Hc with He (v := J.pcMap i pc)
  all_goals try (rw [hs6])
  all_goals try (simpa using (huser 0 (by simp)).canonical)
  all_goals try (exact hdat.load4 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp))
  have hv0 : gpr32 f 0 = J.pcMap i pc := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have e3 := hgpr
  xstep Hc
  have hv1 : gpr32 f 0 = ~~~(J.pcMap i pc) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [hv0]; apply BitVec.eq_of_toNat_eq; simp
  have e4 := hgpr
  xstep Hc
  have hv2 : (f .GPR)[0]!.setWidth 8 = (~~~(J.pcMap i pc) >>> 31#8).setWidth 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [hv1]; apply BitVec.eq_of_toNat_eq; simp
    have := (J.pcMap i pc).isLt
    have h1 : (4294967295 - (J.pcMap i pc).toNat) >>> 31 < 256 := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [Nat.mod_eq_of_lt (show 4294967295 - (J.pcMap i pc).toNat < 18446744073709551616 by omega)]
    try rw [Nat.mod_eq_of_lt h1]
  have e5 := hgpr
  have h4 : (f .GPR)[4]! = Gr[4]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have hcs : Keep Gr (f .GPR) := by
    rw [hgpr]; repeat (first | refine keep_set _ ?_ | exact keep_refl _)
  clear e1 e2 e3 e4
  generalize hG1 : f .GPR = G1 at *
  rw [← h4]
  xstep Hc with Hr (v := ra)
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [Sep.qword])
  iapply K $$ %f %(by xret_k) [] Hr
  have hr0 : (f .GPR)[0]!.setWidth 8 = (~~~(J.pcMap i pc) >>> 31#8).setWidth 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hv2
  simp only []
  generalize J.pcMap i pc = v at *
  by_cases hv : 0 ≤ v.toInt
  · iright; unfold jitEntry; iexists pmA, v
    rw [ptsN_eq_bytes, ptsN_eq_bytes]
    isplitr; · iexact Hp
    isplitr; · iexact He
    ipureintro; exact ⟨hj, hpm, hv⟩
  · ileft; ipureintro
    have hm : v.msb = true := by
      rw [BitVec.msb_eq_toInt]; simp; omega
    rw [hr0]; apply BitVec.eq_of_getElem_eq; intro j hj8
    simp [BitVec.msb_eq_getLsbD_last] at hm ⊢
    rcases j with _ | j
    · simpa using hm
    · intro h; omega

end

/-! ## `jit_enter` -/

section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS] [HG : HeapGS]

/-- A state that knows no types. -/
theorem xj_tyOk_unk {s : JS} {ls st : List (BitVec 64)} (hT : ∀ k, s.stype.getD k 0 = 0)
    (hS : ∀ k, s.ssrc.getD k (-1) = -1) (hL : ∀ j, s.ltype.getD j 0 = 0) :
    ⊢ xtyOk (G := G) (HG := HG) s ls st := by
  unfold xtyOk
  iintro
  isplit
  · ipureintro; intro k _ h; rw [hS] at h; omega
  isplit
  · iintro !> %k %v %_
    rw [hT]; unfold xtyV; rw [if_neg (show ¬(0 = AT_ARRAY) by simp [AT_ARRAY])]
    isplit; · first | iempintro | (ipureintro; trivial)
    ipureintro; intro h; exact absurd h (by simp [AT_BOOL])
  · iintro !> %k %v %_
    rw [hL]; unfold xtyV; rw [if_neg (show ¬(0 = AT_ARRAY) by simp [AT_ARRAY])]
    isplit; · first | iempintro | (ipureintro; trivial)
    ipureintro; intro h; exact absurd h (by simp [AT_BOOL])

theorem xj_fa_unk (i : JIn) (s : JS) :
    (∀ k, (xjFaState i s).stype.getD k 0 = 0) ∧ (∀ k, (xjFaState i s).ssrc.getD k (-1) = -1) ∧
      ∀ j, (xjFaState i s).ltype.getD j 0 = 0 := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩ <;>
    simp only [xjFaState, List.getD_eq_getElem?_getD, List.getElem?_replicate, AT_UNKNOWN] <;>
    split <;> rfl

/-- The types at the entry of the code of `pc`: none at a jump target. -/
theorem xj_tyOk_tgt {pc : Nat} {i : JIn} {s : JS} {ls st : List (BitVec 64)} (ht : i.tgts.getD pc 0 ≠ 0) :
    ⊢ xtyOk (G := G) (HG := HG) (xjPreInsn pc i s) ls st := by
  have h := xj_fa_unk i { s with pcMap := s.pcMap.set pc (-1) }
  exact xj_tyOk_unk (by simp only [xjPreInsn, if_pos ht]; exact h.1)
    (by simp only [xjPreInsn, if_pos ht]; exact h.2.1) (by simp only [xjPreInsn, if_pos ht]; exact h.2.2)

/-- The types at the start of the main loop: none. -/
theorem xj_tyOk_pre0 (i : JIn) {ls st : List (BitVec 64)} :
    ⊢ xtyOk (G := G) (HG := HG) (xjPreInsn 0 i (xjStart i)) ls st := by
  by_cases ht : i.tgts.getD 0 0 ≠ 0
  · exact xj_tyOk_tgt ht
  · have h := xj_fa_unk i (initState i)
    exact xj_tyOk_unk (by simp only [xjPreInsn, if_neg ht, xjStart_eq]; split <;> exact h.1)
      (by simp only [xjPreInsn, if_neg ht, xjStart_eq]; split <;> exact h.2.1)
      (by simp only [xjPreInsn, if_neg ht, xjStart_eq]; split <;> exact h.2.2)

theorem xj_sext_len {L : Nat} (h : L < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (L : Int)) = BitVec.ofNat 64 L := by
  have e : BitVec.ofInt 32 (L : Int) = BitVec.ofNat 32 L := by
    apply BitVec.eq_of_toInt_eq; simp
  have hm : (BitVec.ofNat 32 L).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [e, BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq; simp; omega

variable [SafeJIT.Holds XSS_all.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- **`jit_enter(jc, fr, pc)`** for the x86 JIT: tail-jumps to the prologue, which enters the
code of `pc`. -/
theorem xjit_enter {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {nj d : Nat} {pm : Perm} {Ee : Addr} {ob : List Byte} {p : Addr} {fi : FnInfo}
    {a : Addr} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat} {B : Addr} {rs : List (BitVec 64)}
    (hrip : f .RIP = 0x411cd0#64) (hpr' : pm'.r = true)
    (hpre : JePre f nj d Ee fi a pc ls st n B rs) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ ▷ VC (G := G) (J := x86Jit) -∗ objAt p (.fn fi) -∗
      jitCode p fi (f .GPR)[7]! -∗
      (⌜pc = 0⌝ ∨ (jitEntry p fi (f .GPR)[7]! pc ∗ ⌜fi.tgts.getD pc 0 ≠ 0⌝)) -∗
      frameAt (f .GPR)[6]! p fi a pc ls st n -∗ vstk B rs -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * (jeW + vcW nj (d + 1)))) (jeW + vcW nj (d + 1)) -∗
      vmWorld nj (d + 1) -∗ bytesQ (f .GPR)[4]! dq' pm' (Sep.qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR)
        (jeQ (f .GPR)[6]! (f .GPR)[4]! nj d p fi a (ls.length + st.length + n) B rs) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hal, hsl, hnj, hdd, hpc, haal, hfal, htop, hfit0, hbal, hblo, hbsz⟩ := hpre
  generalize hG : f .GPR = Gr at *
  iintro #HC #HΦ #HRo HV #Ho HJ Hen Hfa HL Hs HW Hr K
  ihave #Hc0 := SafeJIT.X86.Sep.rtCtx_text $$ HC
  ihave #Hc := xj_enter_code $$ Hc0
  ihave %hpr := rtCtx_pm $$ HC
  ihave %hof := objAt_fn $$ Ho
  rw [jitCode_x86]
  icases HJ with ⟨%i, %mem, %pmA, %⟨hi, hj, hpm⟩, #Hm, #Hp, #Hcode, #Hmap⟩
  unfold x86JitCode
  icases Hcode with ⟨#Hcode, %hfit⟩
  have hi' := hi
  obtain ⟨hfc, hcs, htg, hhl, hgl, hics, hok, hbl⟩ := hi'
  unfold frameAt
  icases Hfa with ⟨%⟨hls, hdp, hsm⟩, F0, F8, F16, F20, F24, Hv, Hsl⟩
  have hpcl : pc < fi.fc.len := xj_depthAt_nonneg (by omega)
  have hl16 : fi.fc.len ≤ 65535 := hof.1.2.1
  ihave #He : ptsN (pmA + BitVec.ofNat 64 (4 * pc)) .discard rwPerm 4 (x86JcMap i pc) $$ []
  · iapply Hmap; ipureintro; exact hpcl
  ihave %hv : ⌜0 ≤ (compile i).pcMap.getD pc (-1) ∧ (pc = 0 ∨ i.tgts.getD pc 0 ≠ 0)⌝ $$ [Hen]
  · icases Hen with (%h0 | ⟨Hen, %ht⟩)
    · subst h0; ipureintro
      refine ⟨?_, Or.inl rfl⟩
      rw [(xj_compile_facts i).1, xjLoopEnd_pcMap0 i (by rw [hfc]; omega)]; omega
    · unfold jitEntry
      icases Hen with ⟨%pmA', %v, Hp', He', %⟨-, -, hv⟩⟩
      ihave %e1 := ptsN_agree 8 (Gr[7]! + 16#64) pmA pmA' $$ [Hp']
      · isplitr; · iexact Hp
        iexact Hp'
      subst e1
      ihave %e2 := ptsN_agree 4 (pmA + BitVec.ofNat 64 (4 * pc)) (x86JcMap i pc) v $$ [He']
      · isplitr; · iexact He
        iexact He'
      subst e2
      ipureintro
      refine ⟨?_, Or.inr (htg ▸ ht)⟩
      revert hv; unfold x86JcMap; split
      · intro; assumption
      · intro h; exfalso; revert h; decide
  xstep Hc
  have hs2 : BitVec.signExtend 64 (gpr32 f 2) <<< 2#2 = BitVec.ofNat 64 (4 * pc) := by
    have := xj_pm_addr 0#64 (pc := pc) (by omega)
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hpc]; simpa using this
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 Gr[7]! mem, ptsN_eq_bytes 8 (Gr[7]! + 16#64) pmA]
  xstep Hc with Hm (v := mem)
  all_goals try (simpa using (huser 0 (by simp)).canonical)
  all_goals try (exact hdat.load8' hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  xstep Hc with Hp (v := pmA)
  all_goals try (simpa using (huser 0 (by simp)).canonical)
  all_goals try (exact hdat.load8' hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  rw [ptsN_eq_bytes 4 _ (x86JcMap i pc)]
  xstep Hc with He (v := x86JcMap i pc)
  all_goals try (rw [hs2])
  all_goals try (simpa using (huser 0 (by simp)).canonical)
  all_goals try (exact hdat.load4 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp))
  xstep Hc
  xstep Hc
  have h4 : (f .GPR)[4]! = Gr[4]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have h7 : (f .GPR)[7]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6 : (f .GPR)[6]! = BitVec.signExtend 64 (x86JcMap i pc) + mem := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have hkp : Keep Gr (f .GPR) := by
    rw [hgpr]; repeat (first | refine keep_set _ ?_ | exact keep_refl _)
  obtain ⟨m, hm1, hm2, hm0⟩ := xj_entry_step (i := i) (pc := pc) (by rw [hfc]; exact hpcl) hv.1
  have hkb := xj_traj_buf_le i m
  have hjm : x86JcMap i pc = BitVec.ofInt 32 ((xjTraj i m).2.buf.length : Int) := by
    unfold x86JcMap; rw [if_pos hv.1, hm2]
  have hA : (f .GPR)[RSI]! = jpc mem (xjTraj i m).2.buf.length := by
    show (f .GPR)[6]! = _
    rw [h6, hjm, xj_sext_len (by omega), BitVec.add_comm]
  have hrip0 : f .RIP = jpc mem 0 := by rw [hrip]; simp [jpc]
  have hK : 7 ≤ jeW + vcW nj (d + 1) := by unfold jeW; omega
  ihave ⟨Hs, H7⟩ := (slots_split_top 7 hK rfl).1 $$ Hs
  have hnlR : xjNl i ≤ (ls ++ st).length := by
    simp only [xjNl, List.length_append]; rw [hfc]; omega
  iapply (xwp_pro (E := E) (Φ := Φ) (i := i) (B := mem) (f := f) (sp := Gr[4]!) (fr := Gr[6]!) (sl := a)
    (dq := .own 1) (pm := rwPerm) (R := ls ++ st) hok hfit hcfg hrip0 h4 h7 (by decide) hnlR) $$ Hcode [H7] [F8] Hv
  · iapply slots_mv (by unfold jeW at hK ⊢; bv_omega) $$ H7
  · iexact F8
  iintro %f' %hP Hw H1 F8 Hv
  let ε : XJEnv := ⟨i, mem, Gr[6]!, p, fi, a, ls.length + st.length + n, Gr[4]!, ra, dq', pm', f .GPR,
    E, nj, d, pm, Ee, ob, B, rs⟩
  ihave #HJ : xjCtx ε Φ $$ []
  · unfold xjCtx; isplitr
    · ipureintro; exact ⟨hi, hfit, hfit0, haal, htop, hfal, hal, hsl, hnj, hdd, hpr'⟩
    isplitr; · iexact Hcode
    isplitr; · iexact Ho
    isplitr; · iexact HC
    isplitr; · iexact HΦ
    iexact HRo
  ihave #HS := (XSS_all (ε := ε) (Φ := Φ)) $$ HJ
  ihave #HSm := HS $$ %m
  have hRO : XRegsOk ε f' ls := by
    refine ⟨⟨hP.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1⟩, fun j v hj hjv => ?_⟩
    have hjl : j < ls.length := (List.getElem?_eq_some_iff.1 hjv).1
    rw [hP.2.2.2.2.2 j (by simp only [xjNl]; rw [hfc]; omega), List.getElem?_append_left hjl, hjv]; rfl
  have hrp : f' .RIP = jpc ε.B (xjTraj ε.i m).2.buf.length := hP.2.1.trans hA
  have hP1 : (xjTraj i m).1 < i.fc.len := by rw [hm1, hfc]; exact hpcl
  have hP2 : i.fc.depthAt (xjTraj i m).1 = st.length := by rw [hm1, hfc]; exact hdp
  have hP3 : ls.length = i.fc.nlocals := by rw [hfc]; exact hls
  ihave %hob := objAt_fn $$ Ho
  have hpb : st.length ≤ (xjPreInsn (xjTraj i m).1 i (xjTraj i m).2).pb := by
    by_cases h0 : pc = 0
    · have h := hob.1.1; rw [hm1, h0, hfc, h] at hP2; omega
    · have ht : i.tgts.getD (xjTraj i m).1 0 ≠ 0 := by rw [hm1]; exact hv.2.resolve_left h0
      unfold xjPreInsn; dsimp only; rw [if_pos ht]; split <;> (dsimp only [xjFaState]; omega)
  unfold XSS
  iapply HSm $$ %f' %ls %st %⟨hP1, hP2, hRO, hrp, hP3⟩ [] [Hr Hw H1 Hs F0 F8 F16 F20 F24 Hv Hsl HW K HL] [HV]
  · by_cases h0 : pc = 0
    · have := hm0 h0; subst this
      have e : xjPreInsn (xjTraj i 0).1 i (xjTraj i 0).2 = xjPreInsn 0 i (xjStart i) := rfl
      dsimp only [ε]; rw [e]; iapply xj_tyOk_pre0
    · iapply xj_tyOk_tgt; show i.tgts.getD (xjTraj i m).1 0 ≠ 0
      rw [hm1]; exact hv.2.resolve_left h0
  · iapply (xb_resP_of_le hpb); iapply xo_resM_res
    unfold xjResM xjRes0 xjSaved xjStk xjW
    isplitl [Hr Hw H1 Hs F0 F8 F16 F20 Hv Hsl HW K HL]
    · isplitr; · ipureintro; dsimp only [ε]; omega
      isplitl [Hr]; · iexact Hr
      isplitl [Hw]; · iexact Hw
      isplitl [H1]; · iexact H1
      isplitl [Hs]; · iexact Hs
      isplitl [F0]; · iexact F0
      isplitl [F8]; · iexact F8
      isplitl [F16 F20]
      · iapply slots_any 1; simp only [slots]; isplitl [F16 F20]
        · iapply (word8_split _).2
          isplitl [F16]; · iexists _; iexact F16
          iexists _; iapply ptsN_mv (by first | (dsimp only [ε]; bv_omega) | (simp only [ε]; bv_omega)) $$ F20
        iempintro
      isplitl [Hv]; · iexact Hv
      isplitl [Hsl]
      · rw [show ls.length + st.length + n - (ls.length + st.length) = n by omega]; iexact Hsl
      isplitl [HW]; · iexact HW
      unfold xjKontR xjKont
      isplitl []; · ipureintro; exact ⟨hbal, hblo, hbsz⟩
      isplitl [HL]; · iexact HL
      iintro %HG' %f'' %hret T HL' Hs' HW' Hout Hr'
      iapply K $$ %f'' %(hret.mono hkp) [T HL' Hs' HW' Hout] Hr'
      unfold jeQ; iexists HG'
      isplitl [T]; · iexact T
      isplitl [HL']; · iexact HL'
      isplitl [Hs']; · iexact Hs'
      isplitl [HW']; · iexact HW'
      unfold xjOut; iexact Hout
    · iexact F24
  · iexact HV

section xjEnterHolds
attribute [local instance] x86Jit

spec_holds jit_enter_spec := xjit_enter hrip hpr' hpre

end xjEnterHolds

section xjHasEntryHolds
variable [J : JitModel]

spec_holds jit_has_entry_spec := xjit_has_entry hcfg hrip hpr' hpc hl hl'

end xjHasEntryHolds
