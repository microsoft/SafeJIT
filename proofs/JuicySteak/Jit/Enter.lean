import JuicySteak.Jit.Dispatch

/-!
# Entering JIT code: `jit_has_entry` and `jit_enter`
-/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## The `pc_map` of the compiled code -/

theorem compile_pcMap (i : JIn) : (compile i).pcMap = (loopEnd i).pcMap := by
  rw [compile_eq]; exact (genFixups_exec _ i _ (loopEnd_nodup i)).1

/-- The first instruction's code starts right after the prologue. -/
theorem traj_pcMap0 (i : JIn) (hl : 0 < i.fc.len) (hd : 0 ≤ i.fc.depthAt 0) :
    ∀ n, (traj i (n + 1)).2.pcMap[0]? = some ((startState i).buf.length : Int) := by
  intro n
  induction n with
  | zero =>
    show (if (0 : Nat) < i.fc.len then _ else _ : Nat × JS).2.pcMap[0]? = _
    rw [if_pos hl]
    have := (genStep_pcMap 0 i (startState i) (traj_fixW i 0)).2.2.2.1
      (by rw [(startState_pcMap i).1]; simpa using hl)
    simp only [show traj i 0 = (0, startState i) from rfl]
    rw [this, if_neg (by omega)]
  | succ n ih =>
    have hp := traj_pc_ge i (n + 1)
    show (if (traj i (n + 1)).1 < i.fc.len then _ else _ : Nat × JS).2.pcMap[0]? = _
    split
    · rw [(genStep_pcMap _ i _ (traj_fixW i (n + 1))).2.2.1 0 (by omega)]; exact ih
    · exact ih

theorem loopEnd_pcMap0 (i : JIn) (hd : 0 ≤ i.fc.depthAt 0) :
    (loopEnd i).pcMap.getD 0 (-1) = ((startState i).buf.length : Int) := by
  have hl : 0 < i.fc.len := depthAt_nonneg hd
  rw [loopEnd_eq, show i.fc.len = (i.fc.len - 1) + 1 by omega, List.getD_eq_getElem?_getD,
    traj_pcMap0 i hl hd]
  rfl

theorem traj_eq_zero {i : JIn} {m : Nat} (hl : 0 < i.fc.len) (h : (traj i m).1 = 0) : m = 0 := by
  have := traj_pc_ge i m; omega

theorem sext_ofInt4 (k : Nat) (h : 4 * k < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (4 * (k : Int))) = BitVec.ofNat 64 (4 * k) := by
  have e : BitVec.ofInt 32 (4 * (k : Int)) = BitVec.ofNat 32 (4 * k) := by
    rw [show (4 * (k : Int)) = ((4 * k : Nat) : Int) by omega, BitVec.ofInt_natCast]
  rw [e, BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem and_not1 (z : BitVec 64) (h : z.toNat % 4 = 0) : z &&& 18446744073709551614#64 = z := by
  have : z % 4#64 = 0 := by apply BitVec.eq_of_toNat_eq; simp [h]
  bv_decide

theorem and_not1' (z : BitVec 64) (h : z.toNat % 4 = 0) : z &&& ~~~1#64 = z := by
  have : z % 4#64 = 0 := by apply BitVec.eq_of_toNat_eq; simp [h]
  bv_decide

theorem compile_pos (i : JIn) : 0 < (compile i).buf.length :=
  Nat.lt_of_lt_of_le (by rw [show traj i 0 = (0, startState i) from rfl, startState_eq]; simp [deoptCode]; omega)
    (compile_len i 0)

/-- The entry for `pc`: the code of a step of the main loop whose state knows no types. -/
theorem entry_step {i : JIn} {pc : Nat} (hpc : pc < i.fc.len) (hv : 0 ≤ (compile i).pcMap.getD pc (-1)) :
    ∃ m, (traj i m).1 = pc ∧ (compile i).pcMap.getD pc (-1) = ((traj i m).2.buf.length : Int) ∧
      (pc = 0 → m = 0) := by
  rw [compile_pcMap] at hv ⊢
  obtain ⟨v, hv', -, hm⟩ := loopEnd_pcMap i hpc
  have hg : (loopEnd i).pcMap.getD pc (-1) = v := by rw [List.getD_eq_getElem?_getD, hv']; rfl
  rw [hg] at hv ⊢
  obtain ⟨m, h1, -, h2⟩ := hm hv
  exact ⟨m, h1, h2, fun h0 => traj_eq_zero (by omega) (h1.trans h0)⟩

variable [G : JuicyGS] [HG : HeapGS]

/-- At the start of the main loop, the compiler knows no types. -/
theorem tyOk_pre0 (i : JIn) {ls st : List (BitVec 64)} :
    ⊢ tyOk (G := G) (HG := HG) (preInsn 0 i (startState i)) ls st := by
  by_cases ht : i.tgts.getD 0 0 ≠ 0
  · exact tyOk_pre_tgt ht
  · have e : (preInsn 0 i (startState i)).stype = (faState i (initState i)).stype ∧
        (preInsn 0 i (startState i)).ssrc = (faState i (initState i)).ssrc ∧
        (preInsn 0 i (startState i)).ltype = (faState i (initState i)).ltype := by
      simp only [preInsn, if_neg ht, startState_eq]; simp
    exact (tyOk_fa i _).trans (tyOk_congr e.1 e.2.1 e.2.2)

/-! ## `jit_has_entry` -/

omit HG in
/-- `jit_has_entry(jc, pc)` (`40007f84`): nonzero only at an entry. -/
theorem jit_has_entry_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {p : Addr} {fi : FnInfo} {pc : Nat}
    (hx0 : x 0 = 0) (hpc : x 11 = BitVec.ofNat 64 pc) (hl : pc < fi.fc.len) :
    ⊢ textCode -∗ jitCode p fi (x 10) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ (⌜x' 10 = 0⌝ ∨ jitEntry p fi (x 10) pc) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_has_entry#64, x, f⟩) {{ Φ }} := by
  iintro #Hc HJ K
  unfold jitCode
  icases HJ with ⟨%i, %mem, %pmA, %⟨hi, hj, hpm⟩, #Hm, #Hp, -, #Hmap⟩
  have ha : pmA + BitVec.ofNat 64 (4 * pc) = pmA + x 11 <<< 2#6 := by
    rw [hpc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  ihave #He : ptsN (pmA + x 11 <<< 2#6) .discard rwPerm 4 (jcMap i pc) $$ []
  · rw [← ha]; iapply Hmap; ipureintro; exact hl
  have hal : (pmA + x 11 <<< 2#6).toNat % 4 = 0 := by rw [← ha]; bv_omega
  sl_step Hc with Hp
  sl_step Hc
  sl_step Hc
  sl_step Hc with He
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply K
  · ipureintro; unfold callerSaved; clobbers
  generalize jcMap i pc = v at *
  by_cases hv : 0 ≤ v.toInt
  · iright; unfold jitEntry; iexists pmA, v
    rw [ha]; iframe; ipureintro; exact ⟨hj, hpm, hv⟩
  · ileft; ipureintro
    have hm : v.msb = true := by
      rw [BitVec.msb_eq_toInt]; simp; omega
    simp; bv_decide

/-! ## `jit_enter` -/

set_option maxHeartbeats 8000000 in
/-- `jit_enter(jc, f, pc)` (`40007fa0`): run the JIT code from `pc`. -/
theorem jit_enter_spec {x f : Nat → BitVec 64} {nj d : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
    {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    {Bl : Addr} {rs : List (BitVec 64)} :
    ⌜x 0 = 0 ∧ x 3 = gpAddr ∧ (x 2).toNat % 16 = 0 ∧ 8 * (jeW + vcW nj (d + 1)) ≤ (x 2).toNat ∧
      nj ≤ 1000 ∧ d < 20000 ∧ x 12 = BitVec.ofNat 64 pc ∧ a.toNat % 8 = 0 ∧ (x 11).toNat % 8 = 0 ∧
      a.toNat + 8 * (ls.length + st.length + n) = E.toNat ∧
      fi.fc.nlocals + fi.fc.maxStack ≤ ls.length + st.length + n ∧
      Bl.toNat % 8 = 0 ∧ Bl.toNat + 8 * rs.length = a.toNat ∧ Bl.toNat + 0x800000 = E.toNat⌝ -∗
    □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo E ob -∗ ▷ VC -∗ objAt p (.fn fi) -∗ jitCode p fi (x 10) -∗
    (⌜pc = 0⌝ ∨ (jitEntry p fi (x 10) pc ∗ ⌜fi.tgts.getD pc 0 ≠ 0⌝)) -∗ frameAt (x 11) p fi a pc ls st n -∗
    vstk Bl rs -∗ slots (x 2 - BitVec.ofNat 64 (8 * (jeW + vcW nj (d + 1)))) (jeW + vcW nj (d + 1)) -∗
    vmWorld nj (d + 1) -∗
    (∀ (HG' : HeapGS) x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ epT HG HG' rs -∗
      vstk (HG := HG') Bl rs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * (jeW + vcW nj (d + 1)))) (jeW + vcW nj (d + 1)) -∗
      vmWorld (HG := HG') nj (d + 1) -∗
      ((⌜x' 10 = 0⌝ ∗ ptsN (x 11) (.own 1) rwPerm 8 p ∗
          ptsN (x 11 + 8) (.own 1) rwPerm 8 a ∗ anyBytes (x 11 + 16) 8 ∗
          (∃ r : BitVec 64, ptsN (x 11 + 24) (.own 1) rwPerm 8 r ∗ □ valOk (HG := HG') r) ∗
          slots a (ls.length + st.length + n)) ∨
        (⌜x' 10 = 1⌝ ∗ ∃ pc' ls' st' n', ⌜pc' < fi.fc.len ∧ ls'.length + st'.length + n' =
          ls.length + st.length + n⌝ ∗ frameAt (HG := HG') (x 11) p fi a pc' ls' st' n')) -∗
      WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
    WP (AExpr.run ⟨&jit_enter#64, x, f⟩) {{ Φ }} := by
  iintro %hc #HC #HΦ #HRo HV #Ho HJ Hen Hfa HL Hs HW K
  obtain ⟨hx0, hx3, hsp, hk, hnj, hdd, hx12, hal, hfr, hE, hN, hB⟩ := hc
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpr := rtCtx_pm $$ HC
  unfold jitCode
  icases HJ with ⟨%i, %mem, %pmA, %⟨hi, hj, hpm⟩, #Hm, #Hp, #Hcode, #Hmap⟩
  obtain ⟨hfc, hcs, htg, hhl, hgl, hics, hok, hbl⟩ := hi
  unfold frameAt
  icases Hfa with ⟨%⟨hls, hdp, hsm⟩, F0, F8, F16, F20, F24, Hv, Hsl⟩
  have hpcl : pc < fi.fc.len := depthAt_nonneg (by omega)
  ihave #He : ptsN (pmA + BitVec.ofNat 64 (4 * pc)) .discard rwPerm 4 (jcMap i pc) $$ []
  · iapply Hmap; ipureintro; exact hpcl
  ihave %hv : ⌜0 ≤ (compile i).pcMap.getD pc (-1) ∧ (pc = 0 ∨ i.tgts.getD pc 0 ≠ 0)⌝ $$ [Hen]
  · icases Hen with (%h0 | ⟨Hen, %ht⟩)
    · subst h0; ipureintro
      refine ⟨?_, Or.inl rfl⟩
      rw [compile_pcMap, loopEnd_pcMap0 i (by rw [hfc]; omega)]; omega
    · unfold jitEntry
      icases Hen with ⟨%pmA', %v, Hp', He', %⟨-, -, hv⟩⟩
      ihave %e1 := ptsN_agree 8 (x 10 + 16#64) pmA pmA' $$ [Hp']
      · isplitr; · iexact Hp
        iexact Hp'
      subst e1
      ihave %e2 := ptsN_agree 4 (pmA + BitVec.ofNat 64 (4 * pc)) (jcMap i pc) v $$ [He']
      · isplitr; · iexact He
        iexact He'
      subst e2
      ipureintro
      refine ⟨?_, Or.inr (htg ▸ ht)⟩
      revert hv; unfold jcMap; split
      · intro; assumption
      · intro h; exfalso; revert h; decide
  have ha : pmA + BitVec.ofNat 64 (4 * pc) = pmA + x 12 <<< 2#6 := by
    rw [hx12]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  ihave #He' : ptsN (pmA + x 12 <<< 2#6) .discard rwPerm 4 (jcMap i pc) $$ []
  · rw [← ha]; iexact He
  have hal4 : (pmA + x 12 <<< 2#6).toNat % 4 = 0 := by rw [← ha]; bv_omega
  sl_step Hc with Hp
  sl_step Hc
  sl_step Hc with Hm
  sl_step Hc
  sl_step Hc with He'
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have hy0 : y 0 = 0 := by rw [← hy]; sl_simp; try exact hx0
  have hy1 : y 1 = x 1 := by rw [← hy]; sl_simp
  have hy2 : y 2 = x 2 := by rw [← hy]; sl_simp
  have hy10 : y 10 = x 11 := by rw [← hy]; sl_simp
  have hy11 : y 11 = mem + BitVec.signExtend 64 (jcMap i pc) := by rw [← hy]; sl_simp
  have hxy : Clobbers x y callerSaved := by rw [← hy]; unfold callerSaved; clobbers
  have hbp := compile_pos i
  ihave ⟨%hct, #Hcd⟩ := (show codeAt mem (compile i).buf ⊢ iprop(⌜∀ n < (compile i).buf.length, TextPC (ipc mem n)⌝ ∗
    □ ∀ n w, ⌜(compile i).buf[n]? = some w⌝ → instrAt (ipc mem n) w) from .rfl) $$ Hcode
  have hm4 : mem.toNat % 4 = 0 := by
    have h := (hct 0 hbp).1; simp [ipc] at h
    have := congrArg BitVec.toNat h; simpa using this
  rw [and_not1 mem hm4]
  have hySP : y SP = x 2 := hy2
  have hyA0 : y A0 = x 11 := hy10
  have hK : 8 ≤ jeW + vcW nj (d + 1) := by unfold jeW; omega
  ihave ⟨Hs, H8⟩ := (slots_split_top 8 hK rfl).1 $$ Hs
  have hpro := wp_pro (E := ⊤) (B := mem) (i := i) (x := y) (f := f) (sl := a) (dq := .own 1) (pm := rwPerm)
    (Φ := Φ) hok hy0 (by rw [hySP]; omega) (by rw [hyA0]; exact hfr) (by decide)
  rw [show ipc mem 0 = mem by simp [ipc]] at hpro
  iapply hpro $$ [] [H8] [F8]
  · unfold codeAt; isplitr; · ipureintro; exact hct
    iexact Hcd
  · iapply slots_mv (by rw [hySP]; unfold jeW at hk ⊢; bv_omega) $$ H8
  · rw [hyA0]; iexact F8
  iintro !> Hw F8
  rw [hyA0]
  obtain ⟨m, hm1, hm2, hm0⟩ := entry_step (i := i) (pc := pc) (by rw [hfc]; exact hpcl) hv.1
  have hkb := compile_len i m
  have hjm : jcMap i pc = BitVec.ofInt 32 (4 * ((traj i m).2.buf.length : Int)) := by
    unfold jcMap; rw [if_pos hv.1, hm2]
  have hA1 : y A1 &&& ~~~1#64 = ipc mem (traj i m).2.buf.length := by
    rw [show y A1 = y 11 from rfl, hy11, hjm, sext_ofInt4 _ (by omega)]; unfold ipc; apply and_not1'; bv_omega
  rw [hA1]
  let ε : JEnv := ⟨i, mem, x 11, p, fi, a, ls.length + st.length + n, y, f, nj, d, pm, E, ob, Bl, rs⟩
  ihave #HJ : jCtx ε Φ $$ []
  · unfold jCtx; isplitr
    · ipureintro
      exact ⟨hok, hfc, hcs, htg, hhl, hgl, hN, hal, hE, hfr, by simp only [ε]; rw [hySP]; omega,
        by simp only [ε]; rw [hySP]; exact hk, hnj, hdd, by simp only [ε]; rw [← hy]; sl_simp; exact hx3, hics⟩
    iframe Hcode Ho HC HΦ HRo
  ihave #HS := SS_all $$ HJ
  ihave #HSm := HS $$ %m
  have hRO : RegsOk ε (proX i y a) := by
    simp only [ε]; unfold RegsOk proX
    simp only [updX, SP, S1, S2, S3, S4, S5, S6, S7, A0]
    refine ⟨by simp [hy0], by simp, by simp, by simp, by simp, by simp, by simp [hy10], by simp, by simp, ?_⟩
    intro j h1 h2 h3
    simp only [savedRegs, RA, S1, S2, S3, S4, S5, S6, S7, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at h2
    try simp only [SP] at h3
    simp [h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2, h3]
  have hP1 : (traj i m).1 < i.fc.len := by rw [hm1, hfc]; exact hpcl
  have hP2 : i.fc.depthAt (traj i m).1 = st.length := by rw [hm1, hfc]; exact hdp
  have hP3 : ls.length = i.fc.nlocals := by rw [hfc]; exact hls
  have hc8 : jeW + vcW nj (d + 1) - 8 = jeW - 8 + vcW nj (d + 1) := by unfold jeW; omega
  ihave Hs := (show slots (x 2 - BitVec.ofNat 64 (8 * (jeW + vcW nj (d + 1)))) (jeW + vcW nj (d + 1) - 8) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * (jeW + vcW nj (d + 1)))) (jeW - 8 + vcW nj (d + 1)) by rw [hc8]) $$ Hs
  have hn1 : (~~~1#64 : BitVec 64) = 18446744073709551614#64 := by decide
  unfold SS
  iapply HSm $$ %(proX i y a) %f %ls %st %⟨hP1, hP2, hRO, fun _ _ => rfl, hP3⟩ [] [Hw Hs F0 F8 F16 F20 F24 Hv Hsl HW K HL] [HV]
  · by_cases h0 : pc = 0
    · have := hm0 h0; subst this
      have e : preInsn (traj i 0).1 i (traj i 0).2 = preInsn 0 i (startState i) := rfl
      simp only [ε]; rw [e]; iapply tyOk_pre0
    · iapply tyOk_pre_tgt; rw [hm1]; exact hv.2.resolve_left h0
  · unfold jRes; simp only [ε]
    isplitr; · ipureintro; omega
    isplitl [Hw]; · iexact Hw
    isplitl [Hs]
    · unfold jStk; iapply slots_mv (by dsimp only; rw [hySP]; unfold jeW at hk ⊢; bv_omega) $$ Hs
    isplitl [F0]; · iexact F0
    isplitl [F8]; · iexact F8
    isplitl [F16 F20]
    · iapply slots_any 1; simp only [slots]; isplitl [F16 F20]
      · iapply (word8_split _).2
        isplitl [F16]; · iexists _; iexact F16
        iexists _; iapply ptsN_mv (by bv_omega) $$ F20
      iempintro
    isplitl [F24]; · iexact F24
    isplitl [Hv]; · iexact Hv
    isplitl [Hsl]
    · rw [show ls.length + st.length + n - (ls.length + st.length) = n by omega]; iexact Hsl
    isplitl [HW]; · iexact HW
    unfold jKontR jKont
    isplitl []; · ipureintro; exact hB
    isplitl [HL]; · iexact HL
    iintro %HG' %x' %f' %⟨hc', hf'⟩ #T HL' Hs' HW' Hr
    dsimp only
    rw [show RA = 1 from rfl, hy1, hn1]
    iapply K $$ %HG' %x' %f' %⟨hxy.trans hc', hf'⟩ T HL' [Hs'] HW' [Hr]
    · rw [hySP]; iexact Hs'
    · unfold frameAt; iexact Hr
  · inext; iexact HV

end JuicySteak.Jit
