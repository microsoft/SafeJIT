import SafeJIT.RV.Jit.GSmall

/-! # The virtual operand stack: `load_local`, `load_const`, `load_stack`, `materialize`, `flush_below` -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

omit G in
theorem mv_word2 {r p : Nat} (hr : r < 32) (hp : p < 32) :
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 p)) <<< 15#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 7#5) ||| 19#64))).setWidth 32 =
      wMV r p := by
  unfold wMV
  rw [← toNat_rg hp, ← toNat_rg hr]
  generalize rg p = x; generalize rg r = y
  simp only [BitVec.ofNat_toNat, Instr.encode]
  bv_decide

set_option maxHeartbeats 8000000 in
/-- `load_local(j, rd, l)`. -/
theorem w_loadLocal {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {rd l : Nat}
    (hn : 40 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 rd)
    (h12 : y 12 = BitVec.ofNat 64 l) (hrd : rd < 32) (hl : l < 2 ^ 16)
    (hb : s.buf.length + 7 < 2 ^ 28) :
    ⊢ GSpec e Φ n &load_local#64 y f s (loadLocal rd (l : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  ihave #HI := gRo_img $$ Hfi
  rinit y
  have hsp0 := hc.sp
  have r0 : y 0 = 0 := hc.r0
  have hpmr := e.hpm
  ihave HT := roImg_bytes (pm := e.pm) 10576 _ gLrTbl_img (by decide) $$ HI
  sl_steps Hc
  sl_step Hc
  sl_cases hsm
  all_goals rw [h12, slt_ofNat (by omega) (by omega)] at hsm
  · have hl5 : ¬ (l : Int) < NLREG := by unfold NLREG; simp at hsm; omega
    sl_steps Hc
    sl_step Hc
    sl_regs z hz
    rcarry hz
    have hret : Clobbers y z callerSaved := by rret
    have hc' : GC e z := ⟨r0, r3, by rw [hclT 2 (by decide)]; exact hsp0, r10⟩
    rw [show exec (loadLocal rd (l : Int)) e.i s = exec (LDX rd S1 (localOff l)) e.i s by
      unfold loadLocal; rw [if_neg hl5]]
    iapply gspec_tail hret (hclT 1 (by decide)) (hclT 2 (by decide))
      (w_ldx (s := s) (off := localOff l) (base := S1) hn hn' hc' h11 (by rw [h12]; rfl) (by rw [r13, ls_e2 (by omega)]; unfold localOff; rw [show (l : Int) * 8 = ((8 * l : Nat) : Int) by omega, BitVec.ofInt_natCast]) hrd (by decide)
        (by unfold localOff; omega) (by unfold localOff; omega) hb) $$ [] HW K
    unfold gP; iframe Hc HR HΦ Hfi
  · have hl5 : l < 5 := by simp at hsm; omega
    ihave ⟨#Ht, -⟩ := tbl_rd _ 5 l hl5 (1073850704#64)
      (&loc_regs#64 + BitVec.ofNat 64 (4 * l)) (by bv_omega) $$ HT
    sl_steps Hc
    sl_step Hc with Ht
    all_goals try (rw [h12, shl2]; done)
    sl_steps Hc
    sl_step Hc
    sl_regs z hz
    rcarry hz
    have hret : Clobbers y z callerSaved := by rret
    have hc' : GC e z := ⟨r0, r3, by rw [hclT 2 (by decide)]; exact hsp0, r10⟩
    have hw : (z 11).setWidth 32 = wMV rd (locReg l) := by
      rw [h11, show gLrTbl l = BitVec.ofNat 32 (locReg l) from rfl]; exact mv_word2 hrd (locReg_lt _)
    rw [show exec (loadLocal rd (l : Int)) e.i s = exec (put ((z 11).setWidth 32)) e.i s by
      rw [hw, exec_put, exec_loadLocal hrd (by unfold SmallL; omega), lLocW, if_pos (by unfold NLREG; omega)]; rfl]
    iapply gspec_tail hret (hclT 1 (by decide)) (hclT 2 (by decide))
      (w_put (s := s) (by omega) hn' hc' (by omega)) $$ [] HW K
    unfold gP; iframe Hc HR HΦ Hfi

omit G in
theorem ex32_eq (x : BitVec 64) : BitVec.extractLsb' 0 32 x = x.setWidth 32 := by
  ext i hi; simp

set_option maxHeartbeats 16000000 in
/-- `load_const(j, rd, v)`. -/
theorem w_loadConst {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {rd : Nat}
    (hn : 52 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 rd) (hrd : rd < 32)
    (hb : s.buf.length + 14 < 2 ^ 28) :
    ⊢ GSpec e Φ n &load_const#64 y f s (loadConst rd (y 12)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  obtain ⟨v, hv⟩ : ∃ v, y 12 = v := ⟨_, rfl⟩
  rw [hv]
  have hx3 : -2 ^ 31 ≤ (v.setWidth 32).toInt := BitVec.le_toInt _
  have hx4 : (v.setWidth 32).toInt < 2 ^ 31 := BitVec.toInt_lt
  rinit y
  have hsp0 := hc.sp
  have r0 : y 0 = 0 := hc.r0
  sl_steps Hc
  sl_step Hc
  sl_cases hi
  · rw [hv] at hi
    ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z1 hz1
    rcarry hz1
    have hti : (z1 12).toInt = (v.setWidth 32).toInt := by
      rfacts; rw [BitVec.toInt_signExtend_of_le (by decide), ex32_eq]
    have hli := w_liAny (e := e) (Φ := Φ) (n := n - 4) (y := z1) (f := f) (s := s) (rd := rd)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by rfacts) hrd (by omega)
    unfold GSpec gP at hli
    rw [hti] at hli
    iapply hli $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    rcarry hcl
    rw [exec_LI hrd (v.setWidth 32).toInt (by omega) (by omega)]
    have hl1 := liCode_short rd (v.setWidth 32).toInt (by omega) (by omega)
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hret : Clobbers y z2 callerSaved := by rret
    rw [show exec (loadConst rd v) e.i s =
        exec (boxInt rd) e.i { s with buf := s.buf ++ liCode rd (v.setWidth 32).toInt } by
      unfold loadConst; rw [if_pos (show v >>> 48 = 65529#64 from hi), exec_bind, exec_LI hrd _ (by omega) (by omega)]]
    iapply gspec_tail hret r1 (by rfacts; bv_omega)
      (w_boxInt (e := e) (Φ := Φ) (n := n) (f := f) (s := { s with buf := s.buf ++ liCode rd (v.setWidth 32).toInt })
        (by omega) hn' hc2 (by rfacts) hrd (by simp only [List.length_append]; omega)) $$ [] [HW F0 F1 F2 F3] K
    · unfold gP; iframe Hc HR HΦ Hfi
    · iapply (gW_push 4 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
      isplitl [F0 F1 F2 F3]
      · iapply slots4_close (a := y 2); iframe F0
        isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
        isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
        iapply ptsN_mv (by bv_omega) $$ F3
      · iapply gW_congr (by bv_omega) rfl $$ HW
  · rw [hv] at hi
    sl_steps Hc
    sl_step Hc
    sl_regs z hz
    rcarry hz
    have hret : Clobbers y z callerSaved := by rret
    have hc' : GC e z := ⟨r0, r3, by rw [hclT 2 (by decide)]; exact hsp0, r10⟩
    rw [show loadConst rd v = LI rd v.toInt by unfold loadConst; rw [if_neg (show ¬ v >>> 48 = 65529#64 from hi)]]
    have := w_liAny (e := e) (Φ := Φ) (n := n) (y := z) (f := f) (s := s) (rd := rd) (by omega) hn' hc'
      (by rfacts) hrd (by omega)
    rw [show z 12 = v by rfacts] at this
    iapply gspec_tail hret (hclT 1 (by decide)) (hclT 2 (by decide)) this $$ [] HW K
    unfold gP; iframe Hc HR HΦ Hfi

omit G in
theorem zext8_ofNat {t : Nat} (ht : t < 256) : BitVec.setWidth 64 (BitVec.ofNat 8 t) = BitVec.ofNat 64 t := by
  apply BitVec.eq_of_toNat_eq; simp; omega

omit G in
theorem sext_small {x : BitVec 64} (h : x.toNat < 2 ^ 16) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 x) = BitVec.ofNat 64 x.toNat := by
  obtain ⟨l, hl, rfl⟩ : ∃ l, l < 2 ^ 16 ∧ x = BitVec.ofNat 64 l := ⟨x.toNat, h, by simp⟩
  rw [ex32, sext_ofNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

omit G in
theorem setw_small {x : BitVec 64} (h : x.toNat < 2 ^ 16) : (x.setWidth 32).toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

/-- The fields `load_stack` reads, for slot `k`. -/
theorem jVirt_rd (j : Addr) {v : Bool} {pb spb : Nat} {pk spk : List Nat} {pa spa : List (BitVec 64)}
    (k : Nat) (hk : k < pk.length) :
    jVirt j v pb pk pa spb spk spa ⊢ ∃ ppk ppa : Addr,
      ⌜ppa.toNat % 8 = 0 ∧ vInv pb pk pa spb spk spa⌝ ∗
      ptsN (j + 345#64) (.own 1) rwPerm 1 (if v then 1 else 0) ∗
      ptsN (j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb) ∗
      ptsN (j + 352#64) (.own 1) rwPerm 8 ppk ∗
      (ppk + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (pk.getD k 0)⟩ ∗
      ptsN (j + 360#64) (.own 1) rwPerm 8 ppa ∗
      ptsN (ppa + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 (pa.getD k 0) ∗
      (ptsN (j + 345#64) (.own 1) rwPerm 1 (if v then 1 else 0) -∗
        ptsN (j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb) -∗
        ptsN (j + 352#64) (.own 1) rwPerm 8 ppk -∗
        (ppk + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (pk.getD k 0)⟩ -∗
        ptsN (j + 360#64) (.own 1) rwPerm 8 ppa -∗
        ptsN (ppa + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 (pa.getD k 0) -∗
        jVirt j v pb pk pa spb spk spa) := by
  unfold jVirt mblock
  iintro ⟨%ppk, %ppa, %hv, Hvb, Hpb, Hpk, Hpa, ⟨%hm1, K1, K2, Kb⟩, ⟨%hm2, A1, A2, Ab⟩, Hsp⟩
  have hka : k < pa.length := by rw [hv.1]; exact hk
  have hg : pa[k] = pa.getD k 0 := by simp [List.getD_eq_getElem?_getD, hka]
  have hg' : pk.getD k 0 = pk[k] := by simp [List.getD_eq_getElem?_getD, hk]
  ihave ⟨Hk, Kw⟩ := bytes8_upd pk k ppk hk $$ Kb
  ihave ⟨Ha, Aw⟩ := words_upd pa k ppa hka $$ Ab
  iexists ppk; iexists ppa
  isplitr; · ipureintro; exact ⟨by omega, hv⟩
  rw [← hg]
  iframe Hvb Hpb Hpk Hk Hpa Ha
  iintro Hvb Hpb Hpk Hk Hpa Ha
  ihave Kb := Kw $$ %(pk.getD k 0) Hk
  ihave Ab := Aw $$ %(pa[k]) Ha
  rw [hg', List.set_getElem_self, List.set_getElem_self]
  iexists ppk; iexists ppa
  isplitr; · ipureintro; exact hv
  iframe Hvb Hpb Hpk Hpa Hsp
  isplitl [K1 K2 Kb]
  · iframe K1 K2 Kb; ipureintro; exact hm1
  · iframe A1 A2 Ab; ipureintro; exact hm2

set_option maxHeartbeats 16000000 in
/-- `load_stack(j, rd, k)`. -/
theorem w_ldstack {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {rd k : Nat}
    (hn : 52 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 rd)
    (h12 : y 12 = BitVec.ofNat 64 k) (hrd : rd < 32) (hk : e.i.fc.nlocals + k < 2 ^ 20)
    (hks : k < s.stype.length) (hl : s.buf.length + 14 < 2 ^ 28) :
    ⊢ GSpec e Φ n &load_stack#64 y f s (loadStack rd (k : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave #Hnl := gRo_nl $$ Hfi
  ihave #HI := gRo_img $$ Hfi
  ihave HPT := roImg_bytes (pm := e.pm) 10600 _ gPoolTbl_img (by decide) $$ HI
  ihave ⟨#Hpt, -⟩ := tbl_rd _ 8 (k % 8) (by omega) (&_etext#64 + BitVec.ofNat 64 10600)
      (&_etext#64 + BitVec.ofNat 64 10600 + BitVec.ofNat 64 (4 * (k % 8))) rfl $$ HPT
  rw [← e.hfc]
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  have hkp : k < s.pkind.length := by have := hTL.1; have := hTL.2.2.2.1; omega
  ihave ⟨%ppk, %ppa, %⟨hal, hvi⟩, HVb, HPb, HPk, HKb, HPa, HAw, HVc⟩ := jVirt_rd e.j k hkp $$ HV
  have hpb : s.pb < 2 ^ 31 := hvi.2.2.2.2.1
  have hkd : s.pkind.getD k 0 < 256 := hvi.2.2.2.2.2.2.1 _ (by simp [List.getD_eq_getElem?_getD, hkp])
  rinit y
  have hj0 : e.j = y 10 := hc.r10.symm
  have hsp0 := hc.sp
  have r0 : y 0 = 0 := hc.r0
  have hpmr := e.hpm
  rw [hj0]
  sl_step Hc with HPb
  all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
  sl_steps Hc
  sl_step Hc
  sl_cases hlt
  all_goals rw [h12, slt_sext_ofNat (by omega) hpb] at hlt
  · have hm : (k : Int) < s.pb := by simp at hlt; omega
    sl_step Hc with HX
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_steps Hc
    sl_step Hc with Hnl
    all_goals try (have := e.hfp; bv_omega)
    sl_steps Hc
    sl_step Hc
    sl_regs z hz
    rcarry hz
    rw [stk_off hk] at r13
    have hret : Clobbers y z callerSaved := by rret
    have hc' : GC e z := ⟨r0, r3, by rw [hclT 2 (by decide)]; exact hsp0, r10⟩
    rw [show exec (loadStack rd (k : Int)) e.i s = exec (LDX rd S1 (((e.i.fc.nlocals : Int) + k) * 8)) e.i s by
      rw [exec_loadStack hrd _ (by unfold SmallS; omega), exec_LDX hrd (by decide) _ (by omega) (by omega), lsW,
        if_pos (by first | exact Or.inl hm | exact Or.inr hm)]]
    ihave HV := HVc $$ HVb HPb HPk HKb HPa HAw
    iapply gspec_tail hret (hclT 1 (by decide)) (hclT 2 (by decide))
      (w_ldx (s := s) (off := ((e.i.fc.nlocals : Int) + k) * 8) (base := S1) (by omega) hn' hc' h11
        (by rw [h12]; rfl) r13 hrd (by decide) (by omega) (by omega) (by omega)) $$ [] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB] K
    · unfold gP; iframe Hc HR HΦ Hfi
    · iapply gW_close; unfold gR jCore; rw [← hj0]
      iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL
  · have hge : ¬ (k : Int) < s.pb := by simp at hlt; omega
    cases hv : s.virt
    · simp only [Bool.false_eq_true, if_false]
      sl_step Hc with HVb
      all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
      sl_step Hc
      sl_cases hb
      rotate_left; · exact absurd rfl hb
      have hm : s.virt = false := hv
      sl_step Hc with HX
      all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
      sl_steps Hc
      sl_step Hc with Hnl
      all_goals try (have := e.hfp; bv_omega)
      sl_steps Hc
      sl_step Hc
      sl_regs z hz
      rcarry hz
      rw [stk_off hk] at r13
      have hret : Clobbers y z callerSaved := by rret
      have hc' : GC e z := ⟨r0, r3, by rw [hclT 2 (by decide)]; exact hsp0, r10⟩
      rw [show exec (loadStack rd (k : Int)) e.i s = exec (LDX rd S1 (((e.i.fc.nlocals : Int) + k) * 8)) e.i s by
        rw [exec_loadStack hrd _ (by unfold SmallS; omega), exec_LDX hrd (by decide) _ (by omega) (by omega), lsW,
          if_pos (by first | exact Or.inl hm | exact Or.inr hm)]]
      ihave HV := HVc $$ HVb HPb HPk HKb HPa HAw
      iapply gspec_tail hret (hclT 1 (by decide)) (hclT 2 (by decide))
        (w_ldx (s := s) (off := ((e.i.fc.nlocals : Int) + k) * 8) (base := S1) (by omega) hn' hc' h11
          (by rw [h12]; rfl) r13 hrd (by decide) (by omega) (by omega) (by omega)) $$ [] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB] K
      · unfold gP; iframe Hc HR HΦ Hfi
      · iapply gW_close; unfold gR jCore; rw [← hj0, hv]
        iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL
    · simp only [if_true]
      sl_step Hc with HVb
      all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
      sl_step Hc
      sl_cases hb
      · exact absurd hb (by decide)
      sl_step Hc with HPk
      all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
      sl_steps Hc
      sl_step Hc with HKb
      sl_step Hc
      sl_cases hk1
      all_goals rw [zext8_ofNat hkd] at hk1
      · have hk1' : s.pkind.getD k 0 = P_REG := by
          have := congrArg BitVec.toNat hk1; simp only [BitVec.toNat_ofNat] at this; unfold P_REG; omega
        sl_steps Hc
        all_goals try bv_omega
        sl_regs z hz
        rcarry hz
        rw [mod8_bv (by omega)] at r15
        sl_step Hc with Hpt
        all_goals try (rw [r15]; bv_omega)
        all_goals try exact e.hpm
        sl_steps Hc
        sl_step Hc
        sl_regs z1 hz1
        rcarry hz1
        rw [gPoolTbl_preg] at r15
        have hret : Clobbers y z1 callerSaved := by rret
        have hc' : GC e z1 := ⟨r0, r3, by rw [hclT 2 (by decide)]; exact hsp0, r10⟩
        have hw : (z1 11).setWidth 32 = wMV rd (preg k) := by
          rw [h11]; exact mv_word2 hrd (preg_lt _)
        rw [show exec (loadStack rd (k : Int)) e.i s = exec (put ((z1 11).setWidth 32)) e.i s by
          rw [hw, exec_put, exec_loadStack hrd _ (by unfold SmallS; omega), lsW, if_neg (by simp [hge, hv]),
            Int.toNat_natCast, if_pos hk1']]
        ihave HV := HVc $$ HVb HPb HPk HKb HPa HAw
        iapply gspec_tail hret (hclT 1 (by decide)) (hclT 2 (by decide))
          (w_put (s := s) (by omega) hn' hc' (by omega)) $$ [] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB] K
        · unfold gP; iframe Hc HR HΦ Hfi
        · iapply gW_close; unfold gR jCore; rw [← hj0, hv]
          iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL
      · have hk1' : s.pkind.getD k 0 ≠ P_REG := by
          intro h; apply hk1; rw [h]; rfl
        sl_step Hc with HPa
        all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
        sl_steps Hc
        sl_step Hc with HAw
        all_goals try (rw [h12, shl3']; done)
        all_goals try (rw [h12, shl3']; bv_omega)
        sl_step Hc
        sl_cases hk2
        all_goals rw [zext8_ofNat hkd] at hk2
        · have hk2' : s.pkind.getD k 0 = P_LOCAL := by
            have := congrArg BitVec.toNat hk2; simp only [BitVec.toNat_ofNat] at this; unfold P_LOCAL; omega
          have hpl := hvi.2.2.2.2.2.2.2.2.1 k hk2'
          sl_steps Hc
          sl_step Hc
          sl_regs z hz
          rcarry hz
          rw [sext_small hpl] at h12
          have hret : Clobbers y z callerSaved := by rret
          have hc' : GC e z := ⟨r0, r3, by rw [hclT 2 (by decide)]; exact hsp0, r10⟩
          rw [show exec (loadStack rd (k : Int)) e.i s =
              exec (loadLocal rd ((s.parg.getD k 0).toNat : Int)) e.i s by
            rw [exec_loadStack hrd _ (by unfold SmallS; omega), exec_loadLocal hrd (by unfold SmallL; omega), lsW,
              if_neg (by simp [hge, hv]), Int.toNat_natCast, if_neg hk1', if_pos hk2', setw_small hpl]]
          have hw := w_loadLocal (Φ := Φ) (f := f) (s := s) (by omega) hn' hc' h11 h12 hrd hpl (by omega)
          ihave HV := HVc $$ HVb HPb HPk HKb HPa HAw
          iapply gspec_tail hret (hclT 1 (by decide)) (hclT 2 (by decide)) hw $$ [] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB] K
          · unfold gP; iframe Hc HR HΦ Hfi
          · iapply gW_close; unfold gR jCore; rw [← hj0, hv]
            iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL
        · have hk2' : s.pkind.getD k 0 ≠ P_LOCAL := by
            intro h; apply hk2; rw [h]; rfl
          sl_step Hc
          sl_regs z hz
          rcarry hz
          have hret : Clobbers y z callerSaved := by rret
          have hc' : GC e z := ⟨r0, r3, by rw [hclT 2 (by decide)]; exact hsp0, r10⟩
          rw [show exec (loadStack rd (k : Int)) e.i s = exec (loadConst rd (z 12)) e.i s by
            rw [exec_loadStack hrd _ (by unfold SmallS; omega), exec_loadConst hrd, lsW,
              if_neg (by simp [hge, hv]), Int.toNat_natCast, if_neg hk1', if_neg hk2', h12]]
          have hw := w_loadConst (Φ := Φ) (f := f) (s := s) (by omega) hn' hc' h11 hrd (by omega)
          ihave HV := HVc $$ HVb HPb HPk HKb HPa HAw
          iapply gspec_tail hret (hclT 1 (by decide)) (hclT 2 (by decide)) hw $$ [] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB] K
          · unfold gP; iframe Hc HR HΦ Hfi
          · iapply gW_close; unfold gR jCore; rw [← hj0, hv]
            iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL

theorem ldxCode_len {rd b : Nat} {off : Int} (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) :
    (ldxCode rd b off).length ≤ 4 := by
  unfold ldxCode; split
  · simp
  · have := liCode_short T6 off h1 h2; simp; omega

theorem lConstW_len {rd : Nat} (hrd : rd < 32) (v : BitVec 64) (i : JIn) (s : JS) :
    (lConstW rd v).length ≤ 11 := by
  unfold lConstW; split
  · have := liCode_short rd (v.setWidth 32).toInt (BitVec.le_toInt _) (BitVec.toInt_lt)
    simp only [List.length_append, boxWr, List.length_cons, List.length_nil]; omega
  · exact liCode_le64 rd hrd v i s

theorem lsW_len {nl rd k : Nat} {s : JS} (hrd : rd < 32) (hk : nl + k < 2 ^ 20) (i : JIn)
    (hloc : ∀ j, s.pkind.getD j 0 = P_LOCAL → (s.parg.getD j 0).toNat < 2 ^ 16) :
    (lsW nl s rd k).length ≤ 11 := by
  unfold lsW
  split
  · exact Nat.le_trans (ldxCode_len (by omega) (by omega)) (by omega)
  split
  · simp
  split
  · rename_i h
    rw [Int.toNat_natCast] at h
    have hl := hloc k h
    rw [Int.toNat_natCast, setw_small hl]; unfold lLocW; split
    · simp
    · exact Nat.le_trans (ldxCode_len (by unfold localOff; omega) (by unfold localOff; omega)) (by omega)
  · exact lConstW_len hrd _ i s

/-- The pending local arguments of the generator state are small. -/
theorem gW_loc {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ⌜∀ j, s.pkind.getD j 0 = P_LOCAL → (s.parg.getD j 0).toNat < 2 ^ 16⌝ ∗ gW e n sp s := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨%hv, HV⟩ := jVirt_inv $$ HV
  isplitr; · ipureintro; exact hv.2.2.2.2.2.2.2.2.1
  iapply gW_close
  unfold gR jCore
  iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
  ipureintro; exact hTL

/-- `lsW` is short, read off the generator state. -/
theorem gW_lsW {e : GEnv} {n : Nat} {sp : Addr} {s : JS} {rd k : Nat} (hrd : rd < 32)
    (hk : e.i.fc.nlocals + k < 2 ^ 20) :
    gW e n sp s ⊢ ⌜(lsW e.i.fc.nlocals s rd k).length ≤ 11⌝ ∗ gW e n sp s := by
  iintro HW
  ihave ⟨%h, HW⟩ := gW_loc $$ HW
  isplitr; · ipureintro; exact lsW_len hrd hk e.i h
  iexact HW

set_option hygiene false in
/-- The common tail of `materialize`: `SDX(j, r, S1, stack_off(j, k))`, from the frame. -/
macro "mat_tail " r:term:max st:term:max hr:term:max hb:term:max : tactic => `(tactic|
  (ihave HW := gW_congr (sp' := y 2 - 32#64) (by bv_omega) rfl $$ HW
   ihave ⟨Hs, HG⟩ := gW_open $$ HW
   unfold gR
   icases HG with ⟨Hos, HS, He, HA, HJc, HF, HX, HM, HD, HB, %hTL⟩
   sl_step Hc with HX
   all_goals try (have := e.hj; (try rfacts); bv_omega)
   sl_steps Hc
   all_goals try ((try rfacts); bv_omega)
   sl_step Hc with Hnl
   all_goals try (have := e.hfp; (try rfacts); bv_omega)
   sl_steps Hc
   all_goals try ((try rfacts); bv_omega)
   sl_step Hc
   sl_regs zt hzt
   rcarry hzt
   have hret : Clobbers y zt callerSaved := by rret
   iapply gspec_tail hret (by rfacts) (by rfacts; bv_omega)
     (w_sdx (e := e) (Φ := Φ) (n := n) (f := f) (s := $st) (rd := $r) (base := S1)
       (off := ((e.i.fc.nlocals : Int) + k) * 8) (by omega) hn'
       (by first | assumption | exact ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩) (by rfacts <;> rfl) (by rfacts; rfl)
       (by rfacts; exact stk_off hk) $hr (by decide) (by omega) (by omega) $hb)
     $$ [] [Hs Hos HS He HA HJc HF HM HD HB HX F0 F1 F2 F3] K
   · unfold gP; iframe Hc HR HΦ Hfi
   · iapply (gW_push 4 (by omega) hn').2
     rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
     isplitl [F0 F1 F2 F3]
     · iapply slots4_close (a := y 2); iframe F0
       isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
       isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
       iapply ptsN_mv (by bv_omega) $$ F3
     · iapply gW_close; unfold gR
       iframe Hs Hos HS He HA HJc HF HM HD HB HX; ipureintro; exact hTL))

set_option maxHeartbeats 16000000 in
/-- `materialize(j, k, kind, a)`. -/
theorem w_materialize {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {k kind : Nat}
    {a : BitVec 64} (hn : 56 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 k)
    (h12 : y 12 = BitVec.ofNat 64 kind) (h13 : y 13 = a) (hkd : kind < 256)
    (hloc : kind = P_LOCAL → a.toNat < 2 ^ 16) (hk : e.i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 21 < 2 ^ 28) :
    ⊢ GSpec e Φ n &materialize#64 y f s (materialize (k : Int) kind a) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave #Hnl := gRo_nl $$ Hfi
  ihave #HI := gRo_img $$ Hfi
  ihave HPT := roImg_bytes (pm := e.pm) 10600 _ gPoolTbl_img (by decide) $$ HI
  ihave ⟨#Hpt, -⟩ := tbl_rd _ 8 (k % 8) (by omega) (&_etext#64 + BitVec.ofNat 64 10600)
      (&_etext#64 + BitVec.ofNat 64 10600 + BitVec.ofNat 64 (4 * (k % 8))) rfl $$ HPT
  ihave #HLT := roImg_bytes (pm := e.pm) 10576 _ gLrTbl_img (by decide) $$ HI
  rw [← e.hfc]
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  have r0 : y 0 = 0 := hc.r0
  have hpmr := e.hpm
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_cases hk1
  · rw [h12] at hk1
    have hk1' : kind = P_REG := by
      have := congrArg BitVec.toNat hk1; simp only [BitVec.toNat_ofNat] at this; unfold P_REG; omega
    sl_steps Hc
    all_goals try bv_omega
    sl_regs z hz
    rcarry hz
    rw [mod8_bv (by omega)] at r15
    sl_step Hc with Hpt
    all_goals try (rw [r15]; bv_omega)
    all_goals try exact e.hpm
    sl_step Hc
    sl_regs z1 hz1
    rcarry hz1
    rw [gPoolTbl_preg, sext_ofNat (by have := preg_lt k; omega)] at h11
    rw [show exec (materialize (k : Int) kind a) e.i s =
        exec (SDX (preg k) S1 (((e.i.fc.nlocals : Int) + k) * 8)) e.i s by
      rw [exec_materialize _ (by unfold SmallS; omega), exec_SDX (preg_lt _) (by decide) _ (by omega) (by omega),
        matW, if_pos hk1', Int.toNat_natCast]]
    mat_tail (preg k) s (preg_lt k) (by omega)
  · rw [h12] at hk1
    have hk1' : kind ≠ P_REG := by intro h; apply hk1; rw [h]; rfl
    sl_steps Hc
    sl_step Hc
    sl_cases hk2
    · rw [h12] at hk2
      have hk2' : kind ≠ P_LOCAL := by intro h; apply hk2; rw [h]; rfl
      sl_steps Hc
      all_goals try bv_omega
      sl_step Hc
      sl_regs z1 hz1
      rcarry hz1
      have hlc := w_loadConst (e := e) (Φ := Φ) (n := n - 4) (y := z1) (f := f) (s := s) (rd := T1)
        (by omega) (by omega) hc (by rfacts; rfl) (by decide) (by omega)
      unfold GSpec gP at hlc
      rw [show z1 12 = a by rfacts] at hlc
      iapply hlc $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %y1 %⟨hcl, -⟩ HW
      rcarry hcl
      rw [exec_loadConst (by decide)]
      sl_steps Hc
      all_goals try bv_omega
      sl_step Hc
      sl_regs z2 hz2
      rcarry hz2
      have hl1 := lConstW_len (rd := T1) (by decide) a e.i s
      rw [show exec (materialize (k : Int) kind a) e.i s =
          exec (SDX T1 S1 (((e.i.fc.nlocals : Int) + k) * 8)) e.i { s with buf := s.buf ++ lConstW T1 a } by
        rw [exec_materialize _ (by unfold SmallS; omega),
          exec_SDX (by decide) (by decide) _ (by omega) (by omega), matW, if_neg hk1',
          if_neg (fun h => hk2' h.1), if_neg hk2']
        simp]
      mat_tail T1 { s with buf := s.buf ++ lConstW T1 a } (by decide)
        (by simp only [List.length_append]; omega)
    · rw [h12] at hk2
      have hk2' : kind = P_LOCAL := by
        have := congrArg BitVec.toNat (Decidable.not_not.1 hk2); simp only [BitVec.toNat_ofNat] at this; unfold P_LOCAL; omega
      obtain ⟨l, hl16, rfl⟩ : ∃ l, l < 2 ^ 16 ∧ a = BitVec.ofNat 64 l :=
        ⟨a.toNat, hloc hk2', by simp⟩
      have hti : (BitVec.ofNat 64 l).toInt = l := by
        rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega
      sl_steps Hc
      sl_step Hc
      sl_cases hk3
      all_goals rw [h13, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, slt_ofNat (by omega) (by omega)] at hk3
      · have hl5 : ¬ (l : Int) < NLREG := by unfold NLREG; simp at hk3; omega
        sl_steps Hc
        all_goals try bv_omega
        sl_step Hc
        sl_regs z1 hz1
        rcarry hz1
        have hldx := w_ldx (e := e) (Φ := Φ) (n := n - 4) (y := z1) (f := f) (s := s) (rd := T1) (base := S1)
          (off := localOff l) (by omega) (by omega) hc (by rfacts; rfl) (by rfacts; rfl)
          (by rfacts; rw [ls_e2 (by omega)]; unfold localOff
              rw [show (l : Int) * 8 = ((8 * l : Nat) : Int) by omega, BitVec.ofInt_natCast])
          (by decide) (by decide) (by unfold localOff; omega) (by unfold localOff; omega) (by omega)
        unfold GSpec gP at hldx
        iapply hldx $$ [] [HW]
        · iframe Hc HR HΦ Hfi
        · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
        iintro %y1 %⟨hcl, -⟩ HW
        rcarry hcl
        rw [exec_LDX (by decide) (by decide) _ (by unfold localOff; omega) (by unfold localOff; omega)]
        sl_steps Hc
        all_goals try bv_omega
        sl_step Hc
        sl_regs z2 hz2
        rcarry hz2
        have hl1 := ldxCode_len (rd := T1) (b := S1) (off := localOff l) (by unfold localOff; omega)
          (by unfold localOff; omega)
        rw [show exec (materialize (k : Int) kind (BitVec.ofNat 64 l)) e.i s =
            exec (SDX T1 S1 (((e.i.fc.nlocals : Int) + k) * 8)) e.i
              { s with buf := s.buf ++ ldxCode T1 S1 (localOff l) } by
          rw [exec_materialize _ (by unfold SmallS; omega),
            exec_SDX (by decide) (by decide) _ (by omega) (by omega), matW, if_neg hk1',
            if_neg (fun h => hl5 (by rw [← hti]; exact h.2)), if_pos hk2', setw_small (by simp; omega), lLocW,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega), if_neg hl5]
          simp]
        mat_tail T1 { s with buf := s.buf ++ ldxCode T1 S1 (localOff l) } (by decide)
          (by simp only [List.length_append]; omega)
      · have hl5 : l < 5 := by simp at hk3; omega
        ihave ⟨#Ht, -⟩ := tbl_rd _ 5 l hl5 (1073850704#64)
          (&loc_regs#64 + BitVec.ofNat 64 (4 * l)) (by bv_omega) $$ HLT
        sl_steps Hc
        sl_step Hc with Ht
        all_goals try (rw [h13, shl2]; done)
        all_goals try (rw [h13, shl2]; bv_omega)
        all_goals try exact e.hpm
        sl_regs z1 hz1
        rcarry hz1
        rw [show gLrTbl l = BitVec.ofNat 32 (locReg l) from rfl,
          sext_ofNat (by have := locReg_lt l; omega)] at h11
        rw [show exec (materialize (k : Int) kind (BitVec.ofNat 64 l)) e.i s =
            exec (SDX (locReg l) S1 (((e.i.fc.nlocals : Int) + k) * 8)) e.i s by
          rw [exec_materialize _ (by unfold SmallS; omega),
            exec_SDX (locReg_lt _) (by decide) _ (by omega) (by omega), matW, if_neg hk1',
            if_pos ⟨hk2', by rw [hti]; unfold NLREG; omega⟩, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
        mat_tail (locReg l) s (locReg_lt l) (by omega)


omit [GDeps] in
theorem slots6_close {a : Addr} {w0 w1 w2 w3 w4 w5 : BitVec 64} :
    ptsN a (.own 1) rwPerm 8 w0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 w1 ∗ ptsN (a + 8 + 8) (.own 1) rwPerm 8 w2 ∗
      ptsN (a + 8 + 8 + 8) (.own 1) rwPerm 8 w3 ∗ ptsN (a + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w4 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w5 ⊢ slots a 6 := by
  iintro ⟨F0, F1, F2, F3, F4, F5⟩
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iexact F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iexact F3
  iapply slots_succ.2; isplitl [F4]; · iexists _; iexact F4
  iapply slots_succ.2; isplitl [F5]; · iexists _; iexact F5
  simp only [slots]; iempintro

omit G in
theorem flushW_snoc (nl : Nat) (pk : List Nat) (pa : List (BitVec 64)) (k i : Nat) :
    flushW nl pk pa k (i + 1) =
      flushW nl pk pa k i ++ matW nl ((k + i : Nat) : Int) (pk.getD (k + i) 0) (pa.getD (k + i) 0) := by
  induction i generalizing k with
  | zero => simp [flushW]
  | succ i ih =>
    rw [flushW, ih (k + 1), flushW]
    simp only [List.append_assoc, show k + 1 + i = k + (i + 1) by omega]

omit G in
theorem sdxCode_len {rs b : Nat} {off : Int} (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) :
    (sdxCode rs b off).length ≤ 4 := by
  unfold sdxCode; split
  · simp
  · have := liCode_short T6 off h1 h2; simp; omega

theorem matW_len {nl k kind : Nat} {a : BitVec 64} (i : JIn) (s : JS) (hk : nl + k < 2 ^ 20)
    (hloc : kind = P_LOCAL → a.toNat < 2 ^ 16) : (matW nl (k : Int) kind a).length ≤ 15 := by
  have hs : ∀ r, (sdxCode r S1 (((nl : Int) + k) * 8)).length ≤ 4 := fun _ => sdxCode_len (by omega) (by omega)
  unfold matW
  split
  · have := hs (preg (k : Int).toNat); omega
  split
  · have := hs (locReg a.toNat); omega
  split
  · rename_i h
    have hl := hloc h
    have : (lLocW T1 (a.setWidth 32).toInt).length ≤ 4 := by
      rw [setw_small hl]; unfold lLocW; split
      · simp
      · exact ldxCode_len (by unfold localOff; omega) (by unfold localOff; omega)
    rw [List.length_append]; have := hs T1; omega
  · rw [List.length_append]; have := lConstW_len (rd := T1) (by decide) a i s; have := hs T1; omega

omit [GDeps] in
/-- `pb` of the virtual state. -/
theorem jVirt_pb (j : Addr) {v : Bool} {pb spb : Nat} {pk spk : List Nat} {pa spa : List (BitVec 64)} :
    jVirt j v pb pk pa spb spk spa ⊢ ⌜pb < 2 ^ 31⌝ ∗ ptsN (j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb) ∗
      (∀ pb', ⌜pb' < 2 ^ 31⌝ -∗ ptsN (j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb') -∗
        jVirt j v pb' pk pa spb spk spa) := by
  unfold jVirt
  iintro ⟨%ppk, %ppa, %hv, Hvb, Hpb, H⟩
  isplitr; · ipureintro; exact hv.2.2.2.2.1
  iframe Hpb
  iintro %pb' %hpb Hpb
  iexists ppk; iexists ppa
  isplitr
  · ipureintro
    obtain ⟨a1, a2, a3, a4, -, a6, a7, a8, a9, a10⟩ := hv
    exact ⟨a1, a2, a3, a4, hpb, a6, a7, a8, a9, a10⟩
  iframe Hvb Hpb H

omit G in
theorem addw_ofNat {a b : Nat} (h : a + b < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) + BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a + b) := by
  rw [ex32, ex32, ← BitVec.ofNat_add]; exact sext_ofNat h

omit G in
theorem addiw_succ {n : Nat} (h : n + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n + 1#64)) = BitVec.ofNat 64 (n + 1) := by
  have e : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  have hv : BitVec.ofNat 64 (n + 1) < 2147483648#64 := by
    rw [BitVec.lt_def]; simp; omega
  rw [e]; generalize BitVec.ofNat 64 (n + 1) = v at hv ⊢; bv_decide

omit G in
theorem subw_ofNat {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a - b) := by
  rw [ex32, ex32, show BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega, sext_ofNat (by omega)]

omit G in
theorem subw_le {a b c : Nat} (hab : a ≤ b) (hb : b < 2 ^ 31) (hc : c < 2 ^ 31) :
    (BitVec.ofNat 64 c).slt (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) -
      BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 b)))) = false := by
  rw [sext_ofNat hb]
  have h1 : BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b := by rw [BitVec.le_def]; simp; omega
  have h2 : BitVec.ofNat 64 b < 2147483648#64 := by rw [BitVec.lt_def]; simp; omega
  have h3 : BitVec.ofNat 64 c < 2147483648#64 := by rw [BitVec.lt_def]; simp; omega
  generalize BitVec.ofNat 64 a = A at *
  generalize BitVec.ofNat 64 b = B at *
  generalize BitVec.ofNat 64 c = C at *
  bv_decide

/-- The registers the `flush_below` loop changes. -/
def flushL : List Nat := [1, 9, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

set_option maxHeartbeats 16000000 in
/-- The loop of `flush_below` (`+0x40`), at iteration `i` of `c`. -/
theorem flush_loop {e : GEnv} {Φ : Byte → IP} {n : Nat} {f : Nat → BitVec 64} {sp : Addr} {s : JS} {c : Nat}
    (hn : 56 ≤ n) (hn' : n < 2 ^ 60) (hsp : sp.toNat % 16 = 0) (hc8 : c ≤ 8)
    (hd : s.pb + c ≤ s.stype.length) (hk : e.i.fc.nlocals + s.pb + c < 2 ^ 20) :
    ∀ (m i : Nat) (x : Nat → BitVec 64), i + m + 1 = c →
      x 0 = 0 → x 3 = gpAddr → x 2 = sp → x 8 = e.j → x 9 = BitVec.ofNat 64 i →
      x 18 = BitVec.ofNat 64 c → x 15 = BitVec.ofNat 64 s.pb →
      (s.buf ++ flushW e.i.fc.nlocals s.pkind s.parg s.pb i).length + 15 * (c - i) + 6 < 2 ^ 28 →
      ⊢ gP e Φ -∗ gW e n sp { s with buf := s.buf ++ flushW e.i.fc.nlocals s.pkind s.parg s.pb i } -∗
        (∀ x', ⌜Clobbers x x' flushL ∧ x' 15 = BitVec.ofNat 64 s.pb⌝ -∗
          gW e n sp { s with buf := s.buf ++ flushW e.i.fc.nlocals s.pkind s.parg s.pb c } -∗
          WP (AExpr.run ⟨&flush_below+0x74#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&flush_below+0x40#64, x, f⟩) {{ Φ }} := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro i x hm x0 x3 x2 x8 x9 x18 x15 hl
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  have hkp : s.pb + i < s.pkind.length := by
    have := hTL.1; have := hTL.2.2.2.1; simp only at *; omega
  ihave ⟨%ppk, %ppa, %⟨hal, hvi⟩, HVb, HPb, HPk, HKb, HPa, HAw, HVc⟩ := jVirt_rd e.j (s.pb + i) hkp $$ HV
  have hpb : s.pb < 2 ^ 31 := hvi.2.2.2.2.1
  have hkd : s.pkind.getD (s.pb + i) 0 < 256 :=
    hvi.2.2.2.2.2.2.1 _ (by simp [List.getD_eq_getElem?_getD, hkp])
  have hloc := hvi.2.2.2.2.2.2.2.2.1 (s.pb + i)
  rinit x
  have hpmr := e.hpm
  sl_step Hc with HPa
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_step Hc with HPk
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_steps Hc
  sl_regs z hz
  rcarry hz
  rw [addw_ofNat (show i + s.pb < 2 ^ 31 by omega), Nat.add_comm i] at x15 r13 r11
  rw [shl3'] at r13
  sl_step Hc with HKb
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with HAw
  all_goals try ((try rfacts); bv_omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z1 hz1
  rcarry hz1
  rw [addiw_succ (by omega)] at x9
  rw [zext8_ofNat hkd] at r12
  ihave HV := HVc $$ HVb HPb HPk HKb HPa HAw
  ihave HW : gW e n sp { s with buf := s.buf ++ flushW e.i.fc.nlocals s.pkind s.parg s.pb i } $$
    [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
  · iapply gW_close; unfold gR jCore
    iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL
  have hmat := w_materialize (e := e) (Φ := Φ) (n := n) (y := z1) (f := f)
    (s := { s with buf := s.buf ++ flushW e.i.fc.nlocals s.pkind s.parg s.pb i })
    (k := s.pb + i) (kind := s.pkind.getD (s.pb + i) 0) (a := s.parg.getD (s.pb + i) 0)
    hn hn' ⟨x0, x3, by rw [x2]; exact hsp, r10⟩ r11 r12 r13 hkd hloc (by omega) (by simp only [List.length_append] at hl ⊢; omega)
  unfold GSpec gP at hmat
  iapply hmat $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  clear hmat
  rcarry hcl
  rw [exec_materialize _ (by unfold SmallS; omega)]
  simp only [List.append_assoc, ← flushW_snoc]
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL'⟩
  ihave ⟨-, HPb, HVp⟩ := jVirt_pb e.j $$ HV
  sl_step Hc with HPb
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_step Hc
  ihave HV := HVp $$ %s.pb %hpb HPb
  ihave HW : gW e n sp { s with buf := s.buf ++ flushW e.i.fc.nlocals s.pkind s.parg s.pb (i + 1) } $$
    [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
  · iapply gW_close; unfold gR jCore
    iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL'
  rw [x9, x18, slt_ofNat64 (by omega) (by omega), sext_ofNat hpb]
  sl_cases hlt
  · have hlt' : i + 1 < c := by simpa using hlt
    sl_regs z3 hz3
    rcarry hz3
    have hml := matW_len (nl := e.i.fc.nlocals) (k := s.pb + i) (kind := s.pkind.getD (s.pb + i) 0)
      (a := s.parg.getD (s.pb + i) 0) e.i s (by omega) hloc
    have IH := ih (m - 1) (by omega) (i + 1) z3 (by omega) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption)
      (by rw [flushW_snoc]; simp only [List.length_append] at hl hml ⊢; omega)
    iapply IH $$ [] HW
    · unfold gP; iframe Hc HR HΦ Hfi
    iintro %x' %⟨hx', h15⟩ HW
    iapply K $$ %x' %⟨(show Clobbers x z3 flushL by rret).trans hx', h15⟩ HW
  · have hlt' : i + 1 = c := by simp at hlt; omega
    sl_regs z3 hz3
    rcarry hz3
    subst hlt'
    iapply K $$ %z3 %⟨by rret, by assumption⟩ HW

/-- The registers the prologue of `flush_below` changes. -/
def flT : List Nat := [15, 2, 14, 13, 8, 19, 18]

set_option maxHeartbeats 16000000 in
/-- `flush_below` from `+0x34`, when there is something to flush. -/
theorem flush_mid {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {s : JS} {d : Nat}
    {w0 w3 : BitVec 64}
    (hn : 62 ≤ n) (hn' : n < 2 ^ 60) (hsp : (y 2).toNat % 16 = 0) (hT : Clobbers y x flT)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (x2 : x 2 = y 2 + 18446744073709551568#64) (x8 : x 8 = e.j)
    (x14 : x 14 = BitVec.ofNat 64 (d - s.pb)) (x15 : x 15 = BitVec.ofNat 64 s.pb)
    (x18 : x 18 = BitVec.ofNat 64 (min (d - s.pb) 8)) (x19 : x 19 = BitVec.ofNat 64 d)
    (hpd : s.pb < d) (hd : d ≤ s.stype.length) (hk : e.i.fc.nlocals + d < 2 ^ 20)
    (hl : s.buf.length + 126 < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e (n - 6) (y 2 + 18446744073709551568#64) s -∗
      ptsN (y 2 - 48#64) (.own 1) rwPerm 8 w0 -∗ ptsN (y 2 - 48#64 + 8) (.own 1) rwPerm 8 (y 19) -∗
      ptsN (y 2 - 48#64 + 8 + 8) (.own 1) rwPerm 8 (y 18) -∗
      ptsN (y 2 - 48#64 + 8 + 8 + 8) (.own 1) rwPerm 8 w3 -∗
      ptsN (y 2 - 48#64 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 8) -∗
      ptsN (y 2 - 48#64 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 1) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ noRes (exec (flushBelow (d : Int)) e.i s).1 (y' 10)⌝ -∗
        gW e n (y 2) (exec (flushBelow (d : Int)) e.i s).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&flush_below+0x34#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW F0 F1 F2 F3 F4 F5 K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  unfold flT at hT
  have hx9 : x 9 = y 9 := hT 9 (by decide)
  have hclT := hT
  clear hT
  sl_step Hc
  rw [x14, show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, slt_ofNat64 (by omega) (by omega)]
  simp only [show 0 < d - s.pb by omega, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
  sl_step Hc with F3
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hlp := flush_loop (e := e) (Φ := Φ) (n := n - 6) (f := f) (sp := y 2 + 18446744073709551568#64) (s := s)
    (c := min (d - s.pb) 8) (by omega) (by omega) (by bv_omega) (by omega) (by omega) (by omega)
    (min (d - s.pb) 8 - 1) 0 z (by omega) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by simp only [flushW, List.append_nil]; omega)
  have e0 : { s with buf := s.buf ++ flushW e.i.fc.nlocals s.pkind s.parg s.pb 0 } = s := by
    simp only [flushW, List.append_nil]
  rw [e0] at hlp
  iapply hlp $$ [] HW
  · unfold gP; iframe Hc HR HΦ Hfi
  iintro %x' %⟨hx', h15⟩ HW
  clear hlp
  rcarry hx'
  sl_step Hc with F3
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  rw [h15, x19, slt_ofNat64 (by omega) (by omega)]
  simp only [hpd, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨-, HPb, HVp⟩ := jVirt_pb e.j $$ HV
  sl_step Hc with HPb
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  rw [x19, ex32]
  ihave HV := HVp $$ %d %(by omega) HPb
  ihave HW : gW e (n - 6) (y 2 + 18446744073709551568#64)
      { s with buf := s.buf ++ flushW e.i.fc.nlocals s.pkind s.parg s.pb (min (d - s.pb) 8), pb := d } $$
    [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
  · iapply gW_close; unfold gR jCore
    iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL
  sl_step Hc with F5
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F4
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F2
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc with F1
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  rcarry hz1
  rw [exec_flushBelow e.i _ s (fun _ => by omega), if_pos (show (s.pb : Int) < d by omega),
    show ((d : Int) - s.pb).toNat = d - s.pb by omega, Int.toNat_natCast, show NPOOL = 8 from rfl]
  iapply K $$ %z1 %⟨by rret, trivial⟩ [HW F0 F1 F2 F3 F4 F5]
  iapply (gW_push 6 (by omega) hn').2
  rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
  isplitl [F0 F1 F2 F3 F4 F5]
  · iapply slots6_close; iframe F0 F1 F2 F3 F4 F5
  · iapply gW_congr (by bv_omega) rfl $$ HW

set_option maxHeartbeats 16000000 in
/-- `flush_below(j, d)`. -/
theorem w_flushBelow {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {d : Nat}
    (hn : 62 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 d)
    (hd : d ≤ s.stype.length) (hk : e.i.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 126 < 2 ^ 28) :
    ⊢ GSpec e Φ n &flush_below#64 y f s (flushBelow (d : Int)) noRes := by
  unfold GSpec
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave ⟨Hf, HW⟩ := (gW_push 6 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ Hf
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨%hpb, HPb, HVp⟩ := jVirt_pb e.j $$ HV
  rinit y
  have hj0 : e.j = y 10 := hc.r10.symm
  have hsp0 := hc.sp
  have r0 : y 0 = 0 := hc.r0
  sl_step Hc with HPb
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  ihave HV := HVp $$ %s.pb %hpb HPb
  ihave HW : gW e (n - 6) (y 2 - 48#64) s $$ [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
  · iapply gW_close; unfold gR jCore
    iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  rw [show y 11 = z 11 from (hclT 11 (by decide)).symm, h11]
  by_cases hpd : s.pb < d
  · rw [sext_ofNat hpb] at r15
    rw [sext_ofNat hpb, subw_ofNat (Nat.le_of_lt hpd) (by omega)] at r14
    rw [sext_ofNat hpb, subw_ofNat (Nat.le_of_lt hpd) (by omega)]
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, slt_ofNat64 (by omega) (by omega)]
    sl_cases h8
    · have h8' : 8 < d - s.pb := by simpa using h8
      iapply flush_mid (e := e) (Φ := Φ) (n := n) (f := f) (y := y) (x := z) (s := s) (d := d) hn hn' hsp0
        (Clobbers.mono hclT (by decide)) r0 r3 r2 r8 r14 r15 (by rw [r18, Nat.min_eq_right (by omega)])
        r19 hpd hd hk hl $$ [] [HW] F0 F1 F2 F3 F4 F5 K
      · unfold gP; iframe Hc HR HΦ Hfi
      · iapply gW_congr (by bv_omega) rfl $$ HW
    · have h8' : d - s.pb ≤ 8 := by simp at h8; omega
      sl_step Hc
      sl_regs z1 hz1
      rcarry hz1
      iapply flush_mid (e := e) (Φ := Φ) (n := n) (f := f) (y := y) (x := z1) (s := s) (d := d) hn hn' hsp0
        (Clobbers.mono hclT (by decide)) r0 r3 r2 r8 r14 r15 (by rw [r18, Nat.min_eq_left h8'])
        r19 hpd hd hk hl $$ [] [HW] F0 F1 F2 F3 F4 F5 K
      · unfold gP; iframe Hc HR HΦ Hfi
      · iapply gW_congr (by bv_omega) rfl $$ HW
  · rw [subw_le (by omega) hpb (by omega)]
    simp only [Bool.false_eq_true, if_false]
    sl_step Hc
    sl_step Hc
    rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, r14, subw_le (by omega) hpb (by omega)]
    simp only [Bool.not_false, if_true]
    have q15 := r15
    have q19 := r19
    sl_step Hc
    rw [q15, q19, sext_ofNat hpb, slt_ofNat64 (by omega) (by omega)]
    simp only [show ¬ s.pb < d from hpd, decide_false, Bool.not_false, if_true]
    sl_step Hc with F5
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F4
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F2
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with F1
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs z1 hz1
    rcarry hz1
    rw [exec_flushBelow e.i _ s (fun h => by omega), if_neg (show ¬ (s.pb : Int) < d by omega),
      show ((d : Int) - s.pb).toNat = 0 by omega]
    have e0 : { s with buf := s.buf ++ flushW e.i.fc.nlocals s.pkind s.parg s.pb (min 0 NPOOL), pb := s.pb } = s := by
      simp only [Nat.zero_min, flushW, List.append_nil]
    rw [e0]
    iapply K $$ %z1 %⟨by rret, trivial⟩ [HW F0 F1 F2 F3 F4 F5]
    iapply (gW_push (n := n) 6 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
    isplitl [F0 F1 F2 F3 F4 F5]
    · iapply slots6_close; iframe F0 F1 F2 F3 F4 F5
    · iapply gW_congr (by bv_omega) rfl $$ HW
end SafeJIT.Jit
