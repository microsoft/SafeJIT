import SafeJIT.Jit.GOps

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

omit G in
theorem tyInv_getLocal {st : List Nat} {ss : List Int} {lt : List Nat} {l d : Nat} (h : tyInv st ss lt)
    (hl : l < lt.length) : tyInv (st.set d (lt.getD l 0)) (ss.set d (l : Int)) lt := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simp [h1], by simp [h2], h3, h4, ?_, h6, ?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h5 x hx
    · subst hx; exact h6 _ (by simp [List.getD_eq_getElem?_getD, hl])
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h7 x hx
    · subst hx; omega

/-- `stype[d] = ltype[l]; ssrc[d] = l`, in the order the code accesses them. -/
theorem ty_getLocal (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} (l d : Nat)
    (hl : l < lt.length) (hd : d < st.length) :
    jTypes j st ss lt ⊢ ∃ ps pq pl : Addr, ⌜pq.toNat % 4 = 0⌝ ∗
      ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq ∗
      ptsN (j + 336#64) (.own 1) rwPerm 8 pl ∗
      (pl + BitVec.ofNat 64 l) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (lt.getD l 0)⟩ ∗
      ((pl + BitVec.ofNat 64 l) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (lt.getD l 0)⟩ -∗
        ∃ b0 : Byte, (ps + BitVec.ofNat 64 d) ↦ₘ{.own 1} ⟨rwPerm, b0⟩ ∗
        ((ps + BitVec.ofNat 64 d) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (lt.getD l 0)⟩ -∗
          ∃ w0 : W, ptsN (pq + BitVec.ofNat 64 (4 * d)) (.own 1) rwPerm 4 w0 ∗
          (ptsN (pq + BitVec.ofNat 64 (4 * d)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (l : Int)) -∗
            ptsN (j + 320#64) (.own 1) rwPerm 8 ps -∗ ptsN (j + 328#64) (.own 1) rwPerm 8 pq -∗
            ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗
            jTypes j (st.set d (lt.getD l 0)) (ss.set d (l : Int)) lt))) := by
  unfold jTypes
  iintro ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  have hinv' := tyInv_getLocal (d := d) hinv hl
  have hkd : d < ss.length := by rw [hinv.1]; exact hd
  unfold mblock
  icases Ms with ⟨%hm, M1, M2, Hb⟩
  icases Mq with ⟨%hmq, Q1, Q2, Hq⟩
  icases Ml with ⟨%hml, L1, L2, Hlb⟩
  iexists ps; iexists pq; iexists pl
  isplitr; · ipureintro; have := hmq.1; omega
  iframe Hps Hpq Hpl
  ihave ⟨Ha, Wa⟩ := bytesQ_read _ l pl (by simp; omega) $$ Hlb
  rw [getD_map8]
  iframe Ha
  iintro Ha
  ihave Hlb := Wa $$ Ha
  ihave ⟨Hb', Wb⟩ := bytesQ_write _ d ps (by simp; omega) $$ Hb
  iexists _; iframe Hb'
  iintro Hb'
  ihave Hb := Wb $$ %(BitVec.ofNat 8 (lt.getD l 0)) Hb'
  ihave ⟨Hwb, Hqb⟩ := code_upd (ss.map (BitVec.ofInt 32)) [] pq d (by simpa using hkd) $$ [Hq]
  · rw [List.append_nil]; iexact Hq
  iexists _; iframe Hwb
  iintro Hwb Hps Hpq Hpl
  ihave Hq := Hqb $$ %(BitVec.ofInt 32 (l : Int)) Hwb
  iexists ps; iexists pq; iexists pl
  iframe Hps Hpq Hpl
  isplitr; · ipureintro; exact hinv'
  isplitl [M1 M2 Hb]
  · isplitr; · ipureintro; simpa using hm
    simp only [List.length_set]; iframe M1 M2
    rw [map8_set]; iexact Hb
  isplitl [Q1 Q2 Hq]
  · isplitr; · ipureintro; simpa [codeBytes_length] using hmq
    simp only [List.length_set]; iframe Q1 Q2
    rw [List.append_nil, ← List.map_set]
    iexact Hq
  isplitr; · ipureintro; exact hml
  iframe L1 L2 Hlb

/-- `gen_get_local(j, l, d)`. -/
def genGetLocal (l : Nat) (d : Int) : JM Unit := do
  if l < NLREG then SDX (locReg l) S1 (← stackOff d)
  else
    LDX T0 S1 (localOff l)
    SDX T0 S1 (← stackOff d)
  modify fun s => { s with stype := s.stype.set d.toNat (s.ltype.getD l 0),
                           ssrc := s.ssrc.set d.toNat l }

set_option maxHeartbeats 16000000 in
theorem w_getLocal {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {l d : Nat}
    (hn : 44 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 l)
    (h12 : y 12 = BitVec.ofNat 64 d) (hll : l < s.ltype.length) (hl16 : l < 65536)
    (hds : d < s.stype.length) (hd : e.i.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_get_local#64 y f s (genGetLocal l (d : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave #Hnl := gRo_nl $$ Hfi
  rw [← e.hfc]
  have ho : -2 ^ 31 ≤ ((e.i.fc.nlocals : Int) + d) * 8 ∧ ((e.i.fc.nlocals : Int) + d) * 8 < 2 ^ 31 := by omega
  have hpmr := e.hpm
  have hj := e.hj
  have hfp := e.hfp
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_cases hb
  all_goals rw [h11, hc.r0, show (0 : BitVec 64) + 4#64 = BitVec.ofNat 64 4 from rfl,
    slt_ofNat (by omega) (show l < 2 ^ 31 by omega)] at hb
  all_goals simp only [decide_eq_true_eq] at hb
  focus
    -- a slot local
    unfold genGetLocal localOff
    simp only [exec_bind, stackOff_exec, exec_modify, show ¬l < NLREG by unfold NLREG; omega, if_false]
    rw [exec_LDX (show T0 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega)]
    dsimp only
    rw [exec_SDX (show T0 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega)]
    dsimp only
    have hlx := ldx_len' T0 S1 ((l : Int) * 8) (by omega) (by omega)
    sl_steps Hc
    sl_step Hc
    sl_regs z hz
    rcarry hz
    rw [ls_e2 (by omega), show BitVec.ofNat 64 (8 * l) = BitVec.ofInt 64 ((l : Int) * 8) by
      rw [show ((l : Int) * 8) = ((8 * l : Nat) : Int) by push_cast; omega, BitVec.ofInt_natCast]] at r13
    have hp := w_ldx (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (rd := T0) (base := S1)
      (off := (l : Int) * 8) (by omega) (by omega) hc (by assumption) (by assumption) r13 (by decide) (by decide)
      (by omega) (by omega) (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    rcarry hcl
    ihave HW := gW_congr (s' := { s with buf := s.buf ++ ldxCode T0 S1 ((l : Int) * 8) }) rfl
      (by rw [exec_LDX (by decide) (by decide) _ (by omega) (by omega)]) $$ HW
    ihave ⟨Hs, HG⟩ := gW_open $$ HW
    unfold gR
    icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, HD, HB⟩
    have hy8 : y1 8 = e.j ∧ True := ⟨r8, trivial⟩
    rw [← r8] at hj ⊢
    sl_step Hc with HX
    all_goals try bv_omega
    sl_steps Hc
    sl_step Hc with Hnl
    all_goals try (have := e.hfp; bv_omega)
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    rw [stk_off hd] at r13
    have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hsd := w_sdx (e := e) (Φ := Φ) (n := n - 4) (y := z2) (f := f)
      (s := { s with buf := s.buf ++ ldxCode T0 S1 ((l : Int) * 8) }) (rd := T0) (base := S1)
      (off := ((e.i.fc.nlocals : Int) + d) * 8) (by omega) (by omega) hc2 (by assumption) (by assumption)
      (by assumption) (by decide) (by decide) ho.1 ho.2 (by simp only [List.length_append]; omega)
    unfold GSpec gP at hsd
    rw [hy8.1]
    iapply hsd $$ [] [Hs Hos HS He HA HJC HF HX HM HD HB]
    · iframe Hc HR HΦ Hfi
    · iapply gW_close; unfold gR; rw [r2]
      iframe Hos HS He HA HJC HF HX HM HD HB
      iapply slots_mv (by bv_omega) $$ Hs
    iintro %y2 %⟨hcl, -⟩ HW
    rcarry hcl
    ihave HW := gW_congr (s' := { s with
        buf := s.buf ++ ldxCode T0 S1 ((l : Int) * 8) ++ sdxCode T0 S1 (((e.i.fc.nlocals : Int) + d) * 8) }) rfl
      (by rw [exec_SDX (by decide) (by decide) _ (by omega) (by omega)]) $$ HW
    sl_step Hc
    generalize s.buf ++ ldxCode T0 S1 ((l : Int) * 8) ++ sdxCode T0 S1 (((e.i.fc.nlocals : Int) + d) * 8) = B
  rotate_left
  focus
    -- a register local
    have hL : l < NLREG := by unfold NLREG; omega
    unfold genGetLocal
    simp only [exec_bind, stackOff_exec, exec_modify, hL, if_true]
    rw [exec_SDX (locReg_lt l) (show S1 < 32 by decide) _ (by omega) (by omega)]
    dsimp only
    ihave ⟨Hfn, HW⟩ := gW_fn $$ HW
    ihave HI := gRo_img $$ Hfi
    ihave HT := roImg_bytes (pm := e.pm) 10576 _ gLrTbl_img (by decide) $$ HI
    ihave ⟨#Ht, -⟩ := tbl_rd _ 5 l (by omega) (&_etext#64 + BitVec.ofNat 64 10576)
      (&loc_regs#64 + BitVec.ofNat 64 (4 * l)) (by bv_omega) $$ HT
    sl_step Hc with Hfn
    all_goals try exact hc.r10
    sl_steps Hc
    sl_step Hc with Hnl
    all_goals try (rfacts <;> bv_omega)
    sl_steps Hc
    sl_step Hc with Ht
    all_goals try (rw [h11, shl2]; done)
    ihave HW := HW $$ Hfn
    sl_steps Hc
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    rw [stk_off hd] at r13
    rw [lr_sext l (by omega)] at h11
    have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hsd := w_sdx (e := e) (Φ := Φ) (n := n - 4) (y := z2) (f := f) (s := s) (rd := locReg l) (base := S1)
      (off := ((e.i.fc.nlocals : Int) + d) * 8) (by omega) (by omega) hc2 (by assumption) (by assumption)
      (by assumption) (locReg_lt l) (by decide) ho.1 ho.2 (by omega)
    unfold GSpec gP at hsd
    iapply hsd $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts <;> bv_omega) rfl $$ HW
    iintro %y2 %⟨hcl, -⟩ HW
    rcarry hcl
    ihave HW := gW_congr (s' := { s with buf := s.buf ++ sdxCode (locReg l) S1 (((e.i.fc.nlocals : Int) + d) * 8) }) rfl
      (by rw [exec_SDX (locReg_lt l) (by decide) _ (by omega) (by omega)]) $$ HW
    generalize s.buf ++ sdxCode (locReg l) S1 (((e.i.fc.nlocals : Int) + d) * 8) = B
  all_goals
    ihave ⟨Hs, HG⟩ := gW_open $$ HW
    unfold gR jCore
    icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
    dsimp only at *
    ihave ⟨%ps, %pq, %pl, %hpq, Hps, Hpq, Hpl, Ha, Hcl⟩ := ty_getLocal (e.j) l d hll hds $$ HT
    sl_step Hc with Hpl
    all_goals try (have := e.hj; bv_omega)
    sl_step Hc with Hps
    all_goals try (have := e.hj; bv_omega)
    sl_steps Hc
    sl_step Hc with Ha
    all_goals try (rfacts; bv_omega)
    ihave ⟨%b0, Hb, Hcl⟩ := Hcl $$ Ha
    sl_steps Hc
    sl_step Hc with Hb
    all_goals try (rfacts; bv_omega)
    ihave ⟨%w4, Hw, Hcl⟩ := Hcl $$ Hb
    sl_step Hc with Hpq
    all_goals try (have := e.hj; bv_omega)
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc with Hw
    all_goals try (rw [r18, shl2]; done)
    all_goals try (rfacts; bv_omega)
    rw [r9, ex32, show BitVec.ofNat 32 l = BitVec.ofInt 32 (l : Int) by rw [BitVec.ofInt_natCast]]
    sl_steps Hc
    sl_regs z3 hz3
    rcarry hz3
    sl_step Hc
    rw [r1]
    iapply K $$ %z3 %⟨by rret, trivial⟩
    ihave HT := Hcl $$ Hw Hps Hpq Hpl
    iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    isplitl [F0 F1 F2 F3]
    · iapply slots4_close (a := y 2); iframe F0
      isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
      isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
      iapply ptsN_mv (by bv_omega) $$ F3
    iapply gW_close
    unfold gR jCore
    dsimp only
    simp only [Int.toNat_natCast]
    try rw [show (S1 : Nat) = 9 from rfl]
    iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
    isplitl [Hs]
    · iapply slots_mv (by bv_omega) $$ Hs
    ipureintro; tl_close

end SafeJIT.Jit
