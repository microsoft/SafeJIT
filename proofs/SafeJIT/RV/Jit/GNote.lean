import SafeJIT.RV.Jit.GHelp

/-! # `note_jump`: record the facts that hold at a jump to a bytecode pc -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

set_option hygiene false in
macro "nj_fin" : tactic => `(tactic| (
  rw [ek, x11, slt_ofNat64 (by omega) (by omega)]
  sl_regs z hz
  have z15 : z 15 = BitVec.ofNat 64 (l + 1) := by
    subst hz; simp only [updX]; simp; rw [x15]; apply BitVec.eq_of_toNat_eq; simp; try omega
  by_cases hlt : l + 1 < L
  · have hd : decide (l + 1 < L) = true := by simp [hlt]
    simp only [hd, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    iapply nj_loop hL hL16 m (l + 1) z (by omega) (by omega) (by subst hz; simp [updX, x0]) z15
      (by subst hz; simp [updX, x11]) (by subst hz; simp [updX, x6]) (by subst hz; simp [updX, x17])
      $$ Hc Hb
    iintro %y %hy Hb
    iapply K $$ %y [] Hb
    ipureintro; intro k a b c d e; rw [hy k a b c d e]; subst hz; simp [updX, a, b, c, d, e]
  · have hd : decide (l + 1 < L) = false := by simp [hlt]
    simp only [hd, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    iapply K $$ %z [] Hb
    ipureintro; intro k a b c d e; subst hz; simp [updX, a, b, c, d, e]))

omit [GDeps] in
set_option maxHeartbeats 8000000 in
/-- The loop of `note_jump` (`+0x50`): read `ltype[l]` for `l < L`. -/
theorem nj_loop {f : Nat → BitVec 64} {Φ : Byte → IP} {pl : Addr} {lt : List Nat} {L : Nat}
    (hL : L ≤ lt.length) (hL16 : L ≤ 16) :
    ∀ (m l : Nat) (x : Nat → BitVec 64), l + m = L → 0 < m → x 0 = 0 →
      x 15 = BitVec.ofNat 64 l → x 11 = BitVec.ofNat 64 L → x 6 = pl → x 17 = 15#64 →
      ⊢ textCode -∗ bytesAt pl rwPerm (lt.map (BitVec.ofNat 8)) -∗
        (∀ y, ⌜∀ k, k ≠ 10 → k ≠ 12 → k ≠ 13 → k ≠ 14 → k ≠ 15 → y k = x k⌝ -∗
          bytesAt pl rwPerm (lt.map (BitVec.ofNat 8)) -∗
          WP (AExpr.run ⟨&note_jump+0x7c#64, y, f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&note_jump+0x50#64, x, f⟩) {{ Φ }}
  | 0, _, _, _, hm, _, _, _, _, _ => absurd hm (by omega)
  | m + 1, l, x, hm, _, x0, x15, x11, x6, x17 => by
    iintro #Hc Hb K
    ihave ⟨Hk, Hw⟩ := bytesQ_read _ l pl (by simp; omega) $$ Hb
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hk
    all_goals try (rw [x6, x15]; bv_omega)
    sl_step Hc
    ihave Hb := Hw $$ Hk
    have ek : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 15 + 1#64)) = BitVec.ofNat 64 (l + 1) := by
      rw [x15, show BitVec.ofNat 64 l + 1#64 = BitVec.ofNat 64 (l + 1) by
          apply BitVec.eq_of_toNat_eq; simp; try omega,
        show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (l + 1)) = BitVec.ofNat 32 (l + 1) by
          apply BitVec.eq_of_toNat_eq; simp; try omega]
      exact sext_ofNat (by omega)
    sl_cases h1
    · sl_step Hc
      sl_cases h2
      all_goals sl_steps Hc
      all_goals sl_step Hc
      all_goals nj_fin
    · sl_steps Hc
      sl_step Hc
      nj_fin

/-- `nf[t]` of the loop fields. -/
theorem jLoop_nf (j : Addr) (i : JIn) {pl pn : Addr} (hd : List Int) (t : Nat) (ht : t < i.fc.len) :
    jLoop j i pl pn hd ⊢ ∃ (v : BitVec 64), ⌜pn.toNat % 8 = 0⌝ ∗ ptsN (j + 456#64) (.own 1) rwPerm 8 pn ∗
      ptsN (pn + BitVec.ofNat 64 (8 * t)) (.own 1) rwPerm 8 v ∗
      (∀ w, ptsN (j + 456#64) (.own 1) rwPerm 8 pn -∗ ptsN (pn + BitVec.ofNat 64 (8 * t)) (.own 1) rwPerm 8 w -∗
        jLoop j i pl pn hd) := by
  unfold jLoop mblock
  iintro ⟨%ph, %nf, %fl, %h, Hpl, Ml, Hpn, ⟨%hm, N1, N2, Nb⟩, Hph, Mh, Hfl⟩
  have htn : t < nf.length := by omega
  ihave ⟨Hv, Nw⟩ := words_upd nf t pn htn $$ Nb
  iexists nf[t]
  isplitr; · ipureintro; omega
  iframe Hpn Hv
  iintro %w Hpn Hv
  ihave Nb := Nw $$ %w Hv
  iexists ph; iexists (nf.set t w); iexists fl
  isplitr; · ipureintro; simp only [List.length_set]; exact h
  iframe Hpl Ml Hpn Hph Mh Hfl
  simp only [List.length_set]
  iframe N1 N2 Nb; ipureintro; simp only [wordsBytes_len, List.length_set] at hm ⊢; exact hm

/-- `lf[t]` and `head[t]` of the loop fields (read-only). -/
theorem jLoop_rd (j : Addr) (i : JIn) {pl pn : Addr} (hd : List Int) (t : Nat) (ht : t < i.fc.len) :
    jLoop j i pl pn hd ⊢ ∃ (ph : Addr), ⌜pl.toNat % 8 = 0 ∧ ph.toNat % 4 = 0 ∧ -1 ≤ hd.getD t (-1) ∧
        hd.getD t (-1) < 2 ^ 28⌝ ∗
      ptsN (j + 448#64) (.own 1) rwPerm 8 pl ∗ ptsN (pl + BitVec.ofNat 64 (8 * t)) (.own 1) rwPerm 8 (i.lf.getD t 0) ∗
      ptsN (j + 464#64) (.own 1) rwPerm 8 ph ∗
      ptsN (ph + BitVec.ofNat 64 (4 * t)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (hd.getD t (-1))) ∗
      (ptsN (j + 448#64) (.own 1) rwPerm 8 pl -∗
        ptsN (pl + BitVec.ofNat 64 (8 * t)) (.own 1) rwPerm 8 (i.lf.getD t 0) -∗
        ptsN (j + 464#64) (.own 1) rwPerm 8 ph -∗
        ptsN (ph + BitVec.ofNat 64 (4 * t)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (hd.getD t (-1))) -∗
        jLoop j i pl pn hd) := by
  unfold jLoop mblock
  iintro ⟨%ph, %nf, %fl, %h, Hpl, ⟨%hml, L1, L2, Lb⟩, Hpn, Mn, Hph, ⟨%hmh, H1, H2, Hb⟩, Hfl⟩
  obtain ⟨hlf, hnf, hhd, hrng⟩ := h
  have htl : t < i.lf.length := by omega
  have hth : t < hd.length := by omega
  have hlf' : i.lf.getD t 0 = i.lf[t] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl]
  have hhd' : hd.getD t (-1) = hd[t] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hth]
  have hr := hrng _ (List.getElem_mem hth)
  ihave ⟨Lv, Lw⟩ := words_upd i.lf t pl htl $$ Lb
  ihave ⟨Hv, Hw⟩ := code_upd (hd.map (BitVec.ofInt 32)) [] ph t (by simpa using hth) $$ [Hb]
  · rw [List.append_nil]; iexact Hb
  iexists ph
  isplitr; · ipureintro; rw [hhd']; exact ⟨by omega, by omega, hr.1, hr.2⟩
  rw [hlf', hhd']
  simp only [List.getElem_map]
  iframe Hpl Lv Hph Hv
  iintro Hpl Lv Hph Hv
  ihave Lb := Lw $$ %i.lf[t] Lv
  ihave Hb := Hw $$ %(BitVec.ofInt 32 hd[t]) Hv
  rw [List.set_getElem_self] at *
  iexists ph; iexists nf; iexists fl
  isplitr; · ipureintro; exact ⟨hlf, hnf, hhd, hrng⟩
  iframe Hpl Hpn Mn Hph Hfl
  isplitl [L1 L2 Lb]
  · iframe L1 L2; isplitr; · ipureintro; exact hml
    iexact Lb
  iframe H1 H2; isplitr; · ipureintro; exact hmh
  rw [show (hd.map (BitVec.ofInt 32)).set t (BitVec.ofInt 32 hd[t]) = hd.map (BitVec.ofInt 32) by
    rw [← List.getElem_map (f := BitVec.ofInt 32) (h := by simpa using hth)]; exact List.set_getElem_self _]
  rw [List.append_nil]; iexact Hb

/-- The `ltype` bytes. -/
theorem jTypes_lt (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} :
    jTypes j st ss lt ⊢ ∃ pl : Addr, ptsN (j + 336#64) (.own 1) rwPerm 8 pl ∗
      bytesAt pl rwPerm (lt.map (BitVec.ofNat 8)) ∗
      (ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗ bytesAt pl rwPerm (lt.map (BitVec.ofNat 8)) -∗
        jTypes j st ss lt) := by
  unfold jTypes mblock
  iintro ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, ⟨%hm, L1, L2, Lb⟩⟩
  iexists pl
  iframe Hpl Lb
  iintro Hpl Lb
  iexists ps; iexists pq; iexists pl
  iframe Hps Hpq Hpl Ms Mq L1 L2 Lb
  ipureintro; exact ⟨hinv, hm⟩

omit [GDeps] in
set_option maxHeartbeats 8000000 in
/-- `note_jump` from `+0x28`: with `a1 = L = min nl 16`, store the facts word and return. -/
theorem nj_tail {f : Nat → BitVec 64} {Φ : Byte → IP} {pl j a w : Addr} {lt : List Nat} {L nl : Nat}
    (x : Nat → BitVec 64) (hL : L ≤ lt.length) (hL16 : L = min nl 16) (hnl : nl < 2 ^ 31)
    (hj : j.toNat % 8 = 0) (ha : a.toNat % 8 = 0)
    (x0 : x 0 = 0) (x15 : x 15 = BitVec.ofNat 64 nl) (x11 : x 11 = BitVec.ofNat 64 L)
    (x10 : x 10 = j) (x28 : x 28 = a) :
    ⊢ textCode -∗ ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗ bytesAt pl rwPerm (lt.map (BitVec.ofNat 8)) -∗
      ptsN a (.own 1) rwPerm 8 w -∗
      (∀ y (w' : BitVec 64), ⌜∀ k, k ∉ [5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 28] → y k = x k⌝ -∗
        ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗ bytesAt pl rwPerm (lt.map (BitVec.ofNat 8)) -∗
        ptsN a (.own 1) rwPerm 8 w' -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, y, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&note_jump+0x28#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hp Hb Ha K
  rinit x
  sl_step Hc
  have e0 : BitVec.slt 0 (BitVec.ofNat 64 nl) = decide (0 < nl) := by
    have := slt_ofNat64 (a := 0) (b := nl) (by omega) (by omega); simpa using this
  rw [x15, e0]
  by_cases h0 : 0 < nl
  · have hd : decide (0 < nl) = true := by simp [h0]
    simp only [hd, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    sl_step Hc with Hp
    all_goals try (rfacts; bv_omega)
    sl_steps Hc
    sl_step Hc
    iapply nj_loop (pl := pl) (lt := lt) hL (by omega) L 0 _ (by omega) (by omega)
      (by simp [updX, x0]) (by simp [updX]) (by simp [updX, x11]) (by simp [updX]) (by simp [updX])
      $$ Hc Hb
    iintro %z %hz Hb
    have z28 : z 28 = a := by rw [hz 28 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [updX, x28]
    have z1 : z 1 = x 1 := by rw [hz 1 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [updX]
    have z0 : z 0 = 0 := by rw [hz 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [updX, x0]
    rinit z
    sl_step Hc with Ha
    all_goals try (rw [z28]; bv_omega)
    sl_step Hc
    rw [z1]
    iapply K $$ %_ %_ [] Hp Hb Ha
    ipureintro; intro k hk; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hk
    rw [hz k (by omega) (by omega) (by omega) (by omega) (by omega)]; simp [updX]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · have hd : decide (0 < nl) = false := by simp [h0]
    simp only [hd, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    sl_step Hc
    sl_step Hc with Ha
    all_goals try (rfacts; bv_omega)
    sl_step Hc
    iapply K $$ %_ %_ [] Hp Hb Ha
    ipureintro; intro k hk; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hk
    simp [updX]; omega

theorem jTypes_inv (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} :
    jTypes j st ss lt ⊢ ⌜tyInv st ss lt⌝ ∗ jTypes j st ss lt := by
  unfold jTypes
  iintro ⟨%ps, %pq, %pl, %hinv, H⟩
  isplitr; · ipureintro; exact hinv
  iexists ps; iexists pq; iexists pl; iframe H; ipureintro; exact hinv

set_option hygiene false in
/-- `w_noteJump` from `+0x28` once `a1 = L`. -/
macro "nj_close" L:term:max x11:term:max : tactic => `(tactic| (
  have hlt := hTL.2.2.1
  iapply nj_tail (pl := pl) (lt := s.ltype) (L := $L) (nl := e.fi.fc.nlocals) (j := y 10)
    (a := pn + BitVec.ofNat 64 (8 * t)) _ (by rw [hlt, hfc]; omega) (by omega) (by omega) hj
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by simp [updX, r0]) (by simp [updX])
    $x11 (by simp [updX]) (by simp only [updX, h11, shl3]; simp) $$ Hc Hpl Hlt Hv
  iintro %z %w' %hz Hpl Hlt Hv
  simp only [updX, Nat.reduceEqDiff, _root_.false_and, ↓reduceIte]
  ihave HT := HTk $$ Hpl Hlt
  ihave HL := HLk $$ %w' Hpn Hv
  iapply K $$ %z
  · ipureintro; refine ⟨?_, trivial⟩
    intro k hk; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hk
    rw [hz k (by simp only [List.mem_cons, List.not_mem_nil, _root_.or_false]; omega)]
    simp only [updX]; simp; repeat rw [if_neg (by omega)]
  iapply gW_close
  unfold gR jCore jMaps
  rw [← hj0, hpn0]
  iframe Hos HS He HA HJ HFl HGd HT HV HF HX HPm HL HD HB Hs
  ipureintro; exact hTL))

set_option maxHeartbeats 16000000 in
/-- `note_jump(j, t)`: only `nf` changes, which `jLoop` leaves free. -/
theorem w_noteJump {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {t : Nat}
    (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 t) (ht : t < e.i.fc.len) :
    ⊢ GSpec e Φ n &note_jump#64 y f s (pure ()) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  ihave #Hnl := gRo_nl $$ Hfi
  simp only [exec_pure]
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore jMaps
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, ⟨HPm, HL⟩, HD, HB, %hTL⟩
  obtain ⟨pn, hpn0⟩ : ∃ pn, e.nfp = pn := ⟨_, rfl⟩
  rw [hpn0]
  ihave ⟨%v, %hpn, Hpn, Hv, HLk⟩ := jLoop_nf e.j e.i s.head t ht $$ HL
  ihave ⟨%pl, Hpl, Hlt, HTk⟩ := jTypes_lt e.j $$ HT
  have hj0 : e.j = y 10 := hc.r10.symm
  have hj := e.hj
  have hfp := e.hfp
  have hnl := e.hnl
  have hfc := e.hfc
  rw [hj0] at hj
  rinit y
  have r0 : y 0 = 0 := hc.r0
  rw [hj0]
  sl_step Hc with HX
  all_goals try (rfacts; bv_omega)
  sl_step Hc with Hpn
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_step Hc with Hnl
  all_goals try (rfacts; bv_omega)
  sl_steps Hc
  sl_step Hc with Hv
  all_goals try (rfacts; rw [shl3]; done)
  rw [sext_ofNat (show e.fi.fc.nlocals < 2 ^ 31 by omega)]
  sl_step Hc
  sl_step Hc
  sl_cases h16
  · have h16' : e.fi.fc.nlocals ≤ 16 := by
      rw [slt_ofNat64 (by omega) (by omega)] at h16; simpa using h16
    nj_close e.fi.fc.nlocals (by
      simp [updX]
      rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 e.fi.fc.nlocals) = BitVec.ofNat 32 e.fi.fc.nlocals by
          apply BitVec.eq_of_toNat_eq; simp; try omega]
      exact sext_ofNat (by omega))
  · have h16' : 16 < e.fi.fc.nlocals := by
      rw [slt_ofNat64 (by omega) (by omega)] at h16; simpa using h16
    sl_step Hc
    nj_close 16 (by simp [updX])

end SafeJIT.Jit
