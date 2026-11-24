import SafeJIT.RV.Jit.GNote
import SafeJIT.RV.Jit.GCheckW
import SafeJIT.RV.Jit.GStepS

/-! # `gen_step`: the loop-fact fields it touches (`falls`, `head`, `lf`) -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

/-- `falls` of the loop fields (any value). -/
theorem jLoop_fl (j : Addr) (i : JIn) {pl pn : Addr} (hd : List Int) :
    jLoop j i pl pn hd ⊢ ∃ fl : BitVec 8, ptsN (j + 472#64) (.own 1) rwPerm 1 fl ∗
      (∀ fl' : BitVec 8, ptsN (j + 472#64) (.own 1) rwPerm 1 fl' -∗ jLoop j i pl pn hd) := by
  unfold jLoop
  iintro ⟨%ph, %nf, %fl, %h, Hpl, Ml, Hpn, Mn, Hph, Mh, Hfl⟩
  iexists fl
  iframe Hfl
  iintro %fl' Hfl
  iexists ph; iexists nf; iexists fl'
  iframe Hpl Ml Hpn Mn Hph Mh Hfl; ipureintro; exact h

/-- Write `head[t] := v`. -/
theorem jLoop_hdW (j : Addr) (i : JIn) {pl pn : Addr} (hd : List Int) (t : Nat) (v : Int) (ht : t < i.fc.len)
    (hv : -1 ≤ v ∧ v < 2 ^ 28) :
    jLoop j i pl pn hd ⊢ ∃ (ph : Addr) (w : BitVec 32), ⌜ph.toNat % 4 = 0⌝ ∗ ptsN (j + 464#64) (.own 1) rwPerm 8 ph ∗
      ptsN (ph + BitVec.ofNat 64 (4 * t)) (.own 1) rwPerm 4 w ∗
      (ptsN (j + 464#64) (.own 1) rwPerm 8 ph -∗
        ptsN (ph + BitVec.ofNat 64 (4 * t)) (.own 1) rwPerm 4 (BitVec.ofInt 32 v) -∗
        jLoop j i pl pn (hd.set t v)) := by
  unfold jLoop mblock
  iintro ⟨%ph, %nf, %fl, %h, Hpl, Ml, Hpn, Mn, Hph, ⟨%hmh, H1, H2, Hb⟩, Hfl⟩
  obtain ⟨hlf, hnf, hhd, hrng⟩ := h
  have hth : t < hd.length := by omega
  ihave ⟨Hv, Hw⟩ := code_upd (hd.map (BitVec.ofInt 32)) [] ph t (by simpa using hth) $$ [Hb]
  · rw [List.append_nil]; iexact Hb
  iexists ph; iexists (hd.map (BitVec.ofInt 32))[t]'(by simpa using hth)
  isplitr; · ipureintro; omega
  iframe Hph Hv
  iintro Hph Hv
  ihave Hb := Hw $$ %(BitVec.ofInt 32 v) Hv
  iexists ph; iexists nf; iexists fl
  isplitr
  · ipureintro
    refine ⟨hlf, hnf, by simp [hhd], ?_⟩
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact hrng x hx
    · exact hv
  iframe Hpl Ml Hpn Mn Hfl Hph
  simp only [List.length_set]
  iframe H1 H2
  isplitr; · ipureintro; simp only [codeBytes_length, List.length_map, List.length_set] at hmh ⊢; exact hmh
  rw [List.append_nil, List.map_set]; iexact Hb

/-- `falls`, for update. -/
theorem gW_falls {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ∃ fl : BitVec 8, ptsN (e.j + 472#64) (.own 1) rwPerm 1 fl ∗
      (∀ fl' : BitVec 8, ptsN (e.j + 472#64) (.own 1) rwPerm 1 fl' -∗ gW e n sp s) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jMaps
  icases HG with ⟨Hos, HS, He, HA, HC, HX, Hfn, ⟨HPm, HL⟩, HD, HB, %hTL⟩
  ihave ⟨%fl, Hf, HLk⟩ := jLoop_fl _ _ _ $$ HL
  iexists fl; iframe Hf
  iintro %fl' Hf
  ihave HL := HLk $$ %fl' Hf
  iapply gW_close; unfold gR jMaps
  iframe Hs Hos HS He HA HC HX Hfn HPm HL HD HB; ipureintro; exact hTL

/-- `lf[t]`, read. -/
theorem gW_lf {e : GEnv} {n : Nat} {sp : Addr} {s : JS} (t : Nat) (ht : t < e.i.fc.len) :
    gW e n sp s ⊢ ∃ pl : Addr, ⌜pl.toNat % 8 = 0⌝ ∗ ptsN (e.j + 448#64) (.own 1) rwPerm 8 pl ∗
      ptsN (pl + BitVec.ofNat 64 (8 * t)) (.own 1) rwPerm 8 (e.i.lf.getD t 0) ∗
      (ptsN (e.j + 448#64) (.own 1) rwPerm 8 pl -∗
        ptsN (pl + BitVec.ofNat 64 (8 * t)) (.own 1) rwPerm 8 (e.i.lf.getD t 0) -∗ gW e n sp s) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jMaps
  icases HG with ⟨Hos, HS, He, HA, HC, HX, Hfn, ⟨HPm, HL⟩, HD, HB, %hTL⟩
  obtain ⟨pl, hpl0⟩ : ∃ pl, e.lfp = pl := ⟨_, rfl⟩
  rw [hpl0]
  ihave ⟨%ph, %⟨hpl, -⟩, Hpl, Hlf, Hph, Hhd, HLk⟩ := jLoop_rd e.j e.i s.head t ht $$ HL
  iexists pl
  isplitr; · ipureintro; exact hpl
  iframe Hpl Hlf
  iintro Hpl Hlf
  ihave HL := HLk $$ Hpl Hlf Hph Hhd
  iapply gW_close; unfold gR jMaps; rw [hpl0]
  iframe Hs Hos HS He HA HC HX Hfn HPm HL HD HB; ipureintro; exact hTL

/-- Write `head[t] := v`, with `len` (read). -/
theorem gW_hdW {e : GEnv} {n : Nat} {sp : Addr} {s : JS} (t : Nat) (v : Int) (ht : t < e.i.fc.len)
    (hv : -1 ≤ v ∧ v < 2 ^ 28) :
    gW e n sp s ⊢ ∃ (ph : Addr) (w : BitVec 32), ⌜ph.toNat % 4 = 0⌝ ∗ ptsN (e.j + 464#64) (.own 1) rwPerm 8 ph ∗
      ptsN (ph + BitVec.ofNat 64 (4 * t)) (.own 1) rwPerm 4 w ∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      (ptsN (e.j + 464#64) (.own 1) rwPerm 8 ph -∗
        ptsN (ph + BitVec.ofNat 64 (4 * t)) (.own 1) rwPerm 4 (BitVec.ofInt 32 v) -∗
        ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        gW e n sp { s with head := s.head.set t v }) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore jMaps
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, ⟨HPm, HL⟩, HD, HB, %hTL⟩
  ihave ⟨Hlen, HJk⟩ := jBuf_len e.j _ $$ HJ
  ihave ⟨%ph, %w, %hph, Hph, Hw, HLk⟩ := jLoop_hdW e.j e.i s.head t v ht hv $$ HL
  iexists ph; iexists w
  isplitr; · ipureintro; exact hph
  iframe Hph Hw Hlen
  iintro Hph Hw Hlen
  ihave HJ := HJk $$ Hlen
  ihave HL := HLk $$ Hph Hw
  iapply gW_close; unfold gR jCore jMaps
  iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HPm HL HD HB; ipureintro; exact hTL

omit [GDeps] in
theorem slots12_close {a : Addr} {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64} :
    ptsN a (.own 1) rwPerm 8 w0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 w1 ∗ ptsN (a + 8 + 8) (.own 1) rwPerm 8 w2 ∗
      ptsN (a + 8 + 8 + 8) (.own 1) rwPerm 8 w3 ∗ ptsN (a + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w4 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w5 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w6 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w7 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w8 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w9 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w10 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w11 ⊢ slots a 12 := by
  iintro ⟨F0, F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11⟩
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iexact F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iexact F3
  iapply slots_succ.2; isplitl [F4]; · iexists _; iexact F4
  iapply slots_succ.2; isplitl [F5]; · iexists _; iexact F5
  iapply slots_succ.2; isplitl [F6]; · iexists _; iexact F6
  iapply slots_succ.2; isplitl [F7]; · iexists _; iexact F7
  iapply slots_succ.2; isplitl [F8]; · iexists _; iexact F8
  iapply slots_succ.2; isplitl [F9]; · iexists _; iexact F9
  iapply slots_succ.2; isplitl [F10]; · iexists _; iexact F10
  iapply slots_succ.2; isplitl [F11]; · iexists _; iexact F11
  simp only [slots]; iempintro

end SafeJIT.Jit
