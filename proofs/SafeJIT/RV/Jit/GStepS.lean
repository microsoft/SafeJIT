import SafeJIT.RV.Jit.GVirt
import SafeJIT.RV.Jit.GHelp

/-! # `gen_step`: the virtual-stack fields it writes, and the snapshot loop -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

omit [GDeps] in
/-- The `virt` byte, for update. -/
theorem jVirt_virtW (j : Addr) {v : Bool} {pb spb : Nat} {pk spk : List Nat} {pa spa : List (BitVec 64)} :
    jVirt j v pb pk pa spb spk spa ⊢ ptsN (j + 345#64) (.own 1) rwPerm 1 (if v then 1 else 0) ∗
      (∀ v' : Bool, ptsN (j + 345#64) (.own 1) rwPerm 1 (if v' then 1 else 0) -∗
        jVirt j v' pb pk pa spb spk spa) := by
  unfold jVirt
  iintro ⟨%ppk, %ppa, %hv, H1, H⟩
  iframe H1
  iintro %v' H1
  iexists ppk; iexists ppa
  iframe H1 H; ipureintro; exact hv

theorem gW_virt {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ptsN (e.j + 345#64) (.own 1) rwPerm 1 (if s.virt then 1 else 0) ∗
      (∀ v' : Bool, ptsN (e.j + 345#64) (.own 1) rwPerm 1 (if v' then 1 else 0) -∗
        gW e n sp { s with virt := v' }) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨Hv, HVk⟩ := jVirt_virtW e.j $$ HV
  iframe Hv
  iintro %v' Hv
  ihave HV := HVk $$ %v' Hv
  iapply gW_close; unfold gR jCore
  iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL

theorem gW_pb {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ⌜s.pb < 2 ^ 31⌝ ∗ ptsN (e.j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.pb) ∗
      (∀ pb', ⌜pb' < 2 ^ 31⌝ -∗ ptsN (e.j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb') -∗
        gW e n sp { s with pb := pb' }) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨%hpb, Hp, HVk⟩ := jVirt_pb e.j $$ HV
  isplitr; · ipureintro; exact hpb
  iframe Hp
  iintro %pb' %hpb' Hp
  ihave HV := HVk $$ %pb' %hpb' Hp
  iapply gW_close; unfold gR jCore
  iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB; ipureintro; exact hTL

/-- What a new snapshot must satisfy. -/
def snapOk (spb : Nat) (spk : List Nat) (spa : List (BitVec 64)) : Prop :=
  spb < 2 ^ 31 ∧ spk.length = 8 ∧ spa.length = 8 ∧ (∀ t ∈ spk, t < 256) ∧
  (∀ k, spk.getD k 0 = P_LOCAL → (spa.getD k 0).toNat < 2 ^ 16)

omit [GDeps] in
/-- The fields the snapshot reads and writes. -/
theorem jVirt_snapO (j : Addr) {v : Bool} {pb spb : Nat} {pk spk : List Nat} {pa spa : List (BitVec 64)} :
    jVirt j v pb pk pa spb spk spa ⊢ ∃ ppk ppa : Addr,
      ⌜ppa.toNat % 8 = 0 ∧ vInv pb pk pa spb spk spa⌝ ∗
      ptsN (j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb) ∗
      ptsN (j + 352#64) (.own 1) rwPerm 8 ppk ∗ ptsN (j + 360#64) (.own 1) rwPerm 8 ppa ∗
      ptsN (j + 368#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 spb) ∗
      bytesAt ppk rwPerm (pk.map (BitVec.ofNat 8)) ∗ bytesAt ppa rwPerm (wordsBytes pa) ∗
      bytesAt (j + 372#64) rwPerm (spk.map (BitVec.ofNat 8)) ∗ bytesAt (j + 384#64) rwPerm (wordsBytes spa) ∗
      (∀ spb' spk' spa', ⌜snapOk spb' spk' spa'⌝ -∗
        ptsN (j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pb) -∗
        ptsN (j + 352#64) (.own 1) rwPerm 8 ppk -∗ ptsN (j + 360#64) (.own 1) rwPerm 8 ppa -∗
        ptsN (j + 368#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 spb') -∗
        bytesAt ppk rwPerm (pk.map (BitVec.ofNat 8)) -∗ bytesAt ppa rwPerm (wordsBytes pa) -∗
        bytesAt (j + 372#64) rwPerm (spk'.map (BitVec.ofNat 8)) -∗ bytesAt (j + 384#64) rwPerm (wordsBytes spa') -∗
        jVirt j v pb pk pa spb' spk' spa') := by
  unfold jVirt mblock
  iintro ⟨%ppk, %ppa, %hv, Hvb, Hpb, Hpk, Hpa, ⟨%hm1, K1, K2, Kb⟩, ⟨%hm2, A1, A2, Ab⟩, Hsb, Sk, Sa⟩
  iexists ppk; iexists ppa
  isplitr; · ipureintro; exact ⟨by omega, hv⟩
  iframe Hpb Hpk Hpa Hsb Kb Ab Sk Sa
  iintro %spb' %spk' %spa' %hok Hpb Hpk Hpa Hsb Kb Ab Sk Sa
  iexists ppk; iexists ppa
  isplitr
  · ipureintro
    obtain ⟨a1, a2, -, -, a5, -, a7, -, a9, -⟩ := hv
    obtain ⟨b1, b2, b3, b4, b5⟩ := hok
    exact ⟨a1, a2, b2, b3, a5, b1, a7, b4, a9, b5⟩
  iframe Hvb Hpb Hpk Hpa Hsb Sk Sa
  isplitl [K1 K2 Kb]
  · iframe K1 K2 Kb; ipureintro; exact hm1
  · iframe A1 A2 Ab; ipureintro; exact hm2

theorem gW_snapO {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ∃ ppk ppa : Addr,
      ⌜ppa.toNat % 8 = 0 ∧ vInv s.pb s.pkind s.parg s.spb s.spk s.spa ∧ TL e.i s⌝ ∗
      ptsN (e.j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.pb) ∗
      ptsN (e.j + 352#64) (.own 1) rwPerm 8 ppk ∗ ptsN (e.j + 360#64) (.own 1) rwPerm 8 ppa ∗
      ptsN (e.j + 368#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.spb) ∗
      bytesAt ppk rwPerm (s.pkind.map (BitVec.ofNat 8)) ∗ bytesAt ppa rwPerm (wordsBytes s.parg) ∗
      bytesAt (e.j + 372#64) rwPerm (s.spk.map (BitVec.ofNat 8)) ∗
      bytesAt (e.j + 384#64) rwPerm (wordsBytes s.spa) ∗
      (∀ spb' spk' spa', ⌜snapOk spb' spk' spa'⌝ -∗
        ptsN (e.j + 348#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.pb) -∗
        ptsN (e.j + 352#64) (.own 1) rwPerm 8 ppk -∗ ptsN (e.j + 360#64) (.own 1) rwPerm 8 ppa -∗
        ptsN (e.j + 368#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 spb') -∗
        bytesAt ppk rwPerm (s.pkind.map (BitVec.ofNat 8)) -∗ bytesAt ppa rwPerm (wordsBytes s.parg) -∗
        bytesAt (e.j + 372#64) rwPerm (spk'.map (BitVec.ofNat 8)) -∗
        bytesAt (e.j + 384#64) rwPerm (wordsBytes spa') -∗
        gW e n sp { s with spb := spb', spk := spk', spa := spa' }) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨%ppk, %ppa, %⟨hpa, hv⟩, Hpb, Hpk, Hpa, Hsb, Kb, Ab, Sk, Sa, HVk⟩ := jVirt_snapO e.j $$ HV
  iexists ppk; iexists ppa
  isplitr; · ipureintro; exact ⟨hpa, hv, hTL⟩
  iframe Hpb Hpk Hpa Hsb Kb Ab Sk Sa
  iintro %spb' %spk' %spa' %hok Hpb Hpk Hpa Hsb Kb Ab Sk Sa
  ihave HV := HVk $$ %spb' %spk' %spa' %hok Hpb Hpk Hpa Hsb Kb Ab Sk Sa
  iapply gW_close; unfold gR jCore
  iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
  ipureintro; unfold TL at hTL ⊢; exact ⟨hTL.1, hTL.2.1, hTL.2.2.1, hTL.2.2.2.1, hTL.2.2.2.2.1,
    by rw [hok.2.1]; rfl, by rw [hok.2.2.1]; rfl⟩

omit G in
theorem snapL_step {α} (f : List α) (d : α) (pb i m : Nat) (l : List α) :
    snapL f d pb (pb + i) (m + 1) l = snapL f d pb (pb + (i + 1)) m (l.set i (f.getD (pb + i) d)) := by
  simp only [snapL, Nat.add_sub_cancel_left]; rfl

set_option maxHeartbeats 16000000 in
/-- The snapshot loop of `gen_step` (`+0x174`), at iteration `i`: `spk[i] = pkind[pb+i]`,
`spa[i] = parg[pb+i]`. -/
theorem snap_loop {f : Nat → BitVec 64} {Φ : Byte → IP} (j ppk ppa : Addr) (pb c : Nat) (pk : List Nat)
    (pa : List (BitVec 64)) (hj : j.toNat % 8 = 0) (hpa8 : ppa.toNat % 8 = 0) (hc : c ≤ 8)
    (hpbc : pb + c ≤ pk.length) (hpal : pa.length = pk.length) (hpb : pb < 2 ^ 31) (hk : ∀ t ∈ pk, t < 256) :
    ∀ (m i : Nat) (x : Nat → BitVec 64) (L : List Nat) (A : List (BitVec 64)), i + m + 1 = c →
      L.length = 8 → A.length = 8 →
      x 15 = BitVec.ofNat 64 i → x 16 = BitVec.ofNat 64 pb → x 17 = ppk →
      x 12 = ppa + BitVec.ofNat 64 (8 * (pb + i)) → x 11 = j + 384#64 + BitVec.ofNat 64 (8 * i) →
      x 13 = BitVec.ofNat 64 c → x 9 = j →
      ⊢ textCode -∗ bytesAt ppk rwPerm (pk.map (BitVec.ofNat 8)) -∗ bytesAt ppa rwPerm (wordsBytes pa) -∗
        bytesAt (j + 372#64) rwPerm (L.map (BitVec.ofNat 8)) -∗ bytesAt (j + 384#64) rwPerm (wordsBytes A) -∗
        (∀ x', ⌜Clobbers x x' [10, 11, 12, 14, 15]⌝ -∗
          bytesAt ppk rwPerm (pk.map (BitVec.ofNat 8)) -∗ bytesAt ppa rwPerm (wordsBytes pa) -∗
          bytesAt (j + 372#64) rwPerm ((snapL pk 0 pb (pb + i) (m + 1) L).map (BitVec.ofNat 8)) -∗
          bytesAt (j + 384#64) rwPerm (wordsBytes (snapL pa 0 pb (pb + i) (m + 1) A)) -∗
          WP (AExpr.run ⟨&gen_step+0x1a4#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&gen_step+0x174#64, x, f⟩) {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro i x L A hm hL hA h15 h17 h13 h11 h10 h16 h9
    iintro #Hc Hk Ha Sk Sa K
    have hia : pb + i < pa.length := by omega
    have hpi : pb + i < pk.length := by omega
    have hkd : pk.getD (pb + i) 0 < 256 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpi, Option.getD_some]
      exact hk _ (List.getElem_mem hpi)
    have hga : pa.getD (pb + i) 0 = pa[pb + i] := by simp [List.getD_eq_getElem?_getD, hia]
    ihave ⟨Hb, Hkw⟩ := bytesQ_read _ (pb + i) ppk (by simp; omega) $$ Hk
    rw [getD_map8]
    ihave ⟨Hw, Haw⟩ := words_upd pa (pb + i) ppa hia $$ Ha
    ihave ⟨Hs, Skw⟩ := bytes8_upd L i (j + 372#64) (by omega) $$ Sk
    ihave ⟨Hs2, Saw⟩ := words_upd A i (j + 384#64) (by omega) $$ Sa
    have g15 := h15
    have g16 := h16
    rinit x
    sl_steps Hc
    sl_step Hc with Hb
    all_goals try ((try rfacts); bv_omega)
    sl_steps Hc
    sl_step Hc with Hs
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with Hw
    all_goals try ((try rfacts); bv_omega)
    sl_steps Hc
    sl_step Hc with Hs2
    all_goals try ((try rfacts); bv_omega)
    sl_regs z hz
    rcarry hz
    rw [g15, g16, addiw_succ (by omega), slt_ofNat64 (by omega) (by omega)]
    sl_cases c
    · exfalso; simp at c; omega
    ihave Hk := Hkw $$ Hb
    ihave Ha := Haw $$ %(pa[pb + i]) Hw
    rw [List.set_getElem_self]
    ihave Sk := Skw $$ %(pk.getD (pb + i) 0) Hs
    ihave Sa := Saw $$ %(pa[pb + i]) Hs2
    iapply K $$ %z %(by rret) Hk Ha [Sk] [Sa]
    · rw [show snapL pk 0 pb (pb + i) (0 + 1) L = L.set i (pk.getD (pb + i) 0) from snapL_step ..]
      iexact Sk
    · rw [show snapL pa 0 pb (pb + i) (0 + 1) A = A.set i pa[pb + i] by rw [snapL_step, hga]; rfl]
      iexact Sa
  | succ m ih =>
    intro i x L A hm hL hA h15 h17 h13 h11 h10 h16 h9
    iintro #Hc Hk Ha Sk Sa K
    have hia : pb + i < pa.length := by omega
    have hpi : pb + i < pk.length := by omega
    have hkd : pk.getD (pb + i) 0 < 256 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpi, Option.getD_some]
      exact hk _ (List.getElem_mem hpi)
    have hga : pa.getD (pb + i) 0 = pa[pb + i] := by simp [List.getD_eq_getElem?_getD, hia]
    ihave ⟨Hb, Hkw⟩ := bytesQ_read _ (pb + i) ppk (by simp; omega) $$ Hk
    rw [getD_map8]
    ihave ⟨Hw, Haw⟩ := words_upd pa (pb + i) ppa hia $$ Ha
    ihave ⟨Hs, Skw⟩ := bytes8_upd L i (j + 372#64) (by omega) $$ Sk
    ihave ⟨Hs2, Saw⟩ := words_upd A i (j + 384#64) (by omega) $$ Sa
    have g15 := h15
    have g16 := h16
    rinit x
    sl_steps Hc
    sl_step Hc with Hb
    all_goals try ((try rfacts); bv_omega)
    sl_steps Hc
    sl_step Hc with Hs
    all_goals try ((try rfacts); bv_omega)
    sl_step Hc with Hw
    all_goals try ((try rfacts); bv_omega)
    sl_steps Hc
    sl_step Hc with Hs2
    all_goals try ((try rfacts); bv_omega)
    sl_regs z hz
    rcarry hz
    rw [g15, g16, addiw_succ (by omega), slt_ofNat64 (by omega) (by omega)]
    sl_cases c
    · ihave Hk := Hkw $$ Hb
      ihave Ha := Haw $$ %(pa[pb + i]) Hw
      rw [List.set_getElem_self]
      ihave Sk := Skw $$ %(pk.getD (pb + i) 0) Hs
      ihave Sa := Saw $$ %(pa[pb + i]) Hs2
      iapply ih (i + 1) z (L.set i (pk.getD (pb + i) 0)) (A.set i pa[pb + i]) (by omega) (by simp [hL])
        (by simp [hA]) (by rw [h15]; bv_omega) h17 h13 (by rw [h11]; bv_omega) (by rw [h10]; bv_omega)
        h16 h9 $$ Hc Hk Ha Sk Sa
      iintro %x' %hx' Hk Ha Sk Sa
      iapply K $$ %x' %((show Clobbers x z [10, 11, 12, 14, 15] by rret).trans hx') Hk Ha [Sk] [Sa]
      · rw [show snapL pk 0 pb (pb + i) (m + 1 + 1) L =
          snapL pk 0 pb (pb + (i + 1)) (m + 1) (L.set i (pk.getD (pb + i) 0)) from snapL_step ..]
        iexact Sk
      · rw [show snapL pa 0 pb (pb + i) (m + 1 + 1) A =
          snapL pa 0 pb (pb + (i + 1)) (m + 1) (A.set i pa[pb + i]) by rw [snapL_step, hga]]
        iexact Sa
    · exfalso; simp at c; omega

end SafeJIT.Jit
