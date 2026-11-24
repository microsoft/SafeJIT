import SafeJIT.RV.Jit.GBr
import SafeJIT.RV.Jit.GNote

/-! # `jump_to_pc` and `jump_to_pc_unless` -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]
omit G in
theorem fact_eq (fv : BitVec 64) {l : Nat} (hl : l < 16) :
    (fv >>> BitVec.extractLsb' 0 6 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 l) <<< 2#5)) &&& 15#64)
      = BitVec.ofNat 64 (factOf fv l) := by
  have h1 : BitVec.extractLsb' 0 6 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 l) <<< 2#5))
      = BitVec.ofNat 6 (4 * l) := by
    have : BitVec.ofNat 64 l < 16#64 := by apply BitVec.lt_def.2; simp; omega
    have e : BitVec.ofNat 6 (4 * l) = (BitVec.ofNat 64 l <<< 2#6).setWidth 6 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    rw [e]; generalize BitVec.ofNat 64 l = L at *; bv_decide
  rw [h1]
  unfold factOf
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  congr 1
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ofNat]
  congr 1; omega
omit G in
theorem iwf_tgt {m : Sep.FnCode} {pc d : Nat} (h : m.InstWF pc d)
    (hop : m.byte pc = Sep.Op.JMP ∨ m.byte pc = Sep.Op.JMP_IF_FALSE ∨ m.byte pc = Sep.Op.JMP_IF_TRUE) :
    m.u16 (pc + 1) < m.len := by
  have h := h.2.2.2.2.2.2.2.2.2.1 hop
  simp only [Sep.FnCode.depthAt] at h; split at h <;> omega
omit G in
theorem fact_lt (fv : BitVec 64) (l : Nat) : factOf fv l < 16 := by
  unfold factOf; rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by simp)

omit G in
theorem sext_ofInt32 {h : Int} (h1 : -2 ^ 31 ≤ h) (h2 : h < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 h) = BitVec.ofInt 64 h := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
omit G in
theorem gjtp_slt_ofInt0 {h : Int} (h1 : -2 ^ 31 ≤ h) (h2 : h < 2 ^ 31) :
    (BitVec.ofInt 64 h).slt 0 = decide (h < 0) := by
  rw [BitVec.slt, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]; simp
omit G in
theorem ofInt_toNat {h : Int} (h1 : 0 ≤ h) : BitVec.ofInt 64 h = BitVec.ofNat 64 h.toNat := by
  rw [show h = (h.toNat : Int) by omega, BitVec.ofInt_natCast]; simp only [Int.toNat_natCast]

omit G in
theorem sext_pred {L : Nat} (h : L < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (L + 1) + 18446744073709551615#64)) =
      BitVec.ofNat 64 L := by
  have e1 : BitVec.ofNat 64 (L + 1) = BitVec.ofNat 64 L + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega
  have hA : BitVec.ofNat 64 L < 0x10000000#64 := by apply BitVec.lt_def.2; simp; omega
  rw [e1]
  generalize BitVec.ofNat 64 L = A at *
  bv_decide

/-- One fact of `implies`. -/
abbrev jiP (fv : BitVec 64) (lt : List Nat) (l : Nat) : Bool :=
  decide (factOf fv l = AT_UNKNOWN ∨ factOf fv l = lt.getD l 0)

set_option hygiene false in
macro "ji_fin" : tactic => `(tactic| (
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have ek : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 14 + 1#64)) = BitVec.ofNat 64 (l + 1) := by
    rw [x14, show BitVec.ofNat 64 l + 1#64 = BitVec.ofNat 64 (l + 1) by
        apply BitVec.eq_of_toNat_eq; simp; try omega,
      show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (l + 1)) = BitVec.ofNat 32 (l + 1) by
        apply BitVec.eq_of_toNat_eq; simp; try omega]
    exact sext_ofNat (by omega)
  rw [ek, x10, slt_ofNat64 (by omega) (by omega)]
  sl_regs z hz
  have z14 : z 14 = BitVec.ofNat 64 (l + 1) := by
    subst hz; simp only [updX]; simp; rw [x14]; apply BitVec.eq_of_toNat_eq; simp; try omega
  by_cases hlt' : l + 1 < L
  · have hd : decide (l + 1 < L) = true := by simp [hlt']
    simp only [hd, ↓reduceIte]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    iapply ji_loop (f := f) (Φ := Φ) (fv := fv) (pl := pl) (j := j) hL hL16 hlt hj (m' + 1) (l + 1) z (by omega) (by omega) (by subst hz; simp [updX, x0]) z14
      (by subst hz; simp [updX, x10]) (by subst hz; simp [updX, x16]) (by subst hz; simp [updX, x8])
      $$ Hc Hp Hb
    iintro %y %hy Hp Hb
    iapply K $$ %y [] Hp Hb
    ipureintro; intro k a b c; rw [hy k a b c]; subst hz; simp [updX, a, b, c]
  · have hd : decide (l + 1 < L) = false := by simp [hlt']
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [List.range'_zero, List.all_nil, ↓reduceIte]
    iapply K $$ %z [] Hp Hb
    ipureintro; intro k a b c; subst hz; simp [updX, a, b, c]))

omit [GDeps] in
set_option maxHeartbeats 8000000 in
/-- The loop of `implies` in `jump_to_pc` (`+0x60`): check the facts `fv` of the locals `l < L`. -/
theorem ji_loop {f : Nat → BitVec 64} {Φ : Byte → IP} {pl j : Addr} {lt : List Nat} {L : Nat} {fv : BitVec 64}
    (hL : L ≤ lt.length) (hL16 : L ≤ 16) (hlt : ∀ v ∈ lt, v < 256) (hj : j.toNat % 8 = 0) :
    ∀ (m l : Nat) (x : Nat → BitVec 64), l + m = L → 0 < m → x 0 = 0 →
      x 14 = BitVec.ofNat 64 l → x 10 = BitVec.ofNat 64 L → x 16 = fv → x 8 = j →
      ⊢ textCode -∗ ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗ bytesAt pl rwPerm (lt.map (BitVec.ofNat 8)) -∗
        (∀ y, ⌜∀ k, k ≠ 13 → k ≠ 14 → k ≠ 15 → y k = x k⌝ -∗
          ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗ bytesAt pl rwPerm (lt.map (BitVec.ofNat 8)) -∗
          WP (AExpr.run ⟨if (List.range' l m).all (jiP fv lt)
            then &jump_to_pc+0x8c#64 else &jump_to_pc+0xc0#64, y, f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&jump_to_pc+0x60#64, x, f⟩) {{ Φ }}
  | 0, _, _, _, hm, _, _, _, _, _ => absurd hm (by omega)
  | m + 1, l, x, hm, _, x0, x14, x10, x16, x8 => by
    iintro #Hc Hp Hb K
    rw [List.range'_succ, List.all_cons]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [x14, x16, fact_eq fv (by omega)]
    have hl : l < lt.length := by omega
    have hlv := hlt _ (List.getElem_mem hl)
    have hfl := fact_lt fv l
    sl_step Hc
    sl_cases h1
    · have hf0 : factOf fv l = 0 := by
        have := congrArg BitVec.toNat h1; simp at this; omega
      have hP : jiP fv lt l = true := by simp [jiP, hf0, AT_UNKNOWN]
      rw [hP, Bool.true_and]
      ji_fin
    · ihave ⟨Hk, Hw⟩ := bytesQ_read _ l pl (by simp; omega) $$ Hb
      sl_step Hc with Hp
      all_goals try (rw [x8]; bv_omega)
      sl_step Hc
      sl_step Hc with Hk
      all_goals try (rw [x14]; bv_omega)
      ihave Hb := Hw $$ Hk
      have hb : BitVec.setWidth 64 ((List.map (BitVec.ofNat 8) lt).getD l 0) = BitVec.ofNat 64 (lt.getD l 0) := by
        rw [getD_map8]; apply BitVec.eq_of_toNat_eq
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; omega
      rw [hb]
      have hf0 : factOf fv l ≠ 0 := by
        intro h; apply h1; rw [h]; rfl
      have hlv' : lt.getD l 0 < 256 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; omega
      have heq : (BitVec.ofNat 64 (lt.getD l 0) = BitVec.ofNat 64 (factOf fv l)) ↔ lt.getD l 0 = factOf fv l := by
        constructor
        · intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at this
          exact this
        · intro h; rw [h]
      sl_step Hc
      by_cases h2 : lt.getD l 0 = factOf fv l
      · have hc : (¬BitVec.ofNat 64 (lt.getD l 0) = BitVec.ofNat 64 (factOf fv l)) = False := by
          simp only [heq, h2, not_true]
        simp only [hc, if_false]
        have hP : jiP fv lt l = true := by simp only [jiP, decide_eq_true_eq]; exact Or.inr h2.symm
        rw [hP, Bool.true_and]
        ji_fin
      · have hc : (¬BitVec.ofNat 64 (lt.getD l 0) = BitVec.ofNat 64 (factOf fv l)) = True := by
          simp only [heq, h2, not_false_eq_true]
        simp only [hc, if_true]
        have hP : jiP fv lt l = false := by
          simp only [jiP, AT_UNKNOWN, decide_eq_false_iff_not, not_or]; exact ⟨hf0, fun h => h2 h.symm⟩
        rw [hP, Bool.false_and]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iapply K $$ %_ [] Hp Hb
        ipureintro; intro k a b c; simp [updX, a, c]


set_option maxHeartbeats 16000000 in
/-- `jump_to_pc` from `+0x28`, with a free entry in the `fix` table at `p`. -/
theorem jtp_mid {e : GEnv} {Φ : Byte → IP} {n : Nat} {y z f : Nat → BitVec 64} {s : JS} {t : Nat}
    {p : Addr} {cap : Nat} {rest : List Byte}
    (hn : 24 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (hl : s.buf.length + 1 < 2 ^ 28)
    (hF : s.fix.length + 1 < 2 ^ 28) (hlt : s.fix.length < cap) (hcap : cap ≤ max 64 (2 * (s.fix.length + 1)))
    (hL : (codeBytes (fixWords s.fix) ++ rest).length = 8 * cap)
    (hclT : Clobbers y z [1, 2, 8, 9, 18, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31])
    (r0 : z 0 = 0) (r2 : z 2 = y 2 - 32#64) (r3 : z 3 = gpAddr) (r8 : z 8 = y 10)
    (r9 : z 9 = BitVec.ofNat 64 t) (r10 : z 10 = p) (r15 : z 15 = BitVec.ofNat 64 s.fix.length) :
    ⊢ textCode -∗ □ rtRo e.pm -∗ □ Φ 1 -∗ □ gRo e -∗ ptsN (y 2 - 32#64) (.own 1) rwPerm 8 (y 18) -∗ ptsN (y 2 - 24#64) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 16#64) (.own 1) rwPerm 8 (y 8) -∗ ptsN (y 2 - 8#64) (.own 1) rwPerm 8 (y 1) -∗
      slots (y 2 - 32#64 - 160#64) 20 -∗ slots (y 2 - 32#64 - BitVec.ofNat 64 (8 * (n - 4))) (n - 4 - 20) -∗
      gRx e s -∗ ptsN (e.j + 32#64) (.own 1) rwPerm 8 p -∗
      ptsN (e.j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.fix.length) -∗
      ptsN (e.j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗
      mblock p (8 * cap) (codeBytes (fixWords s.fix) ++ rest) -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗
        gW e n (y 2) { s with buf := s.buf ++ [encJ 0 ZERO], fix := s.fix ++ [(s.buf.length, t)] } -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jump_to_pc+0xd0#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfi F0 F1 F2 F3 H20 Hs HG Hfp Hnf Hcap Hm K
  have hj0 : e.j = y 10 := hc.r10.symm
  have hj := e.hj
  have hsp0 := hc.sp
  rw [hj0] at hj ⊢
  ihave ⟨%hp, Ha, Hb2, Hk⟩ := fix_open (j := y 10) hlt hcap hF hL $$ [Hcap Hfp Hm]
  · iframe Hcap Hfp Hm
  unfold gRx jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HX, HM, HD, HB, %hTL⟩
  rw [hj0]
  ihave ⟨Hlen, HJk⟩ := jBuf_len (y 10) _ $$ HJ
  icases Ha with ⟨%v1, Ha⟩
  icases Hb2 with ⟨%v2, Hb2⟩
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with Ha
  all_goals try (rfacts; rw [shl3]; done)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with Hb2
  all_goals try (rfacts; rw [shl3]; done)
  sl_steps Hc
  all_goals try bv_omega
  ihave HJ := HJk $$ Hlen
  ihave HFx := Hk $$ %s.buf.length %t [Hnf] [Ha] [Hb2]
  · rw [r15, show BitVec.ofNat 32 (s.fix.length + 1) = BitVec.extractLsb' 0 32 (BitVec.signExtend 64
        (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 s.fix.length + 1#64))) by
        rw [show BitVec.ofNat 32 (s.fix.length + 1) = (BitVec.ofNat 64 s.fix.length + 1#64).setWidth 32 by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
        generalize BitVec.ofNat 64 s.fix.length = L; bv_decide]
    iexact Hnf
  · rw [show BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 s.buf.length)) =
        BitVec.ofNat 32 s.buf.length by generalize BitVec.ofNat 32 s.buf.length = L; bv_decide]
    iexact Ha
  · rw [r9, show BitVec.ofNat 32 t = BitVec.extractLsb' 0 32 (BitVec.ofNat 64 t) by
        apply BitVec.eq_of_toNat_eq; simp; try omega]
    iexact Hb2
  sl_step Hc
  sl_regs y1 hy1
  rcarry hy1
  have r2' : y1 2 = y 2 := by rw [r2]; bv_omega
  have hc1 : GC e y1 := ⟨r0, r3, by rw [r2']; exact hsp0, by rw [r10, hj0]⟩
  have hp := w_put (e := e) (Φ := Φ) (n := n) (y := y1) (f := f)
    (s := { s with fix := s.fix ++ [(s.buf.length, t)] }) hn hn' hc1 hl
  unfold GSpec gP at hp
  iapply hp $$ [] [F0 F1 F2 F3 H20 Hs HFx Hos HS He HA HJ HFl HGd HT HV HX HM HD HB]
  · iframe Hc HR HΦ Hfi
  · rw [r2']
    iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    isplitl [F0 F1 F2 F3]
    · iapply slots4_close (a := y 2); iframe F0 F1 F2 F3
    iapply (gW_split 20 (by omega) (by omega)).2
    rw [show BitVec.ofNat 64 (8 * 20) = 160#64 from rfl]
    iframe H20 Hs
    iapply gR_fix.2
    unfold gRx jCore
    dsimp only
    rw [← hj0]
    iframe HFx Hos HS He HA HJ HFl HGd HT HV HX HM HD HB
    ipureintro; tl_close
  iintro %y2 %⟨hcl, -⟩ HW
  have hcl1 : Clobbers y y1 callerSaved := by rret
  rw [r1]
  iapply K $$ %y2 %(hcl1.trans hcl)
  rw [exec_put, r2', r11, ← encJ_111]
  iexact HW

set_option maxHeartbeats 16000000 in
/-- `jump_to_pc`'s grow path from `+0x70`: the `fix` table is full, grow it to `nc` entries. -/
theorem jtp_grow {e : GEnv} {Φ : Byte → IP} {n : Nat} {y z f : Nat → BitVec 64} {s : JS} {t : Nat}
    {p : Addr} {rest : List Byte} {nc : Nat}
    (hn : 24 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (hl : s.buf.length + 1 < 2 ^ 28)
    (hF : s.fix.length + 1 < 2 ^ 28) (hn1 : s.fix.length < nc) (hn2 : nc ≤ max 64 (2 * (s.fix.length + 1)))
    (hfull : (codeBytes (fixWords s.fix) ++ rest).length = 8 * s.fix.length)
    (hclT : Clobbers y z [1, 2, 8, 9, 18, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31])
    (r0 : z 0 = 0) (r2 : z 2 = y 2 - 32#64) (r3 : z 3 = gpAddr) (r8 : z 8 = y 10)
    (r9 : z 9 = BitVec.ofNat 64 t) (r10 : z 10 = p) (r11 : z 11 = BitVec.ofNat 64 (8 * nc)) :
    ⊢ textCode -∗ □ rtRo e.pm -∗ □ Φ 1 -∗ □ gRo e -∗ ptsN (y 2 - 32#64) (.own 1) rwPerm 8 (y 18) -∗
      ptsN (y 2 - 24#64) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 16#64) (.own 1) rwPerm 8 (y 8) -∗ ptsN (y 2 - 8#64) (.own 1) rwPerm 8 (y 1) -∗
      slots (y 2 - 32#64 - 160#64) 20 -∗ slots (y 2 - 32#64 - BitVec.ofNat 64 (8 * (n - 4))) (n - 4 - 20) -∗
      gRx e s -∗ ptsN (e.j + 32#64) (.own 1) rwPerm 8 p -∗
      ptsN (e.j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.fix.length) -∗
      ptsN (e.j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗
      oldBlk p (codeBytes (fixWords s.fix) ++ rest) -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗
        gW e n (y 2) { s with buf := s.buf ++ [encJ 0 ZERO], fix := s.fix ++ [(s.buf.length, t)] } -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jump_to_pc+0x124#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfi F0 F1 F2 F3 H20 Hs HG Hfp Hnf Hcap Hold K
  have hj0 : e.j = y 10 := hc.r10.symm
  have hj := e.hj
  have hsp0 := hc.sp
  rw [hj0] at hj ⊢
  unfold gRx
  icases HG with ⟨Hos, HS, He, HA, HG⟩
  sl_step Hc
  sl_regs v hv
  rcarry hv
  iapply xrealloc_spec (x := v) (f := f) (os := e.os) (Φ := Φ) (pm := e.pm) r0 r3
    (by rw [r2]; bv_omega) e.hpm $$ Hc HR HΦ [H20] Hos HS He HA [Hold]
  · rw [r2]; iexact H20
  · rw [r10]; iexact Hold
  iintro %y' %hGCy0 Hm HA H20 Hos HS He
  rcarry hGCy0
  have hsz : xmSize (BitVec.ofNat 64 (8 * nc)) = 8 * nc := by
    unfold xmSize
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
    simp; omega
  rw [hsz]
  icases Hm with (⟨%hm, -⟩ | Hm)
  · exfalso; have hm := hm.2; rw [hfull] at hm; omega
  have hL : (codeBytes (fixWords s.fix) ++ (rest ++ List.replicate (8 * nc - 8 * s.fix.length) 0)).length
      = 8 * nc := by
    simp only [List.length_append, List.length_replicate] at hfull ⊢; omega
  rw [hfull, List.append_assoc]
  sl_steps Hc
  all_goals try bv_omega
  rw [sext_ofNat (show s.fix.length < 2 ^ 31 by omega)] at *
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  iapply jtp_mid (y := y) (z := z2) (p := y' 10) (cap := nc) hn hn' hc hl hF hn1 hn2 hL
    (Clobbers.mono hclT (by decide)) r0 r2 r3 r8 r9 (by subst hz2; simp [updX]) r15
    $$ Hc HR HΦ Hfi F0 F1 F2 F3 H20 Hs [Hos HS He HA HG] [Hfp] [Hnf] [Hcap] Hm K
  · unfold gRx; iframe Hos HS He HA HG
  · rw [hj0]; iexact Hfp
  · rw [hj0]; iexact Hnf
  · rw [hj0]; iexact Hcap

set_option maxHeartbeats 16000000 in
/-- `jump_to_pc`'s fix path from `+0xc0`: record a fixup and emit a placeholder jump. -/
theorem jtp_fix {e : GEnv} {Φ : Byte → IP} {n : Nat} {y z f : Nat → BitVec 64} {s : JS} {t : Nat}
    (hn : 24 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (hl : s.buf.length + 1 < 2 ^ 28)
    (hF : s.fix.length + 1 < 2 ^ 28)
    (hclT : Clobbers y z [1, 2, 8, 9, 18, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31])
    (r0 : z 0 = 0) (r2 : z 2 = y 2 - 32#64) (r3 : z 3 = gpAddr) (r8 : z 8 = y 10)
    (r9 : z 9 = BitVec.ofNat 64 t) :
    ⊢ textCode -∗ □ rtRo e.pm -∗ □ Φ 1 -∗ □ gRo e -∗ ptsN (y 2 - 32#64) (.own 1) rwPerm 8 (y 18) -∗
      ptsN (y 2 - 24#64) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 16#64) (.own 1) rwPerm 8 (y 8) -∗ ptsN (y 2 - 8#64) (.own 1) rwPerm 8 (y 1) -∗
      gW e (n - 4) (y 2 - 32#64) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗
        gW e n (y 2) { s with buf := s.buf ++ [encJ 0 ZERO], fix := s.fix ++ [(s.buf.length, t)] } -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jump_to_pc+0xc0#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfi F0 F1 F2 F3 HW K
  ihave ⟨H20, Hs, HG⟩ := (gW_split 20 (by omega) (by omega)).1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 20) = 160#64 from rfl]
  ihave ⟨HFx, HG⟩ := gR_fix.1 $$ HG
  unfold jFix
  icases HFx with ⟨%p, %cap, %rest, %hinv, Hfp, Hnf, Hcap, Hold⟩
  obtain ⟨hle, hcapm, -, hL⟩ := hinv
  have hj0 : e.j = y 10 := hc.r10.symm
  have hj := e.hj
  rw [hj0] at hj ⊢
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  have hcap31 : cap < 2 ^ 31 := by omega
  rw [sext_ofNat (show s.fix.length < 2 ^ 31 by omega), sext_ofNat hcap31] at *
  sl_step Hc
  sl_cases heq
  · have hfc : s.fix.length = cap := by
      have := congrArg BitVec.toNat heq; simp at this; omega
    subst hfc
    sl_step Hc
    sl_cases hz
    · have hz' : s.fix.length ≠ 0 := by
        intro h0; apply hz; rw [h0]; rfl
      sl_step Hc
      sl_steps Hc
      sl_step Hc
      sl_steps Hc
      all_goals try bv_omega
      sl_regs z hz2
      rcarry hz2
      rw [slliw64 (by omega)] at *
      rw [shl3] at r11
      rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (2 * s.fix.length)) = BitVec.ofNat 32 (2 * s.fix.length) by
        apply BitVec.eq_of_toNat_eq; simp; try omega]
      iapply jtp_grow (y := y) (z := z) (t := t) (p := p) (nc := 2 * s.fix.length) hn hn' hc hl hF
        (by omega) (by omega) hL (Clobbers.mono hclT (by decide)) r0 (by rw [r2]; try bv_omega) r3
        (by rw [r8]; try rw [hj0]) r9 r10 r11
        $$ Hc HR HΦ Hfi F0 F1 F2 F3 H20 Hs HG [Hfp] [Hnf] [Hcap] Hold K
      · rw [hj0]; iexact Hfp
      · rw [hj0]; iexact Hnf
      · rw [hj0]; iexact Hcap
    · have hz' : s.fix.length = 0 := by
        have := congrArg BitVec.toNat (Classical.not_not.1 hz); simp at this; omega
      sl_steps Hc
      all_goals try bv_omega
      sl_regs z hz2
      rcarry hz2
      iapply jtp_grow (y := y) (z := z) (t := t) (p := p) (nc := 64) hn hn' hc hl hF
        (by omega) (by omega) hL (Clobbers.mono hclT (by decide)) r0 (by rw [r2]; try bv_omega) r3
        (by rw [r8]; try rw [hj0]) r9 r10 (by rw [r11]; try rfl)
        $$ Hc HR HΦ Hfi F0 F1 F2 F3 H20 Hs HG [Hfp] [Hnf] [Hcap] Hold K
      · rw [hj0]; iexact Hfp
      · rw [hj0]; iexact Hnf
      · rw [hj0]; iexact Hcap
  · have hlt : s.fix.length < cap := by
      have : s.fix.length ≠ cap := fun h => heq (by rw [h])
      omega
    sl_regs z hz
    rcarry hz
    unfold oldBlk
    icases Hold with (%hz0 | Hm)
    · exfalso; obtain ⟨-, h⟩ := hz0; have := congrArg List.length h
      rw [hL] at this; simp at this; omega
    rw [hL]
    iapply jtp_mid (y := y) (z := z) (t := t) (p := p) (cap := cap) hn hn' hc hl hF hlt (by omega) hL
      (Clobbers.mono hclT (by decide)) r0 (by rw [r2]; try bv_omega) r3 (by rw [r8]; try rw [hj0]) r9 r10 r15
      $$ Hc HR HΦ Hfi F0 F1 F2 F3 H20 Hs HG [Hfp] [Hnf] [Hcap] Hm K
    · rw [hj0]; iexact Hfp
    · rw [hj0]; iexact Hnf
    · rw [hj0]; iexact Hcap


set_option hygiene false in
/-- Close everything in `w_jtp` and continue with `jtp_fix` (needs `hnj : ¬ jHead e.i s t`). -/
macro "jtp_tofix" : tactic => `(tactic| (
  sl_regs z hz
  rcarry hz
  ihave HL := HLk $$ Hpl Hlf Hph Hhd
  rw [← hpl0]
  rw [exec_jumpToPc_fix _ _ _ hnj]
  rw [show y 2 + 18446744073709551584#64 = y 2 - 32#64 by bv_omega]
  iapply jtp_fix (y := y) (z := z) (t := t) (by omega) hn' ‹GC e y› hl hF (Clobbers.mono hclT (by decide)) r0
    (by rw [r2]; try bv_omega) r3 (by rw [r8, (‹GC e y›).r10]) r9
    $$ Hc HR HΦ Hfi F0 [F1] [F2] [F3] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HPm HL HD HB] [K]
  · iapply ptsN_mv (by bv_omega) $$ F1
  · iapply ptsN_mv (by bv_omega) $$ F2
  · iapply ptsN_mv (by bv_omega) $$ F3
  · iapply gW_close; unfold gR jCore jMaps
    iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HPm HL HD HB
    ipureintro; exact hTL
  · iintro %y' %hy HW
    iapply K $$ %y' %⟨hy, trivial⟩ HW))

set_option hygiene false in
/-- `w_jtp` from `+0x8c` when `jHead` holds (`hjh`): `put(j, J 0)` and tail call `patch_to`. -/
macro "jtp_back" : tactic => `(tactic| (
  ihave HL := HLk $$ Hpl Hlf Hph Hhd
  rw [← hpl0]
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  have hp1 := w_put (e := e) (Φ := Φ) (n := n - 4) (y := z2) (f := f) (s := s) (by omega) (by omega)
    ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by omega)
  unfold GSpec gP at hp1
  iapply hp1 $$ [] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HPm HL HD HB]
  · iframe Hc HR HΦ Hfi
  · iapply gW_close; rw [r2]; unfold gR jCore jMaps
    iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HPm HL HD HB
    ipureintro; exact hTL
  iintro %y3 %⟨hcl, -⟩ HW
  rcarry hcl
  simp only [exec_put]
  rw [← encJ_111]
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL'⟩
  simp only [List.append_eq] at hTL' ⊢
  ihave ⟨Hlen, HJk⟩ := jBuf_len _ _ $$ HJ
  sl_step Hc with Hlen
  all_goals try (rfacts; bv_omega)
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_regs z5 hz5
  rcarry hz5
  replace r11 : z5 11 = BitVec.ofNat 64 s.buf.length := by
    rw [r11, List.length_append, List.length_singleton, sext_ofNat (by omega)]
    exact sext_pred (by omega)
  replace r12 : z5 12 = BitVec.ofNat 64 (s.head.getD t (-1)).toNat := by
    rw [r12, ofInt_toNat (by omega)]
  sl_step Hc
  have hret : Clobbers y z5 callerSaved := by rret
  have hpt := w_patch (e := e) (Φ := Φ) (n := n) (y := z5) (f := f)
    (s := { s with buf := s.buf ++ [encJ 0 ZERO] }) hn'
    ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ r11 r12
    (by simp) (by omega)
  ihave HJ := HJk $$ Hlen
  rw [exec_jumpToPc, if_pos hjh, exec_jumpBack]
  iapply gspec_tail hret (by rfacts) (by rfacts; bv_omega) hpt
    $$ [] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB F0 F1 F2 F3] K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    isplitl [F0 F1 F2 F3]
    · iapply slots4_close (a := y 2); iframe F0
      isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
      isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
      iapply ptsN_mv (by bv_omega) $$ F3
    iapply gW_close
    unfold gR jCore
    iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
    isplitl [Hs]
    · iapply slots_mv (by bv_omega) $$ Hs
    ipureintro; exact hTL'))

set_option hygiene false in
/-- `w_jtp` from `+0x5c` (`a0 = L`, `nfact e.i = L`): run `implies`, then jump back or fix. -/
macro "jtp_loop" L:term:max hLn:term:max h10:term:max : tactic => `(tactic| (
  sl_step Hc
  sl_regs z hz
  rcarry hz
  ihave ⟨%pq, Hq, Hb, HTk⟩ := jTypes_lt e.j $$ HT
  have hLn : nfact e.i = $L := $hLn
  have hTl := hTL.2.2.1
  iapply ji_loop (f := f) (Φ := Φ) (fv := e.i.lf.getD t 0) (pl := pq) (j := e.j) (L := $L) (lt := s.ltype)
    (by rw [hTl, hfc]; omega) (by omega) hty.2.2.2.2.2.1 hj $L 0 z (by omega) (by omega) r0
    (by rw [r14]; rfl) $h10 (by rw [r16]) (by rw [r8])
    $$ Hc Hq Hb
  iintro %y2 %hy Hq Hb
  ihave HT := HTk $$ Hq Hb
  have hy' : Clobbers z y2 [13, 14, 15] := fun k hk =>
    hy k (fun h => hk (by simp [h])) (fun h => hk (by simp [h])) (fun h => hk (by simp [h]))
  rcarry hy'
  have hI : impliesF s.ltype (nfact e.i) (e.i.lf.getD t 0) =
      (List.range' 0 $L).all (jiP (e.i.lf.getD t 0) s.ltype) := by
    rw [hLn]; unfold impliesF; rw [List.range_eq_range']
  by_cases hok : (List.range' 0 $L).all (jiP (e.i.lf.getD t 0) s.ltype) = true
  · simp only [hok, ↓reduceIte]
    have hjh : jHead e.i s t := ⟨by omega, by rw [hI]; exact hok⟩
    jtp_back
  · simp only [Bool.not_eq_true] at hok
    simp only [hok, Bool.false_eq_true, ↓reduceIte]
    have hnj : ¬ jHead e.i s t := fun h => by
      have := h.2; rw [hI, hok] at this; exact Bool.false_ne_true this
    jtp_tofix))

set_option maxHeartbeats 16000000 in
/-- `jump_to_pc(j, t)`. -/
theorem w_jtp {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {t : Nat}
    (hn : 28 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 t) (ht : t < e.i.fc.len)
    (hl : s.buf.length + 1 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ GSpec e Φ n &jump_to_pc#64 y f s (jumpToPc t) noRes := by
  unfold GSpec
  iintro #HP HW K
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hc1 : GC e z := ⟨by assumption, by assumption, by rfacts; bv_omega, by first | assumption | rfacts⟩
  have hp := w_noteJump (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (t := t) (by omega) hc1
    (by rfacts) ht
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  simp only [exec_pure]
  rcarry hcl
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore jMaps
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, ⟨HPm, HL⟩, HD, HB, %hTL⟩
  obtain ⟨pl, hpl0⟩ : ∃ pl, e.lfp = pl := ⟨_, rfl⟩
  rw [hpl0]
  ihave ⟨%ph, %⟨hpl, hph, hh1, hh2⟩, Hpl, Hlf, Hph, Hhd, HLk⟩ := jLoop_rd e.j e.i s.head t ht $$ HL
  have hj := e.hj
  sl_step Hc with Hph
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hhd
  all_goals try (rfacts; rw [shl2]; done)
  rw [sext_ofInt32 (by omega) (by omega)]
  sl_step Hc
  rw [gjtp_slt_ofInt0 (by omega) (by omega)]
  by_cases hneg : s.head.getD t (-1) < 0
  · have hd : decide (s.head.getD t (-1) < 0) = true := decide_eq_true hneg
    simp only [hd, ↓reduceIte]
    have hnj : ¬ jHead e.i s t := fun h => by have := h.1; omega
    jtp_tofix
  · have hd : decide (s.head.getD t (-1) < 0) = false := decide_eq_false hneg
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    ihave #Hnl := gRo_nl $$ Hfi
    ihave ⟨%hty, HT⟩ := jTypes_inv e.j $$ HT
    have hfp := e.hfp
    have hnl := e.hnl
    have hfc := e.hfc
    sl_step Hc with HX
    all_goals try (rfacts; bv_omega)
    sl_step Hc with Hpl
    all_goals try (rfacts; bv_omega)
    sl_step Hc
    sl_step Hc with Hnl
    all_goals try (rfacts; bv_omega)
    sl_steps Hc
    sl_step Hc with Hlf
    all_goals try (rfacts; rw [shl3]; done)
    rw [sext_ofNat (show e.fi.fc.nlocals < 2 ^ 31 by omega)]
    sl_step Hc
    sl_step Hc
    sl_cases h16
    · have h16' : 16 < e.fi.fc.nlocals := by
        rw [slt_ofNat64 (by omega) (by omega)] at h16; simpa using h16
      sl_step Hc
      sl_step Hc
      sl_step Hc
      have hb : BitVec.slt 0 (BitVec.ofNat 64 e.fi.fc.nlocals) = true := by
        rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, slt_ofNat64 (by omega) (by omega)]; simp; omega
      simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      jtp_loop 16 (by simp only [nfact, NFACT, hfc]; try omega) (by rw [r10]; try rfl)
    · have h16' : e.fi.fc.nlocals ≤ 16 := by
        rw [slt_ofNat64 (by omega) (by omega)] at h16; simpa using h16
      have e10 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 e.fi.fc.nlocals)) =
          BitVec.ofNat 64 e.fi.fc.nlocals := by
        rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 e.fi.fc.nlocals) = BitVec.ofNat 32 e.fi.fc.nlocals by
            apply BitVec.eq_of_toNat_eq; simp; try omega]
        exact sext_ofNat (by omega)
      rw [e10]
      sl_step Hc
      by_cases h0 : e.fi.fc.nlocals = 0
      · have hb : BitVec.slt 0 (BitVec.ofNat 64 e.fi.fc.nlocals) = false := by rw [h0]; rfl
        simp only [hb, Bool.not_false, ↓reduceIte]
        have hjh : jHead e.i s t := ⟨by omega, by simp [impliesF, nfact, hfc, h0]⟩
        jtp_back
      · have hb : BitVec.slt 0 (BitVec.ofNat 64 e.fi.fc.nlocals) = true := by
          rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, slt_ofNat64 (by omega) (by omega)]; simp; omega
        simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        jtp_loop e.fi.fc.nlocals (by simp only [nfact, NFACT, hfc]; omega) (by rw [r10])

omit G in
theorem jtpu_word {rs2 rs1 f3 : Nat} (h2 : rs2 < 32) (h1 : rs1 < 32) (h3 : f3 < 8) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rs2) <<< 20#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 f3) <<< 12#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rs1) <<< 15#5) ||| 1123#64))) =
      encB 8 rs2 rs1 f3 := by
  unfold encB
  rw [ofNat32_of_lt h2, ofNat32_of_lt h1, ofNat32_of_lt (show f3 < 32 by omega)]
  have : BitVec.ofNat 64 rs2 < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have : BitVec.ofNat 64 rs1 < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have : BitVec.ofNat 64 f3 < 8#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 rs2 = A at *
  generalize BitVec.ofNat 64 rs1 = B at *
  generalize BitVec.ofNat 64 f3 = C at *
  bv_decide

set_option maxHeartbeats 16000000 in
/-- `jump_to_pc_unless(j, f3, rs1, rs2, t)`. -/
theorem w_jtpu {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {f3 rs1 rs2 t : Nat}
    (hn : 28 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 f3)
    (h12 : y 12 = BitVec.ofNat 64 rs1) (h13 : y 13 = BitVec.ofNat 64 rs2) (h14 : y 14 = BitVec.ofNat 64 t)
    (hf3 : f3 < 8) (hr1 : rs1 < 32) (hr2 : rs2 < 32) (hl : s.buf.length + 2 < 2 ^ 28)
    (hF : s.fix.length + 1 < 2 ^ 28) (ht : t < e.i.fc.len) :
    ⊢ GSpec e Φ n &jump_to_pc_unless#64 y f s (jumpToPcUnless f3 rs1 rs2 t) noRes := by
  unfold GSpec
  iintro #HP HW K
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hw : (z 11).setWidth 32 = encB 8 rs2 rs1 f3 := by rw [h11]; exact jtpu_word hr2 hr1 hf3
  have hp := w_put (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (by omega) (by omega) hc
    (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rw [exec_put, hw]
  rcarry hcl
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hret : Clobbers y z2 callerSaved := by rret
  rw [show exec (jumpToPcUnless f3 rs1 rs2 t) e.i s =
      exec (jumpToPc t) e.i { s with buf := s.buf ++ [encB 8 rs2 rs1 f3] } by
    simp [jumpToPcUnless, exec_bind]]
  iapply gspec_tail hret r1 (by rfacts; bv_omega)
    (w_jtp (e := e) (Φ := Φ) (n := n) (f := f) (s := { s with buf := s.buf ++ [encB 8 rs2 rs1 f3] })
      (by omega) hn' hc2 r11 ht (by simp; omega) (by simpa using hF)) $$ [] [HW F0 F1 F2 F3] K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    isplitl [F0 F1 F2 F3]
    · iapply slots4_close (a := y 2); iframe F0
      isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
      isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
      iapply ptsN_mv (by bv_omega) $$ F3
    · iapply gW_congr (by bv_omega) rfl $$ HW

end SafeJIT.Jit
