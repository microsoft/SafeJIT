import SafeJIT.Jit.GHelp

/-! # Branch emitters: `deopt_if` and `jump_to_pc` -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

/-- Read `len` of `struct J`. -/
theorem jBuf_len (j : Addr) (ws : List W) :
    jBuf j ws ⊢ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ws.length) ∗
      (ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ws.length) -∗ jBuf j ws) := by
  unfold jBuf
  iintro ⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩
  iframe Hlen
  iintro Hlen
  iexists b; iexists cap; iexists rest
  isplitr; · ipureintro; exact hinv
  iframe Hbp Hlen Hcap Hold

omit G in
theorem guards_take {vs : List W} {gs : List Nat} {g : Nat}
    (h : vs.take (gs ++ [g]).length = (gs ++ [g]).map (BitVec.ofNat 32)) :
    vs.take gs.length = gs.map (BitVec.ofNat 32) := by
  have := congrArg (List.take gs.length) h
  simp only [List.take_take, List.length_append, List.length_singleton, List.map_append] at this
  rw [Nat.min_eq_left (by omega), List.take_left' (by simp)] at this
  exact this

/-- Reserve the next guard slot (whatever it holds) after bumping `nguards`. -/
theorem jGuards_bump {j : Addr} {gs : List Nat} {tot : Nat} {vs : List W} (hn : gs.length < 64)
    (hvs : vs.length = 64) (htk : vs.take gs.length = gs.map (BitVec.ofNat 32)) :
    bytesAt (j + 56#64) rwPerm (codeBytes vs) ∗
      ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (gs.length + 1)) ∗
      ptsN (j + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 tot) ⊢
    jGuards j (gs ++ [(vs[gs.length]'(by omega)).toNat]) tot := by
  iintro ⟨Hgs, Hng, Htot⟩
  unfold jGuards
  iexists vs
  isplitr
  · ipureintro
    refine ⟨by simp; omega, hvs, ?_⟩
    rw [List.length_append, List.length_singleton, List.take_add_one, htk,
      List.getElem?_eq_getElem (by omega)]
    simp
  rw [show (gs ++ [(vs[gs.length]'(by omega)).toNat]).length = gs.length + 1 by simp]
  iframe Hgs Hng Htot

/-- Fill the last guard slot and bump `nguards_total`. -/
theorem jGuards_set {j : Addr} {gs : List Nat} {g tot : Nat} :
    jGuards j (gs ++ [g]) tot ⊢
      (∃ v, ptsN (j + 56#64 + BitVec.ofNat 64 (4 * gs.length)) (.own 1) rwPerm 4 v) ∗
      ptsN (j + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 tot) ∗
      (∀ g' : Nat, ∀ tot' : Nat, ptsN (j + 56#64 + BitVec.ofNat 64 (4 * gs.length)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g') -∗
        ptsN (j + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 tot') -∗ jGuards j (gs ++ [g']) tot') := by
  unfold jGuards
  iintro ⟨%vs, %hv, Hgs, Hng, Htot⟩
  obtain ⟨hg, hvs, htk⟩ := hv
  have hn : gs.length < 64 := by simp at hg; omega
  ihave ⟨Hg, Hk⟩ := code_upd vs [] (j + 56#64) gs.length (by omega) $$ [Hgs]
  · rw [List.append_nil]; iexact Hgs
  isplitl [Hg]; · iexists _; iexact Hg
  iframe Htot
  iintro %g' %tot' Hg Htot
  ihave H := Hk $$ Hg
  rw [List.append_nil]
  iexists vs.set gs.length (BitVec.ofNat 32 g')
  isplitr
  · ipureintro
    refine ⟨by simpa using hg, by simp [hvs], ?_⟩
    rw [List.length_append, List.length_singleton, take_set_succ _ _ _ (by omega), guards_take htk]
    simp
  rw [show (gs ++ [g']).length = (gs ++ [g]).length by simp]
  iframe H Hng Htot

set_option maxHeartbeats 16000000 in
/-- `deopt_if(j, f3, rs1, rs2)`. -/
theorem w_deopt {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {f3 rs1 rs2 : Nat}
    (hn : 28 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 f3)
    (h12 : y 12 = BitVec.ofNat 64 rs1) (h13 : y 13 = BitVec.ofNat 64 rs2) (hf3 : f3 < 8) (hr1 : rs1 < 32)
    (hr2 : rs2 < 32) (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ GSpec e Φ n &deopt_if#64 y f s (deoptIf f3 rs1 rs2) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  rw [exec_deoptIf']
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  unfold jGuards
  icases HGd with ⟨%vs, %hv, Hgs, Hng, Htot⟩
  obtain ⟨hg64, hvs, htk⟩ := hv
  have hj0 : e.j = y 10 := hc.r10.symm
  have hj := e.hj
  rw [hj0] at hj ⊢
  rinit y
  have hsp0 := hc.sp
  have r0 : y 0 = 0 := hc.r0
  sl_steps Hc
  all_goals try bv_omega
  rw [sext_ofNat (show s.guards.length < 2 ^ 31 by omega)] at *
  sl_step Hc
  sl_cases hfull
  · have h64 : s.guards.length = 64 := by
      have := congrArg BitVec.toNat hfull; simp at this; omega
    unfold jFailed
    sl_steps Hc
    all_goals try bv_omega
    sl_regs z hz
    rcarry hz
    sl_step Hc
    rw [r1]
    iapply K $$ %z %⟨by rret, trivial⟩
    unfold deoptRes
    rw [if_pos h64]
    iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    isplitl [F0 F1 F2 F3]
    · iapply slots4_close (a := y 2); iframe F0
      isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
      isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
      iapply ptsN_mv (by bv_omega) $$ F3
    ihave HFl : jFailed (y 10) true $$ [HFl]
    · unfold jFailed; simp only [if_pos]; iexact HFl
    ihave HGd : jGuards (y 10) s.guards s.nguardsTotal $$ [Hgs Hng Htot]
    · unfold jGuards; iexists vs
      isplitr; · ipureintro; exact ⟨hg64, hvs, htk⟩
      iframe Hgs Hng Htot
    iapply gW_close
    unfold gR jCore
    dsimp only
    rw [← hj0]
    iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
    isplitl [Hs]
    · iapply slots_mv (by bv_omega) $$ Hs
    ipureintro; tl_close
  · have hn64 : s.guards.length < 64 := by
      have : s.guards.length ≠ 64 := fun e => hfull (by rw [e])
      omega
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z hz
    rcarry hz
    ihave HGd := jGuards_bump (j := y 10) (gs := s.guards) (tot := s.nguardsTotal) hn64 hvs htk $$ [Hgs Hng Htot]
    · iframe Hgs Htot
      rw [show BitVec.ofNat 32 (s.guards.length + 1) = BitVec.extractLsb' 0 32 (BitVec.signExtend 64
          (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 s.guards.length + 1#64))) by
          rw [show BitVec.ofNat 32 (s.guards.length + 1) = (BitVec.ofNat 64 s.guards.length + 1#64).setWidth 32 by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
          generalize BitVec.ofNat 64 s.guards.length = L; bv_decide]
      iexact Hng
    have hw : (z 11).setWidth 32 = encB 0 rs2 rs1 f3 := by rw [h11]; exact deopt_word hr2 hr1 hf3
    let g := (vs[s.guards.length]'(by omega)).toNat
    have hp := w_put (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f)
      (s := { s with guards := s.guards ++ [g] }) (by omega) (by omega) hc hl
    unfold GSpec gP at hp
    iapply hp $$ [] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
    · iframe Hc HR HΦ Hfi
    · iapply gW_close; unfold gR jCore; rw [r2, ← hj0]
      dsimp only
      iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
      isplitl [Hs]
      · iapply slots_mv (by bv_omega) $$ Hs
      ipureintro; tl_close
    iintro %y1 %⟨hcl, -⟩ HW
    rw [exec_put, hw]
    rcarry hcl
    try dsimp only
    ihave ⟨Hs, HG⟩ := gW_open $$ HW
    unfold gR jCore
    icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
    rw [hj0]
    ihave ⟨Hlen, HJk⟩ := jBuf_len (y 10) _ $$ HJ
    ihave ⟨⟨%v0, Hg⟩, Htot, HGk⟩ := jGuards_set $$ HGd
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc with Hg
    all_goals try (rfacts; rw [show ∀ a : BitVec 64, a <<< 2#6 = a * 4 from fun a => by bv_decide]; bv_omega)
    sl_steps Hc
    all_goals try bv_omega
    sl_regs z2 hz2
    rcarry hz2
    sl_step Hc
    rw [r1]
    iapply K $$ %z2 %⟨by rret, trivial⟩
    unfold deoptRes
    rw [if_neg (by omega)]
    ihave HJ := HJk $$ [Hlen]
    · simp only [List.length_append, List.length_singleton]; iexact Hlen
    ihave HGd := HGk $$ %s.buf.length %(s.nguardsTotal + 1) [Hg] [Htot]
    · rfacts
      simp only [List.length_append, List.length_singleton]
      rw [show BitVec.ofNat 32 s.buf.length = BitVec.extractLsb' 0 32 (BitVec.signExtend 64
          (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 (s.buf.length + 1)) +
            18446744073709551615#64))) by
          rw [show BitVec.ofNat 32 (s.buf.length + 1) = BitVec.ofNat 32 s.buf.length + 1 by
            apply BitVec.eq_of_toNat_eq; simp]
          generalize BitVec.ofNat 32 s.buf.length = L; bv_decide]
      iexact Hg
    · rfacts
      rw [show BitVec.ofNat 32 (s.nguardsTotal + 1) = BitVec.extractLsb' 0 32 (BitVec.signExtend 64
          (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 s.nguardsTotal) + 1#64))) by
          rw [show BitVec.ofNat 32 (s.nguardsTotal + 1) = BitVec.ofNat 32 s.nguardsTotal + 1 by
            apply BitVec.eq_of_toNat_eq; simp]
          generalize BitVec.ofNat 32 s.nguardsTotal = T; bv_decide]
      iexact Htot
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
    rw [← hj0]
    iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
    isplitl [Hs]
    · iapply slots_mv (by bv_omega) $$ Hs
    ipureintro; tl_close

/-- `gR` without the `fix` table. -/
def gRx (e : GEnv) (s : JS) : IP :=
  iprop(osIs e.os ∗ stdStreams e.os ∗ errno ∗ allocInv ∗ jCore e.j s ∗
    ptsN e.j (.own 1) rwPerm 8 e.fp ∗ jPcMap e.j s.pcMap ∗ jDE e.j s.deoptExit s.epilogue ∗
    bytesQ e.fbp (.own 1) rwPerm e.i.fb ∗ ⌜TL e.i s⌝)

theorem gR_fix {e : GEnv} {s : JS} : gR e s ⊣⊢ jFix e.j s.fix ∗ gRx e s := by
  unfold gR gRx
  constructor
  · iintro ⟨Hos, HS, He, HA, HJ, HF, HX, HM, HD, HB, %h⟩
    iframe Hos HS He HA HJ HF HX HM HD HB; ipureintro; exact h
  · iintro ⟨HF, Hos, HS, He, HA, HJ, HX, HM, HD, HB, %h⟩
    iframe Hos HS He HA HJ HF HX HM HD HB; ipureintro; exact h

omit G in
theorem encJ_111 : encJ 0 ZERO = (111#64 : BitVec 64).setWidth 32 := by decide

set_option maxHeartbeats 16000000 in
/-- `jump_to_pc` from `+0x28`, with a free entry in the `fix` table at `p`. -/
theorem jtp_mid {e : GEnv} {Φ : Byte → IP} {n : Nat} {y z f : Nat → BitVec 64} {s : JS} {t : Nat}
    {p : Addr} {cap : Nat} {rest : List Byte} {w0 : BitVec 64}
    (hn : 24 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (hl : s.buf.length + 1 < 2 ^ 28)
    (hF : s.fix.length + 1 < 2 ^ 28) (hlt : s.fix.length < cap) (hcap : cap ≤ max 64 (2 * (s.fix.length + 1)))
    (hL : (codeBytes (fixWords s.fix) ++ rest).length = 8 * cap)
    (hclT : Clobbers y z [1, 2, 8, 9, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31])
    (r0 : z 0 = 0) (r2 : z 2 = y 2 - 32#64) (r3 : z 3 = gpAddr) (r8 : z 8 = y 10)
    (r9 : z 9 = BitVec.ofNat 64 t) (r10 : z 10 = p) (r15 : z 15 = BitVec.ofNat 64 s.fix.length) :
    ⊢ textCode -∗ □ rtRo e.pm -∗ □ Φ 1 -∗ □ gRo e -∗ ptsN (y 2 - 32#64) (.own 1) rwPerm 8 w0 -∗ ptsN (y 2 - 24#64) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 16#64) (.own 1) rwPerm 8 (y 8) -∗ ptsN (y 2 - 8#64) (.own 1) rwPerm 8 (y 1) -∗
      slots (y 2 - 32#64 - 160#64) 20 -∗ slots (y 2 - 32#64 - BitVec.ofNat 64 (8 * (n - 4))) (n - 4 - 20) -∗
      gRx e s -∗ ptsN (e.j + 32#64) (.own 1) rwPerm 8 p -∗
      ptsN (e.j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.fix.length) -∗
      ptsN (e.j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗
      mblock p (8 * cap) (codeBytes (fixWords s.fix) ++ rest) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ noRes (exec (jumpToPc t) e.i s).1 (y' 10)⌝ -∗
        gW e n (y 2) (exec (jumpToPc t) e.i s).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jump_to_pc+0x28#64, z, f⟩) {{ Φ }} := by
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
  iapply K $$ %y2 %⟨hcl1.trans hcl, trivial⟩
  rw [exec_put, exec_jumpToPc, r2', r11, ← encJ_111]
  iexact HW

set_option maxHeartbeats 16000000 in
/-- `jump_to_pc`'s grow path from `+0x70`: the `fix` table is full, grow it to `nc` entries. -/
theorem jtp_grow {e : GEnv} {Φ : Byte → IP} {n : Nat} {y z f : Nat → BitVec 64} {s : JS} {t : Nat}
    {p : Addr} {rest : List Byte} {w0 : BitVec 64} {nc : Nat}
    (hn : 24 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (hl : s.buf.length + 1 < 2 ^ 28)
    (hF : s.fix.length + 1 < 2 ^ 28) (hn1 : s.fix.length < nc) (hn2 : nc ≤ max 64 (2 * (s.fix.length + 1)))
    (hfull : (codeBytes (fixWords s.fix) ++ rest).length = 8 * s.fix.length)
    (hclT : Clobbers y z [1, 2, 8, 9, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31])
    (r0 : z 0 = 0) (r2 : z 2 = y 2 - 32#64) (r3 : z 3 = gpAddr) (r8 : z 8 = y 10)
    (r9 : z 9 = BitVec.ofNat 64 t) (r10 : z 10 = p) (r11 : z 11 = BitVec.ofNat 64 (8 * nc)) :
    ⊢ textCode -∗ □ rtRo e.pm -∗ □ Φ 1 -∗ □ gRo e -∗ ptsN (y 2 - 32#64) (.own 1) rwPerm 8 w0 -∗
      ptsN (y 2 - 24#64) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 16#64) (.own 1) rwPerm 8 (y 8) -∗ ptsN (y 2 - 8#64) (.own 1) rwPerm 8 (y 1) -∗
      slots (y 2 - 32#64 - 160#64) 20 -∗ slots (y 2 - 32#64 - BitVec.ofNat 64 (8 * (n - 4))) (n - 4 - 20) -∗
      gRx e s -∗ ptsN (e.j + 32#64) (.own 1) rwPerm 8 p -∗
      ptsN (e.j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.fix.length) -∗
      ptsN (e.j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nc) -∗
      oldBlk p (codeBytes (fixWords s.fix) ++ rest) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ noRes (exec (jumpToPc t) e.i s).1 (y' 10)⌝ -∗
        gW e n (y 2) (exec (jumpToPc t) e.i s).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jump_to_pc+0x70#64, z, f⟩) {{ Φ }} := by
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
  iintro %y' %hcy Hm HA H20 Hos HS He
  rcarry hcy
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
/-- `jump_to_pc(j, t)`. -/
theorem w_jtp {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {t : Nat}
    (hn : 24 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 t)
    (hl : s.buf.length + 1 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ GSpec e Φ n &jump_to_pc#64 y f s (jumpToPc t) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  ihave ⟨H20, Hs, HG⟩ := (gW_split 20 (by omega) (by omega)).1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 20) = 160#64 from rfl]
  ihave ⟨HFx, HG⟩ := gR_fix.1 $$ HG
  unfold jFix
  icases HFx with ⟨%p, %cap, %rest, %hinv, Hfp, Hnf, Hcap, Hold⟩
  obtain ⟨hle, hcapm, -, hL⟩ := hinv
  have hj0 : e.j = y 10 := hc.r10.symm
  have hj := e.hj
  rw [hj0] at hj ⊢
  rinit y
  have hsp0 := hc.sp
  have r0 : y 0 = 0 := hc.r0
  have r3 : y 3 = gpAddr := hc.r3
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
      rw [shl3] at h11
      rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (2 * s.fix.length)) = BitVec.ofNat 32 (2 * s.fix.length) by
        apply BitVec.eq_of_toNat_eq; simp; try omega]
      iapply jtp_grow (y := y) (z := z) (t := t) (p := p) (nc := 2 * s.fix.length) hn hn' hc hl hF
        (by omega) (by omega) hL (Clobbers.mono hclT (by decide)) r0 (by rw [r2]; bv_omega) r3
        (by rw [r8, hj0]) r9 r10 h11
        $$ Hc HR HΦ Hfi F0 [F1] [F2] [F3] H20 Hs HG [Hfp] [Hnf] [Hcap] Hold K
      · iapply ptsN_mv (by bv_omega) $$ F1
      · iapply ptsN_mv (by bv_omega) $$ F2
      · iapply ptsN_mv (by bv_omega) $$ F3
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
        (by omega) (by omega) hL (Clobbers.mono hclT (by decide)) r0 (by rw [r2]; bv_omega) r3
        (by rw [r8, hj0]) r9 r10 (by rw [h11]; try rfl)
        $$ Hc HR HΦ Hfi F0 [F1] [F2] [F3] H20 Hs HG [Hfp] [Hnf] [Hcap] Hold K
      · iapply ptsN_mv (by bv_omega) $$ F1
      · iapply ptsN_mv (by bv_omega) $$ F2
      · iapply ptsN_mv (by bv_omega) $$ F3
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
      (Clobbers.mono hclT (by decide)) r0 (by rw [r2]; bv_omega) r3 (by rw [r8, hj0]) r9 r10 r15
      $$ Hc HR HΦ Hfi F0 [F1] [F2] [F3] H20 Hs HG [Hfp] [Hnf] [Hcap] Hm K
    · iapply ptsN_mv (by bv_omega) $$ F1
    · iapply ptsN_mv (by bv_omega) $$ F2
    · iapply ptsN_mv (by bv_omega) $$ F3
    · rw [hj0]; iexact Hfp
    · rw [hj0]; iexact Hnf
    · rw [hj0]; iexact Hcap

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

/-- A tail call to a generator with the same stack and callee-saved registers. -/
theorem gspec_tail {α} {e : GEnv} {Φ : Byte → IP} {n : Nat} {a : Addr} {y z f : Nat → BitVec 64} {s : JS}
    {m : JM α} {r : α → BitVec 64 → Prop} (hcl : Clobbers y z callerSaved) (h1 : z 1 = y 1) (h2 : z 2 = y 2)
    (H : ⊢ GSpec e Φ n a z f s m r) :
    ⊢ gP e Φ -∗ gW e n (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ r (exec m e.i s).1 (y' 10)⌝ -∗ gW e n (y 2) (exec m e.i s).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨a, z, f⟩) {{ Φ }} := by
  iintro #HP HW K
  unfold GSpec at H
  rw [← h1, ← h2]
  iapply H $$ HP HW
  iintro %y' %⟨hc, hr⟩ HW
  iapply K $$ %y' %⟨hcl.trans hc, hr⟩ HW

set_option maxHeartbeats 16000000 in
/-- `jump_to_pc_unless(j, f3, rs1, rs2, t)`. -/
theorem w_jtpu {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {f3 rs1 rs2 t : Nat}
    (hn : 28 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 f3)
    (h12 : y 12 = BitVec.ofNat 64 rs1) (h13 : y 13 = BitVec.ofNat 64 rs2) (h14 : y 14 = BitVec.ofNat 64 t)
    (hf3 : f3 < 8) (hr1 : rs1 < 32) (hr2 : rs2 < 32) (hl : s.buf.length + 2 < 2 ^ 28)
    (hF : s.fix.length + 1 < 2 ^ 28) :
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
      (by omega) hn' hc2 r11 (by simp; omega) (by simpa using hF)) $$ [] [HW F0 F1 F2 F3] K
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
