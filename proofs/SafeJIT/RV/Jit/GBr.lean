import SafeJIT.RV.Jit.GHelp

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
    ptsN e.j (.own 1) rwPerm 8 e.fp ∗ jMaps e.j e.i e.lfp e.nfp s.pcMap s.head ∗ jDE e.j s.deoptExit s.epilogue ∗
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

end SafeJIT.Jit
