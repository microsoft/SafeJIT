import JuicySteak.Sep.CompStmtC

/-! # `statement_inner`: the block statement -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

/-! ## Ending a scope -/

omit G HG in
theorem cs_decw {k : Nat} (h : k + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (k + 1) + 18446744073709551615#64)) =
      BitVec.ofNat 64 k := by
  have e1 : ∀ v : BitVec 64, 1#64 ≤ v → v < 0x80000000#64 → BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (v + 18446744073709551615#64)) = v - 1#64 := by
    intro v; bv_decide
  rw [e1 _ (by apply BitVec.le_def.2; simp; omega) (by apply BitVec.lt_def.2; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

omit HG in
theorem lcAt_eq {s : Addr} {ls : List Loc} {nl : Nat} : lcAt s ls nl ⊣⊢
    ⌜LocOk ls nl⌝ ∗ locArr s 0 ls ∗ slots (lcE s ls.length) (3 * (1024 - ls.length)) ∗
    ptsN (s + 24656#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ls.length) ∗
    ptsN (s + 24660#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nl) ∗
    (∃ sd : BitVec 32, ptsN (s + 24664#64) (.own 1) rwPerm 4 sd) ∗
    □ ([∗list] l ∈ ls, cstrQ l.p .discard rwPerm l.name) := .rfl

omit HG in
/-- A dropped `Local` entry is three free slots again. -/
theorem entAt_slots (a : Addr) (l : Loc) : entAt a l ⊢ slots a 3 := by
  unfold entAt
  iintro ⟨E0, E1, E2, E3, ⟨%w, E4⟩⟩
  simp only [slots]
  isplitl [E0]; · iexists _; iexact E0
  isplitl [E1 E2]
  · iexists _
    ihave E1 := ptsN_mv (show a + 8#64 = a + 8 by rfl) $$ E1
    ihave E2 := ptsN_mv (show a + 12#64 = a + 8 + 4 by bv_omega) $$ E2
    iapply ptsN_join8 (v := ((BitVec.ofNat 32 l.slot ++ BitVec.ofNat 32 l.name.length).cast (by decide)))
    isplitl [E1]
    · iapply ptsN_cong rfl ?_ $$ E1; bv_decide
    · iapply ptsN_cong rfl ?_ $$ E2; bv_decide
  isplitl [E3 E4]
  · iexists _
    ihave E3 := ptsN_mv (show a + 16#64 = a + 8 + 8 by bv_omega) $$ E3
    ihave E4 := ptsN_mv (show a + 20#64 = a + 8 + 8 + 4 by bv_omega) $$ E4
    iapply ptsN_join8 (v := ((w ++ l.dep).cast (by decide)))
    isplitl [E3]
    · iapply ptsN_cong rfl ?_ $$ E3; bv_decide
    · iapply ptsN_cong rfl ?_ $$ E4; bv_decide
  iempintro

omit HG in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40003618`: `end_scope`'s loop, dropping the locals deeper than `a1`. -/
theorem es_loop {s : Addr} {nl : Nat} {Φ : Byte → IP} (hal : s.toNat % 8 = 0) :
    ∀ (k : Nat) (ls : List Loc) (v g : Nat → BitVec 64),
    ls.length = k + 1 → v 15 = BitVec.ofNat 64 (k + 1) → v 14 = lcE s k + 16#64 →
    v 10 = s + 24576#64 → v 0 = 0 →
    ⊢ □ textCode -∗ lcAt s ls nl -∗
      (∀ w ls', ⌜Clobbers v w callerSaved⌝ -∗ lcAt s ls' nl -∗
        WP (AExpr.run ⟨&statement_inner+0x108#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&statement_inner+0xf8#64, v, g⟩) {{ Φ }}
  | k, ls, v, g, hl, h15, h14, h10, h0 => by
    obtain ⟨ls0, l, rfl⟩ : ∃ ls0 l, ls = ls0 ++ [l] := by
      have h : ls ≠ [] := by rintro rfl; simp at hl
      exact ⟨ls.dropLast, ls.getLast h, (List.dropLast_concat_getLast h).symm⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have hl0 : ls0.length = k := by omega
    iintro #Hc Hl K
    ihave ⟨%hok, HA, HF, Hnn, Hns, Hsd, #Hnm⟩ := lcAt_eq.1 $$ Hl
    obtain ⟨hlen, hnl, hls⟩ := hok
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    ihave ⟨HA, HE⟩ := (locArr_snoc s l ls0 0).1 $$ HA
    rw [Nat.zero_add, hl0]
    unfold entAt
    ihave ⟨E0, E1, E2, E3, E4⟩ := HE
    sl_step Hc with E3
    all_goals try (rw [h14]; done)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [h15, cs_decw (by omega)]
    sl_cases hb
    · sl_step Hc with Hnn
      all_goals try (rw [h10]; bv_omega)
      all_goals try bv_omega
      sl_step Hc
      sl_step Hc
      sl_regs u hu
      have hcu : Clobbers v u callerSaved := by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
      have hLo : LocOk ls0 nl := ⟨by omega, hnl, fun l' hl' => hls l' (by simp [hl'])⟩
      ihave HS := entAt_slots _ l $$ [E0 E1 E2 E3 E4]
      · unfold entAt; iframe
      ihave HF := (slots_split (a := lcE s k) (b := lcE s (k + 1)) 3 (3 * (1024 - (k + 1)))
        (lcE_succ s _ (by omega))).2 $$ [HS HF]
      · iframe HS
        rw [List.length_append, List.length_singleton, hl0]; iexact HF
      ihave #Hnm' : [∗list] l' ∈ ls0, cstrQ l'.p .discard rwPerm l'.name $$ [Hnm]
      · ihave ⟨H, -⟩ := BigSepL.bigSepL_snoc.1 $$ Hnm; iexact H
      ihave Hl : lcAt s ls0 nl $$ [HA HF Hnn Hns Hsd]
      · iapply lcAt_eq.2
        isplitr; · ipureintro; exact hLo
        iframe HA
        rw [hl0]
        isplitl [HF]
        · iapply slots_mvk rfl (by omega) $$ HF
        isplitl [Hnn]
        · iapply ptsN_cong (by first | rfl | (rw [h10]; bv_omega)) ?_ $$ Hnn
          rw [cs_lo32]
        iframe
        imodintro; iexact Hnm'
      rcases k with _ | k
      · sl_cases hz
        · iapply K $$ %u %ls0 %hcu Hl
        · exact absurd rfl hz
      sl_cases hz
      · exact absurd hz (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)
      iapply es_loop hal k ls0 u g hl0 (by rw [← hu]; sl_simp) (by rw [← hu]; sl_simp; rw [h14, lcE_succ s _ (by omega)]; try bv_omega)
        (by rw [← hu]; sl_simp; exact h10) (by rw [← hu]; sl_simp; try exact h0) $$ Hc Hl
      iintro %w %ls' %hc Hl
      iapply K $$ %w %ls' %(hcu.trans hc) Hl
    sl_regs u hu
    have hcu : Clobbers v u callerSaved := by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    iapply K $$ %u %(ls0 ++ [l]) %hcu
    iapply lcAt_eq.2
    isplitr; · ipureintro; exact ⟨by simp; omega, hnl, hls⟩
    isplitl [HA E0 E1 E2 E3 E4]
    · iapply (locArr_snoc s l ls0 0).2; iframe HA; rw [Nat.zero_add, hl0]; unfold entAt; iframe
    simp only [List.length_append, List.length_cons, List.length_nil]
    iframe
    imodintro; iexact Hnm

/-! ## The block's frame -/

/-- The registers inside a block: `s2`, `s3` saved. -/
def SRk (x v : Nat → BitVec 64) : Prop :=
  Clobbers x v (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) ∧ v 2 = x 2 - 416 ∧ v 8 = x 10

omit G HG in
theorem SRk.cs {x v w : Nat → BitVec 64} (h : SRk x v) (hc : Clobbers v w callerSaved) : SRk x w :=
  ⟨h.1.trans (hc.mono fun j hj => by simp [hj]), (hc 2 (by decide)).trans h.2.1,
    (hc 8 (by decide)).trans h.2.2⟩

/-- `stB` with `s2`, `s3` saved. -/
abbrev stBk (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (B : List (Nat × Nat)) (L : List Lp) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(stLo x n tb ∗ slots (x 2 - 416) 47 ∗ sv (x 2 - 40) (x 19) ∗ sv (x 2 - 32) (x 18) ∗
    sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1) ∗ rtWorld ∗ globalsInv ∗
    cpVarsF fa ∗ nestAt (x 10) n ∗ tlAt s tb ∗ cxX (x 10) ∗ stK x f Φ fa src bs s e B L n tb)

omit HG in
theorem stk_join {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 47 ∗ (∃ a, sv (x 2 - 40) a) ∗ (∃ a, sv (x 2 - 32) a) ⊢ slots (x 2 - 416) 49 := by
  iintro ⟨H, A, B⟩
  iapply (slots_split (a := x 2 - 416) (b := x 2 - 40) 47 2 (by bv_omega)).2
  iframe H
  simp only [slots]
  rw [show x 2 - 40 + 8 = x 2 - 32 by bv_omega]
  iframe

omit HG in
theorem stk_split {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 49 ⊢ slots (x 2 - 416) 47 ∗ (∃ a, sv (x 2 - 40) a) ∗ (∃ a, sv (x 2 - 32) a) := by
  iintro H
  ihave ⟨H, H2⟩ := (slots_split (a := x 2 - 416) (b := x 2 - 40) 47 2 (by bv_omega)).1 $$ H
  iframe H
  simp only [slots]
  rw [show x 2 - 40 + 8 = x 2 - 32 by bv_omega]
  ihave ⟨A, B, -⟩ := H2
  iframe

omit HG in
theorem stk_err {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 47 ⊢ slots (x 2 - 416) 39 ∗ slots (x 2 - 104) 7 ∗ slots (x 2 - 48) 1 := by
  iintro H
  ihave ⟨H, H8⟩ := (slots_split (a := x 2 - 416) (b := x 2 - 104) 39 8 (by bv_omega)).1 $$ H
  iframe H
  iapply (slots_split (a := x 2 - 104) (b := x 2 - 48) 7 1 (by bv_omega)).1 $$ H8

omit G HG in
theorem lcE_pre (s : Addr) (n : Nat) (h : n ≤ 1024) :
    s + ((BitVec.ofNat 64 (n + 1) <<< 1#6 + BitVec.ofNat 64 (n + 1)) <<< 3#6 + 72#64) = lcE s n + 16#64 := by
  simp only [lcE, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- The current token's kind, text pointer and length words. -/
theorem pSt_tk {c src : Addr} {bs : List Byte} {s : Addr} {e : Em} {ls : List Loc} :
    pSt c src bs s e ls ⊢ ∃ (k l : BitVec 32) (off : Nat), ⌜off ≤ bs.length⌝ ∗
      ptsN (c + 32#64) (.own 1) rwPerm 4 k ∗
      ptsN (c + 32#64 + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 off) ∗
      ptsN (c + 32#64 + 16#64) (.own 1) rwPerm 4 l ∗
      (ptsN (c + 32#64) (.own 1) rwPerm 4 k -∗
        ptsN (c + 32#64 + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 off) -∗
        ptsN (c + 32#64 + 16#64) (.own 1) rwPerm 4 l -∗ pSt c src bs s e ls) := by
  iintro HP
  ihave ⟨HT, HR⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, HX⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  iexists _, _, t1.off
  isplitr; · ipureintro; omega
  isplitl [K0a]; · iexact K0a
  isplitl [K1]; · iexact K1
  isplitl [K2a]; · iexact K2a
  iintro A B C
  iapply pSt_eq.2; isplitr [HR]
  · iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL HX
    iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
    ihave K0 := ptsN_join8 _ _ $$ [A K0b]; · iframe
    ihave K2 := ptsN_join8 _ _ $$ [C K2b]; · iframe
    iframe
  · iexact HR

section blk
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40003628`: restore `s2`, `s3` and return. -/
theorem st_3628 {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {L' : List Lp}
    (R : SRk x v) (hF : FKeep f g) (hok : StE e e' B L L') :
    ⊢ □ textCode -∗ stBk x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x108#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #Hc ⟨Hlo, H47, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  sl_step Hc with S18
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S19
  all_goals try (rw [h2]; bv_omega)
  sl_regs w hw
  have R' : SR x w := by
    refine ⟨?_, by rw [← hw]; sl_simp; exact h2, by rw [← hw]; sl_simp; exact h8⟩
    have hA : Clobbers x w (19 :: 18 :: 1 :: 2 :: 8 :: 9 :: callerSaved) := by
      have hR' : Clobbers x v (19 :: 18 :: 1 :: 2 :: 8 :: 9 :: callerSaved) :=
        hR.mono fun j hj => by
          simp only [List.mem_cons] at hj ⊢
          rcases hj with h | h | h | h | h | h | h <;> simp [h]
      rw [← hw]; eclobu hR'
    refine clob_fix (clob_fix hA ?_) ?_ <;> rw [← hw] <;> sl_simp
  ihave H49 := stk_join (x := x) (by omega) $$ [H47 S19 S18]
  · iframe H47; iframe
  iapply st_ret hE hn R' hF hok $$ Hc [Hlo H49 S9 S8 S1 HW HG HV HN HTl HX K] HP HLp
  unfold stB; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `400035d4`: after the closing brace: `end_scope`. -/
theorem st_35d4 {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {L' : List Lp}
    (R : SRk x v) (hF : FKeep f g) (hok : StE e e' B L L') :
    ⊢ □ textCode -∗ stBk x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0xb4#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  iintro #Hc HB HP HLp
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%hlk, HA, HF', Hnn, Hns, ⟨%sd, Hsd⟩, #Hnm⟩ := lcAt_eq.1 $$ Hlc
  have hlen := hlk.1
  sl_step Hc with Hfs
  all_goals try (rw [h8]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hsd
  all_goals try bv_omega
  sl_step Hc with Hnn
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with Hsd
  all_goals try bv_omega
  rw [cs_sext_ofNat (by omega)]
  ihave Hlc := lcAt_eq.2 $$ [HA HF' Hnn Hns Hsd]
  · isplitr; · ipureintro; exact hlk
    iframe HA HF' Hnn Hns
    isplitl [Hsd]; · iexists _; iexact Hsd
    iexact Hnm
  sl_step Hc
  sl_cases hb
  · sl_regs w hw
    have Rw : SRk x w := ⟨by rw [← hw]; eclobu hR, by rw [← hw]; sl_simp; exact h2,
      by rw [← hw]; sl_simp; exact h8⟩
    iapply st_3628 hE hn (ls' := ls') Rw hF hok $$ Hc HB [HT Hfs HE Hcs Hlc] HLp
    iapply pSt_eq.2; simp only [psRest]; iframe
  have hne : ls'.length ≠ 0 := by
    intro h; rw [h] at hb; exact hb (by decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have Rw : SRk x w := ⟨by rw [← hw]; eclobu hR, by rw [← hw]; sl_simp; exact h2,
    by rw [← hw]; sl_simp; exact h8⟩
  obtain ⟨k, hk⟩ : ∃ k, ls'.length = k + 1 := ⟨ls'.length - 1, by omega⟩
  iapply es_loop (Φ := Φ) hals k ls' w g hk (by rw [← hw]; sl_simp; rw [hk])
    (by rw [← hw]; sl_simp; rw [hk, lcE_pre s k (by omega)])
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp; try exact hv0) $$ Hc Hlc
  iintro %w' %ls'' %hc Hlc
  iapply st_3628 hE hn (ls' := ls'') (Rw.cs hc) hF hok $$ Hc HB [HT Hfs HE Hcs Hlc] HLp
  iapply pSt_eq.2; simp only [psRest]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `400035c4`: `expect(c, "}")`. -/
theorem st_35c4 {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {L' : List Lp}
    (R : SRk x v) (hF : FKeep f g) (hok : StE e e' B L L') :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stBk x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0xa4#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  iintro #HC #HΦ #Hb ⟨Hlo, H47, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HRs⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SRk x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  iapply st_exp hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 812 (cMsg "}") rbrace_img (by omega) (by decide) (by decide)
    (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0xb4#64 by rw [← hy]; sl_simp]
  iapply st_35d4 hE hn (fa := fa) (Ry.cs hc) (hF.trans hg) hok $$ Hc
    [Hlo H47 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HRs] HLp
  · unfold stBk; iframe
  · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `4000357c`: end of input (an error) or another statement. -/
theorem st_357c {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {L' : List Lp}
    (R : SRk x v) (hF : FKeep f g) (hok : StE e e' B L L') :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stBk x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗
      (∀ w, ⌜Clobbers v w callerSaved⌝ -∗ stBk x f Φ fa src bs s e B L n tb -∗
        pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗ WP (AExpr.run ⟨&statement_inner+0x60#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&statement_inner+0x5c#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb HB HP HLp K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_cases hz
  · iapply st_35c4 hE hn R hF hok $$ HC HΦ Hb HB HP HLp
  · iapply K $$ %v %(fun _ _ => rfl) HB HP HLp

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `400035b0`: is the token `}`? -/
theorem st_35b0 {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {L' : List Lp}
    (R : SRk x v) (hF : FKeep f g) (hok : StE e e' B L L') :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stBk x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗
      (∀ w, ⌜Clobbers v w callerSaved⌝ -∗ stBk x f Φ fa src bs s e B L n tb -∗
        pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗ WP (AExpr.run ⟨&statement_inner+0x60#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&statement_inner+0x90#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  iintro #HC #HΦ #Hb HB HP HLp K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%k, %l, %off, %hoff, Kk, Kp, Kl, W⟩ := pSt_tk $$ HP
  sl_step Hc with Kl
  all_goals try (rw [h8]; try bv_omega)
  sl_step Hc
  sl_cases h1
  · sl_regs w hw
    ihave HP := W $$ Kk Kp Kl
    iapply K $$ %w %(by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)) HB HP HLp
  sl_step Hc with Kp
  all_goals try (rw [h8]; try bv_omega)
  all_goals try bv_omega
  ihave ⟨%h0b, HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) off src (by simp; omega) $$ HS
  sl_step Hc with Hj
  all_goals try bv_omega
  sl_step Hc
  sl_cases h2
  · sl_regs w hw
    ihave HP := W $$ Kk Kp Kl
    iapply K $$ %w %(by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)) HB HP HLp
  sl_regs w hw
  ihave HP := W $$ Kk Kp Kl
  iapply st_35c4 hE hn (v := w) (R.cs (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)))
    hF hok $$ HC HΦ Hb HB HP HLp

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003580`: the block's loop (the Löb hypothesis): one more statement. -/
theorem st_blk (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      ∀ (v g : Nat → BitVec 64) (e' : Em) (ls' : List Loc) (L' : List Lp),
      ⌜SRk x v ∧ v 18 = 1000#64 ∧ FKeep f g ∧ StE e e' B L L'⌝ -∗
      stBk x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x60#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HS #HC #HΦ #Hb
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  iloeb as IH
  iintro %v %g %e' %ls' %L' %⟨R, h18, hF, hok⟩
    ⟨Hlo, H47, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  sl_step Hc with HN
  all_goals try (rw [h8]; done)
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [h8]; done)
  sl_step Hc
  sl_cases hb
  · have hn' : n = 1000 := by
      apply Classical.byContradiction; intro hc
      rw [h18, nest_slt (by omega)] at hb; exact absurd hb (by decide)
    ihave ⟨H39, H7, H1⟩ := stk_err (x := x) (by omega) $$ H47
    ihave ⟨⟨%a, A⟩, -⟩ := (show slots (x 2 - 48) 1 ⊢ iprop((∃ w : BitVec (8 * 8),
      ptsN (x 2 - 48) (.own 1) rwPerm 8 w) ∗ emp) from .rfl) $$ H1
    sl_step Hc with A
    all_goals try (rw [h2]; bv_omega)
    sl_regs w hw
    iapply st_err hE hn (y := w) &statement_inner+0x3c8#64 372 (cMsg "nesting too deep") (Or.inl ⟨rfl, rfl, rfl⟩)
      (by rw [← hw]; sl_simp; exact h2) (by rw [← hw]; sl_simp; try exact hv0)
      (by rw [← hw]; sl_simp; rw [hR 3 (by decide)]; exact hgp) $$ HC HΦ HV Hlo HW H7
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; rw [h18] at hb; exact hb (by decide)
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SRk x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact h8
  have y18 : y 18 = 1000#64 := by rw [← hy]; sl_simp; exact h18
  have hI' : e'.Inv (B ++ chOpn L' e'.sp) := by rw [hok.2.1]; exact hok.2.2.1
  have hC' : ChCt e' L' := hC.ext hok.1 hok.2.1 hok.2.2.2
  iapply st_sti hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp) hn1 y10
    hI' hC' $$ HS HC HΦ Hb Hlo HW HG HV HP [HN] HTl HLp HX [H47 S19 S18 S9 S8 S1 K]
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  iintro %w %g' %e2 %ls2 %L2 %⟨hc, hg, hok2⟩ Hlo HW HG HV HP HN HTl HLp HX
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x78#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have w18 : w 18 = 1000#64 := by rw [hc 18 (by decide)]; exact y18
  sl_step Hc with HN
  all_goals try (rw [Rw.2.2]; done)
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [Rw.2.2]; done)
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  ihave ⟨%k, %l, %off, %hoff, Kk, Kp, Kl, W⟩ := pSt_tk $$ HP
  sl_step Hc with Kk
  all_goals try (rw [Rw.2.2]; try bv_omega)
  sl_step Hc
  sl_step Hc
  have hok' := hok.trans hok2
  have hF' := hF.trans hg
  sl_cases ht
  · sl_regs z hz
    have hcz : Clobbers w z callerSaved := by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers w w callerSaved)
    have Rz := Rw.cs hcz
    have z18 : z 18 = 1000#64 := by rw [hcz 18 (by decide)]; exact w18
    ihave HP := W $$ Kk Kp Kl
    iapply st_357c hE hn Rz hF' hok' $$ HC HΦ Hb [Hlo H47 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] HP HLp
    · unfold stBk; iframe
    iintro %u %hu HB HP HLp
    iapply IH $$ %u %g' %e2 %ls2 %L2 %⟨Rz.cs hu, by rw [hu 18 (by decide)]; exact z18, hF', hok'⟩ HB HP HLp
  · sl_regs z hz
    have hcz : Clobbers w z callerSaved := by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers w w callerSaved)
    have Rz := Rw.cs hcz
    have z18 : z 18 = 1000#64 := by rw [hcz 18 (by decide)]; exact w18
    ihave HP := W $$ Kk Kp Kl
    iapply st_35b0 hE hn Rz hF' hok' $$ HC HΦ Hb [Hlo H47 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] HP HLp
    · unfold stBk; iframe
    iintro %u %hu HB HP HLp
    iapply IH $$ %u %g' %e2 %ls2 %L2 %⟨Rz.cs hu, by rw [hu 18 (by decide)]; exact z18, hF', hok'⟩ HB HP HLp

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003544`: the block statement after `{`. -/
theorem st_3544 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR x v) (hF : FKeep f g)
    (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x24#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  obtain ⟨hR, h2, h8⟩ := R
  have hRk : Clobbers x v (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) :=
    hR.mono fun j hj => by
      simp only [List.mem_cons] at hj ⊢
      rcases hj with h | h | h | h | h <;> simp [h]
  have hv18 : v 18 = x 18 := hR 18 (by decide)
  have hv19 : v 19 = x 19 := hR 19 (by decide)
  iintro #HS #HC #HΦ #Hb ⟨Hlo, H49, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨H47, ⟨%a, A⟩, ⟨%b, Bq⟩⟩ := stk_split (x := x) (by omega) $$ H49
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%hlk, HA, HF', Hnn, Hns, ⟨%sd, Hsd⟩, #Hnm⟩ := lcAt_eq.1 $$ Hlc
  sl_step Hc with Hfs
  all_goals try (rw [h8]; done)
  sl_step Hc
  sl_step Hc with Bq
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc with Hsd
  all_goals try bv_omega
  sl_step Hc with A
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hsd
  all_goals try bv_omega
  ihave Hlc := lcAt_eq.2 $$ [HA HF' Hnn Hns Hsd]
  · isplitr; · ipureintro; exact hlk
    iframe HA HF' Hnn Hns
    isplitl [Hsd]; · iexists _; iexact Hsd
    iexact Hnm
  ihave HP := pSt_eq.2 $$ [HT Hfs HE Hcs Hlc]
  · simp only [psRest]; iframe
  ihave ⟨%k, %l, %off, %hoff, Kk, Kp, Kl, W⟩ := pSt_tk $$ HP
  sl_step Hc with Kk
  all_goals try (rw [h8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [hv18, hv19]
  sl_cases ht
  · sl_regs w hw
    have hcw : Clobbers x w (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) := by rw [← hw]; eclobu hRk
    have Rw : SRk x w := ⟨hcw, by rw [← hw]; sl_simp; exact h2, by rw [← hw]; sl_simp; exact h8⟩
    have w18 : w 18 = 1000#64 := by rw [← hw]; sl_simp; rw [hR 0 (by decide), hx0]; rfl
    ihave HP := W $$ Kk Kp Kl
    iapply st_35b0 hE hn Rw hF (StE.refl hI) $$ HC HΦ Hb [Hlo H47 A Bq S9 S8 S1 HW HG HV HN HTl HX K] HP HLp
    · unfold stBk; iframe
    iintro %u %hu HB HP HLp
    iapply st_blk hE hn hC $$ HS HC HΦ Hb %u %g %e %ls %L
      %⟨Rw.cs hu, by rw [hu 18 (by decide)]; exact w18, hF, StE.refl hI⟩ HB HP HLp
  · sl_regs w hw
    have hcw : Clobbers x w (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) := by rw [← hw]; eclobu hRk
    have Rw : SRk x w := ⟨hcw, by rw [← hw]; sl_simp; exact h2, by rw [← hw]; sl_simp; exact h8⟩
    have w18 : w 18 = 1000#64 := by rw [← hw]; sl_simp; rw [hR 0 (by decide), hx0]; rfl
    ihave HP := W $$ Kk Kp Kl
    iapply st_357c hE hn Rw hF (StE.refl hI) $$ HC HΦ Hb [Hlo H47 A Bq S9 S8 S1 HW HG HV HN HTl HX K] HP HLp
    · unfold stBk; iframe
    iintro %u %hu HB HP HLp
    iapply st_blk hE hn hC $$ HS HC HΦ Hb %u %g %e %ls %L
      %⟨Rw.cs hu, by rw [hu 18 (by decide)]; exact w18, hF, StE.refl hI⟩ HB HP HLp

end blk

end JuicySteak.Sep
