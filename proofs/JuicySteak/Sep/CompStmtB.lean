import JuicySteak.Sep.CompStmtA

/-! # `statement_inner`: pure lemmas and the saved-register state -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

omit G HG in
/-- `emitPop_inv`, with the length bound taken from the result. -/
theorem Em.emitPop_inv' {e : Em} {opn : List (Nat × Nat)} (hI : e.Inv opn) (hps : e.PopSafe)
    (hsp : 1 ≤ e.sp) (hL : e.emitPop.len ≤ 65535) :
    e.emitPop.Inv opn ∧ e.Ext e.emitPop ∧ e.emitPop.sp = e.sp - 1 := by
  by_cases h : e.len + 1 ≤ 65535
  · exact e.emitPop_inv hI hps hsp h
  rcases Classical.em e.P1 with h1 | h1
  · unfold emitPop; rw [if_pos h1]
    obtain ⟨l, hl, h3, hb, hset, htn, hdup, hinc⟩ := h1
    rw [hl, Int.toNat_natCast]
    exact e.peep1_inv hI hps hl h3 hb hset htn hdup hinc
  rcases Classical.em e.P2 with h2 | h2
  · unfold emitPop; rw [if_neg h1, if_pos h2]
    obtain ⟨p, hp, hl, hdup, hb, hset⟩ := h2
    rw [hp, Int.toNat_natCast]
    exact e.peep2_inv hI hp hl hdup hb hset
  exfalso
  unfold emitPop at hL; rw [if_neg h1, if_neg h2] at hL
  simp [emitIns_eq, len] at hL; simp [len] at h; omega

open Classical in
omit G HG in
theorem emitPop_nl (e : Em) : e.emitPop.nlocals = e.nlocals := by
  unfold emitPop; split
  · rfl
  split
  · rfl
  exact emitIns_nl _ _ _ _ _

omit G HG in
theorem StE.refl {e : Em} {B : List (Nat × Nat)} {L : List Lp} (hI : e.Inv (B ++ chOpn L e.sp)) :
    StE e e B L L := ⟨Ext.refl e, rfl, hI, rfl⟩

omit G HG in
theorem StE.trans {e e' e'' : Em} {B : List (Nat × Nat)} {L L' L'' : List Lp}
    (h1 : StE e e' B L L') (h2 : StE e' e'' B L' L'') : StE e e'' B L L'' :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, by rw [← h1.2.1]; exact h2.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

omit G HG in
theorem StE.of_expr {e e' : Em} {B : List (Nat × Nat)} {L : List Lp}
    (h : ExprOk e e' (B ++ chOpn L e.sp) 0) : StE e e' B L L :=
  ⟨h.1, h.2.2.1, h.2.1, rfl⟩

omit G HG in
theorem StE.pop {e e1 : Em} {B : List (Nat × Nat)} {L : List Lp}
    (h : ExprOk e e1 (B ++ chOpn L e.sp) 1) (hL : e1.emitPop.len ≤ 65535) :
    StE e e1.emitPop B L L := by
  obtain ⟨X, I, hs, -, P⟩ := h
  have hps := P.of_sp (by omega)
  obtain ⟨I', X', hs'⟩ := Em.emitPop_inv' I hps (by omega) hL
  exact ⟨X.trans X', by omega, I', rfl⟩

/-! ## The state with `s2`–`s4` saved -/

/-- The registers once `s2`, `s3`, `s4` are saved. -/
def SR3 (x v : Nat → BitVec 64) : Prop :=
  Clobbers x v (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved) ∧ v 2 = x 2 - 416 ∧ v 8 = x 10

omit G HG in
theorem SR3.cs {x v w : Nat → BitVec 64} (h : SR3 x v) (hc : Clobbers v w callerSaved) : SR3 x w :=
  ⟨h.1.trans (hc.mono fun j hj => by simp [hj]), (hc 2 (by decide)).trans h.2.1,
    (hc 8 (by decide)).trans h.2.2⟩

/-- `stB` with `s2`–`s4` saved. -/
abbrev stB3 (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (B : List (Nat × Nat)) (L : List Lp) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(stLo x n tb ∗ slots (x 2 - 416) 46 ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗
    sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗
    sv (x 2 - 8) (x 1) ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗ nestAt (x 10) n ∗ tlAt s tb ∗
    cxX (x 10) ∗ stK x f Φ fa src bs s e B L n tb)

omit HG in
theorem st3_join {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 46 ∗ (∃ a, sv (x 2 - 48) a) ∗ (∃ a, sv (x 2 - 40) a) ∗
      (∃ a, sv (x 2 - 32) a) ⊢ slots (x 2 - 416) 49 := by
  iintro ⟨H, A, B, C⟩
  iapply (slots_split (a := x 2 - 416) (b := x 2 - 48) 46 3 (by bv_omega)).2
  iframe H
  simp only [slots]
  rw [show x 2 - 48 + 8 = x 2 - 40 by bv_omega, show x 2 - 40 + 8 = x 2 - 32 by bv_omega]
  iframe

omit HG in
theorem st3_split {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 49 ⊢ slots (x 2 - 416) 46 ∗ (∃ a, sv (x 2 - 48) a) ∗
      (∃ a, sv (x 2 - 40) a) ∗ (∃ a, sv (x 2 - 32) a) := by
  iintro H
  ihave ⟨H, H3⟩ := (slots_split (a := x 2 - 416) (b := x 2 - 48) 46 3 (by bv_omega)).1 $$ H
  iframe H
  simp only [slots]
  rw [show x 2 - 48 + 8 = x 2 - 40 by bv_omega, show x 2 - 40 + 8 = x 2 - 32 by bv_omega]
  ihave ⟨A, B, C, -⟩ := H3
  iframe

omit HG in
theorem st46_err {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 46 ⊢ slots (x 2 - 416) 39 ∗ slots (x 2 - 104) 7 :=
  (slots_split (a := x 2 - 416) (b := x 2 - 104) 39 7 (by bv_omega)).1

section st3
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `4000378c`: restore `s2`–`s4` and tail-call `accept(c, ";")`. -/
theorem st_378c {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {L' : List Lp}
    (R : SR3 x v) (h9 : v 9 = (0x40010000#64 : Addr)) (hF : FKeep f g) (hok : StE e e' B L L') :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x26c#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with S18
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S19
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S20
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have R' : SR x w := by
    refine ⟨?_, by rw [← hw]; sl_simp; exact h2, by rw [← hw]; sl_simp; exact h8⟩
    have hA : Clobbers x w (20 :: 19 :: 18 :: 1 :: 2 :: 8 :: 9 :: callerSaved) := by
      have hR' : Clobbers x v (20 :: 19 :: 18 :: 1 :: 2 :: 8 :: 9 :: callerSaved) :=
        hR.mono fun j hj => by
          simp only [List.mem_cons] at hj ⊢
          rcases hj with h | h | h | h | h | h | h | h <;> simp [h]
      rw [← hw]; eclobu hR'
    refine clob_fix (clob_fix (clob_fix hA ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
  ihave H49 := st3_join (x := x) (by omega) $$ [H46 S20 S19 S18]
  · iframe H46; iframe
  iapply st_tail hE hn (v := w) R' (by rw [← hw]; sl_simp; exact h8)
    (by rw [← hw]; sl_simp; rw [h9]; rfl) hF hok $$ HC HΦ Hb
    [Hlo H49 S9 S8 S1 HW HG HV HN HTl HX K] HP HLp
  unfold stB; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `400038e8`, `40004030`, `40004138`: spill `s5`–`s11` and call `syntax_error`. -/
theorem st_err {y g : Nat → BitVec 64} (pc : BitVec 64) (j : Nat) (str : List Byte)
    (hc : (pc = &statement_inner+0x3c8#64 ∧ j = 372 ∧ str = cMsg "nesting too deep") ∨
      (pc = &statement_inner+0xb10#64 ∧ j = 916 ∧ str = cMsg "break outside loop") ∨
      (pc = &statement_inner+0xc18#64 ∧ j = 956 ∧ str = cMsg "continue outside loop"))
    (hy2 : y 2 = x 2 - 416) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ stLo x n tb -∗ rtWorld -∗ slots (x 2 - 104) 7 -∗
      WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW H7
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  simp only [slots]
  ihave ⟨⟨%a0, A0⟩, ⟨%a1, A1⟩, ⟨%a2, A2⟩, ⟨%a3, A3⟩, ⟨%a4, A4⟩, ⟨%a5, A5⟩, ⟨%a6, A6⟩, -⟩ := H7
  ihave ⟨-, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 180 (by omega) hsl).1 $$ Hlo
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    sl_step Hc
    sl_step Hc
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    sl_regs w hw
  · iapply syntax_error_lit (x := w) (pm := pm) (fa := fa) (fn := fn) 496 _
      (by rw [← hw]; sl_simp; try exact hy0) (by rw [← hw]; sl_simp; exact hy3)
      (by rw [← hw]; sl_simp; rw [hy2]; bv_omega) (by rw [← hw]; sl_simp; rw [hy2]; bv_omega)
      (by rw [← hw]; sl_simp; try rfl) nest_img (by unfold postTextLen; omega) (by decide) (by decide) (by decide)
      $$ HC HV [Hs] HW HΦ
    rw [← hw]; sl_simp; rw [hy2]; iexact Hs
  · iapply syntax_error_lit (x := w) (pm := pm) (fa := fa) (fn := fn) 1048 _
      (by rw [← hw]; sl_simp; try exact hy0) (by rw [← hw]; sl_simp; exact hy3)
      (by rw [← hw]; sl_simp; rw [hy2]; bv_omega) (by rw [← hw]; sl_simp; rw [hy2]; bv_omega)
      (by rw [← hw]; sl_simp; try rfl) brout_img (by unfold postTextLen; omega) (by decide) (by decide) (by decide)
      $$ HC HV [Hs] HW HΦ
    rw [← hw]; sl_simp; rw [hy2]; iexact Hs
  · iapply syntax_error_lit (x := w) (pm := pm) (fa := fa) (fn := fn) 1088 _
      (by rw [← hw]; sl_simp; try exact hy0) (by rw [← hw]; sl_simp; exact hy3)
      (by rw [← hw]; sl_simp; rw [hy2]; bv_omega) (by rw [← hw]; sl_simp; rw [hy2]; bv_omega)
      (by rw [← hw]; sl_simp; try rfl) coout_img (by unfold postTextLen; omega) (by decide) (by decide) (by decide)
      $$ HC HV [Hs] HW HΦ
    rw [← hw]; sl_simp; rw [hy2]; iexact Hs

end st3

omit HG in
theorem lpChain_nil (p : Addr) : lpChain p [] ⊣⊢ ⌜p = 0⌝ := .rfl

omit HG in
theorem lpChain_cons (p : Addr) (l : Lp) (L : List Lp) : lpChain p (l :: L) ⊣⊢
    ⌜p = l.a ∧ p ≠ 0 ∧ p.toNat % 8 = 0 ∧ (l.ct.isSome → l.co = [])⌝ ∗
      ∃ nx : Addr, ptsN p (.own 1) rwPerm 8 nx ∗ ptsN (p + 8#64) (.own 1) rwPerm 4 (ctBv l.ct) ∗
        (∃ w : BitVec 32, ptsN (p + 12#64) (.own 1) rwPerm 4 w) ∗ plAt (p + 16#64) (pl32 l.br) ∗
        plAt (p + 32#64) (pl32 l.co) ∗ lpChain nx L := .rfl

omit HG in
theorem lpAt_eq (s : Addr) (L : List Lp) : lpAt s L ⊣⊢
    ∃ h : Addr, ptsN (s + 24672#64) (.own 1) rwPerm 8 h ∗ lpChain h L := .rfl

omit G HG in
theorem pl32_snoc (l : List Nat) (k : Nat) (hk : k < 2 ^ 32) :
    pl32 l ++ [(BitVec.ofNat 64 k).setWidth 32] = pl32 (l ++ [k]) := by
  simp only [pl32, List.map_append, List.map_cons, List.map_nil]
  congr 2; apply BitVec.eq_of_toNat_eq; simp; try omega

omit G HG in
theorem ofNat_nslt {t : Nat} (h : t < 2 ^ 31) : ¬ (BitVec.ofNat 64 t).slt 0#64 = true := by
  rw [BitVec.slt_eq_decide]; simp only [decide_eq_true_eq, BitVec.toInt_zero]
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

omit G HG in
theorem jb_eq (e : Em) (t : Nat) : (e.jumpBack t).len = e.len + 3 ∧ (e.jumpBack t).sp = e.sp ∧
    (e.jumpBack t).nconsts = e.nconsts ∧ (e.jumpBack t).nlocals = e.nlocals := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Em.jumpBack, Em.emitIns_eq, Em.len, Em.u16b]

omit G HG in
@[simp] theorem jb_ni (e : Em) (t : Nat) : (e.jumpBack t).nics = e.nics := by
  simp [Em.jumpBack, Em.emitIns_eq]

section ap
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {n : Nat} {tb : BitVec 8}
  (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
  {y g : Nat → BitVec 64} (hy2 : y 2 = x 2 - 416) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
include hE hn hy2 hy0 hy3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `add_patch(&l->x, &l->n, &l->cap, at)`. -/
theorem st_ap {a : Addr} {ps : List (BitVec 32)} (h10 : y 10 = a) (hal' : a.toNat % 8 = 0)
    (h11 : y 11 = a + 8#64) (h12 : y 12 = a + 12#64) (hps : ps.length < 2 ^ 28) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ stLo x n tb -∗ rtWorld -∗ plAt a ps -∗
      (∀ w, ⌜Clobbers y w callerSaved⌝ -∗ stLo x n tb -∗ rtWorld -∗
        plAt a (ps ++ [(y 13).setWidth 32]) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&add_patch#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ Hlo HW HP K
  ihave #HR := cCtx_rt $$ HC
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 24 (by omega) hsl).1 $$ Hlo
  iapply add_patch_spec y g Φ hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [h10]; exact hal') (by rw [h11, h10]) (by rw [h12, h10]) hps $$ HR HΦ [Hs] HW [HP] [K Hlo]
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 24) = x 2 - 416 - 192 by rfl]; iexact Hs
  · rw [h10]; iexact HP
  iintro %w %hc Hs HW HP
  iapply K $$ %w %hc [Hlo Hs] HW [HP]
  · iapply (st_carve (x := x) (n := n) (tb := tb) 24 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 24) = x 2 - 416 - 192 by rfl, ← hy2]; iexact Hs
  · rw [← h10]; iexact HP

end ap

section br
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40004160`: an expression statement `parse_prec(c, 1); emit_pop(c);`. -/
theorem st_dflt {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v) (h9 : v 9 = (0x40010000#64 : Addr))
    (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0xc40#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  iintro #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  iapply st_pp hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) hI (by rw [← hy]; sl_simp <;> first | rfl | (unfold undefV; rfl) | decide)
    $$ HC HΦ Hb Hlo HW HG HV HP HN
  iintro %w %g' %e2 %⟨hc, hg, hok⟩ Hlo HW HG HV HP HN
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0xc4c#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have Ru : SR3 x u := ⟨by rw [← hu]; eclobu Rw.1, by rw [← hu]; sl_simp; exact Rw.2.1,
    by rw [← hu]; sl_simp; exact Rw.2.2⟩
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  iapply st_pop hE hn (y := u) Ru.2.1 (Ru.1 0 (by decide) ▸ hx0) (Ru.1 3 (by decide) ▸ hgp)
    (by rw [← hu]; sl_simp; exact Rw.2.2) hok.2.1 (by rw [hok.2.2.1]; omega)
    $$ HC HΦ Hlo HW HV Hfs HE
  iintro %w' %hc' Hlo HW HV Hfs HE
  rw [show u 1 &&& 18446744073709551614#64 = &statement_inner+0xc54#64 by rw [← hu]; sl_simp]
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  sl_step Hc
  sl_regs w2 hw2
  have Rw2 : SR3 x w2 := by rw [← hw2]; exact Ru.cs hc'
  have h9' : w2 9 = (0x40010000#64 : Addr) := by
    rw [← hw2, hc' 9 (by decide), ← hu]; sl_simp; rw [hc 9 (by decide), ← hy]; sl_simp; exact h9
  iapply st_378c hE hn (v := w2) Rw2 h9' (hF.trans hg) (StE.pop hok hok'.1) $$ HC HΦ Hb
    [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT Hfs HE Hcs Hlc] HLp
  · unfold stB3; iframe
  · iapply pSt_eq.2; simp only [psRest, emitPop_nc, emitPop_nl, emitPop_ni]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003778`: `emit_op_effect(c, OP_RETURN, 1, 0)`, then the common exit. -/
theorem st_3778 {v g : Nat → BitVec 64} {e1 : Em} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40010000#64 : Addr)) (hF : FKeep f g) (hok : ExprOk e e1 (B ++ chOpn L e.sp) 1) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e1 ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x258#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  iintro #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  iapply st_eoe hE hn (y := y) (e1 := e1) (op := 37) (po := 1) (pu := 0) Ry.2.1
    (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp) (by rw [← hy]; sl_simp; exact h8)
    (by rw [← hy]; sl_simp <;> first | rfl | (unfold undefV; rfl) | decide) (by rw [← hy]; sl_simp <;> first | rfl | (unfold undefV; rfl) | decide)
    (by rw [← hy]; sl_simp <;> first | rfl | (unfold undefV; rfl) | decide)
    (by decide) (by rw [hok.2.2.1]; omega) (by decide) $$ HC HΦ Hlo HW HV Hfs HE
  iintro %w %hc Hlo HW HV Hfs HE
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x26c#64 by rw [← hy]; sl_simp]
  ihave ⟨%hb, HE⟩ := emAt_ok $$ HE
  have ok2 := ins_ok hok (op := 37) (po := 1) (pu := 0) (args := []) (by decide) (by decide) rfl
    (by decide) (Nat.le_refl _) hb.2 hb.1 (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  have ok3 : ExprOk e (e1.emitOpEffect 37 1 0) (B ++ chOpn L e.sp) 0 := ok2
  have h9' : w 9 = (0x40010000#64 : Addr) := by
    rw [hc 9 (by decide), ← hy]; sl_simp; exact h9
  iapply st_378c hE hn (v := w) (Ry.cs hc) h9' hF (StE.of_expr ok3) $$ HC HΦ Hb
    [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT Hfs HE Hcs Hlc] HLp
  · unfold stB3; iframe
  · iapply pSt_eq.2; simp only [psRest, eoe_nc, eoe_nl, eoe_ni]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003930`: `return;`: `emit_const(c, undefined)`, then `OP_RETURN`. -/
theorem st_3930 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40010000#64 : Addr)) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x410#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  iintro #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, ⟨%cs, %hcs, Hcs⟩, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%hcl, Hcs⟩ := csAt_len $$ Hcs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  iapply st_ec hE hn (y := y) (e1 := e) (cs := cs) (val := undefV) Ry.2.1
    (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp) (by rw [← hy]; sl_simp; exact h8)
    (by rw [← hy]; sl_simp <;> first | rfl | (unfold undefV; rfl) | decide) $$ HC HΦ [] HV Hlo HW Hfs HE Hcs
  · unfold valOk; iright; ileft; ipureintro; unfold IsSpecial ptrMask undefV; constructor <;> decide
  iintro %w %hc Hlo HW HV Hfs Hcs HE
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x424#64 by rw [← hy]; sl_simp]
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have ok := const_ok (e0 := e) (e := e) (val := undefV)
    ⟨Em.Ext.refl _, hI, by simp, rfl, Em.PS.refl _⟩ hcs hcl hbd.2 hbd.1
  sl_step Hc
  sl_regs u hu
  have Ru : SR3 x u := by rw [← hu]; exact Ry.cs hc
  have h9' : u 9 = (0x40010000#64 : Addr) := by
    rw [← hu, hc 9 (by decide), ← hy]; sl_simp; exact h9
  iapply st_3778 hE hn (v := u) Ru h9' hF ok $$ HC HΦ Hb
    [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT Hfs HE Hcs Hlc] HLp
  · unfold stB3; iframe
  iapply pSt_eq.2; iframe HT
  simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
  · rw [emitIns_ni]; iexists (addC cs undefV); iframe Hcs; ipureintro; rw [emitIns_nc]
  rw [emitIns_nl]; iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `4000374c`: `return e;`: the inlined `parse_prec(c, 1)`, then `OP_RETURN`. -/
theorem st_374c {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40010000#64 : Addr)) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x22c#64, v, g⟩) {{ Φ }} := by
  have PI := ppi_spec (G := G) (HG := HG)
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  unfold PPI at PI
  ihave #HPI := PI
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with HN
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_cases hb
  · have hn' : n = 1000 := by
      apply Classical.byContradiction; intro hc
      rw [nest_slt (by omega)] at hb; exact absurd hb (by decide)
    sl_regs w hw
    ihave ⟨-, H7⟩ := st46_err (x := x) (by omega) $$ H46
    iapply st_err hE hn (y := w) &statement_inner+0x3c8#64 372 (cMsg "nesting too deep") (Or.inl ⟨rfl, rfl, rfl⟩)
      (by rw [← hw]; sl_simp; exact h2) (by rw [← hw]; sl_simp)
      (by rw [← hw]; sl_simp; rw [hR 3 (by decide)]; exact hgp) $$ HC HΦ HV Hlo HW H7
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; exact hb (by decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact h8
  have hW := ppW_succ (n := n) (by omega)
  have hS := stW_succ n tb hn1
  have hEy : pEnv y src bs s (ppW (n + 1)) :=
    ⟨Ry.1 0 (by decide) ▸ hx0, Ry.1 3 (by decide) ▸ hgp, by rw [Ry.2.1]; bv_omega,
      by rw [Ry.2.1]; bv_omega, by rw [y10]; exact hal, hals, hbs, hsrc1, hsrc2⟩
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) (ppW (n + 1)) (by omega) hsl).1 $$ Hlo
  iapply HPI $$ %y %g %Φ %pm %fa %fn %src %bs %s %e %(B ++ chOpn L e.sp) %ls %(n + 1) %1
    %⟨hEy, by rw [← hy]; sl_simp <;> first | rfl | decide, by omega, by omega, hI⟩ HC HΦ Hb [Hs] HW HG HV [HP] [HN]
    [Hlo H46 S20 S19 S18 S9 S8 S1 HTl HX K HLp]
  · rw [Ry.2.1]; iexact Hs
  · rw [y10]; iexact HP
  · rw [y10]; simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  simp only [ppiK]
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x24c#64 by rw [← hy]; sl_simp, y10, Ry.2.1]
  iintro %x' %f' %e' %⟨hx', hf', hok⟩ Hs HW HG HV HP HN
  have Rx := Ry.cs hx'
  sl_step Hc with HN
  all_goals try (rw [Rx.2.2]; done)
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [Rx.2.2]; done)
  sl_regs z hz
  have Rz : SR3 x z := ⟨by rw [← hz]; eclobu Rx.1, by rw [← hz]; sl_simp; exact Rx.2.1,
    by rw [← hz]; sl_simp; exact Rx.2.2⟩
  have h9' : z 9 = (0x40010000#64 : Addr) := by
    rw [← hz]; sl_simp; rw [hx' 9 (by decide), ← hy]; sl_simp; exact h9
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  ihave Hlo := (st_carve (x := x) (n := n) (tb := tb) (ppW (n + 1)) (by omega) hsl).2 $$ [Hlo Hs]
  · iframe Hlo; iexact Hs
  iapply st_3778 hE hn (v := z) Rz h9' (hF.trans hf') hok $$ HC HΦ Hb
    [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] HP HLp
  unfold stB3; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `4000373c`: after `return`: an empty `return;` / `return }` pushes `undefined`. -/
theorem st_373c {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40010000#64 : Addr)) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x21c#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  iintro #HC #HΦ #Hb HB HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, HX⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc
  all_goals try (rw [h8]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hk
  rotate_left
  · sl_regs w hw
    iapply st_374c hE hn (v := w) (by rw [← hw]; exact ⟨by eclobu hR, by sl_simp; exact h2,
      by sl_simp; exact h8⟩) (by rw [← hw]; sl_simp; exact h9) hF hI $$ HC HΦ Hb HB
      [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc] HLp
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc
  all_goals try (rw [h8]; try bv_omega)
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  sl_step Hc
  sl_cases hl
  · sl_regs w hw
    iapply st_374c hE hn (v := w) (by rw [← hw]; exact ⟨by eclobu hR, by sl_simp; exact h2,
      by sl_simp; exact h8⟩) (by rw [← hw]; sl_simp; exact h9) hF hI $$ HC HΦ Hb HB
      [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc] HLp
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  sl_step Hc
  all_goals try (rw [h8]; try bv_omega)
  ihave ⟨%h0b, HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) t1.off src (by simp; omega) $$ HS
  sl_step Hc
  sl_step Hc with Hj
  all_goals try bv_omega
  sl_step Hc
  sl_cases hs
  · sl_regs w hw
    iapply st_3930 hE hn (v := w) (by rw [← hw]; exact ⟨by eclobu hR, by sl_simp; exact h2,
      by sl_simp; exact h8⟩) (by rw [← hw]; sl_simp; exact h9) hF hI $$ HC HΦ Hb HB
      [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc] HLp
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  sl_step Hc
  sl_step Hc
  sl_cases hs2
  · sl_regs w hw
    iapply st_374c hE hn (v := w) (by rw [← hw]; exact ⟨by eclobu hR, by sl_simp; exact h2,
      by sl_simp; exact h8⟩) (by rw [← hw]; sl_simp; exact h9) hF hI $$ HC HΦ Hb HB
      [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc] HLp
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  sl_regs w hw
  iapply st_3930 hE hn (v := w) (by rw [← hw]; exact ⟨by eclobu hR, by sl_simp; exact h2,
    by sl_simp; exact h8⟩) (by rw [← hw]; sl_simp; exact h9) hF hI $$ HC HΦ Hb HB
    [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc] HLp
  iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
  · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
    iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
    iframe
  · simp only [psRest]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003fc0`: `break`: a forward jump joins the innermost loop's `break` list. -/
theorem st_3fc0 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40010000#64 : Addr)) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0xaa0#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  iintro #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%h, HH, HCh⟩ := (lpAt_eq s L).1 $$ HLp
  sl_step Hc
  all_goals try (rw [h8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  cases L with
  | nil =>
    ihave %hh := (lpChain_nil h).1 $$ HCh
    subst hh
    sl_step Hc
    simp only [hv0, ↓reduceIte]
    sl_regs w hw
    ihave ⟨-, H7⟩ := st46_err (x := x) (by omega) $$ H46
    iapply st_err hE hn (y := w) &statement_inner+0xb10#64 916 (cMsg "break outside loop")
      (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by rw [← hw]; sl_simp; exact h2)
      (by rw [← hw]; sl_simp)
      (by rw [← hw]; sl_simp; rw [hR 3 (by decide)]; exact hgp) $$ HC HΦ HV Hlo HW H7
  | cons l L0 =>
    ihave ⟨%⟨ha, hne, hal8, hco⟩, %nx, P0, P8, P12, PB, PC, Hr⟩ := (lpChain_cons h l L0).1 $$ HCh
    sl_step Hc
    sl_cases hb
    · exact (hne (by first | exact hb | (rw [hv0] at hb; exact hb))).elim
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
      by rw [← hy]; sl_simp; exact h8⟩
    have y18 : y 18 = h := by rw [← hy]; sl_simp
    iapply st_ej hE hn (y := y) (e1 := e) (op := 33) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0)
      (Ry.1 3 (by decide) ▸ hgp) (by rw [← hy]; sl_simp; exact h8)
      (by rw [← hy]; sl_simp <;> first | rfl | decide) (by decide)
      (by rw [show cPops 33 = 0 by decide]; exact Nat.zero_le _) $$ HC HΦ Hlo HW HV Hfs HE
    iintro %w %⟨hc, h10, hsp'⟩ Hlo HW HV Hfs HE
    rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0xac0#64 by rw [← hy]; sl_simp]
    have Rw := Ry.cs hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs u hu
    have Ru : SR3 x u := ⟨by rw [← hu]; eclobu Rw.1, by rw [← hu]; sl_simp; exact Rw.2.1,
      by rw [← hu]; sl_simp; exact Rw.2.2⟩
    have w18 : w 18 = h := by rw [hc 18 (by decide)]; exact y18
    have u13 : u 13 = BitVec.ofNat 64 (e.len + 1) := by rw [← hu]; sl_simp; exact h10
    have hps : (pl32 l.br).length < 2 ^ 28 := by
      have := hI.opn_len; have := chOpn_len_br (l := l) (L := L0) (d := e.sp)
      simp only [pl32, List.length_map, List.length_append] at *; omega
    ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
    have hlen : e.len + 3 ≤ 65535 := by rw [eI_len] at hok'; simp [Em.u16b] at hok'; omega
    subst ha
    iapply st_ap hE hn (y := u) Ru.2.1 (Ru.1 0 (by decide) ▸ hx0) (Ru.1 3 (by decide) ▸ hgp)
      (a := l.a + 16#64) (by rw [← hu]; sl_simp; rw [w18])
      (by bv_omega) (by rw [← hu]; sl_simp; rw [w18]; bv_omega) (by rw [← hu]; sl_simp; rw [w18]; bv_omega)
      hps $$ HC HΦ Hlo HW PB
    rw [u13, pl32_snoc _ _ (by omega)]
    iintro %w2 %hc2 Hlo HW PB
    rw [show u 1 &&& 18446744073709551614#64 = &statement_inner+0xad4#64 by rw [← hu]; sl_simp]
    sl_step Hc
    sl_regs z hz
    have Rz : SR3 x z := by rw [← hz]; exact Ru.cs hc2
    have h9' : z 9 = (0x40010000#64 : Addr) := by
      rw [← hz, hc2 9 (by decide), ← hu]; sl_simp; rw [hc 9 (by decide), ← hy]; sl_simp; exact h9
    have hcp : cPops 33 = 0 ∧ cPushes 33 = 0 := by decide
    obtain ⟨I', X'⟩ := e.emitJump_inv hI (op := 33) (pops := 0) (by decide) (effOf_jmp _)
      (Nat.zero_le _) hlen
    have hok : StE e (e.emitIns 33 (cPops 33) (cPushes 33) (Em.u16b 65535)) B (l :: L0)
        ({ l with br := l.br ++ [e.len + 1] } :: L0) := by
      rw [hcp.1, hcp.2]
      refine ⟨X', by rw [emitIns_sp]; rfl, ?_, rfl⟩
      exact I'.perm (chOpn_br_perm B l L0 e.sp (e.len + 1))
    iapply st_378c hE hn (v := z) Rz h9' (hF.trans FKeep.rfl') hok $$ HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT Hfs HE Hcs Hlc]
      [HH P0 P8 P12 PB PC Hr]
    · unfold stB3; iframe
    · iapply pSt_eq.2; simp only [psRest, emitIns_nc, emitIns_nl, emitIns_ni]; iframe
    · iapply (lpAt_eq _ _).2; iexists l.a; iframe HH
      iapply (lpChain_cons _ _ _).2; isplitr
      · ipureintro; exact ⟨rfl, hne, hal8, hco⟩
      iexists nx; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `4000406c`: `continue`: a jump back to the innermost loop's `continue` target if it is
known, otherwise a forward jump joins its `continue` list. -/
theorem st_406c {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (h9 : v 9 = (0x40010000#64 : Addr)) (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0xb4c#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  iintro #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%h, HH, HCh⟩ := (lpAt_eq s L).1 $$ HLp
  sl_step Hc
  all_goals try (rw [h8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  cases L with
  | nil =>
    ihave %hh := (lpChain_nil h).1 $$ HCh
    subst hh
    sl_step Hc
    simp only [hv0, ↓reduceIte]
    sl_regs w hw
    ihave ⟨-, H7⟩ := st46_err (x := x) (by omega) $$ H46
    iapply st_err hE hn (y := w) &statement_inner+0xc18#64 956 (cMsg "continue outside loop")
      (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (by rw [← hw]; sl_simp; exact h2)
      (by rw [← hw]; sl_simp)
      (by rw [← hw]; sl_simp; rw [hR 3 (by decide)]; exact hgp) $$ HC HΦ HV Hlo HW H7
  | cons l L0 =>
    ihave ⟨%⟨ha, hne, hal8, hco⟩, %nx, P0, P8, P12, PB, PC, Hr⟩ := (lpChain_cons h l L0).1 $$ HCh
    sl_step Hc
    sl_cases hb
    · exact (hne (by first | exact hb | (rw [hv0] at hb; exact hb))).elim
    sl_step Hc
    all_goals try bv_omega
    rcases hct : l.ct with _ | t
    · try simp only [ctBv]
      sl_step Hc
      sl_cases hb2
      rotate_left
      · exact absurd hb2 (by decide)
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs y hy
      have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
        by rw [← hy]; sl_simp; exact h8⟩
      have y18 : y 18 = h := by rw [← hy]; sl_simp
      iapply st_ej hE hn (y := y) (e1 := e) (op := 33) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0)
        (Ry.1 3 (by decide) ▸ hgp) (by rw [← hy]; sl_simp; exact h8)
        (by rw [← hy]; sl_simp <;> first | rfl | decide) (by decide)
        (by rw [show cPops 33 = 0 by decide]; exact Nat.zero_le _) $$ HC HΦ Hlo HW HV Hfs HE
      iintro %w %⟨hc, h10, hsp'⟩ Hlo HW HV Hfs HE
      rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0xbec#64 by rw [← hy]; sl_simp]
      have Rw := Ry.cs hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs u hu
      have Ru : SR3 x u := ⟨by rw [← hu]; eclobu Rw.1, by rw [← hu]; sl_simp; exact Rw.2.1,
        by rw [← hu]; sl_simp; exact Rw.2.2⟩
      have w18 : w 18 = h := by rw [hc 18 (by decide)]; exact y18
      have u13 : u 13 = BitVec.ofNat 64 (e.len + 1) := by rw [← hu]; sl_simp; exact h10
      have hps : (pl32 l.co).length < 2 ^ 28 := by
        have := hI.opn_len; have := chOpn_len_co (l := l) (L := L0) (d := e.sp)
        simp only [pl32, List.length_map, List.length_append] at *; omega
      ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
      have hlen : e.len + 3 ≤ 65535 := by rw [eI_len] at hok'; simp [Em.u16b] at hok'; omega
      subst ha
      iapply st_ap hE hn (y := u) Ru.2.1 (Ru.1 0 (by decide) ▸ hx0) (Ru.1 3 (by decide) ▸ hgp)
        (a := l.a + 32#64) (by rw [← hu]; sl_simp; rw [w18])
        (by bv_omega) (by rw [← hu]; sl_simp; rw [w18]; bv_omega) (by rw [← hu]; sl_simp; rw [w18]; bv_omega)
        hps $$ HC HΦ Hlo HW PC
      rw [u13, pl32_snoc _ _ (by omega)]
      iintro %w2 %hc2 Hlo HW PC
      rw [show u 1 &&& 18446744073709551614#64 = &statement_inner+0xc00#64 by rw [← hu]; sl_simp]
      sl_step Hc
      sl_regs z hz
      have Rz : SR3 x z := by rw [← hz]; exact Ru.cs hc2
      have h9' : z 9 = (0x40010000#64 : Addr) := by
        rw [← hz, hc2 9 (by decide), ← hu]; sl_simp; rw [hc 9 (by decide), ← hy]; sl_simp; exact h9
      have hcp : cPops 33 = 0 ∧ cPushes 33 = 0 := by decide
      obtain ⟨I', X'⟩ := e.emitJump_inv hI (op := 33) (pops := 0) (by decide) (effOf_jmp _)
        (Nat.zero_le _) hlen
      have hok : StE e (e.emitIns 33 (cPops 33) (cPushes 33) (Em.u16b 65535)) B (l :: L0)
          ({ l with co := l.co ++ [e.len + 1] } :: L0) := by
        rw [hcp.1, hcp.2]
        refine ⟨X', by rw [emitIns_sp]; rfl, ?_, rfl⟩
        exact I'.perm (chOpn_co_perm B l L0 e.sp (e.len + 1))
      iapply st_378c hE hn (v := z) Rz h9' (hF.trans FKeep.rfl') hok $$ HC HΦ Hb
        [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT Hfs HE Hcs Hlc]
        [HH P0 P8 P12 PB PC Hr]
      · unfold stB3; iframe
      · iapply pSt_eq.2; simp only [psRest, emitIns_nc, emitIns_nl, emitIns_ni]; iframe
      · iapply (lpAt_eq _ _).2; iexists l.a; iframe HH
        iapply (lpChain_cons _ _ _).2; isplitr
        · ipureintro; exact ⟨rfl, hne, hal8, fun h => by rw [hct] at h; cases h⟩
        iexists nx; iframe; simp only [hct, ctBv]; iframe
    · have hJ := hC l (List.mem_cons_self ..) t hct
      have ht : t ≤ 65535 := by have := hJ.2; have := hI.2.2.2.2.2.2.1; have := hI.2.2.1; omega
      try simp only [ctBv]
      sl_step Hc
      sl_cases hb2
      · rw [ei_sx (by omega)] at hb2; exact absurd hb2 (ofNat_nslt (by omega))
      sl_step Hc
      sl_step Hc
      sl_regs y hy
      have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
        by rw [← hy]; sl_simp; exact h8⟩
      iapply st_ejb hE hn (y := y) (e1 := e) (tg := t) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0)
        (Ry.1 3 (by decide) ▸ hgp) (by rw [← hy]; sl_simp; exact h8)
        (by rw [← hy]; sl_simp; exact ei_sx (by omega)) (by have := hJ.2; have := hI.2.2.2.2.2.2.1; omega)
        $$ HC HΦ Hlo HW HV Hfs HE
      iintro %w %⟨hc, hsp'⟩ Hlo HW HV Hfs HE
      rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0xb70#64 by rw [← hy]; sl_simp]
      have Rw := Ry.cs hc
      ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
      have hj := jb_eq e t
      have hlen : e.len + 3 ≤ 65535 := by rw [hj.1] at hok'; omega
      sl_step Hc
      sl_regs z hz
      have Rz : SR3 x z := by rw [← hz]; exact Rw
      have h9' : z 9 = (0x40010000#64 : Addr) := by
        rw [← hz, hc 9 (by decide), ← hy]; sl_simp; exact h9
      obtain ⟨I', X'⟩ := e.jumpBack_inv hI hJ hlen
      have hok : StE e (e.jumpBack t) B (l :: L0) (l :: L0) :=
        ⟨X', hj.2.1, I', rfl⟩
      iapply st_378c hE hn (v := z) Rz h9' (hF.trans FKeep.rfl') hok $$ HC HΦ Hb
        [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT Hfs HE Hcs Hlc]
        [HH P0 P8 P12 PB PC Hr]
      · unfold stB3; iframe
      · iapply pSt_eq.2; simp only [psRest, hj.2.2.1, hj.2.2.2, jb_ni]; iframe
      · iapply (lpAt_eq _ _).2; iexists h; iframe HH
        iapply (lpChain_cons _ _ _).2; isplitr
        · ipureintro; exact ⟨ha, hne, hal8, hco⟩
        iexists nx; iframe; simp only [hct, ctBv]; iframe

end br

end JuicySteak.Sep
