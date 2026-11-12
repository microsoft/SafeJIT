import JuicySteak.Sep.CompStmtB

/-! # `statement_inner`: recursive calls and the `if` statement -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

/-! ## Pure facts -/

omit G HG in
theorem filter_key {a d : Nat} {opn : List (Nat × Nat)} (h : (((a, d) :: opn).map Prod.fst).Nodup) :
    ((a, d) :: opn).filter (·.1 ≠ a) = opn := by
  simp only [List.map_cons, List.nodup_cons] at h
  rw [List.filter_cons_of_neg (by simp)]
  apply List.filter_eq_self.2
  intro p hp
  simp only [ne_eq, decide_eq_true_eq]
  intro hpa
  exact h.1 (hpa ▸ List.mem_map_of_mem (f := Prod.fst) hp)

omit G HG in
/-- Patching the newest open jump. -/
theorem Em.patch_inv' {e : Em} {a d : Nat} {opn : List (Nat × Nat)} (hI : e.Inv ((a, d) :: opn))
    (hd : d = e.sp) : (e.patch a).Inv opn ∧ e.Ext (e.patch a) := by
  subst hd
  have := e.patch_inv hI (List.mem_cons_self ..)
  rwa [filter_key hI.2.2.2.2.2.2.2.2.2.2.2.1] at this

omit G HG in
@[simp] theorem Em.patch_sp (e : Em) (a : Nat) : (e.patch a).sp = e.sp := rfl
omit G HG in
@[simp] theorem Em.patch_nc (e : Em) (a : Nat) : (e.patch a).nconsts = e.nconsts := rfl
omit G HG in
@[simp] theorem Em.patch_nl (e : Em) (a : Nat) : (e.patch a).nlocals = e.nlocals := rfl
omit G HG in
@[simp] theorem Em.patch_ni (e : Em) (a : Nat) : (e.patch a).nics = e.nics := rfl

omit G HG in
theorem ChCt.ext {e e' : Em} {L L' : List Lp} (h : ChCt e L) (hX : e.Ext e') (hs : e'.sp = e.sp)
    (hL : L'.map Lp.hd = L.map Lp.hd) : ChCt e' L' := by
  intro l' hl' t ht
  have hm : l'.hd ∈ L.map Lp.hd := hL ▸ List.mem_map_of_mem hl'
  obtain ⟨l, hl, he⟩ := List.mem_map.1 hm
  have hct : l.ct = l'.ct := congrArg Prod.snd he
  rw [hs]; exact hX.2.1 _ _ (h l hl t (hct ▸ ht))

omit G HG in
theorem jif_eq (e : Em) : ((e.emitOpEffect 34 1 0).emitByte 255#8).emitByte 255#8 =
    e.emitIns 34 1 0 (u16b 65535) := rfl

/-! ## Calls -/

section calls
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
  {y g : Nat → BitVec 64} (hy2 : y 2 = x 2 - 416) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
include hE hn hy2 hy0 hy3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_byte(c->fs, b)`. -/
theorem st_eb {e1 : Em} {b : BitVec 8} (hy10 : y 10 = s) (h11 : (y 11).setWidth 8 = b) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗ emAt s e1 -∗
      (∀ w, ⌜Clobbers y w callerSaved⌝ -∗ stLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        emAt s (e1.emitByte b) -∗ WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_byte#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ Hlo HW HV HE K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 184 (by omega) hsl).1 $$ Hlo
  iapply emit_byte_em (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hals) $$ HC HΦ HV [Hs] HW [HE] [K Hlo]
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 184) = x 2 - 416 - 1472 by rfl]; iexact Hs
  · rw [hy10]; iexact HE
  iintro %w %hc Hs HW HV HE
  iapply K $$ %w %hc [Hlo Hs] HW HV [HE]
  · iapply (st_carve (x := x) (n := n) (tb := tb) 184 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 184) = x 2 - 416 - 1472 by rfl, ← hy2]; iexact Hs
  · rw [← hy10, ← h11]; iexact HE

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A nested `statement_inner(c)` at nesting `n + 1`. -/
theorem st_sti {e1 : Em} {B1 : List (Nat × Nat)} {L1 : List Lp} {ls : List Loc} (hn1 : n < 1000)
    (hy10 : y 10 = x 10) (hI : e1.Inv (B1 ++ chOpn L1 e1.sp)) (hC : ChCt e1 L1) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗ rtWorld -∗
      globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e1 ls -∗ nestAt (x 10) (n + 1) -∗ tlAt s tb -∗
      lpAt s L1 -∗ cxX (x 10) -∗
      (∀ w g' e2 ls' L2, ⌜Clobbers y w callerSaved ∧ FKeep g g' ∧ StE e1 e2 B1 L1 L2⌝ -∗
        stLo x n tb -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e2 ls' -∗
        nestAt (x 10) (n + 1) -∗ tlAt s tb -∗ lpAt s L2 -∗ cxX (x 10) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&statement_inner#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have hS := stW_succ n tb hn1
  have hle := stW_le n tb
  have hEy : pEnv y src bs s (stW (n + 1) tb) :=
    ⟨hy0, hy3, by rw [hy2]; bv_omega, by rw [hy2]; bv_omega, by rw [hy10]; exact hal, hals, hbs,
      hsrc1, hsrc2⟩
  unfold STI
  iintro #HS #HC #HΦ #Hb Hlo HW HG HV HP HN HTl HLp HX K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) (stW (n + 1) tb) (by omega) hsl).1 $$ Hlo
  iapply HS $$ %y %g %Φ %pm %fa %fn %src %bs %s %e1 %B1 %L1 %ls %(n + 1) %tb
    %⟨hEy, by omega, hI, hC⟩ HC HΦ Hb [Hs] HW HG HV [HP] [HN] HTl HLp [HX] [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HP
  · rw [hy10]; iexact HN
  · rw [hy10]; iexact HX
  iintro %w %g' %e2 %ls' %L2 %hok Hs HW HG HV HP HN HTl HLp HX
  rw [hy10, hy2]
  iapply K $$ %w %g' %e2 %ls' %L2 %hok [Hlo Hs] HW HG HV HP HN HTl HLp HX
  iapply (st_carve (x := x) (n := n) (tb := tb) (stW (n + 1) tb) (by omega) hsl).2; iframe

end calls

/-! ## The `if` statement -/

section sif
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `400038c4`: restore the frame and tail-call `patch_jump(c, a)`. -/
theorem st_38c4 {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {L' : List Lp} {a : Nat}
    (R : SR3 x v) (h10 : v 10 = x 10) (h11 : v 11 = BitVec.ofNat 64 a) (hF : FKeep f g)
    (hX : e.Ext e') (hs : e'.sp = e.sp) (hI : e'.Inv ((a, e.sp) :: (B ++ chOpn L' e.sp)))
    (hL : L'.map Lp.hd = L.map Lp.hd) :
    ⊢ □ cCtx pm fa fn -∗ stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗
      lpAt s L' -∗ WP (AExpr.run ⟨&statement_inner+0x3a4#64, v, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  obtain ⟨hR, h2, h8⟩ := R
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  have ha := hI.key_lt (List.mem_cons_self ..)
  obtain ⟨I', X'⟩ := Em.patch_inv' hI hs.symm
  have hok : StE e (e'.patch a) B L L' := ⟨hX.trans X', hs, I', hL⟩
  iintro #HC ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with S8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S18
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S19
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S20
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S9
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hC : Clobbers x w callerSaved := by
    have hA : Clobbers x w (20 :: 19 :: 18 :: 1 :: 2 :: 8 :: 9 :: callerSaved) := by
      have hR' : Clobbers x v (20 :: 19 :: 18 :: 1 :: 2 :: 8 :: 9 :: callerSaved) :=
        hR.mono fun j hj => by
          simp only [List.mem_cons] at hj ⊢
          rcases hj with h | h | h | h | h | h | h | h <;> simp [h]
      rw [← hw]; eclobu hR'
    refine clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix hA ?_) ?_) ?_) ?_)
      ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
    all_goals (rw [h2]; bv_omega)
  have w10 : w 10 = x 10 := by rw [← hw]; sl_simp; exact h10
  have w1 : w 1 = x 1 := by rw [← hw]; sl_simp
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  iapply patch_jump_spec (x := w) (f := g) (a := a) (by rw [hC 0 (by decide)]; exact hx0)
    (by rw [w10]; exact hal) hals (by rw [← hw]; sl_simp; exact h11) ha $$ HC [Hfs] HE
  · rw [w10]; iexact Hfs
  iintro %x' %hc' Hfs HE
  rw [w1, w10]
  iapply K $$ %x' %g %(e'.patch a) %ls' %L' %⟨hC.trans hc', hF, hok⟩ [Hlo H46 S20 S19 S18 S9 S8 S1]
    HW HG HV [HT Hfs HE Hcs Hlc] HN HTl HLp HX
  · iapply st_join hsl; iframe Hlo
    isplitl [H46 S20 S19 S18]
    · iapply st3_join (x := x) (by omega); iframe
    iframe
  · iapply pSt_eq.2; simp only [psRest, Em.patch_nc, Em.patch_nl, Em.patch_ni]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003874`: `else`: jump over the `else` branch, patch the condition's jump, and compile the
`else` branch. -/
theorem st_3874 {v g : Nat → BitVec 64} {e3 : Em} {ls : List Loc} {L' : List Lp} {p : Nat}
    (R : SR3 x v) (h9 : v 9 = BitVec.ofNat 64 p) (hF : FKeep f g) (hn1 : n < 1000)
    (hX : e.Ext e3) (hs : e3.sp = e.sp) (hI : e3.Inv ((p, e.sp) :: (B ++ chOpn L' e.sp)))
    (hL : L'.map Lp.hd = L.map Lp.hd) (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e3 ls -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x354#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HS #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y9 : y 9 = BitVec.ofNat 64 p := by rw [← hy]; sl_simp; exact h9
  iapply st_ej hE hn (y := y) (e1 := e3) (op := 33) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0)
    (Ry.1 3 (by decide) ▸ hgp) (by rw [← hy]; sl_simp; exact h8)
    (by rw [← hy]; sl_simp <;> first | rfl | decide) (by decide)
    (by rw [show cPops 33 = 0 by decide]; exact Nat.zero_le _) $$ HC HΦ Hlo HW HV Hfs HE
  iintro %w %⟨hc, h10, -⟩ Hlo HW HV Hfs HE
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x360#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have hcp : cPops 33 = 0 ∧ cPushes 33 = 0 := by decide
  rw [hcp.1, hcp.2]
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  have hlen : e3.len + 3 ≤ 65535 := by rw [eI_len] at hok'; simp [Em.u16b] at hok'; omega
  obtain ⟨I4, X4⟩ := e3.emitJump_inv hI (op := 33) (pops := 0) (by decide) (effOf_jmp _)
    (Nat.zero_le _) hlen
  have I4' : (e3.emitIns 33 0 0 (u16b 65535)).Inv
      ((p, e.sp) :: (e3.len + 1, e.sp) :: (B ++ chOpn L' e.sp)) := by
    apply I4.perm; rw [hs, Nat.sub_zero]; exact List.Perm.swap _ _ _
  have ha := I4'.key_lt (List.mem_cons_self ..)
  have hs4 : (e3.emitIns 33 0 0 (u16b 65535)).sp = e.sp := by rw [emitIns_sp]; omega
  obtain ⟨I5, X5⟩ := Em.patch_inv' I4' hs4.symm
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have Ru : SR3 x u := ⟨by rw [← hu]; eclobu Rw.1, by rw [← hu]; sl_simp; exact Rw.2.1,
    by rw [← hu]; sl_simp; exact Rw.2.2⟩
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp; exact Rw.2.2
  have u9 : u 9 = BitVec.ofNat 64 (e3.len + 1) := by rw [← hu]; sl_simp; exact h10
  iapply patch_jump_spec (x := u) (f := g) (a := p) (Ru.1 0 (by decide) ▸ hx0)
    (by rw [u10]; exact hal) hals (by rw [← hu]; sl_simp; rw [hc 9 (by decide)]; exact y9) ha
    $$ HC [Hfs] HE
  · rw [u10]; iexact Hfs
  iintro %z0 %hcz Hfs HE
  rw [show u 1 &&& 18446744073709551614#64 = &statement_inner+0x374#64 by rw [← hu]; sl_simp, u10]
  have Rz0 := Ru.cs hcz
  sl_step Hc with HN
  all_goals try (rw [Rz0.2.2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [Rz0.2.2]; done)
  sl_step Hc
  sl_cases hb
  · rw [Rz0.1 0 (by decide), hx0, show (0 : BitVec 64) + 1000#64 = 1000#64 by decide, nest_slt hn1] at hb; exact absurd hb (by decide)
  sl_step Hc
  sl_step Hc
  sl_regs t ht
  have Rt : SR3 x t := ⟨by rw [← ht]; eclobu Rz0.1, by rw [← ht]; sl_simp; exact Rz0.2.1,
    by rw [← ht]; sl_simp; exact Rz0.2.2⟩
  have t9 : t 9 = BitVec.ofNat 64 (e3.len + 1) := by
    rw [← ht]; sl_simp; rw [hcz 9 (by decide)]; exact u9
  have hs5 : ((e3.emitIns 33 0 0 (u16b 65535)).patch p).sp = e.sp := by rw [Em.patch_sp, hs4]
  have hC5 : ChCt ((e3.emitIns 33 0 0 (u16b 65535)).patch p) L' :=
    hC.ext (hX.trans (X4.trans X5)) hs5 hL
  iapply st_sti hE hn (y := t) (B1 := (e3.len + 1, e.sp) :: B) Rt.2.1 (Rt.1 0 (by decide) ▸ hx0)
    (Rt.1 3 (by decide) ▸ hgp) hn1 (by rw [← ht]; sl_simp; exact Rz0.2.2)
    (by rw [hs5]; exact I5) hC5 $$ HS HC HΦ Hb Hlo HW HG HV [HT Hfs HE Hcs Hlc] [HN] HTl HLp HX
  · iapply pSt_eq.2; simp only [psRest, Em.patch_nc, Em.patch_nl, Em.patch_ni, emitIns_nc, emitIns_nl, emitIns_ni]; iframe
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  iintro %w2 %g2 %e6 %ls6 %L2 %⟨hc2, hg2, X6, hs6, I6, hL2⟩ Hlo HW HG HV HP HN HTl HLp HX
  rw [show t 1 &&& 18446744073709551614#64 = &statement_inner+0x390#64 by rw [← ht]; sl_simp]
  have Rw2 := Rt.cs hc2
  sl_step Hc with HN
  all_goals try (rw [Rw2.2.2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [Rw2.2.2]; done)
  sl_regs z hz
  have Rz : SR3 x z := ⟨by rw [← hz]; eclobu Rw2.1, by rw [← hz]; sl_simp; exact Rw2.2.1,
    by rw [← hz]; sl_simp; exact Rw2.2.2⟩
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  rw [hs5] at I6
  iapply st_38c4 hE hn (v := z) (a := e3.len + 1) Rz (by rw [← hz]; sl_simp; exact Rw2.2.2)
    (by rw [← hz]; sl_simp; rw [hc2 9 (by decide)]; exact t9) (hF.trans hg2)
    (hX.trans (X4.trans (X5.trans X6))) (by rw [hs6, hs5]) I6 (hL2.trans hL) $$ HC
    [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] HP HLp
  unfold stB3; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003854`: after the `then` branch: an optional `else`. -/
theorem st_3854 {v g : Nat → BitVec 64} {e3 : Em} {ls : List Loc} {L' : List Lp} {p : Nat}
    (R : SR3 x v) (h9 : v 9 = BitVec.ofNat 64 p) (hF : FKeep f g) (hn1 : n < 1000)
    (hX : e.Ext e3) (hs : e3.sp = e.sp) (hI : e3.Inv ((p, e.sp) :: (B ++ chOpn L' e.sp)))
    (hL : L'.map Lp.hd = L.map Lp.hd) (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stLo x n tb -∗ slots (x 2 - 416) 46 -∗ sv (x 2 - 48) (x 20) -∗ sv (x 2 - 40) (x 19) -∗
      sv (x 2 - 32) (x 18) -∗ sv (x 2 - 24) (x 9) -∗ sv (x 2 - 16) (x 8) -∗ sv (x 2 - 8) (x 1) -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) (n + 1) -∗ tlAt s tb -∗ cxX (x 10) -∗
      stK x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e3 ls -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x334#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HS #HC #HΦ #Hb Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with HN
  all_goals try (rw [h8]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try (rw [h8]; done)
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y9 : y 9 = BitVec.ofNat 64 p := by rw [← hy]; sl_simp; exact h9
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  ihave ⟨HT, HP⟩ := pSt_eq.1 $$ HP
  iapply st_acc hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 996 (cMsg "else") else_img (by unfold postTextLen; omega) (by decide)
    (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x350#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have w9 : w 9 = BitVec.ofNat 64 p := by rw [hc 9 (by decide)]; exact y9
  sl_step Hc
  sl_cases hb
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have Rz : SR3 x z := ⟨by rw [← hz]; eclobu Rw.1, by rw [← hz]; sl_simp; exact Rw.2.1,
      by rw [← hz]; sl_simp; exact Rw.2.2⟩
    iapply st_38c4 hE hn (v := z) (a := p) Rz (by rw [← hz]; sl_simp; exact Rw.2.2)
      (by rw [← hz]; sl_simp; exact w9) (hF.trans hg) hX hs hI hL $$ HC
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe
  · iapply st_3874 hE hn (v := w) Rw w9 (hF.trans hg) hn1 hX hs hI hL hC $$ HS HC HΦ Hb
      [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] [HT HP] HLp
    · unfold stB3; iframe
    · iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400037e8`: after the condition: `expect(")")`, `JMP_IF_FALSE`, and the `then` branch. -/
theorem st_37e8 {v g : Nat → BitVec 64} {e1 : Em} {ls : List Loc}
    (R : SR3 x v) (h18 : v 18 = 1000#64) (hF : FKeep f g) (hn1 : n < 1000)
    (hok : ExprOk e e1 (B ++ chOpn L e.sp) 1) (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stLo x n tb -∗ slots (x 2 - 416) 46 -∗ sv (x 2 - 48) (x 20) -∗ sv (x 2 - 40) (x 19) -∗
      sv (x 2 - 32) (x 18) -∗ sv (x 2 - 24) (x 9) -∗ sv (x 2 - 16) (x 8) -∗ sv (x 2 - 8) (x 1) -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) (n + 1) -∗ tlAt s tb -∗ cxX (x 10) -∗
      stK x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e1 ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x2c8#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  obtain ⟨X1, I1, hs1, -, -⟩ := hok
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HS #HC #HΦ #Hb Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with HN
  all_goals try (rw [h8]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try (rw [h8]; done)
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y18 : y 18 = 1000#64 := by rw [← hy]; sl_simp; exact h18
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  iapply st_exp hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 524 (cMsg ")") rparen_img (by unfold postTextLen; omega) (by decide) (by decide)
    (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x2e4#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have w18 : w 18 = 1000#64 := by rw [hc 18 (by decide)]; exact y18
  have hw0 : w 0 = 0 := Rw.1 0 (by decide) ▸ hx0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have Ru : SR3 x u := ⟨by rw [← hu]; eclobu Rw.1, by rw [← hu]; sl_simp; exact Rw.2.1,
    by rw [← hu]; sl_simp; exact Rw.2.2⟩
  have u18 : u 18 = 1000#64 := by rw [← hu]; sl_simp; exact w18
  have hu0 : u 0 = 0 := Ru.1 0 (by decide) ▸ hx0
  iapply st_eoe hE hn (y := u) (e1 := e1) (op := 34) (po := 1) (pu := 0) Ru.2.1 hu0
    (Ru.1 3 (by decide) ▸ hgp) (by rw [← hu]; sl_simp; exact Rw.2.2)
    (by rw [← hu]; sl_simp <;> first | rfl | (rw [hu0]; rfl) | decide)
    (by rw [← hu]; sl_simp <;> first | rfl | (rw [hu0]; rfl) | decide)
    (by rw [← hu]; sl_simp <;> first | rfl | (rw [hu0]; rfl) | decide) (by decide) (by omega)
    (by decide) $$ HC HΦ Hlo HW HV Hfs HE
  iintro %w1 %hc1 Hlo HW HV Hfs HE
  rw [show u 1 &&& 18446744073709551614#64 = &statement_inner+0x2f8#64 by rw [← hu]; sl_simp]
  have Rw1 := Ru.cs hc1
  have hw10 : w1 0 = 0 := Rw1.1 0 (by decide) ▸ hx0
  sl_step Hc with Hfs
  all_goals try (rw [Rw1.2.2]; done)
  sl_step Hc
  sl_step Hc
  sl_regs u1 hu1
  have Ru1 : SR3 x u1 := ⟨by rw [← hu1]; eclobu Rw1.1, by rw [← hu1]; sl_simp; exact Rw1.2.1,
    by rw [← hu1]; sl_simp; exact Rw1.2.2⟩
  have hu10 : u1 0 = 0 := Ru1.1 0 (by decide) ▸ hx0
  iapply st_eb hE hn (y := u1) (b := 255#8) Ru1.2.1 hu10 (Ru1.1 3 (by decide) ▸ hgp)
    (by rw [← hu1]; sl_simp) (by rw [← hu1]; sl_simp <;> first | rfl | (rw [hu10]; rfl) | decide)
    $$ HC HΦ Hlo HW HV HE
  iintro %w2 %hc2 Hlo HW HV HE
  rw [show u1 1 &&& 18446744073709551614#64 = &statement_inner+0x304#64 by rw [← hu1]; sl_simp]
  have Rw2 := Ru1.cs hc2
  have hw20 : w2 0 = 0 := Rw2.1 0 (by decide) ▸ hx0
  sl_step Hc with Hfs
  all_goals try (rw [Rw2.2.2]; done)
  sl_step Hc
  sl_step Hc
  sl_regs u2 hu2
  have Ru2 : SR3 x u2 := ⟨by rw [← hu2]; eclobu Rw2.1, by rw [← hu2]; sl_simp; exact Rw2.2.1,
    by rw [← hu2]; sl_simp; exact Rw2.2.2⟩
  have hu20 : u2 0 = 0 := Ru2.1 0 (by decide) ▸ hx0
  iapply st_eb hE hn (y := u2) (b := 255#8) Ru2.2.1 hu20 (Ru2.1 3 (by decide) ▸ hgp)
    (by rw [← hu2]; sl_simp) (by rw [← hu2]; sl_simp <;> first | rfl | (rw [hu20]; rfl) | decide)
    $$ HC HΦ Hlo HW HV HE
  iintro %w3 %hc3 Hlo HW HV HE
  rw [show u2 1 &&& 18446744073709551614#64 = &statement_inner+0x310#64 by rw [← hu2]; sl_simp, jif_eq]
  have Rw3 := Ru2.cs hc3
  have w3_18 : w3 18 = 1000#64 := by
    rw [hc3 18 (by decide), ← hu2]; sl_simp; rw [hc2 18 (by decide), ← hu1]; sl_simp
    rw [hc1 18 (by decide)]; exact u18
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  have hlen : e1.len + 3 ≤ 65535 := by rw [eI_len] at hok'; simp [Em.u16b] at hok'; omega
  obtain ⟨I2, X2⟩ := e1.emitJump_inv I1 (op := 34) (pops := 1) (by decide) (effOf_jif _).1
    (by omega) hlen
  have hs2 : (e1.emitIns 34 1 0 (u16b 65535)).sp = e.sp := by rw [emitIns_sp]; omega
  have hl2 : (e1.emitIns 34 1 0 (u16b 65535)).len = e1.len + 3 := by rw [eI_len]; simp [u16b]
  ihave ⟨%-, Hlen, HEk⟩ := emAt_len $$ HE
  sl_step Hc with Hfs
  all_goals try (rw [Rw3.2.2]; done)
  sl_step Hc with HN
  all_goals try (rw [Rw3.2.2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [Rw3.2.2]; done)
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · first
      | (rw [nest_slt hn1] at hb; exact absurd hb (by decide))
      | (rw [w3_18, nest_slt hn1] at hb; exact absurd hb (by decide))
  sl_step Hc
  sl_step Hc
  sl_regs t ht
  have Rt : SR3 x t := ⟨by rw [← ht]; eclobu Rw3.1, by rw [← ht]; sl_simp; exact Rw3.2.1,
    by rw [← ht]; sl_simp; exact Rw3.2.2⟩
  have t9 : t 9 = BitVec.ofNat 64 (e1.len + 1) := by
    rw [← ht]; sl_simp; rw [hl2, cs_addw2 (by omega) (by omega)]; first | rfl | (congr 1; omega)
  ihave HE := HEk $$ Hlen
  rw [hl2] at hok'
  have hC2 : ChCt (e1.emitIns 34 1 0 (u16b 65535)) L := hC.ext (X1.trans X2) hs2 rfl
  have I2' : (e1.emitIns 34 1 0 (u16b 65535)).Inv
      (((e1.len + 1, e.sp) :: B) ++ chOpn L (e1.emitIns 34 1 0 (u16b 65535)).sp) := by
    rw [hs2]; have := I2; rw [hs1, Nat.add_sub_cancel] at this; exact this
  iapply st_sti hE hn (y := t) (B1 := (e1.len + 1, e.sp) :: B) Rt.2.1 (Rt.1 0 (by decide) ▸ hx0)
    (Rt.1 3 (by decide) ▸ hgp) hn1 (by rw [← ht]; sl_simp; exact Rw3.2.2) I2' hC2
    $$ HS HC HΦ Hb Hlo HW HG HV [HT Hfs HE Hcs Hlc] [HN] HTl HLp HX
  · iapply pSt_eq.2; simp only [psRest, emitIns_nc, emitIns_nl, emitIns_ni]; iframe
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  iintro %w4 %g4 %e3 %ls3 %L' %⟨hc4, hg4, X3, hs3, I3, hL⟩ Hlo HW HG HV HP HN HTl HLp HX
  rw [show t 1 &&& 18446744073709551614#64 = &statement_inner+0x334#64 by rw [← ht]; sl_simp]
  rw [hs2] at I3
  iapply st_3854 hE hn (v := w4) (p := e1.len + 1) (Rt.cs hc4) (by rw [hc4 9 (by decide)]; exact t9)
    (hF.trans (hg.trans hg4)) hn1 (X1.trans (X2.trans X3)) (by rw [hs3, hs2]) I3 hL hC
    $$ HS HC HΦ Hb Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K HP HLp

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400037b8`: `if (cond) stmt [else stmt]`. -/
theorem st_37b8 {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x298#64, v, g⟩) {{ Φ }} := by
  have PI := ppi_spec (G := G) (HG := HG)
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HS #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  unfold PPI at PI
  ihave #HPI := PI
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HP⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  iapply st_exp hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (by rw [← hy]; sl_simp; exact h8) 492 (cMsg "(") lparen_img (by unfold postTextLen; omega) (by decide) (by decide)
    (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x2a8#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have hw0 : w 0 = 0 := Rw.1 0 (by decide) ▸ hx0
  ihave HP : pSt (x 10) src bs s e ls $$ [HT HP]
  · iapply pSt_eq.2; iframe
  sl_step Hc with HN
  all_goals try (rw [Rw.2.2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [Rw.2.2]; done)
  sl_step Hc
  sl_cases hb
  · have hn' : n = 1000 := by
      apply Classical.byContradiction; intro hc
      first
        | (rw [nest_slt (by omega)] at hb; exact absurd hb (by decide))
        | (rw [hw0, show (0 : BitVec 64) + 1000#64 = 1000#64 by decide, nest_slt (by omega)] at hb;
           exact absurd hb (by decide))
    sl_regs u hu
    ihave ⟨-, H7⟩ := st46_err (x := x) (by omega) $$ H46
    iapply st_err hE hn (y := u) &statement_inner+0x3c8#64 372 (cMsg "nesting too deep") (Or.inl ⟨rfl, rfl, rfl⟩)
      (by rw [← hu]; sl_simp; exact Rw.2.1) (by rw [← hu]; sl_simp)
      (by rw [← hu]; sl_simp; rw [Rw.1 3 (by decide)]; exact hgp) $$ HC HΦ HV Hlo HW H7
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; exact hb (by first | decide | (rw [hw0]; decide))
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have Ru : SR3 x u := ⟨by rw [← hu]; eclobu Rw.1, by rw [← hu]; sl_simp; exact Rw.2.1,
    by rw [← hu]; sl_simp; exact Rw.2.2⟩
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp; exact Rw.2.2
  have u18 : u 18 = 1000#64 := by rw [← hu]; sl_simp <;> first | rfl | (rw [hw0]; rfl) | decide
  have hW := ppW_succ (n := n) (by omega)
  have hS := stW_succ n tb hn1
  have hEu : pEnv u src bs s (ppW (n + 1)) :=
    ⟨Ru.1 0 (by decide) ▸ hx0, Ru.1 3 (by decide) ▸ hgp, by rw [Ru.2.1]; bv_omega,
      by rw [Ru.2.1]; bv_omega, by rw [u10]; exact hal, hals, hbs, hsrc1, hsrc2⟩
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) (ppW (n + 1)) (by omega) hsl).1 $$ Hlo
  iapply HPI $$ %u %g' %Φ %pm %fa %fn %src %bs %s %e %(B ++ chOpn L e.sp) %ls
    %(n + 1) %1 %⟨hEu, by rw [← hu]; sl_simp <;> first | rfl | (rw [hw0]; rfl) | decide, by omega,
      by omega, hI⟩ HC HΦ Hb [Hs] HW HG HV [HP] [HN]
    [Hlo H46 S20 S19 S18 S9 S8 S1 HTl HX K HLp]
  · rw [Ru.2.1]; iexact Hs
  · rw [u10]; iexact HP
  · rw [u10]; simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  simp only [ppiK]
  rw [show u 1 &&& 18446744073709551614#64 = &statement_inner+0x2c8#64 by rw [← hu]; sl_simp, u10, Ru.2.1]
  iintro %x' %f' %e1 %⟨hx', hf', hok⟩ Hs HW HG HV HP HN
  ihave Hlo := (st_carve (x := x) (n := n) (tb := tb) (ppW (n + 1)) (by omega) hsl).2 $$ [Hlo Hs]
  · iframe Hlo; iexact Hs
  iapply st_37e8 hE hn (v := x') (Ru.cs hx') (by rw [hx' 18 (by decide)]; exact u18)
    (hF.trans (hg.trans hf')) hn1 hok hC $$ HS HC HΦ Hb Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN
    HTl HX K HP HLp

end sif

end JuicySteak.Sep
