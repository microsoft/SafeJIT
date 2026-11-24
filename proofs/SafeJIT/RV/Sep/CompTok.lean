/-
Token-level parser helpers: `accept` (`400013bc`) and `expect` (`400014d8`).
-/
import SafeJIT.RV.Sep.Intf.CompTok
import SafeJIT.RV.Sep.Intf.CompLexD

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Sep.lex_spec.Stmt]
variable [Holds SafeJIT.Sep.strlen_spec.Stmt]
variable [Holds SafeJIT.Sep.strncmp_spec.Stmt]
variable [Holds SafeJIT.Sep.syntax_error_spec.Stmt]

/-- `accept`'s frame: the callees' stack, the scratch token and the saved registers. -/
abbrev acFr (x : Nat → BitVec 64) : IP :=
  iprop(slots (x 2 - 1616) 192 ∗ tokW (x 2 - 80) ∗ sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗
    sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

omit HG in
theorem ac_unframe (s : Addr) : slots (s - 1616) 202 ⊢
    slots (s - 1616) 192 ∗ tokW (s - 80) ∗ (∃ a, sv (s - 32) a) ∗ (∃ a, sv (s - 24) a) ∗
      (∃ a, sv (s - 16) a) ∗ (∃ a, sv (s - 8) a) := by
  iintro H
  ihave ⟨Hs, H⟩ := (slots_split (a := s - 1616) (b := s - 80) 192 10 (by bv_omega)).1 $$ H
  ihave ⟨H6, H⟩ := (slots_split (a := s - 80) (b := s - 32) 6 4 (by bv_omega)).1 $$ H
  ihave H6 := (slots_tokW _).1 $$ H6
  iframe Hs; iframe H6
  simp only [slots]
  rw [show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  ihave ⟨H0, H1, H2, H3, -⟩ := H
  iframe

omit HG in
theorem ac_frame (s : Addr) (a b c d : BitVec 64) :
    slots (s - 1616) 192 ∗ tokW (s - 80) ∗ sv (s - 32) a ∗ sv (s - 24) b ∗ sv (s - 16) c ∗
      sv (s - 8) d ⊢ slots (s - 1616) 202 := by
  iintro ⟨Hs, H6, H0, H1, H2, H3⟩
  iapply (slots_split (a := s - 1616) (b := s - 80) 192 10 (by bv_omega)).2
  iframe Hs
  iapply (slots_split (a := s - 80) (b := s - 32) 6 4 (by bv_omega)).2
  isplitl [H6]; · iapply (slots_tokW _).2; iexact H6
  simp only [slots]
  rw [show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  isplitl [H0]; · iexists _; iexact H0
  isplitl [H1]; · iexists _; iexact H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  iempintro

omit G HG in
theorem cs_join8' (v : BitVec (8 * 8)) : ((BitVec.extractLsb' 32 32 v ++ BitVec.extractLsb' 0 32 v).cast
    (by decide) : BitVec (8 * 8)) = v := cs_join8 v

/-- `expect`'s frame: the callees' stack, the spill slot of `s`, the scratch token, `s0` and `ra`. -/
abbrev exFr (x : Nat → BitVec 64) : IP :=
  iprop(slots (x 2 - 1616) 192 ∗ (∃ a, sv (x 2 - 80) a) ∗ (∃ a, sv (x 2 - 72) a) ∗ tokW (x 2 - 64) ∗
    sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

omit HG in
theorem ex_unframe (s : Addr) : slots (s - 1616) 202 ⊢
    slots (s - 1616) 192 ∗ (∃ a, sv (s - 80) a) ∗ (∃ a, sv (s - 72) a) ∗ tokW (s - 64) ∗
      (∃ a, sv (s - 16) a) ∗ (∃ a, sv (s - 8) a) := by
  iintro H
  ihave ⟨Hs, H⟩ := (slots_split (a := s - 1616) (b := s - 80) 192 10 (by bv_omega)).1 $$ H
  ihave ⟨H2, H⟩ := (slots_split (a := s - 80) (b := s - 64) 2 8 (by bv_omega)).1 $$ H
  ihave ⟨H6, H⟩ := (slots_split (a := s - 64) (b := s - 16) 6 2 (by bv_omega)).1 $$ H
  ihave H6 := (slots_tokW _).1 $$ H6
  iframe Hs
  simp only [slots]
  rw [show s - 80 + 8 = s - 72 by bv_omega, show s - 16 + 8 = s - 8 by bv_omega]
  ihave ⟨A, B, -⟩ := H2
  ihave ⟨C, D, -⟩ := H
  iframe

omit HG in
theorem ex_frame (s : Addr) (c d : BitVec 64) :
    slots (s - 1616) 192 ∗ (∃ a, sv (s - 80) a) ∗ (∃ a, sv (s - 72) a) ∗ tokW (s - 64) ∗
      sv (s - 16) c ∗ sv (s - 8) d ⊢ slots (s - 1616) 202 := by
  iintro ⟨Hs, ⟨%a, A⟩, ⟨%b, B⟩, H6, C, D⟩
  iapply (slots_split (a := s - 1616) (b := s - 80) 192 10 (by bv_omega)).2
  iframe Hs
  iapply (slots_split (a := s - 80) (b := s - 64) 2 8 (by bv_omega)).2
  isplitl [A B]
  · simp only [slots]; rw [show s - 80 + 8 = s - 72 by bv_omega]
    isplitl [A]; · iexists _; iexact A
    isplitl [B]; · iexists _; iexact B
    iempintro
  iapply (slots_split (a := s - 64) (b := s - 16) 6 2 (by bv_omega)).2
  isplitl [H6]
  · iapply (slots_tokW _).2; iexact H6
  simp only [slots]; rw [show s - 16 + 8 = s - 8 by bv_omega]
  isplitl [C]; · iexists _; iexact C
  isplitl [D]; · iexists _; iexact D
  iempintro

section tok
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1616 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hbs : bs.length ≤ 2 ^ 30)
include hx0 hgp hsp hsl hal hbs

set_option maxHeartbeats 8000000 in
/-- `40001418`: `accept` returns `0`. -/
theorem acc_r0 {y g : Nat → BitVec 64} (hy : Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved))
    (h2 : y 2 = x 2 - 80) (hg : FKeep f g) :
    ⊢ textCode -∗ tkK x f Φ fa src bs -∗ acFr x -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
      WP (AExpr.run ⟨&accept+0x5c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc K ⟨Hs, H6, S18, S9, S8, S1⟩ HW HV HT
  sl_step Hc with S8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S9
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc with S18
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hA : Clobbers x w (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by rw [← hw]; eclobu hy
  have hC : Clobbers x w callerSaved :=
    clob_fix (clob_fix (clob_fix (clob_fix (clob_fix hA (by rw [← hw]; sl_simp))
      (by rw [← hw]; sl_simp; rw [h2]; bv_omega)) (by rw [← hw]; sl_simp)) (by rw [← hw]; sl_simp))
      (by rw [← hw]; sl_simp)
  iapply K $$ %w %g %⟨hC, hg⟩ [Hs H6 S18 S9 S8 S1] HW HV
  · iapply ac_frame; iframe
  rw [show x 10 = x 10 from rfl]; iexact HT

set_option maxHeartbeats 16000000 in
/-- `40001444`: `advance(c)` inside `accept`, then return `1`. -/
theorem acc_adv {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (hy : Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved)) (h2 : y 2 = x 2 - 80) (h8 : y 8 = x 10)
    (hg : FKeep f g) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ tkK x f Φ fa src bs -∗ acFr x -∗
      rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗ tokW (x 10 + 32#64) -∗
      tokAt (x 10 + 80#64) src bs t2 -∗ WP (AExpr.run ⟨&accept+0x88#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #HC #HΦ #Hb K ⟨Hs, H6, S18, S9, S8, S1⟩ HW HV HL
    ⟨%v0, %v1, %v2, %v3, %v4, %v5, C0, C1, C2, C3, C4, C5⟩ HN
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%ht2, N0, N1, N2, N3, N4, N5, ND⟩ := tokAt_eq.1 $$ HN
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have v0 : v 0 = 0 := by rw [← hv]; sl_simp; try exact hy0
  have v3 : v 3 = gpAddr := by rw [← hv]; sl_simp; exact hy3
  have v2 : v 2 = x 2 - 80 := by rw [← hv]; sl_simp; exact h2
  have v10 : v 10 = x 2 - 80 := by rw [← hv]; sl_simp; exact h2
  have v11 : v 11 = x 10 := by rw [← hv]; sl_simp; exact h8
  have v8 : v 8 = x 10 := by rw [← hv]; sl_simp; exact h8
  have v1 : v 1 = &accept+0xc4#64 := by rw [← hv]; sl_simp
  have vA : Clobbers x v (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by rw [← hv]; eclobu hy
  iapply lex_spec (x := v) (f := g) v0 v3 (by rw [v2]; bv_omega) (by rw [v2]; bv_omega)
    (by rw [v10]; bv_omega) (by rw [v11]; exact hal) hbs (o := o) (ln := ln) $$ HC HΦ Hb
    [K S18 S9 S8 S1 C0 C1 C2 C3 C4 C5 N0 N1 N2 N3 N4 N5 ND] [Hs] [H6] HV HW [HL]
  rotate_left
  · rw [v2, show x 2 - 80 - 1536 = x 2 - 1616 by bv_omega]; iexact Hs
  · rw [v10]; iexact H6
  · rw [v11]; iexact HL
  simp only [lexK]
  rw [v1, v10, v11, v2, show x 2 - 80 - 1536 = x 2 - 1616 by bv_omega]
  iintro %x' %f' %o' %ln' %tk %⟨hc', hf', h10'⟩ Hs HW HV HL HT
  have e2 : x' 2 = x 2 - 80 := by rw [hc' 2 (by decide), v2]
  have e8 : x' 8 = x 10 := by rw [hc' 8 (by decide), v8]
  have e3 : x' 3 = gpAddr := by rw [hc' 3 (by decide), v3]
  have eA : Clobbers x x' (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) :=
    vA.trans (hc'.mono fun j hj => by simp only [List.mem_cons] at hj ⊢; simp [hj])
  rw [show (&accept+0xc4#64 &&& 18446744073709551614#64 : BitVec 64) = &accept+0xc4#64 by decide]
  ihave ⟨%htk, T0, T1, T2, T3, T4, T5, TD⟩ := tokAt_eq.1 $$ HT
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  ihave ⟨C2a, C2b⟩ := cs_split8 _ _ $$ C2
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  ihave C2 := ptsN_join8 _ _ $$ [C2a C2b]
  · iframe
  ihave ⟨Hfa, ⟨%wl, Hl⟩, HJ0⟩ := (show cpVarsF fa ⊢ iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
    (∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) ∗ joinSt 0) from .rfl) $$ HV
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with S8
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  sl_step Hc with Hl
  all_goals try (rw [e3]; rfl)
  sl_step Hc with S9
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  sl_step Hc with S18
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hA : Clobbers x w (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by rw [← hw]; eclobu eA
  have hC : Clobbers x w callerSaved :=
    clob_fix (clob_fix (clob_fix (clob_fix (clob_fix hA (by rw [← hw]; sl_simp))
      (by rw [← hw]; sl_simp; rw [e2]; bv_omega)) (by rw [← hw]; sl_simp)) (by rw [← hw]; sl_simp))
      (by rw [← hw]; sl_simp)
  iapply K $$ %w %f' %⟨hC, FKeep.trans hg hf'⟩ [Hs T0 T1 T2 T3 T4 T5 S18 S9 S8 S1] HW [Hfa Hl HJ0]
    [HL C0 C1 C2 C3 C4 C5 N0 N1 N2 N3 N4 N5 ND TD]
  · iapply ac_frame; iframe Hs
    isplitl [T0 T1 T2 T3 T4 T5]
    · iexists _, _, _, _, _, _; iframe
    iframe
  · unfold cpVarsF; iframe Hfa HJ0; iexists _; iexact Hl
  unfold cTk; iexists o', ln', t2, tk
  iframe HL
  isplitl [C0 C1 C2 C3 C4 C5 ND]
  · iapply tokAt_eq.2; isplitr; · ipureintro; exact ht2
    iframe
  iapply tokAt_eq.2; isplitr; · ipureintro; exact htk
  iframe

set_option maxHeartbeats 16000000 in

spec_holds accept_spec := by
  iintro #HC #HΦ #Hb #HS K Hsl HW HV HT
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  ihave ⟨Hs, H6, ⟨%a0, S18⟩, ⟨%a1, S9⟩, ⟨%a2, S8⟩, ⟨%a3, S1⟩⟩ := ac_unframe (x 2) $$ Hsl
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with S18
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases e0
  · sl_step Hc with S8
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc with S9
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_regs u hu
    have uA : Clobbers x u (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by
      rw [← hu]; eclobu (fun _ _ => rfl : Clobbers x x (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved))
    have u0 : u 0 = 0 := by rw [← hu]; sl_simp; try exact hx0
    have u2 : u 2 = x 2 - 80 := by rw [← hu]; sl_simp; bv_omega
    have u8 : u 8 = x 10 := by rw [← hu]; sl_simp
    have u9 : u 9 = x 11 := by rw [← hu]; sl_simp
    iapply strlen_spec u f .discard p hp s u0 Φ $$ Hc [] [-]
    · rw [show u 10 = x 11 by rw [← hu]; sl_simp]; iexact HS
    iintro - %x3 %⟨hc3, h310⟩
    rw [show u 1 &&& ~~~1#64 = &accept+0x4c#64 by rw [← hu]; sl_simp; try rfl]
    have e2 : x3 2 = x 2 - 80 := by rw [hc3 2 (by decide), u2]
    have e8 : x3 8 = x 10 := by rw [hc3 8 (by decide), u8]
    have e9 : x3 9 = x 11 := by rw [hc3 9 (by decide), u9]
    have eA : Clobbers x x3 (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := uA.trans (hc3.mono fun j hj => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
    ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
    sl_step Hc
    all_goals try (rw [e8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
    · iframe
    ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
    · iframe
    sl_cases e1
    · sl_step Hc
      all_goals try (rw [e8]; bv_omega)
      sl_step Hc
      sl_step Hc
      sl_regs z hz
      have z0 : z 0 = 0 := by rw [← hz]; sl_simp; rw [hc3 0 (by decide)]; exact u0
      have zA : Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by rw [← hz]; eclobu eA
      have z2 : z 2 = x 2 - 80 := by rw [← hz]; sl_simp; exact e2
      have z8 : z 8 = x 10 := by rw [← hz]; sl_simp; exact e8
      iapply strncmp_spec z f .discard .discard rwPerm p rfl hp (bs.drop t1.off) s z0 Φ $$ Hc [] [] [-]
      · rw [show z 10 = src + BitVec.ofNat 64 t1.off by rw [← hz]; sl_simp]
        iapply cstr_dropQ t1.off (by omega); iexact Hb
      · rw [show z 11 = x 11 by rw [← hz]; sl_simp; exact e9]; iexact HS
      iintro - - %x4 %⟨hc4, -⟩
      rw [show z 1 &&& ~~~1#64 = &accept+0x84#64 by rw [← hz]; sl_simp; try rfl]
      have fA : Clobbers x x4 (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := zA.trans (hc4.mono fun j hj => by
        simp only [cmpRegs, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
      have f2 : x4 2 = x 2 - 80 := by rw [hc4 2 (by decide), z2]
      have f8 : x4 8 = x 10 := by rw [hc4 8 (by decide), z8]
      sl_step Hc
      sl_cases e2
      · sl_regs w hw
        iapply acc_r0 hx0 hgp hsp hsl hal hbs (y := w) (by rw [← hw]; eclobu fA)
          (by rw [← hw]; sl_simp; exact f2) FKeep.rfl' $$ Hc K [Hs H6 S18 S9 S8 S1] HW HV
          [HL K0 K1 K2 K3 K4 K5 KD H2]
        · simp only [acFr]; iframe
        iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL; iframe H2
        iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
        iframe
      sl_regs w hw
      iapply acc_adv hx0 hgp hsp hsl hal hbs (y := w) (o := o) (ln := ln) (t2 := t2)
        (by rw [← hw]; eclobu fA) (by rw [← hw]; sl_simp; exact f2) (by rw [← hw]; sl_simp; exact f8)
        FKeep.rfl' $$ HC HΦ Hb K [Hs H6 S18 S9 S8 S1] HW HV HL [K0 K1 K2 K3 K4 K5] H2
      · simp only [acFr]; iframe
      iexists _, _, _, _, _, _; iframe
    sl_regs w hw
    iapply acc_r0 hx0 hgp hsp hsl hal hbs (y := w) (by rw [← hw]; eclobu eA)
      (by rw [← hw]; sl_simp; exact e2) FKeep.rfl' $$ Hc K [Hs H6 S18 S9 S8 S1] HW HV
      [HL K0 K1 K2 K3 K4 K5 KD H2]
    · simp only [acFr]; iframe
    iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL; iframe H2
    iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
    iframe
  · sl_step Hc
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have hA : Clobbers x w (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers x x (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved))
    have hC : Clobbers x w callerSaved :=
      clob_fix (clob_fix (clob_fix (clob_fix (clob_fix hA (by rw [← hw]; sl_simp))
        (by rw [← hw]; sl_simp; bv_omega)) (by rw [← hw]; sl_simp)) (by rw [← hw]; sl_simp))
        (by rw [← hw]; sl_simp)
    iapply K $$ %w %f %⟨hC, FKeep.rfl'⟩ [Hs H6 S18 S9 S8 S1] HW HV [HL K0a K0b K1 K2 K3 K4 K5 KD H2]
    · iapply ac_frame; iframe
    iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL; iframe H2
    iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
    isplitl [K0a K0b]; · iapply ptsN_join8; iframe
    iframe

set_option maxHeartbeats 16000000 in
/-- `400014f8`: `expect`'s `syntax_error("expected '%s' but got '%.*s'", s, cur.len, cur.start)`. -/
theorem exp_err {y g : Nat → BitVec 64} {p : Perm} {s : List Byte} {t1 : Tok} (hp : p.r = true)
    (hy : Clobbers x y (1 :: 2 :: 8 :: callerSaved)) (h2 : y 2 = x 2 - 80) (h8 : y 8 = x 10)
    (h11 : y 11 = x 11) (hs0 : x 11 ≠ 0) (hsl32 : s.length < 2 ^ 32)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ cstrQ (x 11) .discard p s -∗
      slots (x 2 - 1616) 192 -∗ cpVarsF fa -∗ rtWorld -∗ tokAt (x 10 + 32#64) src bs t1 -∗
      WP (AExpr.run ⟨&expect+0x20#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #HC #HΦ #Hb #HS Hs HV HW HT
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) 384 _ exF_img (by unfold postTextLen; omega) $$ HI
  ihave ⟨%h0s, #HSb⟩ := (show cstrQ (x 11) .discard p s ⊢
    iprop(⌜0 ∉ s⌝ ∗ bytesQ (x 11) .discard p (s ++ [0])) from .rfl) $$ HS
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ HT
  ihave #Hd := cstr_dropQ t1.off (by omega) $$ Hb
  ihave ⟨%h0d, #Hdb⟩ := (show cstrQ (src + BitVec.ofNat 64 t1.off) .discard rwPerm (bs.drop t1.off) ⊢
    iprop(⌜0 ∉ bs.drop t1.off⌝ ∗ bytesQ (src + BitVec.ofNat 64 t1.off) .discard rwPerm
      (bs.drop t1.off ++ [0])) from .rfl) $$ Hd
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  ihave ⟨Hs0, Hs⟩ := (slots_split (a := x 2 - 1616) (b := x 2 - 1520) 12 180 (by bv_omega)).1 $$ Hs
  have v11 : v 11 = x 11 := by rw [← hv]; sl_simp; exact h11
  have v13 : v 13 = src + BitVec.ofNat 64 t1.off := by rw [← hv]; sl_simp
  iapply syntax_error_spec (x := v) (pm := pm) (pf := pm) (dqf := .discard) (fs := exF)
    (ss := [StrR.mk (v 11) .discard p s, StrR.mk (v 13) .discard rwPerm (bs.drop t1.off)])
    (by rw [← hv]; sl_simp; try exact hy0) (by rw [← hv]; sl_simp; exact hy3)
    (by rw [← hv]; sl_simp; rw [h2]; bv_omega) (by rw [← hv]; sl_simp; rw [h2]; bv_omega) hpm
    (by decide +kernel) (by decide)
    (exF_fmt _ _ _ _ p hp s _ (by rw [v11]; exact hs0) (by rw [v13]; exact src_off_ne hsrc (by omega))
      h0s h0d hsl32 (by simp; omega)) $$ HC HV [Hs] HW [HM] [] HΦ
  · rw [← hv]; sl_simp; rw [h2, show x 2 - 80 - 1440 = x 2 - 1520 by bv_omega]; iexact Hs
  · rw [show v 10 = &rodata+0x180#64 by rw [← hv]; sl_simp; try rfl]
    iexact HM
  · simp only [strsAt]; rw [v11, v13]
    isplitl []; · iexact HSb
    isplitl []; · iexact Hdb
    iempintro

set_option maxHeartbeats 16000000 in
/-- `40001538`: `advance(c)` inside `expect`, then return. -/
theorem exp_adv {y g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok}
    (hy : Clobbers x y (1 :: 2 :: 8 :: callerSaved)) (h2 : y 2 = x 2 - 80) (h8 : y 8 = x 10)
    (hg : FKeep f g) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ tkK x f Φ fa src bs -∗ exFr x -∗
      rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗ tokW (x 10 + 32#64) -∗
      tokAt (x 10 + 80#64) src bs t2 -∗ WP (AExpr.run ⟨&expect+0x60#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #HC #HΦ #Hb K ⟨Hs, A80, A72, H6, S8, S1⟩ HW HV HL
    ⟨%v0, %v1, %v2, %v3, %v4, %v5, C0, C1, C2, C3, C4, C5⟩ HN
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%ht2, N0, N1, N2, N3, N4, N5, ND⟩ := tokAt_eq.1 $$ HN
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have v0 : v 0 = 0 := by rw [← hv]; sl_simp; try exact hy0
  have v3 : v 3 = gpAddr := by rw [← hv]; sl_simp; exact hy3
  have v2 : v 2 = x 2 - 80 := by rw [← hv]; sl_simp; exact h2
  have v10 : v 10 = x 2 - 64 := by rw [← hv]; sl_simp; rw [h2]; bv_omega
  have v11 : v 11 = x 10 := by rw [← hv]; sl_simp; exact h8
  have v8 : v 8 = x 10 := by rw [← hv]; sl_simp; exact h8
  have v1 : v 1 = &expect+0x9c#64 := by rw [← hv]; sl_simp
  have vA : Clobbers x v (1 :: 2 :: 8 :: callerSaved) := by rw [← hv]; eclobu hy
  iapply lex_spec (x := v) (f := g) v0 v3 (by rw [v2]; bv_omega) (by rw [v2]; bv_omega)
    (by rw [v10]; bv_omega) (by rw [v11]; exact hal) hbs (o := o) (ln := ln) $$ HC HΦ Hb
    [K A80 A72 S8 S1 C0 C1 C2 C3 C4 C5 N0 N1 N2 N3 N4 N5 ND] [Hs] [H6] HV HW [HL]
  rotate_left
  · rw [v2, show x 2 - 80 - 1536 = x 2 - 1616 by bv_omega]; iexact Hs
  · rw [v10]; iexact H6
  · rw [v11]; iexact HL
  simp only [lexK]
  rw [v1, v10, v11, v2, show x 2 - 80 - 1536 = x 2 - 1616 by bv_omega]
  iintro %x' %f' %o' %ln' %tk %⟨hc', hf', h10'⟩ Hs HW HV HL HT
  have e2 : x' 2 = x 2 - 80 := by rw [hc' 2 (by decide), v2]
  have e8 : x' 8 = x 10 := by rw [hc' 8 (by decide), v8]
  have e3 : x' 3 = gpAddr := by rw [hc' 3 (by decide), v3]
  have eA : Clobbers x x' (1 :: 2 :: 8 :: callerSaved) :=
    vA.trans (hc'.mono fun j hj => by simp only [List.mem_cons] at hj ⊢; simp [hj])
  rw [show (&expect+0x9c#64 &&& 18446744073709551614#64 : BitVec 64) = &expect+0x9c#64 by decide]
  ihave ⟨%htk, T0, T1, T2, T3, T4, T5, TD⟩ := tokAt_eq.1 $$ HT
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  ihave ⟨C2a, C2b⟩ := cs_split8 _ _ $$ C2
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  ihave C2 := ptsN_join8 _ _ $$ [C2a C2b]
  · iframe
  ihave ⟨Hfa, ⟨%wl, Hl⟩, HJ0⟩ := (show cpVarsF fa ⊢ iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
    (∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) ∗ joinSt 0) from .rfl) $$ HV
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with S8
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with Hl
  all_goals try (rw [e3]; rfl)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hA : Clobbers x w (1 :: 2 :: 8 :: callerSaved) := by rw [← hw]; eclobu eA
  have hC : Clobbers x w callerSaved :=
    clob_fix (clob_fix (clob_fix hA (by rw [← hw]; sl_simp))
      (by rw [← hw]; sl_simp; rw [e2]; bv_omega)) (by rw [← hw]; sl_simp)
  iapply K $$ %w %f' %⟨hC, FKeep.trans hg hf'⟩ [Hs A80 A72 T0 T1 T2 T3 T4 T5 S8 S1] HW [Hfa Hl HJ0]
    [HL C0 C1 C2 C3 C4 C5 N0 N1 N2 N3 N4 N5 ND TD]
  · iapply ex_frame; iframe Hs; iframe A80; iframe A72
    isplitl [T0 T1 T2 T3 T4 T5]
    · iexists _, _, _, _, _, _; iframe
    iframe
  · unfold cpVarsF; iframe Hfa HJ0; iexists _; iexact Hl
  unfold cTk; iexists o', ln', t2, tk
  iframe HL
  isplitl [C0 C1 C2 C3 C4 C5 ND]
  · iapply tokAt_eq.2; isplitr; · ipureintro; exact ht2
    iframe
  iapply tokAt_eq.2; isplitr; · ipureintro; exact htk
  iframe

set_option maxHeartbeats 16000000 in

spec_holds expect_spec := by
  iintro #HC #HΦ #Hb #HS K Hsl HW HV HT
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  ihave ⟨Hs, A80, ⟨%a1, A72⟩, H6, ⟨%a2, S8⟩, ⟨%a3, S1⟩⟩ := ex_unframe (x 2) $$ Hsl
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with S8
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_cases e0
  · sl_step Hc
    sl_step Hc with A72
    all_goals try bv_omega
    sl_step Hc
    sl_regs u hu
    have uA : Clobbers x u (1 :: 2 :: 8 :: callerSaved) := by
      rw [← hu]; eclobu (fun _ _ => rfl : Clobbers x x (1 :: 2 :: 8 :: callerSaved))
    have u0 : u 0 = 0 := by rw [← hu]; sl_simp; try exact hx0
    have u2 : u 2 = x 2 - 80 := by rw [← hu]; sl_simp; bv_omega
    have u8 : u 8 = x 10 := by rw [← hu]; sl_simp
    iapply strlen_spec u f .discard p hp s u0 Φ $$ Hc [] [-]
    · rw [show u 10 = x 11 by rw [← hu]; sl_simp]; iexact HS
    iintro - %x3 %⟨hc3, h310⟩
    rw [show u 1 &&& ~~~1#64 = &expect+0x40#64 by rw [← hu]; sl_simp; try rfl]
    have e2 : x3 2 = x 2 - 80 := by rw [hc3 2 (by decide), u2]
    have e8 : x3 8 = x 10 := by rw [hc3 8 (by decide), u8]
    have eA : Clobbers x x3 (1 :: 2 :: 8 :: callerSaved) := uA.trans (hc3.mono fun j hj => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
    ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
    sl_step Hc
    all_goals try (rw [e8]; bv_omega)
    sl_step Hc
    sl_step Hc
    all_goals try (rw [e2]; bv_omega)
    ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
    · iframe
    sl_step Hc
    sl_cases e1
    · sl_regs w hw
      iapply exp_err hx0 hgp hsp hsl hal hbs (y := w) hp (by rw [← hw]; eclobu eA)
        (by rw [← hw]; sl_simp; exact e2) (by rw [← hw]; sl_simp; exact e8) (by rw [← hw]; sl_simp)
        hs0 hsl32 hsrc $$ HC HΦ Hb HS Hs HV HW [K0 K1 K2 K3 K4 K5 KD]
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    sl_step Hc
    all_goals try (rw [e8]; bv_omega)
    sl_step Hc
    sl_regs z hz
    have z0 : z 0 = 0 := by rw [← hz]; sl_simp; rw [hc3 0 (by decide)]; exact u0
    have zA : Clobbers x z (1 :: 2 :: 8 :: callerSaved) := by rw [← hz]; eclobu eA
    have z2 : z 2 = x 2 - 80 := by rw [← hz]; sl_simp; exact e2
    have z8 : z 8 = x 10 := by rw [← hz]; sl_simp; exact e8
    iapply strncmp_spec z f .discard .discard rwPerm p rfl hp (bs.drop t1.off) s z0 Φ $$ Hc [] [] [-]
    · rw [show z 10 = src + BitVec.ofNat 64 t1.off by rw [← hz]; sl_simp]
      iapply cstr_dropQ t1.off (by omega); iexact Hb
    · rw [show z 11 = x 11 by rw [← hz]; sl_simp]; iexact HS
    iintro - - %x4 %⟨hc4, -⟩
    rw [show z 1 &&& ~~~1#64 = &expect+0x58#64 by rw [← hz]; sl_simp; try rfl]
    have fA : Clobbers x x4 (1 :: 2 :: 8 :: callerSaved) := zA.trans (hc4.mono fun j hj => by
      simp only [cmpRegs, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
    have f2 : x4 2 = x 2 - 80 := by rw [hc4 2 (by decide), z2]
    have f8 : x4 8 = x 10 := by rw [hc4 8 (by decide), z8]
    sl_step Hc
    all_goals try (rw [f2]; bv_omega)
    sl_step Hc
    sl_cases e2
    · sl_regs w hw
      iapply exp_err hx0 hgp hsp hsl hal hbs (y := w) hp (by rw [← hw]; eclobu fA)
        (by rw [← hw]; sl_simp; exact f2) (by rw [← hw]; sl_simp; exact f8) (by rw [← hw]; sl_simp)
        hs0 hsl32 hsrc $$ HC HΦ Hb HS Hs HV HW [K0 K1 K2 K3 K4 K5 KD]
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    sl_regs w hw
    iapply exp_adv hx0 hgp hsp hsl hal hbs (y := w) (o := o) (ln := ln) (t2 := t2)
      (by rw [← hw]; eclobu fA) (by rw [← hw]; sl_simp; exact f2) (by rw [← hw]; sl_simp; exact f8)
      FKeep.rfl' $$ HC HΦ Hb K [Hs A80 A72 H6 S8 S1] HW HV HL [K0 K1 K2 K3 K4 K5] H2
    · simp only [exFr]; iframe Hs; iframe A80; isplitl [A72]; · iexists _; iexact A72
      iframe
    iexists _, _, _, _, _, _; iframe
  sl_regs w hw
  iapply exp_err hx0 hgp hsp hsl hal hbs (y := w) hp
    (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers x x (1 :: 2 :: 8 :: callerSaved)))
    (by rw [← hw]; sl_simp; bv_omega) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
    hs0 hsl32 hsrc $$ HC HΦ Hb HS Hs HV HW [K0 K1 K2 K3 K4 K5 KD]
  iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
  iframe

set_option maxHeartbeats 16000000 in

spec_holds advance_spec := by
  iintro #HC #HΦ #Hb Hs HW HV HL ⟨%v0, %v1, %v2, %v3, %v4, %v5, C0, C1, C2, C3, C4, C5⟩ HN K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%ht2, N0, N1, N2, N3, N4, N5, ND⟩ := tokAt_eq.1 $$ HN
  ihave ⟨Hs, Hf⟩ := (slots_split (a := x 2 - 1600) (b := x 2 - 64) 192 8 (by bv_omega)).1 $$ Hs
  ihave ⟨H6, Hf⟩ := (slots_split (a := x 2 - 64) (b := x 2 - 16) 6 2 (by bv_omega)).1 $$ Hf
  ihave H6 := (slots_tokW _).1 $$ H6
  ihave ⟨⟨%a0, S0⟩, ⟨%a1, S1⟩, -⟩ := (show slots (x 2 - 16) 2 ⊢ iprop((∃ w : BitVec (8 * 8),
    ptsN (x 2 - 16) (.own 1) rwPerm 8 w) ∗ (∃ w : BitVec (8 * 8), ptsN (x 2 - 16 + 8) (.own 1) rwPerm 8 w) ∗ emp)
    from .rfl) $$ Hf
  sl_step Hc
  sl_step Hc with S0
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have u0 : v 0 = 0 := by rw [← hv]; sl_simp; try exact hx0
  have u3 : v 3 = gpAddr := by rw [← hv]; sl_simp; exact hgp
  have u2 : v 2 = x 2 - 64 := by rw [← hv]; sl_simp; bv_omega
  have u10 : v 10 = x 2 - 64 := by rw [← hv]; sl_simp; bv_omega
  have u11 : v 11 = x 10 := by rw [← hv]; sl_simp
  have u8 : v 8 = x 10 := by rw [← hv]; sl_simp
  have u1 : v 1 = &advance+0x4c#64 := by rw [← hv]; sl_simp
  have uA : Clobbers x v (1 :: 2 :: 8 :: callerSaved) := by
    rw [← hv]; eclobu (fun _ _ => rfl : Clobbers x x (1 :: 2 :: 8 :: callerSaved))
  iapply lex_spec (x := v) (f := f) u0 u3 (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)
    (by rw [u10]; bv_omega) (by rw [u11]; exact hal) hbs (o := o) (ln := ln) $$ HC HΦ Hb
    [K S0 S1 C0 C1 C2 C3 C4 C5 N0 N1 N2 N3 N4 N5 ND] [Hs] [H6] HV HW [HL]
  rotate_left
  · rw [u2, show x 2 - 64 - 1536 = x 2 - 1600 by bv_omega]; iexact Hs
  · rw [u10]; iexact H6
  · rw [u11]; iexact HL
  simp only [lexK]
  rw [u1, u10, u11, u2, show x 2 - 64 - 1536 = x 2 - 1600 by bv_omega]
  iintro %x' %f' %o' %ln' %tk %⟨hc', hf', h10'⟩ Hs HW HV HL HT
  have e2 : x' 2 = x 2 - 64 := by rw [hc' 2 (by decide), u2]
  have e8 : x' 8 = x 10 := by rw [hc' 8 (by decide), u8]
  have e3 : x' 3 = gpAddr := by rw [hc' 3 (by decide), u3]
  have eA : Clobbers x x' (1 :: 2 :: 8 :: callerSaved) :=
    uA.trans (hc'.mono fun j hj => by simp only [List.mem_cons] at hj ⊢; simp [hj])
  rw [show (&advance+0x4c#64 &&& 18446744073709551614#64 : BitVec 64) = &advance+0x4c#64 by decide]
  ihave ⟨%htk, T0, T1, T2, T3, T4, T5, TD⟩ := tokAt_eq.1 $$ HT
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e2]; bv_omega)
  ihave ⟨C2a, C2b⟩ := cs_split8 _ _ $$ C2
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  ihave C2 := ptsN_join8 _ _ $$ [C2a C2b]
  · iframe
  ihave ⟨Hfa, ⟨%wl, Hl⟩, HJ0⟩ := (show cpVarsF fa ⊢ iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
    (∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) ∗ joinSt 0) from .rfl) $$ HV
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with S0
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with Hl
  all_goals try (rw [e3]; rfl)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hA : Clobbers x w (1 :: 2 :: 8 :: callerSaved) := by rw [← hw]; eclobu eA
  have hC : Clobbers x w callerSaved :=
    clob_fix (clob_fix (clob_fix hA (by rw [← hw]; sl_simp))
      (by rw [← hw]; sl_simp; rw [e2]; bv_omega)) (by rw [← hw]; sl_simp)
  iapply K $$ %w %f' %⟨hC, hf'⟩ [Hs T0 T1 T2 T3 T4 T5 S0 S1] HW [Hfa Hl HJ0]
    [HL C0 C1 C2 C3 C4 C5 N0 N1 N2 N3 N4 N5 ND TD]
  · iapply (slots_split (a := x 2 - 1600) (b := x 2 - 64) 192 8 (by bv_omega)).2; iframe Hs
    iapply (slots_split (a := x 2 - 64) (b := x 2 - 16) 6 2 (by bv_omega)).2
    isplitl [T0 T1 T2 T3 T4 T5]
    · iapply (slots_tokW _).2; iexists _, _, _, _, _, _; iframe
    iapply (show iprop((∃ w : BitVec (8 * 8), ptsN (x 2 - 16) (.own 1) rwPerm 8 w) ∗
      (∃ w : BitVec (8 * 8), ptsN (x 2 - 16 + 8) (.own 1) rwPerm 8 w) ∗ emp) ⊢ slots (x 2 - 16) 2 from .rfl)
    isplitl [S0]; · iexists _; iexact S0
    isplitl [S1]; · iexists _; iexact S1
    iempintro
  · unfold cpVarsF; iframe Hfa HJ0; iexists _; iexact Hl
  unfold cTk; iexists o', ln', t2, tk
  iframe HL
  isplitl [C0 C1 C2 C3 C4 C5 ND]
  · iapply tokAt_eq.2; isplitr; · ipureintro; exact ht2
    iframe
  iapply tokAt_eq.2; isplitr; · ipureintro; exact htk
  iframe

end tok

end SafeJIT.Sep
