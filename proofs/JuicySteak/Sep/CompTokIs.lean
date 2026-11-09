/-
`tok_is` (`4000047c`): does a token spell a given punctuator/identifier?
-/
import JuicySteak.Sep.CompTok

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

omit HG in
theorem ti_unframe (s : Addr) : slots (s - 32) 4 ⊢
    (∃ a, sv (s - 32) a) ∗ (∃ a, sv (s - 24) a) ∗ (∃ a, sv (s - 16) a) ∗ (∃ a, sv (s - 8) a) := by
  simp only [slots]
  rw [show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  iintro ⟨H0, H1, H2, H3, -⟩
  iframe

omit HG in
theorem ti_frame (s : Addr) (b c d e : BitVec 64) :
    sv (s - 32) b ∗ sv (s - 24) c ∗ sv (s - 16) d ∗ sv (s - 8) e ⊢ slots (s - 32) 4 := by
  simp only [slots]
  rw [show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  iintro ⟨H0, H1, H2, H3⟩
  isplitl [H0]; · iexists _; iexact H0
  isplitl [H1]; · iexists _; iexact H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  iempintro

set_option maxHeartbeats 16000000 in
/-- `tok_is(t, s)`: only reads the token, its source and `s`; the answer is unconstrained. -/
theorem tok_is_spec (x f : Nat → BitVec 64) {src : Addr} {bs : List Byte} {t : Tok} {p : Perm}
    {s : List Byte} (hp : p.r = true) (hx0 : x 0 = 0)
    (hsp : (x 2).toNat % 16 = 0) (hsl : 32 ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ □ cstrQ src .discard rwPerm bs -∗ □ cstrQ (x 11) .discard p s -∗
      tokAt (x 10) src bs t -∗ slots (x 2 - 32) 4 -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ tokAt (x 10) src bs t -∗ slots (x 2 - 32) 4 -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&tok_is#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #Hb #HS HT Hsl K
  ihave ⟨%ht, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ HT
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  ihave ⟨⟨%a0, S0⟩, ⟨%a1, S9⟩, ⟨%a2, S8⟩, ⟨%a3, S1⟩⟩ := ti_unframe (x 2) $$ Hsl
  sl_step Hc with K0a
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  ihave HT := tokAt_eq.2 $$ [K0 K1 K2 K3 K4 K5 KD]
  · isplitr; · ipureintro; exact ht
    iframe
  sl_cases e0
  rotate_left
  · sl_step Hc
    sl_step Hc
    sl_regs w hw
    iapply K $$ %w %(by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers x x callerSaved)) HT
    iapply ti_frame; iframe
  sl_step Hc
  sl_step Hc with S8
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with S9
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  iapply strlen_spec u f .discard p hp s (by rw [← hu]; sl_simp; try exact hx0) Φ $$ Hc [] [-]
  · rw [show u 10 = x 11 by rw [← hu]; sl_simp]; iexact HS
  iintro - %x3 %⟨hc3, -⟩
  rw [show u 1 &&& ~~~1#64 = &tok_is+0x38#64 by rw [← hu]; sl_simp; try rfl]
  have e8 : x3 8 = x 10 := by rw [hc3 8 (by decide), ← hu]; sl_simp
  have e9 : x3 9 = x 11 := by rw [hc3 9 (by decide), ← hu]; sl_simp
  have e2 : x3 2 = x 2 - 32 := by rw [hc3 2 (by decide), ← hu]; sl_simp; bv_omega
  have eA : Clobbers x x3 (1 :: 2 :: 8 :: 9 :: callerSaved) := by
    have : Clobbers x u (1 :: 2 :: 8 :: 9 :: callerSaved) := by
      rw [← hu]; eclobu (fun _ _ => rfl : Clobbers x x (1 :: 2 :: 8 :: 9 :: callerSaved))
    exact this.trans (hc3.mono fun j hj => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
  ihave ⟨%ht, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ HT
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc with K2a
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  sl_step Hc
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  sl_step Hc
  sl_cases e1
  · sl_step Hc with S1
    all_goals try (rw [e2]; bv_omega)
    sl_step Hc with S8
    all_goals try (rw [e2]; bv_omega)
    sl_step Hc with S9
    all_goals try (rw [e2]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have hA : Clobbers x w (1 :: 2 :: 8 :: 9 :: callerSaved) := by rw [← hw]; eclobu eA
    have hC : Clobbers x w callerSaved :=
      clob_fix (clob_fix (clob_fix (clob_fix hA (by rw [← hw]; sl_simp))
        (by rw [← hw]; sl_simp; rw [e2]; bv_omega)) (by rw [← hw]; sl_simp)) (by rw [← hw]; sl_simp)
    iapply K $$ %w %hC [K0 K1 K2 K3 K4 K5 KD] [S0 S1 S8 S9]
    · iapply tokAt_eq.2; isplitr; · ipureintro; exact ht
      iframe
    · iapply ti_frame; iframe
  sl_step Hc with K1
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply strncmp_spec z f .discard .discard rwPerm p rfl hp (bs.drop t.off) s
    (by rw [← hz]; sl_simp; rw [hc3 0 (by decide), ← hu]; sl_simp; try exact hx0) Φ $$ Hc [] [] [-]
  · rw [show z 10 = src + BitVec.ofNat 64 t.off by rw [← hz]; sl_simp]
    iapply cstr_dropQ t.off (by omega); iexact Hb
  · rw [show z 11 = x 11 by rw [← hz]; sl_simp; exact e9]; iexact HS
  iintro - - %x4 %⟨hc4, -⟩
  rw [show z 1 &&& ~~~1#64 = &tok_is+0x54#64 by rw [← hz]; sl_simp; try rfl]
  have fA : Clobbers x x4 (1 :: 2 :: 8 :: 9 :: callerSaved) := by
    have : Clobbers x z (1 :: 2 :: 8 :: 9 :: callerSaved) := by rw [← hz]; eclobu eA
    exact this.trans (hc4.mono fun j hj => by
      simp only [cmpRegs, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
  have f2 : x4 2 = x 2 - 32 := by rw [hc4 2 (by decide), ← hz]; sl_simp; exact e2
  sl_step Hc
  sl_step Hc with S1
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc with S8
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc with S9
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hA : Clobbers x w (1 :: 2 :: 8 :: 9 :: callerSaved) := by rw [← hw]; eclobu fA
  have hC : Clobbers x w callerSaved :=
    clob_fix (clob_fix (clob_fix (clob_fix hA (by rw [← hw]; sl_simp))
      (by rw [← hw]; sl_simp; rw [f2]; bv_omega)) (by rw [← hw]; sl_simp)) (by rw [← hw]; sl_simp)
  iapply K $$ %w %hC [K0 K1 K2 K3 K4 K5 KD] [S0 S1 S8 S9]
  · iapply tokAt_eq.2; isplitr; · ipureintro; exact ht
    iframe
  · iapply ti_frame; iframe

end JuicySteak.Sep
