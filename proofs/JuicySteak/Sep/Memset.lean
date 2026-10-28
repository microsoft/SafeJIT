/-
`memset` (`src/libc/string.c`) in the separation logic: the first function
ported from the step-indexed `Wp` proofs (`Prog/Spec.lean`).

```
4000d424: andi a1,a1,255      4000d434: sb   a1,0(a5)
          addi a5,a0,0                  addi a5,a5,1
          add  a4,a2,a0                 bne  a5,a4,4000d434
          beq  a2,zero,4000d440 4000d440: jalr zero,0(ra)
```

The loop owns only the bytes it has yet to write; the written prefix is
framed out and returned through the continuation.
-/
import JuicySteak.Sep.Tactic
import JuicySteak.Prog.Spec

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

/-- Ownership of the bytes `bs` at `a`, with protection `p`. -/
def bytesAt (a : Addr) (p : Perm) : List Byte → IP
  | [] => iprop(emp)
  | b :: bs => iprop(ptsN a (.own 1) p 1 b ∗ bytesAt (a + 1) p bs)

theorem memset_loop (f : Nat → BitVec 64) (p : Perm) (hpr : p.r = true) (hpw : p.w = true)
    (Φ : Byte → IP) : ∀ (rest : List Byte) (x : Nat → BitVec 64), rest ≠ [] →
    rest.length < 2 ^ 64 → x 0 = 0 → x 14 = x 15 + BitVec.ofNat 64 rest.length →
    ⊢ textCode -∗ bytesAt (x 15) p rest -∗
      (bytesAt (x 15) p (List.replicate rest.length ((x 11).extractLsb' 0 8)) -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, updX x 15 (x 14), f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x4000d434#64, x, f⟩) {{ Φ }}
  | [], _, hne, _, _, _ => absurd rfl hne
  | b :: rest, x, _, hlen, hx0, h14 => by
    simp only [bytesAt]
    iintro #Hc ⟨Hb, Hr⟩ K
    sl_step Hc with Hb
    sl_step Hc
    sl_step Hc
    rcases rest with _ | ⟨b', rest'⟩
    · have : x 15 + 1#64 = x 14 := by rw [h14]; rfl
      rw [if_neg (fun h => h this)]
      sl_step Hc
      rw [this]
      iapply K
      simp only [List.length_singleton, List.replicate_one, bytesAt]
      iframe Hb
    · have hne : x 15 + 1#64 ≠ x 14 := by
        rw [h14]; simp at hlen ⊢; bv_omega
      rw [if_pos hne]
      have IH := memset_loop f p hpr hpw Φ (b' :: rest') (updX x 15 (x 15 + 1#64)) (by simp)
        (by simp at hlen ⊢; omega) (by simpa using hx0)
        (by simp [h14] at hlen ⊢; bv_omega)
      simp (disch := decide) only [updX_same, updX_ne, updX_updX_same, BitVec.reduceNot] at IH
      iapply IH $$ Hc Hr
      iintro Hr
      iapply K
      simp only [List.length_cons, List.replicate_succ, bytesAt]
      iframe Hb Hr

theorem memset_spec (x f : Nat → BitVec 64) (p : Perm) (hpr : p.r = true) (hpw : p.w = true)
    (bs : List Byte) (hlen : bs.length = (x 12).toNat) (hx0 : x 0 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ bytesAt (x 10) p bs -∗
      (bytesAt (x 10) p (List.replicate bs.length ((x 11).extractLsb' 0 8)) -∗
        ∀ x', ⌜Clobbers x x' [11, 14, 15]⌝ -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x4000d424#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hb K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  simp only [hx0]
  by_cases h0 : x 12 = 0
  · rw [if_pos h0]
    sl_step Hc
    have : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
    subst this
    simp only [List.length_nil, List.replicate_zero]
    iapply K $$ Hb
    ipureintro; clobbers
  · rw [if_neg h0]
    have hne : bs ≠ [] := by
      rintro rfl; apply h0; apply BitVec.eq_of_toNat_eq; simp [← hlen]
    have hc : (x 11 &&& 255#64).extractLsb' 0 8 = (x 11).extractLsb' 0 8 := by bv_decide
    have L := memset_loop f p hpr hpw Φ bs
      (updX (updX (updX x 11 (x 11 &&& 255#64)) 15 (x 10)) 14 (x 12 + x 10)) hne
      (by rw [hlen]; exact (x 12).isLt) (by simpa using hx0)
      (by simp [hlen]; bv_omega)
    simp (disch := decide) only [updX_same, updX_ne, hc, BitVec.reduceNot] at L
    iapply L $$ Hc Hb
    iintro Hb
    iapply K $$ Hb
    ipureintro; clobbers

end JuicySteak.Sep
