import SafeJIT.RV.Jit.GenW
import SafeJIT.RV.Jit.GTac

/-! # `jit_compile`: the loop between the passes, which computes the loop facts `lf` from the
facts `nf` of the first pass -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS]

omit G in
theorem jw_a4 {m : Nat} (hm : m < 16) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (4 * m) + 4#64)) = BitVec.ofNat 64 (4 * (m + 1)) := by
  have hb : BitVec.ofNat 64 (4 * m) < 64#64 := by bv_omega
  rw [show 4 * (m + 1) = 4 * m + 4 by omega, ← BitVec.ofNat_add_ofNat]
  generalize BitVec.ofNat 64 (4 * m) = V at hb; bv_decide

set_option maxHeartbeats 8000000 in
/-- The inner loop (`+0x98`): the nibbles `m, …, 15` of `nf[pc]`, in registers only. -/
theorem jw_inner {Φ : Byte → IP} {f : Nat → BitVec 64} : ∀ (d m : Nat) (x : Nat → BitVec 64), m + d = 16 →
    m < 16 → x 0 = 0 → x 10 = 64#64 → x 16 = 15#64 → x 14 = BitVec.ofNat 64 (4 * m) →
    ⊢ textCode -∗ (∀ x', ⌜Clobbers x x' [12, 13, 14, 15]⌝ -∗ WP (AExpr.run ⟨&jit_compile+0xb8#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x98#64, x, f⟩) {{ Φ }}
  | 0, m, x, h, hm, _, _, _, _ => by omega
  | d + 1, m, x, h, hm, r0, r10, r16, r14 => by
    iintro #Hc K
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    sl_regs y hy
    have hcy : Clobbers x y [13, 14, 15] := by rw [← hy]; clobbers
    have y14 : y 14 = BitVec.ofNat 64 (4 * (m + 1)) := by rw [← hy]; simp [updX, r14, jw_a4 hm]
    have y10 : y 10 = 64#64 := by rw [hcy 10 (by decide), r10]
    have y16 : y 16 = 15#64 := by rw [hcy 16 (by decide), r16]
    have y0 : y 0 = 0 := by rw [hcy 0 (by decide), r0]
    clear hy
    have fin : ∀ z, Clobbers y z [12] → ⊢ textCode -∗
        (∀ x', ⌜Clobbers x x' [12, 13, 14, 15]⌝ -∗ WP (AExpr.run ⟨&jit_compile+0xb8#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&jit_compile+0xb4#64, z, f⟩) {{ Φ }} := by
      intro z hcz
      have z14 : z 14 = BitVec.ofNat 64 (4 * (m + 1)) := by rw [hcz 14 (by decide), y14]
      have z10 : z 10 = 64#64 := by rw [hcz 10 (by decide), y10]
      have z16 : z 16 = 15#64 := by rw [hcz 16 (by decide), y16]
      have z0 : z 0 = 0 := by rw [hcz 0 (by decide), y0]
      have hcxz : Clobbers x z [12, 13, 14, 15] := fun r hr => (hcz r (by simp at hr ⊢; omega)).trans
        (hcy r (by simp at hr ⊢; omega))
      iintro #Hc K
      sl_step Hc
      rw [z14, z10]
      by_cases he : m + 1 = 16
      · rw [if_neg (by rw [he]; decide)]
        iapply K; ipureintro; exact hcxz
      · rw [if_pos (by intro h; apply he; have := congrArg BitVec.toNat h; simp at this; omega)]
        iapply jw_inner d (m + 1) z (by omega) (by omega) z0 z10 z16 z14 $$ Hc
        iintro %x' %hc'
        iapply K; ipureintro
        exact fun r hr => (hc' r hr).trans (hcxz r hr)
    sl_step Hc
    sl_cases
    · iapply fin y (fun _ _ => rfl) $$ Hc K
    · sl_step Hc
      iapply fin _ (by clobbers) $$ Hc K
termination_by d => d
decreasing_by omega


set_option maxHeartbeats 8000000 in
/-- The outer loop (`+0x8c`): `lf[i..n)` from `nf[i..n)`, any values. -/
theorem jw_outer {Φ : Byte → IP} {f : Nat → BitVec 64} {n : Nat} {nfp lfp : Addr} {nf : List (BitVec 64)}
    (hn : nf.length = n) (hnb : nfp.toNat + 8 * n < 2 ^ 64) (hna : nfp.toNat % 8 = 0) (hla : lfp.toNat % 8 = 0) :
    ∀ (d i : Nat) (x : Nat → BitVec 64) (lc : List (BitVec 64)), i + d = n → i < n → lc.length = n →
    x 0 = 0 → x 10 = 64#64 → x 16 = 15#64 → x 17 = nfp + BitVec.ofNat 64 (8 * i) →
    x 6 = lfp + BitVec.ofNat 64 (8 * i) → x 28 = nfp + BitVec.ofNat 64 (8 * n) →
    ⊢ textCode -∗ bytesAt nfp rwPerm (wordsBytes nf) -∗ bytesAt lfp rwPerm (wordsBytes lc) -∗
      (∀ x' (lc' : List (BitVec 64)), ⌜Clobbers x x' [6, 11, 12, 13, 14, 15, 17] ∧ lc'.length = n⌝ -∗
        bytesAt nfp rwPerm (wordsBytes nf) -∗ bytesAt lfp rwPerm (wordsBytes lc') -∗
        WP (AExpr.run ⟨&jit_compile+0xc8#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x8c#64, x, f⟩) {{ Φ }}
  | 0, i, x, lc, h, hi, _, _, _, _, _, _, _ => by omega
  | d + 1, i, x, lc, h, hi, hlc, r0, r10, r16, r17, r6, r28 => by
    iintro #Hc Hn Hl K
    ihave ⟨Hn, Hnc⟩ := words_upd nf i nfp (by omega) $$ Hn
    ihave ⟨Hl, Hlc⟩ := words_upd lc i lfp (by omega) $$ Hl
    sl_step Hc with Hn
    all_goals try (rfacts; done)
    sl_step Hc; sl_step Hc
    sl_regs y hy
    have hcy : Clobbers x y [11, 12, 14] := by rw [← hy]; clobbers
    have y14 : y 14 = BitVec.ofNat 64 (4 * 0) := by rw [← hy]; simp [updX]
    iapply jw_inner 16 0 y rfl (by omega) (by rw [hcy 0 (by decide), r0]) (by rw [hcy 10 (by decide), r10])
      (by rw [hcy 16 (by decide), r16]) y14 $$ Hc
    iintro %z %hcz
    have hcxz : Clobbers x z [11, 12, 13, 14, 15] := fun r hr => (hcz r (by simp at hr ⊢; omega)).trans
      (hcy r (by simp at hr ⊢; omega))
    have z6 : z 6 = lfp + BitVec.ofNat 64 (8 * i) := by rw [hcxz 6 (by decide), r6]
    have z17 : z 17 = nfp + BitVec.ofNat 64 (8 * i) := by rw [hcxz 17 (by decide), r17]
    have z28 : z 28 = nfp + BitVec.ofNat 64 (8 * n) := by rw [hcxz 28 (by decide), r28]
    sl_step Hc with Hl
    all_goals try (rfacts; done)
    sl_step Hc; sl_step Hc; sl_step Hc
    ihave Hn : bytesAt nfp rwPerm (wordsBytes (nf.set i nf[i])) $$ [Hn Hnc]
    · iapply Hnc; iexact Hn
    ihave Hl : bytesAt lfp rwPerm (wordsBytes (lc.set i (z 12))) $$ [Hl Hlc]
    · iapply Hlc; iexact Hl
    rw [List.set_getElem_self]
    have hcx : Clobbers x (updX (updX z 17 (z 17 + 8#64)) 6 (z 6 + 8#64)) [6, 11, 12, 13, 14, 15, 17] :=
      fun r hr => by
        have := hcxz r (by simp at hr ⊢; omega)
        simp at hr; simp [updX, hr, this]
    have hl' : (lc.set i (z 12)).length = n := by simp [hlc]
    by_cases hi1 : i + 1 = n
    · have e : z 17 + 8#64 = z 28 := by
        rw [z17, z28, ← hi1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [if_neg (fun h => h e)]
      iapply K $$ %_ %_ %⟨hcx, hl'⟩ Hn Hl
    · have e : ¬ z 17 + 8#64 = z 28 := by
        rw [z17, z28]; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_add] at this; omega
      rw [if_pos e]
      iapply jw_outer hn hnb hna hla d (i + 1) _ (lc.set i (z 12)) (by omega) (by omega) hl'
        (by simp [updX]; rw [hcxz 0 (by decide), r0]; rfl) (by simp [updX]; rw [hcxz 10 (by decide), r10])
        (by simp [updX]; rw [hcxz 16 (by decide), r16])
        (by simp [updX, z17]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
        (by simp [updX, z6]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
        (by simp [updX, z28]) $$ Hc Hn Hl
      iintro %x' %lc' %⟨hc', hl''⟩ Hn Hl
      iapply K $$ %x' %lc' %⟨fun r hr => (hc' r hr).trans (hcx r hr), hl''⟩ Hn Hl
termination_by d => d
decreasing_by omega
end
end SafeJIT.Jit
