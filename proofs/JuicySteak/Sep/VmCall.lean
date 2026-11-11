/-
`vm_call` (`40004938`), the safepoint: it collects garbage once enough objects were allocated
since the last collection, then runs `vm_call_body`. The roots are the callee, the VM stack up to
the arguments' end and the globals.
-/
import JuicySteak.Sep.InterpVM

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-- The native stack `gc` may use. -/
def gcW : Nat := 1024

/-- **The collector** `gc(extra, top)`: the roots are `extra`, the values `R` on the VM stack
from `vm_stack` up to `top`, the globals and the constants of all functions. It ends the heap
epoch, keeping the objects of the roots. -/
theorem gc_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {E : Addr} {ob : List Byte}
    {R : List (BitVec 64)} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
    (hsl : 8 * gcW ≤ (x 2).toNat) (hR : (E - 0x800000#64).toNat + 8 * R.length = (x 11).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo E ob -∗ □ valOk (x 10) -∗ vstk (E - 0x800000#64) R -∗
      slots (x 2 - BitVec.ofNat 64 (8 * gcW)) gcW -∗ rtWorld -∗ globalsInv -∗
      (∀ (HG' : HeapGS) (x' f' : Nat → BitVec 64), ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗
        epT HG HG' (x 10 :: R) -∗ vstk (HG := HG') (E - 0x800000#64) R -∗
        slots (x 2 - BitVec.ofNat 64 (8 * gcW)) gcW -∗ rtWorld (HG := HG') -∗
        globalsInv (HG := HG') -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gc#64, x, f⟩) {{ Φ }} := by
  sorry

/-- `gc_count` and `gc_limit`, out of the runtime's world. -/
theorem rtWorld_gcCL : rtWorld ⊢ ∃ c l : BitVec 64, ptsN gcCountA (.own 1) rwPerm 8 c ∗
    ptsN gcLimitA (.own 1) rwPerm 8 l ∗
    (ptsN gcCountA (.own 1) rwPerm 8 c -∗ ptsN gcLimitA (.own 1) rwPerm 8 l -∗ rtWorld) := by
  unfold rtWorld heapInv heapL gcSt
  iintro ⟨%os, Hos, HS, He, HA, ⟨%M, %L, %FS, Hauth, Hm, %hok, Ho, Hfn, ⟨%c, Hc⟩, ⟨%l, Hl⟩, Hr⟩, HR⟩
  iexists c, l
  iframe Hc Hl
  iintro Hc Hl
  iexists os
  iframe Hos HS He HA HR
  iexists M, L, FS
  iframe Hauth Hm Ho Hfn Hr
  isplitr; · ipureintro; exact hok
  isplitl [Hc]; · iexists c; iexact Hc
  iexists l; iexact Hl

/-- Move `vm_call`'s continuation to other registers that agree on the callee-saved ones. -/
theorem vcKR_regs {x y f g : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP}
    (hc : Clobbers x y callerSaved) (h11 : y 11 = x 11) (hg : FKeep f g) :
    vcKR x f nj d m Φ ⊢ vcKR y g nj d m Φ := by
  have h1 : y 1 = x 1 := hc 1 (by decide)
  have h2 : y 2 = x 2 := hc 2 (by decide)
  unfold vcKR
  iintro ⟨%B, %rs, %hB, HL, HK⟩
  iexists B, rs
  isplitr; · ipureintro; rw [h11]; exact hB
  iframe HL
  iintro %HG' %x' %f' %⟨hc', hf'⟩ #T #Hv HL Hm Hs HW
  rw [h1]
  iapply HK $$ %HG' %x' %f' %⟨hc.trans hc', fun r hr => (hf' r hr).trans (hg r hr)⟩ T Hv HL [Hm] [Hs] HW
  · rw [h11]; iexact Hm
  · rw [h2]; iexact Hs

set_option hygiene false in
/-- `Clobbers x w callerSaved` for the `updX` chain `hw` over `x`. -/
local macro "wclob" : tactic => `(tactic| (
  rw [← hw]; intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
  simp [updX, hj]))

set_option maxHeartbeats 8000000 in
/-- **`vm_call` meets its specification**, given the JIT's entry points. -/
theorem vm_call_spec : ⊢ □ JH -∗ VC := by
  iintro #HJH
  iloeb as IH
  ihave #HB := vm_call_body_spec $$ HJH IH
  unfold VC
  imodintro
  iintro %HG %x %f %nj %d %n %Φ %pm %E %ob %vs %hpre #HC #HΦ #HRo #Hv Hvs Hsl Hst ⟨HW, HGl, HJ, HD⟩ HK
  obtain ⟨hx0, hx3, hsp, hsl, hnj, hd, h12, hvl, hal, htop⟩ := hpre
  ihave #Hc := rtCtx_text $$ HC
  have hW : 6 + gcW ≤ vcW nj d := by unfold vcW vcR gcW jcW; omega
  ihave ⟨Hst, H6⟩ := (slots_split_top 6 (by omega) (b := x 2 - 48) (by bv_omega)).1 $$ Hst
  ihave ⟨⟨%w0, H0⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w1, H1⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w2, H2⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w3, H3⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w4, H4⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ H6
  ihave ⟨%c, %l, Hcnt, Hlim, HWc⟩ := rtWorld_gcCL $$ HW
  sl_step Hc with Hcnt
  sl_step Hc with Hlim
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · -- `gc_count >= gc_limit`: collect, with the callee and the VM stack up to the arguments' end
    -- as roots
    unfold vcKR
    icases HK with ⟨%B, %rs, %hB, HL, HK⟩
    have hBE : B = E - 0x800000#64 := by
      obtain ⟨-, h1, h2⟩ := hB
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp; omega
    subst hBE
    ihave Hvs := (vstk_roots rs vs hB.2.1).1 $$ [HL Hvs]
    · iframe
    have hg : 8 * (vcW nj d - 6 - gcW) + 8 * gcW + 48 = 8 * vcW nj d := by omega
    ihave ⟨Hst, Hg⟩ := (slots_split_top gcW (k := vcW nj d - 6) (by omega)
      (b := x 2 - 48 - BitVec.ofNat 64 (8 * gcW)) (by bv_omega)).1 $$ Hst
    sl_step Hc
    sl_step Hc
    sl_step Hc with H1
    sl_step Hc
    sl_regs y hy
    have hy10 : y 10 = x 10 := by rw [← hy]; sl_simp
    have hsh : BitVec.ofNat 64 vs.length <<< 3#6 = BitVec.ofNat 64 (8 * vs.length) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    ihave HW := HWc $$ Hcnt Hlim
    iapply gc_spec (x := y) (f := f) (Φ := Φ) (pm := pm) (E := E) (ob := ob) (R := rs ++ vs)
      (by rw [← hy]; sl_simp; try exact hx0) (by rw [← hy]; sl_simp; try exact hx3)
      (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp; unfold gcW at hW ⊢; bv_omega)
      (by rw [← hy]; sl_simp; have := hB.2.1; simp only [List.length_append]; rw [h12, hsh]; bv_omega)
      $$ HC HΦ HRo [] Hvs [Hg] HW HGl
    · rw [← hy]; sl_simp; iexact Hv
    · iapply slots_mv (by rw [← hy]; sl_simp; bv_omega) $$ Hg
    iintro %HG' %x' %f' %⟨hc, hf⟩ #T Hvs Hg HW HGl
    have hx'0 : x' 0 = 0 := by rw [hc 0 (by decide), ← hy]; sl_simp; try exact hx0
    have hx'3 : x' 3 = gpAddr := by rw [hc 3 (by decide), ← hy]; sl_simp; try exact hx3
    have hx'2 : x' 2 = x 2 - 48 := by rw [hc 2 (by decide), ← hy]; sl_simp; bv_omega
    have hx'8 : x' 8 = x 11 := by rw [hc 8 (by decide), ← hy]; sl_simp
    have hx'9 : x' 9 = x 10 := by rw [hc 9 (by decide), ← hy]; sl_simp
    rw [show y 1 &&& 18446744073709551614#64 = &vm_call+0x50#64 by rw [← hy]; sl_simp]
    sl_step Hc
    sl_step Hc with H4
    sl_step Hc with H1
    sl_step Hc with H5
    sl_step Hc
    sl_step Hc with H3
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have hcz : Clobbers x z callerSaved := by
      intro j hj
      have h1 := hc j hj
      rw [← hy] at h1; rw [← hz]
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
      simp only [updX] at h1 ⊢
      by_cases a1 : j = 1 <;> by_cases a2 : j = 2 <;> by_cases a8 : j = 8 <;> by_cases a9 : j = 9 <;>
        simp [*] at h1 ⊢ <;> bv_omega
    have hz10 : z 10 = x 10 := by rw [← hz]; sl_simp; exact hx'9
    have hz11 : z 11 = x 11 := by rw [← hz]; sl_simp; exact hx'8
    have hz12 : z 12 = x 12 := by rw [← hz]; sl_simp
    have hz2 : z 2 = x 2 := hcz 2 (by decide)
    ihave ⟨HL, Hvs⟩ := (vstk_roots rs vs hB.2.1).2 $$ Hvs
    ihave #Hv' := epT_valOk (HG := HG) (HG' := HG') (v := x 10) (by rw [hy10]; exact List.mem_cons_self) $$ T Hv
    ihave #T' := epT_mono (HG := HG) (HG' := HG') (R := rs) (R' := y 10 :: (rs ++ vs))
      (fun v h => List.mem_cons_of_mem _ (List.mem_append_left _ h)) $$ T
    ihave HK := vcKR_mk (HG := HG) (HG1 := HG') hB $$ T' HL HK
    ihave HK := vcKR_regs (HG := HG') (y := z) (g := f') hcz hz11 hf $$ HK
    unfold VCB
    iapply HB $$ %HG' %z %f' %nj %d %n %Φ %pm %E %ob %vs [] HC HΦ HRo [] [Hvs] [Hsl]
      [Hst Hg H0 H1 H2 H3 H4 H5] [HW HGl HJ HD] HK
    · ipureintro
      refine ⟨hcz 0 (by decide) ▸ hx0, hcz 3 (by decide) ▸ hx3, hz2 ▸ hsp, hz2 ▸ hsl, hnj, hd,
        hz12 ▸ h12, hvl, hz11 ▸ hal, hz11 ▸ htop⟩
    · rw [hz10]; iexact Hv'
    · rw [hz11]; iexact Hvs
    · rw [hz11]; iexact Hsl
    · rw [hz2]
      iapply (slots_split_top 6 (by omega) (b := x 2 - 48) (by bv_omega)).2
      isplitl [Hst Hg]
      · iapply (slots_split_top gcW (k := vcW nj d - 6) (by omega)
          (b := x 2 - 48 - BitVec.ofNat 64 (8 * gcW)) (by bv_omega)).2
        iframe Hst
        iapply slots_mv (by rw [← hy]; sl_simp; bv_omega) $$ Hg
      sl_slots H : slots (x 2 - 48) 6
      iexact H
    · isplitl [HW]; · iexact HW
      isplitl [HGl]; · iexact HGl
      iframe
  · -- the fast path
    sl_step Hc
    sl_step Hc with H4
    sl_step Hc with H5
    sl_step Hc
    sl_step Hc with H3
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have hcz : Clobbers x z callerSaved := by
      intro j hj
      rw [← hz]
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
      simp only [updX]
      by_cases a1 : j = 1 <;> by_cases a2 : j = 2 <;> by_cases a8 : j = 8 <;> by_cases a9 : j = 9 <;>
        simp [*] <;> bv_omega
    have hz10 : z 10 = x 10 := by rw [← hz]; sl_simp
    have hz11 : z 11 = x 11 := by rw [← hz]; sl_simp
    have hz12 : z 12 = x 12 := by rw [← hz]; sl_simp
    have hz2 : z 2 = x 2 := hcz 2 (by decide)
    ihave HW := HWc $$ Hcnt Hlim
    ihave HK := vcKR_regs (y := z) (g := f) hcz hz11 FKeep.rfl' $$ HK
    unfold VCB
    iapply HB $$ %HG %z %f %nj %d %n %Φ %pm %E %ob %vs [] HC HΦ HRo [] [Hvs] [Hsl]
      [Hst H0 H1 H2 H3 H4 H5] [HW HGl HJ HD] HK
    · ipureintro
      refine ⟨hcz 0 (by decide) ▸ hx0, hcz 3 (by decide) ▸ hx3, hz2 ▸ hsp, hz2 ▸ hsl, hnj, hd,
        hz12 ▸ h12, hvl, hz11 ▸ hal, hz11 ▸ htop⟩
    · rw [hz10]; iexact Hv
    · rw [hz11]; iexact Hvs
    · rw [hz11]; iexact Hsl
    · rw [hz2]
      iapply (slots_split_top 6 (by omega) (b := x 2 - 48) (by bv_omega)).2
      iframe Hst
      sl_slots H : slots (x 2 - 48) 6
      iexact H
    · isplitl [HW]; · iexact HW
      isplitl [HGl]; · iexact HGl
      iframe

end JuicySteak.Sep
