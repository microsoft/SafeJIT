import JuicySteak.Sep.Perror

/-! # The engine runtime in separation logic

`xmalloc`, `xrealloc`, their out-of-memory exits, `js_error` and `mk_number`. -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

set_option linter.unusedSectionVars false

/-- `"out of memory\n"`. -/
def oomMsg : List Byte := [111, 117, 116, 32, 111, 102, 32, 109, 101, 109, 111, 114, 121, 10]

/-- `"Uncaught "`. -/
def uncMsg : List Byte := [85, 110, 99, 97, 117, 103, 104, 116, 32]

/-- The runtime's read-only data: the out-of-memory and uncaught-error messages. -/
abbrev rtRo (pm : Perm) : IP :=
  iprop(bytesQ &"out of memory\n"#64 .discard pm oomMsg ∗ bytesQ &"Uncaught "#64 .discard pm uncMsg)

set_option maxHeartbeats 4000000 in
/-- The common out-of-memory exit: `fwrite("out of memory\n", 1, 14, stderr); exit(1)`. -/
theorem oom_exit {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} (pc : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hpc : pc = &xmalloc+0x24#64 ∨ pc = &str_new+0x88#64 ∨ pc = &str_value+0x90#64 ∨ pc = &array_new+0xa8#64 ∨
      pc = &install_natives+0xa4#64) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (x 2 - 128) 16 -∗ osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run ⟨pc, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  rcases hpc with rfl | rfl | rfl | rfl | rfl <;>
  ( sl_step Hc with Hpe
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    iapply fwrite_spec (bs := oomMsg) (fd := fe) (by sl_simp; try exact hx0) (by sl_simp; try exact hsp) hout.2.1 (by sl_simp; rfl) hpm $$ Hc [Hs] Hos [HFe] []
    · sl_simp; iexact Hs
    · sl_simp; iexact HFe
    · icases HR with ⟨#HR, -⟩; sl_simp; iexact HR
    iintro %os' %x' %pos' %⟨hc, hs⟩ Hs Hos HFe -
    sl_simp
    sl_step Hc
    sl_step Hc
    have h2 : x' 2 = x 2 := by rw [hc 2 (by decide)]; sl_simp
    ihave ⟨-, Hs⟩ := (slots_split (a := x 2 - 128) (b := x 2 - 80) 6 10 (by bv_omega)).1 $$ Hs
    iapply libc_exit_spec (by sl_simp; rw [hc 0 (by decide)]; sl_simp; try exact hx0)
      (by sl_simp; rw [h2]; exact hsp) (by sl_simp; rw [hc 3 (by decide)]; sl_simp; exact hgp) $$ Hc [Hs] Hos [Hpo Hpe HFo HFe] [HΦ]
    · sl_simp; rw [h2]; iexact Hs
    · iexists po, pe, fo, uo, ao, fe, ue, ae, qo, pos'
      iframe Hpo Hpe HFo HFe
      ipureintro; exact ⟨hout.1.of_same hs, hout.2.1.of_same hs, hout.2.2⟩
    · have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
      sl_simp; (try rw [h0]); iexact HΦ)

/-- The size `xmalloc(n)` asks for: `n`, or `1` if `n = 0`. -/
abbrev xmSize (v : BitVec 64) : Nat := if v = 0 then 1 else v.toNat

/-- The continuation of `xmalloc`. -/
abbrev xmK (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ mblock (x' 10) (xmSize (x 10)) (List.replicate (xmSize (x 10)) 0) -∗
    allocInv -∗ slots (x 2 - 144) 18 -∗ osIs os -∗ stdStreams os -∗ errno -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option maxHeartbeats 4000000 in
theorem xm_tail {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {w : BitVec 64}
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy2 : y 2 = x 2 - 16)
    (hy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → y j = x j) (hn : (y 10).toNat = xmSize (x 10)) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 144) 16 -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 w -∗
      ptsN (x 2 - 16 + 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      xmK x f os Φ -∗ WP (AExpr.run ⟨&xmalloc+0x10#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs H0 H1 Hos HS He HA K
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 144) (b := x 2 - 64) 10 6 (by bv_omega)).1 $$ Hs
  sl_step Hc
  iapply malloc_spec _ f os (by sl_simp; try exact hy0) (by sl_simp; try exact hy3)
    (by sl_simp; rw [hy2]; bv_omega) $$ Hc Hos He HA [H6]
  · sl_simp; rw [hy2, show x 2 - 16 - 48 = x 2 - 64 by bv_omega]; iexact H6
  iintro %x' %hc Hm HA H6 Hos He
  have h2 : x' 2 = x 2 - 16 := by rw [hc 2 (by decide)]; sl_simp; try exact hy2
  have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hy0
  have h3 : x' 3 = gpAddr := by rw [hc 3 (by decide)]; sl_simp; try exact hy3
  sl_simp
  sl_step Hc
  sl_cases hz
  · ihave Hs := (slots_split (a := x 2 - 144) (b := x 2 - 64) 10 6 (by bv_omega)).2 $$ [Hs H6]
    · iframe Hs; sl_simp; rw [hy2, show x 2 - 16 - 48 = x 2 - 64 by bv_omega]; iexact H6
    iapply oom_exit (Φ := Φ) _ h0 h3 (by rw [h2]; bv_omega) hpm (.inl rfl) $$ Hc HR [Hs] Hos HS HΦ
    rw [h2, show x 2 - 16 - 128 = x 2 - 144 by bv_omega]; iexact Hs
  icases Hm with (%hm | Hm)
  · exact absurd hm hz
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hcz : Clobbers x z callerSaved := by
    intro j hj
    rw [← hz]
    by_cases a1 : j = 1
    · subst a1; sl_simp
    by_cases a2 : j = 2
    · subst a2; sl_simp; rw [h2]; bv_omega
    simp only [updX, a1, a2, _root_.false_and, if_false]
    rw [hc j hj]
    simp only [updX, a1, _root_.false_and, if_false]
    exact hy j hj a1 a2
  have hz10 : z 10 = x' 10 := by rw [← hz]; sl_simp
  iapply K $$ %z %hcz [Hm] HA [Hs H6 H0 H1] Hos HS He
  · rw [hz10, ← hn]; iexact Hm
  · iapply (slots_split (a := x 2 - 144) (b := x 2 - 16) 16 2 (by bv_omega)).2
    isplitl [Hs H6]
    · iapply (slots_split (a := x 2 - 144) (b := x 2 - 64) 10 6 (by bv_omega)).2
      iframe Hs; rw [hy2, show x 2 - 16 - 48 = x 2 - 64 by bv_omega]; iexact H6
    iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
    iempintro

set_option maxHeartbeats 4000000 in
/-- `xmalloc(n)` (`400082e8`): a fresh zeroed block of `max n 1` bytes, or exit on out-of-memory. -/
theorem xmalloc_spec {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 144) 18 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ xmK x f os Φ -∗ WP (AExpr.run ⟨&xmalloc#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs Hos HS He HA K
  ihave ⟨Hs, H2⟩ := (slots_split (a := x 2 - 144) (b := x 2 - 16) 16 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, H2⟩ := slots_succ.1 $$ H2
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ H2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h10
  · sl_regs y hy
    iapply xm_tail (y := y) (w := w0) hsp hpm (by rw [← hy]; sl_simp; try exact hx0)
      (by rw [← hy]; sl_simp; try exact hgp) (by rw [← hy]; sl_simp; bv_omega)
      (fun j hj a1 a2 => by rw [← hy]; simp [updX, a2]) (by rw [← hy]; simp [updX, xmSize]; intro h; exact absurd h h10)
      $$ Hc HR HΦ Hs [H0] [H1] Hos HS He HA K
    · sl_simp; iexact H0
    · sl_simp; iexact H1
  · sl_step Hc
    sl_regs y hy
    iapply xm_tail (y := y) (w := w0) hsp hpm (by rw [← hy]; sl_simp; try exact hx0)
      (by rw [← hy]; sl_simp; try exact hgp) (by rw [← hy]; sl_simp; bv_omega)
      (fun j hj a1 a2 => by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
        rw [← hy]; simp [updX, a2, hj])
      (by rw [← hy]; simp [updX, xmSize]; intro h; exact absurd h h10)
      $$ Hc HR HΦ Hs [H0] [H1] Hos HS He HA K
    · sl_simp; iexact H0
    · sl_simp; iexact H1

set_option maxHeartbeats 4000000 in
/-- `xrealloc.part.0` (`400080b4`): the out-of-memory exit of `xrealloc`. -/
theorem oom_part {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (x 2 - 144) 18 -∗ osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run ⟨&xrealloc_part_0#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  ihave ⟨Hs, H2⟩ := (slots_split (a := x 2 - 144) (b := x 2 - 16) 16 2 (by bv_omega)).1 $$ Hs
  ihave ⟨-, H2⟩ := slots_succ.1 $$ H2
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ H2
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply fwrite_spec (bs := oomMsg) (fd := fe) (by sl_simp; try exact hx0) (by sl_simp; bv_omega)
    hout.2.1 (by sl_simp; rfl) hpm $$ Hc [Hs] Hos [HFe] []
  · sl_simp; rw [show x 2 + 18446744073709551600#64 - 128 = x 2 - 144 by bv_omega]; iexact Hs
  · sl_simp; iexact HFe
  · icases HR with ⟨#HR, -⟩; sl_simp; iexact HR
  iintro %os' %x' %pos' %⟨hc, hs⟩ Hs Hos HFe -
  sl_simp
  sl_step Hc
  sl_step Hc
  have h2 : x' 2 = x 2 - 16 := by rw [hc 2 (by decide)]; sl_simp; bv_omega
  ihave ⟨-, Hs⟩ := (slots_split (a := x' 2 - 128) (b := x' 2 - 80) 6 10 (by bv_omega)).1 $$ [Hs]
  · rw [h2, show x 2 - 16 - 128 = x 2 + 18446744073709551600#64 - 128 by bv_omega]; iexact Hs
  have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
  iapply libc_exit_spec (by sl_simp; try exact h0)
    (by sl_simp; rw [h2]; bv_omega) (by sl_simp; rw [hc 3 (by decide)]; sl_simp; exact hgp)
    $$ Hc [Hs] Hos [Hpo Hpe HFo HFe] [HΦ]
  · sl_simp; iexact Hs
  · iexists po, pe, fo, uo, ao, fe, ue, ae, qo, pos'
    iframe Hpo Hpe HFo HFe
    ipureintro; exact ⟨hout.1.of_same hs, hout.2.1.of_same hs, hout.2.2⟩
  · sl_simp; (try rw [h0]); iexact HΦ

/-- The old block passed to `realloc`. -/
abbrev oldBlk (p : Addr) (bs : List Byte) : IP := iprop(⌜p = 0 ∧ bs = []⌝ ∨ mblock p bs.length bs)

theorem oldBlk_freeable {p : Addr} {bs : List Byte} : oldBlk p bs ⊢ freeable p := by
  iintro (⟨%h, -⟩ | H)
  · iexists 0, []; ileft; ipureintro; exact h
  · iapply mblock_freeable $$ H

/-- The continuation of `xrealloc(p, n)` on the block `bs` at `p`: the old block comes back
only if it was kept. -/
abbrev xrK (x f : Nat → BitVec 64) (os : OS) (bs : List Byte) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
    (⌜x' 10 = x 10 ∧ xmSize (x 11) ≤ bs.length⌝ ∗ oldBlk (x 10) bs ∨
      mblock (x' 10) (xmSize (x 11)) (bs ++ List.replicate (xmSize (x 11) - bs.length) 0)) -∗
    allocInv -∗ slots (x 2 - 160) 20 -∗ osIs os -∗ stdStreams os -∗ errno -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option maxHeartbeats 4000000 in
theorem xr_tail {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {w : BitVec 64}
    {bs : List Byte} (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy2 : y 2 = x 2 - 16)
    (hy : ∀ j, j ≠ 1 → j ≠ 2 → j ≠ 11 → y j = x j) (hn : (y 11).toNat = xmSize (x 11)) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 160) 18 -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 w -∗
      ptsN (x 2 - 16 + 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      oldBlk (x 10) bs -∗ xrK x f os bs Φ -∗ WP (AExpr.run ⟨&xrealloc+0x10#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs H0 H1 Hos HS He HA Hold K
  have hy10 : y 10 = x 10 := hy 10 (by decide) (by decide) (by decide)
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 160) (b := x 2 - 96) 8 10 (by bv_omega)).1 $$ Hs
  sl_step Hc
  iapply realloc_spec _ f os (by sl_simp; try exact hy0) (by sl_simp; try exact hy3)
    (by sl_simp; rw [hy2]; bv_omega) bs $$ Hc Hos He HA [H6] [Hold]
  · sl_simp; rw [hy2, show x 2 - 16 - 80 = x 2 - 96 by bv_omega]; iexact H6
  · sl_simp; rw [hy10]; iexact Hold
  iintro %x' %hc Hm HA H6 Hos He
  have h2 : x' 2 = x 2 - 16 := by rw [hc 2 (by decide)]; sl_simp; try exact hy2
  have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hy0
  have h3 : x' 3 = gpAddr := by rw [hc 3 (by decide)]; sl_simp; try exact hy3
  sl_simp
  sl_step Hc
  sl_cases hz
  · sl_step Hc
    ihave Hs := (slots_split (a := x 2 - 160) (b := x 2 - 96) 8 10 (by bv_omega)).2 $$ [Hs H6]
    · iframe Hs; rw [hy2, show x 2 - 16 - 80 = x 2 - 96 by bv_omega]; iexact H6
    iapply oom_part (Φ := Φ) (by sl_simp; try exact h0) (by sl_simp; exact h3)
      (by sl_simp; rw [h2]; bv_omega) hpm $$ Hc HR [Hs] Hos HS HΦ
    sl_simp; rw [h2, show x 2 - 16 - 144 = x 2 - 160 by bv_omega]; iexact Hs
  ihave Hm : iprop(⌜x' 10 = y 10 ∧ (y 11).toNat ≤ bs.length⌝ ∗ oldBlk (y 10) bs ∨
      mblock (x' 10) (y 11).toNat (bs ++ List.replicate ((y 11).toNat - bs.length) 0)) $$ [Hm]
  · icases Hm with (⟨(%hm | %hm), Hold⟩ | Hm)
    · exact absurd hm hz
    · ileft; iframe Hold; ipureintro; exact hm
    · iright; iexact Hm
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz'
  have hcz : Clobbers x z callerSaved := by
    intro j hj
    rw [← hz']
    by_cases a1 : j = 1
    · subst a1; sl_simp
    by_cases a2 : j = 2
    · subst a2; sl_simp; rw [h2]; bv_omega
    simp only [updX, a1, a2, _root_.false_and, if_false]
    rw [hc j hj]
    simp only [updX, a1, _root_.false_and, if_false]
    exact hy j a1 a2 (by rintro rfl; exact hj (by decide))
  have hz10 : z 10 = x' 10 := by rw [← hz']; sl_simp
  iapply K $$ %z %hcz [Hm] HA [Hs H6 H0 H1] Hos HS He
  · rw [hz10, ← hn, ← hy10]; iexact Hm
  · iapply (slots_split (a := x 2 - 160) (b := x 2 - 16) 18 2 (by bv_omega)).2
    isplitl [Hs H6]
    · iapply (slots_split (a := x 2 - 160) (b := x 2 - 96) 8 10 (by bv_omega)).2
      iframe Hs; rw [hy2, show x 2 - 16 - 80 = x 2 - 96 by bv_omega]; iexact H6
    iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
    iempintro

set_option maxHeartbeats 4000000 in
/-- `xrealloc(p, n)` (`4000832c`): grow the block `bs` at `p` to `max n 1` bytes (in place if it
already fits), or exit on out-of-memory. -/
theorem xrealloc_spec {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {bs : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 160) 20 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ oldBlk (x 10) bs -∗ xrK x f os bs Φ -∗ WP (AExpr.run ⟨&xrealloc#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs Hos HS He HA Hold K
  ihave ⟨Hs, H2⟩ := (slots_split (a := x 2 - 160) (b := x 2 - 16) 18 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, H2⟩ := slots_succ.1 $$ H2
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ H2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h11
  · sl_regs y hy
    iapply xr_tail (y := y) (w := w0) hsp hpm (by rw [← hy]; sl_simp; try exact hx0)
      (by rw [← hy]; sl_simp; try exact hgp) (by rw [← hy]; sl_simp; bv_omega)
      (fun j a1 a2 a3 => by rw [← hy]; simp [updX, a2])
      (by rw [← hy]; simp [updX, xmSize]; intro h; exact absurd h h11)
      $$ Hc HR HΦ Hs [H0] [H1] Hos HS He HA Hold K
    · sl_simp; iexact H0
    · sl_simp; iexact H1
  · sl_step Hc
    sl_regs y hy
    iapply xr_tail (y := y) (w := w0) hsp hpm (by rw [← hy]; sl_simp; try exact hx0)
      (by rw [← hy]; sl_simp; try exact hgp) (by rw [← hy]; sl_simp; bv_omega)
      (fun j a1 a2 a3 => by rw [← hy]; simp [updX, a2, a3])
      (by rw [← hy]; simp [updX, xmSize]; intro h; exact absurd h h11)
      $$ Hc HR HΦ Hs [H0] [H1] Hos HS He HA Hold K
    · sl_simp; iexact H0
    · sl_simp; iexact H1

/-- `v` is a NaN-boxed number: a double below the tag space or a tagged int32. -/
def IsNum (v : BitVec 64) : Prop := v < 0xFFF9000000000000#64 ∨ v >>> 48 = 0xFFF9#64

/-- The callee-saved FP registers `fs0..fs11` are preserved. -/
def FKeep (f f' : Nat → BitVec 64) : Prop := ∀ r, (r = 8 ∨ r = 9 ∨ (18 ≤ r ∧ r ≤ 27)) → f' r = f r

/-- `mk_number`'s int32 range bounds `-2^31` and `2^31 - 1`. -/
abbrev mkRo (pm : Perm) : IP :=
  iprop(ptsN &__SDATA_BEGIN__#64 .discard pm 8 0xc1e0000000000000#64 ∗
    ptsN &sdata+0x8#64 .discard pm 8 0x41dfffffffc00000#64)

/-- The continuation of `mk_number`. -/
abbrev mkK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ IsNum (x' 10)⌝ -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

omit G in
theorem FKeep.upd {f g : Nat → BitVec 64} (h : FKeep f g) (v : BitVec 64) : FKeep f (updF g 15 v) := by
  intro r hr; simp only [updF]; rw [if_neg (by omega)]; exact h r hr

omit G in
theorem FKeep.rfl' {f : Nat → BitVec 64} : FKeep f f := fun _ _ => rfl

/-- Tail of `mk_number` at `40008394`: return `a5` unless it collides with the tag space. -/
theorem mkn_394 {x y f g : Nat → BitVec 64} {Φ : Byte → IP} (hy0 : y 0 = 0) (hy1 : y 1 = x 1)
    (hc : Clobbers x y callerSaved) (hg : FKeep f g) :
    ⊢ textCode -∗ mkK x f Φ -∗ WP (AExpr.run ⟨&mk_number+0x40#64, y, g⟩) {{ Φ }} := by
  iintro #Hc K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [hy1]
    iapply K $$ %_ %g
    ipureintro
    refine ⟨Clobbers.trans hc (by unfold callerSaved; clobbers), hg, .inl ?_⟩
    sl_simp; decide
  · sl_step Hc
    rw [hy1]
    iapply K $$ %_ %g
    ipureintro
    refine ⟨Clobbers.trans hc (by unfold callerSaved; clobbers), hg, .inl ?_⟩
    sl_simp
    simpa [updX] using hb

/-- Tail of `mk_number` at `400083c8`: box the int32 in `a0`. -/
theorem mkn_3c8 {x y f g : Nat → BitVec 64} {Φ : Byte → IP} (hy0 : y 0 = 0) (hy1 : y 1 = x 1)
    (hc : Clobbers x y callerSaved) (hg : FKeep f g) :
    ⊢ textCode -∗ mkK x f Φ -∗ WP (AExpr.run ⟨&mk_number+0x74#64, y, g⟩) {{ Φ }} := by
  iintro #Hc K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [hy1]
  iapply K $$ %_ %g
  ipureintro
  refine ⟨Clobbers.trans hc (by unfold callerSaved; clobbers), hg, .inr ?_⟩
  sl_simp
  bv_decide

theorem mk_number_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} (hx0 : x 0 = 0)
    (hpm : pm.r = true) :
    ⊢ textCode -∗ □ mkRo pm -∗ mkK x f Φ -∗ WP (AExpr.run ⟨&mk_number#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #⟨#H1, #H2⟩ K
  sl_step Hc
  sl_step Hc with H1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases b1
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases b2
    · iapply mkn_394 (x := x) (f := f) (by sl_simp; try exact hx0) (by sl_simp)
        (by unfold callerSaved; clobbers) ((FKeep.rfl').upd _) $$ Hc K
    · sl_step Hc
      iapply K $$ %_ %_
      ipureintro
      refine ⟨by unfold callerSaved; clobbers, (FKeep.rfl').upd _, .inl ?_⟩
      sl_simp; decide
  sl_step Hc
  sl_step Hc with H2
  sl_step Hc
  sl_step Hc
  sl_cases b3
  · iapply mkn_394 (x := x) (f := f) (by sl_simp; try exact hx0) (by sl_simp)
      (by unfold callerSaved; clobbers) (((FKeep.rfl').upd _).upd _) $$ Hc K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases b4
  · iapply mkn_394 (x := x) (f := f) (by sl_simp; try exact hx0) (by sl_simp)
      (by unfold callerSaved; clobbers) ((((FKeep.rfl').upd _).upd _).upd _) $$ Hc K
  sl_step Hc
  sl_cases b5
  · iapply mkn_3c8 (x := x) (f := f) (by sl_simp; try exact hx0) (by sl_simp)
      (by unfold callerSaved; clobbers) ((((FKeep.rfl').upd _).upd _).upd _) $$ Hc K
  sl_step Hc
  sl_cases b6
  · iapply mkn_3c8 (x := x) (f := f) (by sl_simp; try exact hx0) (by sl_simp)
      (by unfold callerSaved; clobbers) ((((FKeep.rfl').upd _).upd _).upd _) $$ Hc K
  iapply mkn_394 (x := x) (f := f) (by sl_simp; try exact hx0) (by sl_simp)
    (by unfold callerSaved; clobbers) ((((FKeep.rfl').upd _).upd _).upd _) $$ Hc K

set_option maxHeartbeats 8000000 in
/-- `js_error(fmt, ...)` (`400081cc`): flush `stdout`, print `Uncaught ` and the formatted message
to `stderr`, and exit with status 1. -/
theorem js_error_spec {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm pf : Perm} {dqf : DFrac}
    {fs : List Byte} {ss : List StrR}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1360 ≤ (x 2).toNat)
    (hpm : pm.r = true) (hpf : pf.r = true) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64)
    (hV : ∃ mr, FmtS fs [x 11, x 12, x 13, x 14, x 15, x 16, x 17] ss mr ∧ mr < 2 ^ 64) :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ rtRo pm -∗ slots (x 2 - 1360) 170 -∗ osIs os -∗ stdStreams os -∗
      bytesQ (x 10) dqf pf (fs ++ [0]) -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗ Φ 1 -∗
      WP (AExpr.run ⟨&js_error#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HF #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩
    HB HSs Hbn Hd HΦ
  obtain ⟨ho, he, hpo, hpe⟩ := hout
  ihave ⟨HL, Hs⟩ := (slots_split (a := x 2 - 1360) (b := x 2 - 112) 156 14 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, Hs'⟩ := (slots_split (a := x 2 - 112) (b := x 2 - 56) 7 7 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w6, H6⟩, -⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w7, H7⟩, Hs⟩ := slots_succ.1 $$ Hs'
  ihave ⟨⟨%w8, H8⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w9, H9⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w10, H10⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w11, H11⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w12, H12⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w13, H13⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hpo
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have hy2 : y 2 = x 2 - 112 := by rw [← hy]; sl_simp; bv_omega
  ihave ⟨HL, HT⟩ := (slots_split (a := x 2 - 1360) (b := x 2 - 176) 148 8 (by bv_omega)).1 $$ HL
  iapply fflush_spec (x := y) (by rw [← hy]; sl_simp; try exact hx0) (by rw [hy2]; bv_omega)
    (by rw [← hy]; sl_simp; exact hpo) (fun _ => ho) $$ Hc [HT] Hos [HFo]
  · rw [hy2, show x 2 - 112 - 64 = x 2 - 176 by bv_omega]; iexact HT
  · rw [← hy]; sl_simp; iexact HFo
  iintro %os1 %x1 %⟨hc1, hs1⟩ HT Hos HFo
  have hy1 : y 1 = &js_error+0x40#64 := by rw [← hy]; sl_simp
  have hy10 : y 10 = po := by rw [← hy]; sl_simp
  have h12 : x1 2 = x 2 - 112 := by rw [hc1 2 (by decide), hy2]
  have h10 : x1 0 = 0 := by rw [hc1 0 (by decide), ← hy]; sl_simp; try exact hx0
  have h13 : x1 3 = gpAddr := by rw [hc1 3 (by decide), ← hy]; sl_simp; try exact hgp
  have h19 : x1 9 = x 10 := by rw [hc1 9 (by decide), ← hy]; sl_simp
  rw [hy1, hy10]; sl_simp
  ihave HL := (slots_split (a := x 2 - 1360) (b := x 2 - 176) 148 8 (by bv_omega)).2 $$ [HL HT]
  · iframe HL; rw [hy2, show x 2 - 112 - 64 = x 2 - 176 by bv_omega]; iexact HT
  ihave ⟨HL, HT⟩ := (slots_split (a := x 2 - 1360) (b := x 2 - 240) 140 16 (by bv_omega)).1 $$ HL
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  icases HR with ⟨-, #HU⟩
  iapply fwrite_spec (bs := uncMsg) (fd := fe) (by sl_simp; try exact h10) (by sl_simp; rw [h12]; bv_omega)
    (he.of_same hs1) (by sl_simp; rfl) hpm $$ Hc [HT] Hos [HFe] []
  · sl_simp; rw [h12, show x 2 - 112 - 128 = x 2 - 240 by bv_omega]; iexact HT
  · sl_simp; iexact HFe
  · sl_simp; iexact HU
  iintro %os2 %x2 %pos2 %⟨hc2, hs2⟩ HT Hos HFe -
  sl_simp
  have h22 : x2 2 = x 2 - 112 := by rw [hc2 2 (by decide)]; sl_simp; exact h12
  have h20 : x2 0 = 0 := by rw [hc2 0 (by decide)]; sl_simp; try exact h10
  have h23 : x2 3 = gpAddr := by rw [hc2 3 (by decide)]; sl_simp; exact h13
  have h29 : x2 9 = x 10 := by rw [hc2 9 (by decide)]; sl_simp; exact h19
  have h28 : x2 8 = x 8 := by rw [hc2 8 (by decide)]; sl_simp; rw [hc1 8 (by decide), ← hy]; sl_simp
  ihave HL := (slots_split (a := x 2 - 1360) (b := x 2 - 240) 140 16 (by bv_omega)).2 $$ [HL HT]
  · iframe HL; rw [h12, show x 2 - 112 - 128 = x 2 - 240 by bv_omega]; iexact HT
  sl_step Hc
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  obtain ⟨mr, hV, hmr⟩ := hV
  iapply vfprintf_spec (fs := fs) (ss := ss) (m := mr) (args := [x 11, x 12, x 13, x 14, x 15, x 16, x 17])
    (dqa := .own 1) (pa := rwPerm) (by sl_simp; try exact h20) (by sl_simp; rw [h22]; bv_omega)
    (by sl_simp; bv_omega) hpf rfl h0 hmr hfs pm hpm ⟨mr, hV, le_refl _⟩ (by sl_simp; exact hpe)
    (he.of_same (hs1.trans hs2)) (by sl_simp; rw [h22]; bv_omega)
    $$ Hc HF [HL] Hos [HFe] [HB] [H7 H8 H9 H10 H11 H12 H13] HSs Hbn Hd
  · sl_simp; rw [h22, show x 2 - 112 - 1248 = x 2 - 1360 by bv_omega]; iexact HL
  · sl_simp; iexact HFe
  · sl_simp; rw [h29]; iexact HB
  · sl_simp
    rw [show x 2 + 18446744073709551504#64 + 56#64 = x 2 - 56 by bv_omega]
    simp only [argsAt]
    iframe H7 H8 H9 H10 H11 H12 H13
  iintro %os3 %x3 %f3 %⟨hc3, -, hs3⟩ HL Hos ⟨%fd, %u, %af, %pos, %hfd, HFe⟩ HB HA HSs Hbn Hd
  sl_simp
  have h32 : x3 2 = x 2 - 112 := by rw [hc3 2 (by decide)]; sl_simp; exact h22
  have h30 : x3 0 = 0 := by rw [hc3 0 (by decide)]; sl_simp; try exact h20
  have h33 : x3 3 = gpAddr := by rw [hc3 3 (by decide)]; sl_simp; exact h23
  ihave ⟨HL, HT⟩ := (slots_split (a := x 2 - 1360) (b := x 2 - 256) 138 18 (by bv_omega)).1 $$ [HL]
  · rw [h22, show x 2 - 112 - 1248 = x 2 - 1360 by bv_omega]; iexact HL
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  iapply fputc_spec (fd := fd) (by sl_simp; try exact h30) (by sl_simp; rw [h32]; bv_omega)
    (hfd.of_same hs3) $$ Hc [HT] Hos [HFe]
  · sl_simp; rw [h32, show x 2 - 112 - 144 = x 2 - 256 by bv_omega]; iexact HT
  · sl_simp; iexact HFe
  iintro %os4 %x4 %pos4 %⟨hc4, hs4⟩ HT Hos HFe
  sl_simp
  have h42 : x4 2 = x 2 - 112 := by rw [hc4 2 (by decide)]; sl_simp; exact h32
  have h40 : x4 0 = 0 := by rw [hc4 0 (by decide)]; sl_simp; try exact h30
  have h43 : x4 3 = gpAddr := by rw [hc4 3 (by decide)]; sl_simp; exact h33
  sl_step Hc
  sl_step Hc
  ihave HL := (slots_split (a := x 2 - 1360) (b := x 2 - 256) 138 18 (by bv_omega)).2 $$ [HL HT]
  · iframe HL; iapply slots_mv (by bv_omega) $$ HT
  ihave ⟨-, HL⟩ := (slots_split (a := x 2 - 1360) (b := x 2 - 192) 146 10 (by bv_omega)).1 $$ HL
  have hs := hs1.trans (hs2.trans (hs3.trans hs4))
  iapply libc_exit_spec (by sl_simp; try exact h40) (by sl_simp; rw [h42]; bv_omega)
    (by sl_simp; exact h43) $$ Hc [HL] Hos [Hpo Hpe HFo HFe] [HΦ]
  · sl_simp; rw [h42, show x 2 - 112 - 80 = x 2 - 192 by bv_omega]; iexact HL
  · iexists po, pe, fo, uo, ao, fd, u, af, 0, pos4
    iframe Hpo Hpe HFo HFe
    ipureintro; exact ⟨ho.of_same hs, (hfd.of_same (hs3.trans hs4)), hpo, hpe⟩
  · sl_simp; (try rw [h40]); iexact HΦ

/-- `js_error(fmt)` with a `%`-free format. -/
theorem js_error_lit {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm pf : Perm} {dqf : DFrac}
    {fs : List Byte} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
    (hsl : 1360 ≤ (x 2).toNat) (hpm : pm.r = true) (hpf : pf.r = true) (h0 : 0 ∉ fs) (hp : 37 ∉ fs)
    (hfs : fs.length < 2 ^ 64) :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ rtRo pm -∗ slots (x 2 - 1360) 170 -∗ osIs os -∗ stdStreams os -∗
      bytesQ (x 10) dqf pf (fs ++ [0]) -∗ bnAt eBn -∗ anyBytes eDig 780 -∗ Φ 1 -∗
      WP (AExpr.run ⟨&js_error#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HF #HR Hs Hos HS HB Hbn Hd HΦ
  iapply js_error_spec (ss := []) hx0 hgp hsp hsl hpm hpf h0 hfs ⟨_, by simpa using FmtS.lits (t := []) (ss := []) fs hp (.nil _), hfs⟩
    $$ Hc HF HR Hs Hos HS HB [] Hbn Hd HΦ
  simp only [strsAt]; iempintro

end JuicySteak.Sep
