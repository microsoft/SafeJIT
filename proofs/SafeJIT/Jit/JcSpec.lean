import SafeJIT.Jit.Intf.JcSpec
import SafeJIT.Jit.Intf.JcFin
import SafeJIT.Sep.Intf.VmCall
import SafeJIT.Jit.Intf.Enter

set_option linter.unusedSectionVars false

/-! # `jit_compile`: the `JH` clause -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.jc_fin.Stmt]
variable [Holds SafeJIT.Jit.jc_fix.Stmt]
variable [Holds SafeJIT.Jit.jc_main.Stmt]
variable [Holds SafeJIT.Jit.jit_enter_spec.Stmt]
variable [Holds SafeJIT.Jit.jit_has_entry_spec.Stmt]
variable [Holds SafeJIT.Sep.vm_call_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `jit_compile(fn)` (`400066c4`): the first clause of `JH`. -/
theorem jit_compile_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
    {ob : List Byte} {p : Addr} {fi : FnInfo} :
    ⊢ ⌜x 0 = 0 ∧ x 3 = gpAddr ∧ (x 2).toNat % 16 = 0 ∧ 8 * Sep.jcW ≤ (x 2).toNat ∧ x 10 = p ∧ nj ≤ 1000⌝ -∗
    □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo E ob -∗ objAt p (.fn fi) -∗
    slots (x 2 - BitVec.ofNat 64 (8 * Sep.jcW)) Sep.jcW -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
    (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ jitOk p fi (x' 10) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * Sep.jcW)) Sep.jcW -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
    WP (AExpr.run ⟨&jit_compile#64, x, f⟩) {{ Φ }} := by
  iintro %⟨hx0, hgp, hsp, hsl, h10, hnj⟩ #HC #HΦ #Hvm #Ho Hs HW Hg Hj K
  ihave %hpm := (by unfold rtCtx; iintro ⟨%h, -⟩; ipureintro; exact h : rtCtx pm ⊢ ⌜pm.r = true⌝) $$ HC
  ihave #Hc := (by unfold rtCtx; iintro ⟨-, H, -⟩; iexact H : rtCtx pm ⊢ textCode) $$ HC
  ihave #HI := (by unfold rtCtx; iintro ⟨-, -, -, -, -, H⟩; iexact H : rtCtx pm ⊢ roImg pm) $$ HC
  ihave #HR := rtCtx_rt $$ HC
  ihave #O12 := vmRo_tj $$ Hvm
  ihave #O13 := vmRo_dj $$ Hvm
  ihave #Hfn := objAt_fnRo $$ Ho
  ihave %hp := objAt_al $$ Ho
  ihave %hwf := objAt_fn $$ Ho
  have hw := hwf.1
  ihave ⟨%os, Hos, HS, He, HA, Hb, Hcl⟩ := rtWorld_fnOs $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hjp, Hjo, Hn, #Hcs⟩
  have hsl' : 960 ≤ (x 2).toNat := by unfold Sep.jcW at hsl; omega
  have hsl2 : 8 * (Sep.jcW - 120 + 120) ≤ (x 2).toNat := by unfold Sep.jcW at hsl ⊢; omega
  have hKd : diW nj ≤ Sep.jcW - 120 + 58 := by unfold diW tsW Sep.jcW; omega
  have ha : x 2 - BitVec.ofNat 64 (8 * Sep.jcW) = x 2 - 960 - BitVec.ofNat 64 (8 * (Sep.jcW - 120)) := by
    unfold Sep.jcW at hsl ⊢; bv_omega
  rw [ha]
  ihave ⟨Hlow, Hs⟩ := (slots_split_top (a := x 2 - 960 - BitVec.ofNat 64 (8 * (Sep.jcW - 120)))
    (b := x 2 - 960) 120 (by unfold Sep.jcW; omega) (by unfold Sep.jcW at hsl ⊢; bv_omega)).1 $$ Hs
  let i : JIn := { fc := fi.fc, consts := fi.consts, tgts := fi.tgts, fb := fb, ics := fi.icsP }
  have hfp : p.toNat % 16 = 0 := by first | exact hp.1 | (rw [h10] at hp; exact hp.1)
  iapply jc_main (i := i) (os := os) (fb := fb) hx0 hgp hsp hsl' h10 hfp hpm
    rfl rfl rfl rfl rfl rfl rfl (by omega) $$ Hc HR HI HΦ Hfn Hs Hos HS He HA Hfb
  iintro %y %g Hsv H8 H16 H24 H384 HJr HW
  iapply jc_fix (i := i) hw (by bv_omega) g $$ Hc HW
  iintro %y' %g' HW
  iapply jc_fin (K := Sep.jcW - 120) p g' hsp hsl2 hKd hfp hpm hw rfl
    (fun a b => ⟨rfl, rfl, rfl, rfl, rfl, rfl, a, b⟩) $$ Hc HC HΦ Ho [] [] Hsv H8 H16 H24 H384 HJr HW Hlow
    [Hcl Hca Hlo Hde Hjp Hjo Hn] Hg Hj
  · rw [show (optA + 12#64 : BitVec 64) = &opt#64 + 12#64 from rfl]; iexact O12
  · rw [show (optA + 13#64 : BitVec 64) = &opt#64 + 13#64 from rfl]; iexact O13
  · iintro Hos HS He HA Hfb
    iapply Hcl $$ Hos HS He HA
    iexists fb, calls, loops, deopts, j, nb
    iframe; isplitr; · ipureintro; exact hfb
    iexact Hcs
  iintro %x' %f' %⟨hc, hf⟩ HR' Hs Hlow HW Hg Hj
  iapply K $$ %x' %f' %⟨hc, fun r h => hf r (by omega) (by omega) (by omega)⟩ HR' [Hlow Hs] HW Hg Hj
  iapply (slots_split_top (a := x 2 - 960 - BitVec.ofNat 64 (8 * (Sep.jcW - 120))) (b := x 2 - 960) 120
    (by unfold Sep.jcW; omega) (by unfold Sep.jcW at hsl ⊢; bv_omega)).2
  iframe Hlow Hs


/-- **The JIT meets its specification `JH`.** -/
theorem jh_holds : textCode ⊢ JH := by
  iintro #Hc
  unfold JH
  isplitl []
  · imodintro; iintro %HG1 %x %f %nj %Φ %pm %E %ob %p %fi
    iapply jit_compile_spec
  isplitl []
  · imodintro; iintro %x %f %Φ %p %fi %pc %⟨h0, h11, hl⟩ HJ K
    iapply jit_has_entry_spec h0 h11 hl $$ Hc HJ K
  · imodintro; iintro %HG1 %x %f %nj %d %Φ %pm %E %ob %p %fi %a %pc %ls %st %n %Bl %rs
    iapply jit_enter_spec

spec_holds vc_holds := by
  iintro #Hc
  ihave #HJ := jh_holds $$ Hc
  iapply vm_call_spec $$ HJ

end
end SafeJIT.Jit
