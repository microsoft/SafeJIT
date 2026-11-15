import SafeJIT.Jit.Intf.JcSpec
import SafeJIT.Jit.GJcE
import SafeJIT.Sep.Intf.VmCall
import SafeJIT.Jit.Intf.Enter

set_option linter.unusedSectionVars false

/-! # `jit_compile`: the `JH` clause -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.jit_enter_spec.Stmt]
variable [Holds SafeJIT.Jit.jit_has_entry_spec.Stmt]
variable [Holds SafeJIT.Sep.vm_call_spec.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.forget_all_bin.Stmt]
variable [Holds SafeJIT.Jit.ldx_bin.Stmt]
variable [Holds SafeJIT.Jit.li_bin.Stmt]
variable [Holds SafeJIT.Jit.load_stack_bin.Stmt]
variable [Holds SafeJIT.Jit.patch_bin.Stmt]
variable [Holds SafeJIT.Jit.put_bin.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.sdx_bin.Stmt]
variable [Holds SafeJIT.Jit.strategy_spec.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Sep.bo_ret.Stmt]
variable [Holds SafeJIT.Sep.flush_icache_spec.Stmt]
variable [Holds SafeJIT.Sep.free_any.Stmt]
variable [Holds SafeJIT.Sep.loose_eq_spec.Stmt]
variable [Holds SafeJIT.Sep.memcpy_spec.Stmt]
variable [Holds SafeJIT.Sep.memset_spec.Stmt]
variable [Holds SafeJIT.Sep.mmap_spec.Stmt]
variable [Holds SafeJIT.Sep.mprotect_spec.Stmt]
variable [Holds SafeJIT.Sep.munmap_spec.Stmt]
variable [Holds SafeJIT.Sep.strict_eq_spec.Stmt]
variable [Holds SafeJIT.Sep.xmalloc_spec.Stmt]
variable [Holds SafeJIT.Sep.xrealloc_spec.Stmt]
variable [Holds SafeJIT.Jit.jc_dbg.Stmt]
variable [Holds SafeJIT.Jit.jc_fail.Stmt]
attribute [local instance] GDeps.of
theorem objAt_fnRo {p : Addr} {fi : FnInfo} : objAt p (.fn fi) ⊢ fnRo p fi := by
  unfold objAt objRo
  simp only [objRest]
  iintro ⟨-, -, -, -, H, -⟩
  iexact H

/-- The world, opened at a live function: its `os` streams, allocator and body. -/
theorem rtWorld_fnOs {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ ∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ fnBody p fi ∗
      (osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ fnBody p fi -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  simp only [objBody]
  icases Hb with ⟨Hb, Hi⟩
  iexists os
  iframe Hos HS He HA Hb
  iintro Hos HS He HA Hb
  ihave HH := Hcl $$ [Hb Hi]
  · iframe
  iapply rtWorld_open.2
  iexists os; iframe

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
  iintro %⟨hx0, hgp, hsp, hsl, h10, -⟩ #HC #HΦ #Hvm #Ho Hs HW Hg Hj K
  ihave %hpm := (by unfold rtCtx; iintro ⟨%h, -⟩; ipureintro; exact h : rtCtx pm ⊢ ⌜pm.r = true⌝) $$ HC
  ihave #Hc := (by unfold rtCtx; iintro ⟨-, H, -⟩; iexact H : rtCtx pm ⊢ textCode) $$ HC
  ihave #HR := (by unfold rtCtx; iintro ⟨-, -, -, H, -⟩; iexact H : rtCtx pm ⊢ rtRo pm) $$ HC
  ihave #HI := (by unfold rtCtx; iintro ⟨-, -, -, -, -, H⟩; iexact H : rtCtx pm ⊢ roImg pm) $$ HC
  ihave #O12 := vmRo_tj $$ Hvm
  ihave #O13 := vmRo_dj $$ Hvm
  ihave #Hfn := objAt_fnRo $$ Ho
  ihave %hp := objAt_al $$ Ho
  ihave %hfi := fnRo_bnd $$ Hfn
  obtain ⟨-, -, -, -, -⟩ := hfi
  ihave %hwf := objAt_fn $$ Ho
  have hw := hwf.1
  ihave ⟨%os, Hos, HS, He, HA, Hb, Hcl⟩ := rtWorld_fnOs $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hjp, Hjo, Hn, #Hcs⟩
  have hsl' : 1088 ≤ (x 2).toNat := by unfold Sep.jcW at hsl; omega
  ihave ⟨Hlow, Hs⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * Sep.jcW)) (b := x 2 - 1088) 136
    (by unfold Sep.jcW; omega) (by unfold Sep.jcW; bv_omega)).1 $$ Hs
  have hka : x 2 - BitVec.ofNat 64 (8 * Sep.jcW) = x 2 - BitVec.ofNat 64 (8 * (136 + (Sep.jcW - 136))) := by
    unfold Sep.jcW; rfl
  ihave Hlow := slots_mv hka $$ Hlow
  have hfp : p.toNat % 8 = 0 := by
    have : p.toNat % 16 = 0 := by first | exact hp.1 | (rw [h10] at hp; exact hp.1)
    omega
  iapply gjc_main (fb := fb) (k := Sep.jcW - 136) (nj := nj) hx0 hgp hsp hsl' h10 hfp hpm (by omega)
    (by unfold Sep.jcW at hsl ⊢; omega) (by unfold diW tsW Sep.jcW; omega)
    $$ Hc HR HΦ Hfn HI O12 O13 HC Ho [Hca Hlo Hde Hjp Hjo Hn Hcl] Hg Hj Hlow Hs Hos HS He HA Hfb
  · iintro Hos HS He HA Hfb
    iapply Hcl $$ Hos HS He HA
    iexists fb, calls, loops, deopts, j, nb
    iframe; isplitr; · ipureintro; exact hfb
    iexact Hcs
  iintro %x' %f' %⟨hc, hf⟩ HR' Hs Hlow HW Hg Hj
  iapply K $$ %x' %f' %⟨hc, fun r h => hf r (by omega) (by omega) (by omega)⟩ HR' [Hlow Hs] HW Hg Hj
  ihave Hlow := slots_mv hka.symm $$ Hlow
  iapply (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * Sep.jcW)) (b := x 2 - 1088) 136
    (by unfold Sep.jcW; omega) (by unfold Sep.jcW; bv_omega)).2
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
