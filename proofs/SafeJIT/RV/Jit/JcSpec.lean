import SafeJIT.RV.Jit.Intf.JcSpec
import SafeJIT.RV.Jit.GJcE
import SafeJIT.RV.Jit.JcLoop
import SafeJIT.RV.Sep.Intf.VmCall
import SafeJIT.RV.Jit.Intf.Enter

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

omit G HG in
theorem wb_ones : ∀ k, wordsBytes (List.replicate k (-1 : BitVec 64)) = List.replicate (8 * k) 255
  | 0 => rfl
  | k + 1 => by
    rw [wordsBytes_replicate_succ, wb_ones k, show bytesOf 8 (-1 : BitVec 64) = List.replicate 8 255 by rfl,
      List.replicate_append_replicate]; congr 1; omega

set_option maxHeartbeats 4000000 in
/-- `compile_pass` on the closed world. -/
theorem cp_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fi : FnInfo} {lf nf : List (BitVec 64)}
    {p lfp nfp : Addr} {k nj : Nat} {b12 b13 : BitVec 8}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
    (h10 : x 10 = p) (h11 : x 11 = lfp) (h12 : x 12 = nfp) (hfp : p.toNat % 8 = 0) (hpm : pm.r = true)
    (hlf : lf.length = fi.fc.len) (hnf : nf.length = fi.fc.len)
    (hsk : 8 * (174 + k) ≤ (x 2).toNat) (hkd : diW nj ≤ 96 + k) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ □ roImg pm -∗
      □ ((&opt#64 + 12#64) ↦ₘ{.discard} ⟨rwPerm, b12⟩) -∗ □ ((&opt#64 + 13#64) ↦ₘ{.discard} ⟨rwPerm, b13⟩) -∗
      □ rtCtx pm -∗ □ objAt p (.fn fi) -∗ rtWorld -∗
      globalsInv -∗ joinSt nj -∗ slots (x 2 - BitVec.ofNat 64 (8 * (174 + k))) k -∗
      slots (x 2 - 1392#64) 174 -∗
      mblock lfp (8 * lf.length) (wordsBytes lf) -∗ mblock nfp (8 * nf.length) (wordsBytes nf) -∗
      cpK Φ x f p fi lf lfp nfp k nj -∗
      WP (AExpr.run ⟨&compile_pass#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn #HI #O12 #O13 #HC #Ho HW Hg Hj Hk Hs Ml Mn K
  ihave ⟨%os, Hos, HS, He, HA, Hb, Hcl⟩ := rtWorld_fnOs $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hjp, Hjo, Hn, #Hcs⟩
  iapply gjc_main (fb := fb) (lf := lf) (nf := nf) (k := k) (nj := nj) hx0 hgp hsp h10 h11 h12 hfp hpm hfb hlf
    hnf hsk hkd $$ Hc HR HΦ Hfn HI O12 O13 HC Ho [Hca Hlo Hde Hjp Hjo Hn Hcl] Hg Hj Hk Hs Hos HS He HA Hfb Ml Mn K
  iintro Hos HS He HA Hfb
  iapply Hcl $$ Hos HS He HA
  iexists fb, calls, loops, deopts, j, nb
  iframe; isplitr; · ipureintro; exact hfb
  iexact Hcs

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- `jit_compile`'s common exit (`+0xe4`): free both tables, restore the frame, return. -/
theorem jc_exit {x y f g : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {p lfp nfp r : Addr} {fi : FnInfo}
    (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * 40000 ≤ (x 2).toNat)
    (ey0 : y 0 = 0) (ey3 : y 3 = gpAddr) (ey2 : y 2 = x 2 - 48#64) (ey9 : y 9 = lfp) (ey8 : y 8 = nfp)
    (ey20 : y 20 = r)
    (hclT : Clobbers x y [1, 10, 18, 19, 20, 2, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31, 9, 8])
    (hg : FAgS f g) :
    ⊢ textCode -∗
      (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ jitOk p fi (x' 10) -∗
        slots (x 2 - BitVec.ofNat 64 (8 * Sep.jcW)) Sep.jcW -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗ ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) -∗
      ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      jitOk p fi r -∗
      (∃ lf : List (BitVec 64), ⌜lf.length = fi.fc.len⌝ ∗ mblock lfp (8 * lf.length) (wordsBytes lf)) -∗
      (∃ nf : List (BitVec 64), ⌜nf.length = fi.fc.len⌝ ∗ mblock nfp (8 * nf.length) (wordsBytes nf)) -∗
      slots (x 2 - 1440#64) 174 -∗ slots (x 2 - BitVec.ofNat 64 (8 * Sep.jcW)) (Sep.jcW - 180) -∗ rtWorld -∗
      globalsInv -∗ joinSt nj -∗ WP (AExpr.run ⟨&jit_compile+0xe4#64, y, g⟩) {{ Φ }} := by
  iintro #Hc K Hs_0 Hs_2 Hs_1 Hs_6 Hs_5 Hs_3 Hok HLF HNF Hmid Hlow HW Hg Hj
  icases HLF with ⟨%lf, %hlf, Ml⟩
  icases HNF with ⟨%nf, %hnf, Mn⟩
  sl_steps Hc
  sl_step Hc
  sl_regs w1 hw1
  rcarry hw1
  ihave ⟨HA, HWc⟩ := jd_alloc $$ HW
  ihave Fl := mblock_freeable $$ Ml
  iapply free_any (x := w1) (by rfacts) $$ Hc HA [Fl]
  · rfacts; iexact Fl
  iintro %z1 %hz1 HA
  rcarry hz1
  sl_steps Hc
  sl_step Hc
  sl_regs w2 hw2
  rcarry hw2
  ihave Fn := mblock_freeable $$ Mn
  iapply free_any (x := w2) (by rfacts) $$ Hc HA [Fn]
  · rfacts; iexact Fn
  iintro %z2 %hz2 HA
  rcarry hz2
  ihave HW := HWc $$ HA
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_regs z3 hz3
  rcarry hz3
  sl_step Hc
  rw [r1]
  iapply K $$ %z3 %g %⟨by rret, fun r hr => hg r (by omega) (by omega) (by omega)⟩ [Hok] [Hmid Hlow Hs_0 Hs_1 Hs_2 Hs_3 Hs_5 Hs_6] HW Hg Hj
  · rfacts; iexact Hok
  sl_slots Hf : slots (x 2 - 48#64) 6
  ihave Hmid := (slots_split (a := x 2 - 1440#64) (b := x 2 - 48#64) 174 6 (by bv_omega)).2 $$ [Hmid Hf]
  · iframe
  iapply (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * Sep.jcW)) (b := x 2 - 1440#64) 180
    (by unfold Sep.jcW; omega) (by unfold Sep.jcW; bv_omega)).2
  iframe

omit G HG in
theorem slt_pos {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 65535) (c : (!BitVec.slt 0 (BitVec.ofNat 64 n)) = true) :
    False := by
  have e : (BitVec.ofNat 64 n).toInt = n := by
    rw [BitVec.toInt_eq_toNat_of_lt (x := BitVec.ofNat 64 n) (by simp; omega)]; simp; omega
  have : BitVec.slt 0 (BitVec.ofNat 64 n) = true := by
    rw [BitVec.slt_iff_toInt_lt, e]; simp; omega
  rw [this] at c; exact absurd c (by decide)

macro "sm_eq" : tactic =>
  `(tactic| first | bv_omega | (rfacts; done) | (rfacts; bv_omega) | (unfold Sep.jcW; bv_omega) | (rfacts; unfold Sep.jcW; bv_omega))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `jit_compile(fn)` (`4001089c`): the first clause of `JH`. -/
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
  obtain ⟨b1, b2, b3, b4, b5⟩ := hfi
  have hfp : p.toNat % 8 = 0 := by
    have : p.toNat % 16 = 0 := by first | exact hp.1 | (rw [h10] at hp; exact hp.1)
    omega
  have hkd : diW nj ≤ 96 + (Sep.jcW - 180) := by unfold diW tsW Sep.jcW; omega
  have hjw : 8 * Sep.jcW ≤ (x 2).toNat := hsl
  unfold Sep.jcW at hsl
  -- the stack: `k` slots, 174 for `compile_pass`, the 6 of the frame
  ihave ⟨Hlow, Hs⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * Sep.jcW)) (b := x 2 - 1440#64) 180
    (by unfold Sep.jcW; omega) (by unfold Sep.jcW; bv_omega)).1 $$ Hs
  ihave ⟨Hmid, Hfr⟩ := (slots_split (a := x 2 - 1440#64) (b := x 2 - 48#64) 174 6 (by bv_omega)).1 $$ Hs
  ihave ⟨Hmid, Hx18⟩ := (slots_split (a := x 2 - 1440#64) (b := x 2 - 192#64) 156 18 (by bv_omega)).1 $$ Hmid
  ihave #Hl := fnRo_len $$ Hfn
  ihave ⟨%os, Hos, HS, He, HA, Hb, Hcl⟩ := rtWorld_fnOs $$ Ho HW
  rinit x
  sl_step Hc; sl_step Hc
  sl_step Hc with Hl
  all_goals try (rfacts; done)
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_regs v1 hv1
  rcarry hv1
  have z8 : xmSize (BitVec.signExtend 64 (BitVec.ofNat 32 fi.fc.len) <<< 3#6) = 8 * fi.fc.len := by
    rw [sh3 (by omega), xm_ofNat (by omega) (by omega)]
  iapply xmalloc_spec (x := v1) (f := f) (os := os) (Φ := Φ) (pm := pm) hx0 hgp
    (by rfacts <;> bv_omega) hpm $$ Hc HR HΦ [Hx18] Hos HS He HA
  · iapply slots_mv (by rfacts <;> bv_omega) $$ Hx18
  unfold xmK
  rfacts; rw [z8]
  simp only [BitVec.reduceAnd]
  iintro %y1 %hc1 Ml HA Hx18 Hos HS He
  rcarry hc1
  sl_steps Hc
  sl_step Hc
  sl_regs v2 hv2
  rcarry hv2
  iapply xmalloc_spec (x := v2) (f := f) (os := os) (Φ := Φ) (pm := pm) hx0 hgp
    (by rfacts <;> bv_omega) hpm $$ Hc HR HΦ [Hx18] Hos HS He HA
  · iapply slots_mv (by rfacts <;> bv_omega) $$ Hx18
  unfold xmK
  rfacts; rw [z8]
  simp only [BitVec.reduceAnd]
  iintro %y2 %hc2 Mn HA Hx18 Hos HS He
  rcarry hc2
  sl_steps Hc
  sl_step Hc
  sl_regs v3 hv3
  rcarry hv3
  ihave HW := Hcl $$ Hos HS He HA Hb
  ihave ⟨%hml, Ml16, Mlp, Mlb⟩ := mblock_eq.1 $$ Ml
  iapply memset_spec v3 f rwPerm rfl rfl (List.replicate (8 * fi.fc.len) 0) (by
    rw [List.length_replicate]; rfacts; rw [sh3 (by omega)]; simp; omega) hx0 $$ Hc [Mlb]
  · rfacts; iexact Mlb
  rw [List.length_replicate, r10, r11, r1]
  simp only [BitVec.reduceNot, BitVec.reduceAnd, show BitVec.extractLsb' 0 8 (0 : BitVec 64) = (0 : Byte) from rfl]
  iintro Mlb %y3 %hc3
  ihave Ml : mblock (y1 10) (8 * (List.replicate fi.fc.len (0 : BitVec 64)).length)
      (wordsBytes (List.replicate fi.fc.len 0)) $$ [Ml16 Mlp Mlb]
  · rw [wb_zero]; simp only [List.length_replicate]; iapply mblock_eq.2; iframe; ipureintro; simpa using hml
  rcarry hc3
  sl_steps Hc
  sl_step Hc
  sl_regs v4 hv4
  rcarry hv4
  ihave ⟨%hmn, Mn16, Mnp, Mnb⟩ := mblock_eq.1 $$ Mn
  iapply memset_spec v4 f rwPerm rfl rfl (List.replicate (8 * fi.fc.len) 0) (by
    rw [List.length_replicate]; rfacts; rw [sh3 (by omega)]; simp; omega) hx0 $$ Hc [Mnb]
  · rfacts; iexact Mnb
  rw [List.length_replicate, r10, r11, r1]
  simp only [BitVec.reduceNot, BitVec.reduceAnd, show BitVec.extractLsb' 0 8 (255#64 : BitVec 64) = (255 : Byte) from rfl]
  iintro Mnb %y4 %hc4
  ihave Mn : mblock (y2 10) (8 * (List.replicate fi.fc.len (-1 : BitVec 64)).length)
      (wordsBytes (List.replicate fi.fc.len (-1))) $$ [Mn16 Mnp Mnb]
  · rw [wb_ones]; simp only [List.length_replicate]; iapply mblock_eq.2; iframe; ipureintro; simpa using hmn
  rcarry hc4
  sl_steps Hc
  sl_step Hc
  sl_regs v5 hv5
  rcarry hv5
  ihave Hmid := (slots_split (a := x 2 - 1440#64) (b := x 2 - 192#64) 156 18 (by bv_omega)).2 $$ [Hmid Hx18]
  · iframe Hmid; iapply slots_mv (by bv_omega) $$ Hx18
  iapply cp_spec (x := v5) (lf := List.replicate fi.fc.len 0) (nf := List.replicate fi.fc.len (-1))
    (k := jcW - 180) (nj := nj) (b12 := ob.getD 12 0) (b13 := ob.getD 13 0) hx0 hgp (by rfacts <;> bv_omega)
    (by rfacts) (by rfacts) (by rfacts) hfp hpm (by simp) (by simp) (by rfacts; unfold jcW; bv_omega) hkd
    (lfp := y1 10) (nfp := y2 10)
    $$ Hc HR HΦ Hfn HI O12 O13 HC Ho HW Hg Hj [Hlow] [Hmid] [Ml] [Mn]
  · iapply slots_mv (by rfacts; unfold jcW; bv_omega) $$ Hlow
  · iapply slots_mv (by rfacts <;> bv_omega) $$ Hmid
  · simp only [List.length_replicate]; iexact Ml
  · simp only [List.length_replicate]; iexact Mn
  unfold cpK
  iintro %x1 %f1 %⟨hcx1, hf1⟩ Hok Ml HNF Hmid Hlow HW Hg Hj
  -- the common exit at `+0xe4`: free both tables, restore the frame, return
  iclear Hok
  rcarry hcx1
  sl_step Hc
  rfacts
  rw [sext_ofNat (by omega)]
  sl_cases c
  · exact (slt_pos b1 b2 c).elim
  -- the nibble pass over the (pass-1) nibbles
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs v6 hv6
  rcarry hv6
  icases HNF with ⟨%nf, %hnf, Mn⟩
  simp only [List.length_replicate]
  ihave ⟨%hml', Ml16, Mlp, Mlb⟩ := mblock_eq.1 $$ Ml
  ihave ⟨%hmn', Mn16, Mnp, Mnb⟩ := mblock_eq.1 $$ Mn
  iapply jw_outer (Φ := Φ) (f := f1) (n := fi.fc.len) (nfp := y2 10) (lfp := y1 10) (nf := nf) hnf
    (by have := hmn'.2.2.1; omega) (by have := hmn'.1; omega) (by have := hml'.1; omega)
    fi.fc.len 0 v6 (List.replicate fi.fc.len 0) (by omega) (by omega) (by simp) hx0 (by rfacts) (by rfacts)
    (by rfacts; simp) (by rfacts; simp) (by rfacts; rw [sh3 (by omega), BitVec.add_comm]) $$ Hc Mnb Mlb
  iintro %v7 %lc %⟨hc7, hlc⟩ Mnb Mlb
  rcarry hc7
  ihave Ml : mblock (y1 10) (8 * lc.length) (wordsBytes lc) $$ [Ml16 Mlp Mlb]
  · rw [hlc]; iapply mblock_eq.2; iframe; ipureintro
    simp only [wordsBytes_length, hlc]; exact ⟨hml'.1, hml'.2.1, hml'.2.2.1, trivial⟩
  ihave Mn : mblock (y2 10) (8 * nf.length) (wordsBytes nf) $$ [Mn16 Mnp Mnb]
  · iapply mblock_eq.2; iframe; ipureintro; exact hmn'
  -- pass 2
  sl_steps Hc
  sl_step Hc
  sl_regs v8 hv8
  rcarry hv8
  iapply cp_spec (x := v8) (lf := lc) (nf := nf) (k := Sep.jcW - 180) (nj := nj) (b12 := ob.getD 12 0)
    (b13 := ob.getD 13 0) (lfp := y1 10) (nfp := y2 10) hx0 hgp (by rfacts <;> bv_omega)
    (by rfacts) (by rfacts) (by rfacts) hfp hpm hlc hnf (by rfacts; unfold Sep.jcW; bv_omega) hkd
    $$ Hc HR HΦ Hfn HI O12 O13 HC Ho HW Hg Hj [Hlow] [Hmid] Ml Mn
  · iapply slots_mv (by sm_eq) $$ Hlow
  · iapply slots_mv (by sm_eq) $$ Hmid
  unfold cpK
  iintro %x3 %f3 %⟨hcx3, hf3⟩ Hok Ml HNF Hmid Hlow HW Hg Hj
  rcarry hcx3
  sl_step Hc
  sl_step Hc
  sl_regs v9 hv9
  rcarry hv9
  sl_cases c
  · -- fallback: pass 3 from cleared facts
    sl_steps Hc
    sl_step Hc
    sl_regs v10 hv10
    rcarry hv10
    icases HNF with ⟨%nf2, %hnf2, Mn⟩
    ihave ⟨%hml2, Ml16, Mlp, Mlb⟩ := mblock_eq.1 $$ Ml
    iapply memset_spec v10 f3 rwPerm rfl rfl (wordsBytes lc) (by
      rw [wordsBytes_length]; rfacts; rw [sh3 (by omega)]; simp; omega) hx0 $$ Hc [Mlb]
    · rfacts; iexact Mlb
    rw [wordsBytes_length, hlc]
    rfacts
    simp only [BitVec.reduceNot, BitVec.reduceAnd, show BitVec.extractLsb' 0 8 (0 : BitVec 64) = (0 : Byte) from rfl]
    iintro Mlb %y5 %hc5
    ihave Ml : mblock (y1 10) (8 * (List.replicate fi.fc.len (0 : BitVec 64)).length)
        (wordsBytes (List.replicate fi.fc.len 0)) $$ [Ml16 Mlp Mlb]
    · rw [wb_zero]; simp only [List.length_replicate]; iapply mblock_eq.2; iframe; ipureintro
      simp only [List.length_replicate]; rw [hlc] at hml2; exact ⟨hml2.1, hml2.2.1, hml2.2.2.1, trivial⟩
    rcarry hc5
    sl_steps Hc
    sl_step Hc
    sl_regs v11 hv11
    rcarry hv11
    iapply cp_spec (x := v11) (lf := List.replicate fi.fc.len 0) (nf := nf2) (k := Sep.jcW - 180) (nj := nj)
      (b12 := ob.getD 12 0) (b13 := ob.getD 13 0) (lfp := y1 10) (nfp := y2 10) hx0 hgp
      (by rfacts <;> bv_omega) (by rfacts) (by rfacts) (by rfacts) hfp hpm (by simp) hnf2
      (by rfacts; unfold Sep.jcW; bv_omega) hkd
      $$ Hc HR HΦ Hfn HI O12 O13 HC Ho HW Hg Hj [Hlow] [Hmid] Ml Mn
    · iapply slots_mv (by sm_eq) $$ Hlow
    · iapply slots_mv (by sm_eq) $$ Hmid
    unfold cpK
    iintro %x4 %f4 %⟨hcx4, hf4⟩ Hok Ml HNF Hmid Hlow HW Hg Hj
    rcarry hcx4
    sl_step Hc
    sl_step Hc
    sl_regs v12 hv12
    rcarry hv12
    iapply jc_exit (y := v12) (r := x4 10) (lfp := y1 10) (nfp := y2 10) hsp hsl hx0 hgp (by rfacts; bv_omega)
      (by rfacts) (by rfacts) (by rfacts) hclT
      (fun r h1 h2 h3 => ((hf4 r h1 h2 h3).trans (hf3 r h1 h2 h3)).trans (hf1 r h1 h2 h3))
      $$ Hc K Hs_0 Hs_2 Hs_1 Hs_6 Hs_5 Hs_3 Hok [Ml] HNF [Hmid] [Hlow] HW Hg Hj
    · iexists _; iframe; ipureintro; simp
    · iapply slots_mv (by sm_eq) $$ Hmid
    · iapply slots_mv (by sm_eq) $$ Hlow
  iapply jc_exit (y := v9) (r := x3 10) (lfp := y1 10) (nfp := y2 10) hsp hsl hx0 hgp (by rfacts; bv_omega)
    (by rfacts) (by rfacts) (by rfacts) hclT (fun r h1 h2 h3 => (hf3 r h1 h2 h3).trans (hf1 r h1 h2 h3))
    $$ Hc K Hs_0 Hs_2 Hs_1 Hs_6 Hs_5 Hs_3 Hok [Ml] HNF [Hmid] [Hlow] HW Hg Hj
  · iexists _; iframe; ipureintro; exact hlc
  · iapply slots_mv (by sm_eq) $$ Hmid
  · iapply slots_mv (by sm_eq) $$ Hlow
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
