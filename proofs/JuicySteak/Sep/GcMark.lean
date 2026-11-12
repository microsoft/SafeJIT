/-
`gc_mark(v)` (`40004938`): mark the object of `v`, pushing a newly marked array on the mark stack.
-/
import JuicySteak.Sep.GcInv
import JuicySteak.Sep.SetElem

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-- The continuation of `gc_mark`. -/
abbrev gmK (M : MemF Kind) (L S : List Addr) (C : Option Addr) (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' S' T', ⌜Clobbers x x' callerSaved ∧ (∀ p ∈ S, p ∈ S') ∧ MarkedV M S' (x 10)⌝ -∗
    slots (x 2 - 192) 24 -∗ allocW -∗ markSt M L S' T' C -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option hygiene false in
/-- `Clobbers x w callerSaved` for the `updX` chain `hw` over `x`. -/
local macro "wclob" : tactic => `(tactic| (
  rw [← hw]; intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
  simp [updX, hj]))

set_option hygiene false in
/-- `Clobbers x w callerSaved` for `gc_mark`'s epilogue. -/
local macro "eclob" : tactic => `(tactic| (
  rw [← hw]; intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
  simp only [updX]
  by_cases a1 : j = 1 <;> by_cases a2 : j = 2 <;> by_cases a8 : j = 8 <;> by_cases a9 : j = 9 <;>
    by_cases a18 : j = 18 <;> simp [*] <;> bv_omega))

omit HG in
set_option maxHeartbeats 8000000 in
/-- `4000499c`: push the array `p` on the mark stack, then return. -/
theorem gc_mark_push {x z f : Nat → BitVec 64} {Φ : Byte → IP} {T : List Addr} {cap : Nat} {d : Addr}
    {rest : List Byte} {p : Addr} (hz3 : z 3 = gpAddr) (hz2 : z 2 = x 2 - 32)
    (hz8 : z 8 = p) (hz10 : z 10 = d) (hz11 : z 11 = BitVec.ofNat 64 T.length)
    (hzA : Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved)) (hlt : T.length < cap)
    (hb : (wordsBytes T ++ rest).length = 8 * cap) (hd : d.toNat + 8 * cap < 2 ^ 64)
    (hdal : d.toNat % 16 = 0) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      ptsN gcNA (.own 1) rwPerm 8 (BitVec.ofNat 64 T.length) -∗ bytesAt d rwPerm (wordsBytes T ++ rest) -∗
      (∀ w, ⌜Clobbers x w callerSaved⌝ -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
        ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
        ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
        ptsN gcNA (.own 1) rwPerm 8 (BitVec.ofNat 64 (T ++ [p]).length) -∗
        bytesAt d rwPerm (wordsBytes (T ++ [p]) ++ rest.drop 8) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, w, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x4000499c#64, z, f⟩) {{ Φ }} := by
  iintro #Hc H18 H9 H8 H1 Hn Hb K
  have hr := hb
  simp only [List.length_append, wordsBytes_length] at hr
  ihave ⟨Hb1, -, ⟨%v, Hs⟩, Hb4⟩ := arr_ext_open T rest d T.length (Nat.le_refl _) (by omega) $$ Hb
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hn
  sl_step Hc with H18
  sl_step Hc with H9
  sl_step Hc
  have ea : BitVec.ofNat 64 T.length <<< 3#6 = BitVec.ofNat 64 (8 * T.length) := by
    have : T.length < 2 ^ 61 := by omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
    simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : T.length < 2 ^ 64)]; simp; omega
  rw [hz10, hz11, ea, Nat.sub_self]
  sl_step Hc with Hs
  sl_step Hc with H1
  sl_step Hc with H8
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  rw [hz8]
  iapply K $$ %w [] H18 H9 H8 H1 [Hn] [Hb1 Hs Hb4]
  · ipureintro
    intro j hj
    rw [← hw]
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
    by_cases a1 : j = 1
    · subst a1; sl_simp
    by_cases a2 : j = 2
    · subst a2; sl_simp; bv_omega
    by_cases a8 : j = 8
    · subst a8; sl_simp
    by_cases a9 : j = 9
    · subst a9; sl_simp
    by_cases a18 : j = 18
    · subst a18; sl_simp
    simp only [updX, a1, a2, a8, a9, a18, hj, _root_.false_and, if_false]
    exact hzA j (by simp [callerSaved, a1, a2, a8, a9, a18, hj])
  · simp only [List.length_append, List.length_singleton]; rw [BitVec.ofNat_add]; iexact Hn
  · ihave H := arr_ext_close T (rest.drop (8 * 0 + 8)) d 0 p $$ [Hb1 Hs Hb4]
    · iframe Hb1; simp only [List.replicate, wordsBytes, List.flatMap_nil, Nat.add_zero, Nat.mul_zero]
      sl_simp
      isplitr
      · simp only [bytesQ_nil]; iempintro
      iframe
    simp only [List.replicate, List.append_nil, Nat.mul_zero, Nat.zero_add]
    iexact H

set_option maxHeartbeats 8000000 in
theorem gc_mark_spec {M : MemF Kind} {L FS S T : List Addr} {C : Option Addr}
    {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} (hok : GcOk M L FS)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ slots (x 2 - 192) 24 -∗ allocW -∗
      markSt M L S T C -∗ gmK M L S C x f Φ -∗ WP (AExpr.run ⟨&gc_mark#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hv Hsl HA HM K
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases ht
  · sl_step Hc
    sl_regs w hw
    iapply K $$ %w %S %T [] Hsl HA HM
    ipureintro
    exact ⟨by wclob, fun p h => h, fun t => absurd t ht⟩
  · unfold valOk
    icases Hv with (%hn | %hs | ⟨%k, %ht', #Ho⟩)
    · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
    · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
    have t5 : x 10 <<< 16#6 >>> 16#6 = x 10 &&& ptrMask := by unfold ptrMask; bv_decide
    ihave %hp := objAt_pure $$ Ho
    unfold markSt
    icases HM with ⟨Hauth, Hm, %hT, Hstk⟩
    ihave %hk : ⌜get? M (x 10 &&& ptrMask) = some k⌝ $$ [Hauth]
    · unfold objAt tyIs; icases Ho with ⟨-, #Ht, -⟩
      iapply ghost_map_lookup $$ Hauth Ht
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    cases k with
    | fn fi =>
      ihave #Ht := objAt_ty_imm (k := .fn fi) trivial $$ Ho
      simp only [Kind.code]
      rw [t5]
      sl_step Hc with Ht
      sl_step Hc; sl_step Hc; sl_step Hc
      rw [if_neg (by decide)]
      sl_step Hc; sl_step Hc
      rw [if_pos (by decide)]
      repeat sl_step Hc
      sl_regs w hw
      sl_slots H : slots (x 2 - 192) 24
      iapply K $$ %w %S %T [] [H] HA [Hauth Hm Hstk]
      · ipureintro
        refine ⟨by eclob, fun p h => h, fun _ k' hk' hc => ?_⟩
        rw [hk] at hk'; cases hk'; exact absurd hc id
      · iexact H
      · unfold markSt; iframe Hauth Hm Hstk; ipureintro; exact hT
    | nat =>
      ihave #Ht := objAt_ty_imm (k := .nat) trivial $$ Ho
      simp only [Kind.code]
      rw [t5]
      sl_step Hc with Ht
      sl_step Hc; sl_step Hc; sl_step Hc
      rw [if_neg (by decide)]
      sl_step Hc; sl_step Hc
      rw [if_pos (by decide)]
      repeat sl_step Hc
      sl_regs w hw
      sl_slots H : slots (x 2 - 192) 24
      iapply K $$ %w %S %T [] [H] HA [Hauth Hm Hstk]
      · ipureintro
        refine ⟨by eclob, fun p h => h, fun _ k' hk' hc => ?_⟩
        rw [hk] at hk'; cases hk'; exact absurd hc id
      · iexact H
      · unfold markSt; iframe Hauth Hm Hstk; ipureintro; exact hT
    | str cs =>
      icases mark_open (L := L) hk trivial $$ Hm with ⟨Hty, Hh, Hcl⟩
      simp only [Kind.code]
      rw [t5]
      sl_step Hc with Hty
      sl_step Hc; sl_step Hc; sl_step Hc
      rw [if_pos (by decide)]
      sl_step Hc with Hh
      sl_step Hc
      rw [mhdr_bit0 hok.2.2.2.2]
      by_cases hm : x 10 &&& ptrMask ∈ S
      · simp only [hm, if_true]
        sl_step Hc
        rw [if_pos (by decide)]
        repeat sl_step Hc
        sl_regs w hw
        sl_slots H : slots (x 2 - 192) 24
        icases Hcl with ⟨Hcl, -⟩
        iapply K $$ %w %S %T [] [H] HA [Hauth Hcl Hty Hh Hstk]
        · ipureintro
          exact ⟨by eclob, fun p h => h, fun _ _ _ _ => hm⟩
        · iexact H
        · unfold markSt; iframe Hauth Hstk
          isplitl [Hcl Hty Hh]
          · iapply Hcl $$ Hty Hh
          · ipureintro; exact hT
      · simp only [hm, if_false]
        sl_step Hc
        rw [if_neg (by decide)]
        sl_step Hc
        sl_step Hc with Hh
        sl_step Hc
        rw [if_pos (by decide)]
        repeat sl_step Hc
        sl_regs w hw
        sl_slots H : slots (x 2 - 192) 24
        icases Hcl with ⟨-, Hcl⟩
        iapply K $$ %w %((x 10 &&& ptrMask) :: S) %T [] [H] HA [Hauth Hcl Hty Hh Hstk]
        · ipureintro
          exact ⟨by eclob, fun p h => List.mem_cons_of_mem _ h, fun _ _ _ _ => List.mem_cons_self⟩
        · iexact H
        · unfold markSt; iframe Hauth Hstk
          isplitl [Hcl Hty Hh]
          · simp only [markT]; iapply Hcl $$ %trivial Hty Hh
          · ipureintro; exact hT
    | arr =>
      icases mark_open (L := L) hk trivial $$ Hm with ⟨Hty, Hh, Hcl⟩
      simp only [Kind.code]
      rw [t5]
      sl_step Hc with Hty
      sl_step Hc; sl_step Hc; sl_step Hc
      rw [if_pos (by decide)]
      sl_step Hc with Hh
      sl_step Hc
      rw [mhdr_bit0 hok.2.2.2.2]
      by_cases hm : x 10 &&& ptrMask ∈ S
      · simp only [hm, if_true]
        sl_step Hc
        rw [if_pos (by decide)]
        repeat sl_step Hc
        sl_regs w hw
        sl_slots H : slots (x 2 - 192) 24
        icases Hcl with ⟨Hcl, -⟩
        iapply K $$ %w %S %T [] [H] HA [Hauth Hcl Hty Hh Hstk]
        · ipureintro
          exact ⟨by eclob, fun p h => h, fun _ _ _ _ => hm⟩
        · iexact H
        · unfold markSt; iframe Hauth Hstk
          isplitl [Hcl Hty Hh]
          · iapply Hcl $$ Hty Hh
          · ipureintro; exact hT
      · simp only [hm, if_false]
        sl_step Hc
        rw [if_neg (by decide)]
        sl_step Hc
        sl_step Hc with Hh
        sl_step Hc
        rw [if_neg (by decide)]
        icases Hcl with ⟨-, Hcl⟩
        ihave Hm := Hcl $$ %trivial Hty Hh
        simp only [markT]
        unfold mstk
        icases Hstk with ⟨%cap, %d, %rest, %hc, Hcap, Hn, Hsk, Hb⟩
        unfold mblock
        icases Hb with ⟨%hdm, Hdh, Hdp, Hdb⟩
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc with Hn
        sl_step Hc with Hcap
        sl_step Hc with Hsk
        sl_step Hc
        sl_cases hb
        · have hc8 := hdm.2.2.1
          have hTc : T.length = cap := by
            have := congrArg BitVec.toNat hb
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at this
            exact this
          unfold mpad
          icases Hdp with ⟨%hpad, Hdp1, Hdp2⟩
          unfold allocW
          icases HA with ⟨%os, Hos, HS, He, HA⟩
          ihave ⟨%hpm, -, #HR, -⟩ := rtCtx_open $$ HC
          sl_step Hc
          sl_step Hc
          sl_step Hc with Hcap
          sl_step Hc
          sl_regs z hz
          have hz2 : z 2 = x 2 - 32 := by rw [← hz]; sl_simp; bv_omega
          have hzA : Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by
            rw [← hz]; eclobu (fun _ _ => rfl)
          have hz11 : xmSize (z 11) = 16 * cap := by
            have e : z 11 = BitVec.ofNat 64 (16 * cap) := by
              rw [← hz]; sl_simp; rw [← hTc]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
              simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
              rw [Nat.mod_eq_of_lt (by omega : T.length < 2 ^ 64)]; simp; omega
            rw [e]; unfold xmSize
            rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
            simp; omega
          iapply xrealloc_spec (bs := wordsBytes T ++ rest) (by rw [← hz]; sl_simp; try exact hx0)
            (by rw [← hz]; sl_simp; exact hgp) (by rw [hz2]; bv_omega) hpm
            $$ Hc HR HΦ [Hsl] Hos HS He HA [Hdh Hdp1 Hdp2 Hdb]
          · rw [hz2, show x 2 - 32 - 160 = x 2 - 192 by bv_omega]; iexact Hsl
          · iright; unfold mblock mpad
            rw [show z 10 = d by rw [← hz]; sl_simp, hdm.2.2.2]
            iframe; ipureintro; exact ⟨⟨hdm.1, hdm.2.1, hdm.2.2.1, rfl⟩, hpad⟩
          iintro %z' %hcz Hm HA Hsl Hos HS He
          icases Hm with (⟨%hm, -⟩ | Hm)
          · exfalso; have := hm.2; rw [hz11, hdm.2.2.2] at this; omega
          rw [hz11]
          sl_ret hz
          have hz'A : Clobbers x z' (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) :=
            hzA.trans (hcz.mono fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))))
          have h'3 : z' 3 = gpAddr := (hz'A 3 (by decide)).trans hgp
          have h'0 : z' 0 = 0 := (hz'A 0 (by decide)).trans hx0
          rw [hdm.2.2.2, List.append_assoc]
          unfold mblock
          icases Hm with ⟨%hdm', Hdh, Hdp, Hdb⟩
          sl_step Hc with Hn
          sl_step Hc with Hsk
          sl_step Hc
          sl_regs u hu
          have ecap : BitVec.ofNat 64 T.length <<< 1#6 = BitVec.ofNat 64 (2 * cap) := by
            rw [hTc]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
            simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
            rw [Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]; simp; omega
          rw [ecap]
          have hr := hdm.2.2.2
          simp only [List.length_append, wordsBytes_length] at hr
          have hu2 : u 2 = x 2 - 32 := by rw [← hu]; sl_simp; rw [hcz 2 (by decide), hz2]
          iapply gc_mark_push (T := T) (cap := 2 * cap) (d := z' 10)
            (rest := rest ++ List.replicate (8 * cap) 0) (p := x 10 &&& ptrMask)
            (by rw [← hu]; sl_simp; exact h'3) hu2
            (by rw [← hu]; sl_simp; rw [hcz 8 (by decide), ← hz]; sl_simp)
            (by rw [← hu]; sl_simp) (by rw [← hu]; sl_simp)
            (by rw [← hu]; eclobu hz'A) (by omega)
            (by simp only [List.length_append, wordsBytes_length, List.length_replicate]; omega)
            (by have := hdm'.2.2.1; omega) hdm'.1 hsp
            $$ Hc Hs_3 Hs_1 Hs_0 Hs_2 Hn [Hdb]
          · rw [show 16 * cap - 8 * cap = 8 * cap by omega]; iexact Hdb
          iintro %w %hw H18 H9 H8 H1 Hn Hdb
          sl_slots H : slots (x 2 - 192) 24
          iapply K $$ %w %((x 10 &&& ptrMask) :: S) %(T ++ [x 10 &&& ptrMask]) [] [H] [Hos HS He HA]
            [Hauth Hm Hcap Hn Hsk Hdh Hdp Hdb]
          · ipureintro
            exact ⟨hw, fun p h => List.mem_cons_of_mem _ h, fun _ _ _ _ => List.mem_cons_self⟩
          · iexact H
          · unfold allocW; iexists os; iframe
          · unfold markSt mstk mblock
            iframe Hauth Hm
            isplitr
            · ipureintro
              intro q hq
              rcases List.mem_append.1 hq with hq | hq
              · exact hT q hq
              · rw [List.mem_singleton.1 hq]; exact .inl hk
            iexists 2 * cap, z' 10, (rest ++ List.replicate (8 * cap) 0).drop 8
            rw [show 8 * (2 * cap) = 16 * cap by omega]
            iframe Hcap Hn Hsk Hdh Hdp Hdb
            ipureintro
            refine ⟨⟨by simp; omega, by omega⟩, hdm'.1, hdm'.2.1, hdm'.2.2.1, ?_⟩
            simp only [List.length_append, wordsBytes_length, List.length_drop, List.length_singleton,
              List.length_replicate]
            omega
        · sl_regs z hz
          have hlt : T.length < cap := by
            have := hdm.2.2.1
            rcases Nat.lt_or_ge T.length cap with h | h
            · exact h
            · exact absurd (by rw [show T.length = cap by omega]) hb
          iapply gc_mark_push (T := T) (cap := cap) (d := d) (rest := rest) (p := x 10 &&& ptrMask)
            (by rw [← hz]; sl_simp; exact hgp) (by rw [← hz]; sl_simp; bv_omega) (by rw [← hz]; sl_simp)
            (by rw [← hz]; sl_simp) (by rw [← hz]; sl_simp) (by rw [← hz]; eclobu (fun _ _ => rfl))
            hlt hdm.2.2.2 hdm.2.2.1 hdm.1 hsp
            $$ Hc Hs_3 Hs_1 Hs_0 Hs_2 Hn Hdb
          iintro %w %hw H18 H9 H8 H1 Hn Hdb
          sl_slots H : slots (x 2 - 192) 24
          iapply K $$ %w %((x 10 &&& ptrMask) :: S) %(T ++ [x 10 &&& ptrMask]) [] [H] HA
            [Hauth Hm Hcap Hn Hsk Hdh Hdp Hdb]
          · ipureintro
            exact ⟨hw, fun p h => List.mem_cons_of_mem _ h, fun _ _ _ _ => List.mem_cons_self⟩
          · iexact H
          · unfold markSt mstk mblock
            iframe Hauth Hm
            isplitr
            · ipureintro
              intro q hq
              rcases List.mem_append.1 hq with hq | hq
              · exact hT q hq
              · rw [List.mem_singleton.1 hq]; exact .inl hk
            iexists cap, d, rest.drop 8
            have hr := hdm.2.2.2
            simp only [List.length_append, wordsBytes_length] at hr
            iframe Hcap Hn Hsk Hdh Hdp Hdb
            ipureintro
            refine ⟨⟨by simp; omega, hc.2⟩, hdm.1, hdm.2.1, hdm.2.2.1, ?_⟩
            simp only [List.length_append, wordsBytes_length, List.length_drop, List.length_singleton]
            omega

    | obj =>
      icases mark_open (L := L) hk trivial $$ Hm with ⟨Hty, Hh, Hcl⟩
      simp only [Kind.code]
      rw [t5]
      sl_step Hc with Hty
      sl_step Hc; sl_step Hc; sl_step Hc
      rw [if_neg (by decide)]
      sl_step Hc; sl_step Hc
      first | rw [if_neg (by decide)] | rw [if_pos (by decide)]
      sl_step Hc with Hh
      sl_step Hc
      rw [mhdr_bit0 hok.2.2.2.2]
      by_cases hm : x 10 &&& ptrMask ∈ S
      · simp only [hm, if_true]
        sl_step Hc
        rw [if_pos (by decide)]
        repeat sl_step Hc
        sl_regs w hw
        sl_slots H : slots (x 2 - 192) 24
        icases Hcl with ⟨Hcl, -⟩
        iapply K $$ %w %S %T [] [H] HA [Hauth Hcl Hty Hh Hstk]
        · ipureintro
          exact ⟨by eclob, fun p h => h, fun _ _ _ _ => hm⟩
        · iexact H
        · unfold markSt; iframe Hauth Hstk
          isplitl [Hcl Hty Hh]
          · iapply Hcl $$ Hty Hh
          · ipureintro; exact hT
      · simp only [hm, if_false]
        sl_step Hc
        rw [if_neg (by decide)]
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc with Hh
        icases Hcl with ⟨-, Hcl⟩
        ihave Hm := Hcl $$ %trivial Hty Hh
        simp only [markT]
        unfold mstk
        icases Hstk with ⟨%cap, %d, %rest, %hc, Hcap, Hn, Hsk, Hb⟩
        unfold mblock
        icases Hb with ⟨%hdm, Hdh, Hdp, Hdb⟩
        sl_step Hc with Hn
        sl_step Hc with Hcap
        sl_step Hc with Hsk
        sl_step Hc
        sl_cases hb
        · have hc8 := hdm.2.2.1
          have hTc : T.length = cap := by
            have := congrArg BitVec.toNat hb
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at this
            exact this
          unfold mpad
          icases Hdp with ⟨%hpad, Hdp1, Hdp2⟩
          unfold allocW
          icases HA with ⟨%os, Hos, HS, He, HA⟩
          ihave ⟨%hpm, -, #HR, -⟩ := rtCtx_open $$ HC
          sl_step Hc
          sl_step Hc
          sl_step Hc with Hcap
          sl_step Hc
          sl_regs z hz
          have hz2 : z 2 = x 2 - 32 := by rw [← hz]; sl_simp; bv_omega
          have hzA : Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by
            rw [← hz]; eclobu (fun _ _ => rfl)
          have hz11 : xmSize (z 11) = 16 * cap := by
            have e : z 11 = BitVec.ofNat 64 (16 * cap) := by
              rw [← hz]; sl_simp; rw [← hTc]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
              simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
              rw [Nat.mod_eq_of_lt (by omega : T.length < 2 ^ 64)]; simp; omega
            rw [e]; unfold xmSize
            rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
            simp; omega
          iapply xrealloc_spec (bs := wordsBytes T ++ rest) (by rw [← hz]; sl_simp; try exact hx0)
            (by rw [← hz]; sl_simp; exact hgp) (by rw [hz2]; bv_omega) hpm
            $$ Hc HR HΦ [Hsl] Hos HS He HA [Hdh Hdp1 Hdp2 Hdb]
          · rw [hz2, show x 2 - 32 - 160 = x 2 - 192 by bv_omega]; iexact Hsl
          · iright; unfold mblock mpad
            rw [show z 10 = d by rw [← hz]; sl_simp, hdm.2.2.2]
            iframe; ipureintro; exact ⟨⟨hdm.1, hdm.2.1, hdm.2.2.1, rfl⟩, hpad⟩
          iintro %z' %hcz Hm HA Hsl Hos HS He
          icases Hm with (⟨%hm, -⟩ | Hm)
          · exfalso; have := hm.2; rw [hz11, hdm.2.2.2] at this; omega
          rw [hz11]
          sl_ret hz
          have hz'A : Clobbers x z' (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) :=
            hzA.trans (hcz.mono fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))))
          have h'3 : z' 3 = gpAddr := (hz'A 3 (by decide)).trans hgp
          have h'0 : z' 0 = 0 := (hz'A 0 (by decide)).trans hx0
          rw [hdm.2.2.2, List.append_assoc]
          unfold mblock
          icases Hm with ⟨%hdm', Hdh, Hdp, Hdb⟩
          sl_step Hc with Hn
          sl_step Hc with Hsk
          sl_step Hc
          sl_regs u hu
          have ecap : BitVec.ofNat 64 T.length <<< 1#6 = BitVec.ofNat 64 (2 * cap) := by
            rw [hTc]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
            simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
            rw [Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]; simp; omega
          rw [ecap]
          have hr := hdm.2.2.2
          simp only [List.length_append, wordsBytes_length] at hr
          have hu2 : u 2 = x 2 - 32 := by rw [← hu]; sl_simp; rw [hcz 2 (by decide), hz2]
          iapply gc_mark_push (T := T) (cap := 2 * cap) (d := z' 10)
            (rest := rest ++ List.replicate (8 * cap) 0) (p := x 10 &&& ptrMask)
            (by rw [← hu]; sl_simp; exact h'3) hu2
            (by rw [← hu]; sl_simp; rw [hcz 8 (by decide), ← hz]; sl_simp)
            (by rw [← hu]; sl_simp) (by rw [← hu]; sl_simp)
            (by rw [← hu]; eclobu hz'A) (by omega)
            (by simp only [List.length_append, wordsBytes_length, List.length_replicate]; omega)
            (by have := hdm'.2.2.1; omega) hdm'.1 hsp
            $$ Hc Hs_3 Hs_1 Hs_0 Hs_2 Hn [Hdb]
          · rw [show 16 * cap - 8 * cap = 8 * cap by omega]; iexact Hdb
          iintro %w %hw H18 H9 H8 H1 Hn Hdb
          sl_slots H : slots (x 2 - 192) 24
          iapply K $$ %w %((x 10 &&& ptrMask) :: S) %(T ++ [x 10 &&& ptrMask]) [] [H] [Hos HS He HA]
            [Hauth Hm Hcap Hn Hsk Hdh Hdp Hdb]
          · ipureintro
            exact ⟨hw, fun p h => List.mem_cons_of_mem _ h, fun _ _ _ _ => List.mem_cons_self⟩
          · iexact H
          · unfold allocW; iexists os; iframe
          · unfold markSt mstk mblock
            iframe Hauth Hm
            isplitr
            · ipureintro
              intro q hq
              rcases List.mem_append.1 hq with hq | hq
              · exact hT q hq
              · rw [List.mem_singleton.1 hq]; exact .inr hk
            iexists 2 * cap, z' 10, (rest ++ List.replicate (8 * cap) 0).drop 8
            rw [show 8 * (2 * cap) = 16 * cap by omega]
            iframe Hcap Hn Hsk Hdh Hdp Hdb
            ipureintro
            refine ⟨⟨by simp; omega, by omega⟩, hdm'.1, hdm'.2.1, hdm'.2.2.1, ?_⟩
            simp only [List.length_append, wordsBytes_length, List.length_drop, List.length_singleton,
              List.length_replicate]
            omega
        · sl_regs z hz
          have hlt : T.length < cap := by
            have := hdm.2.2.1
            rcases Nat.lt_or_ge T.length cap with h | h
            · exact h
            · exact absurd (by rw [show T.length = cap by omega]) hb
          iapply gc_mark_push (T := T) (cap := cap) (d := d) (rest := rest) (p := x 10 &&& ptrMask)
            (by rw [← hz]; sl_simp; exact hgp) (by rw [← hz]; sl_simp; bv_omega) (by rw [← hz]; sl_simp)
            (by rw [← hz]; sl_simp) (by rw [← hz]; sl_simp) (by rw [← hz]; eclobu (fun _ _ => rfl))
            hlt hdm.2.2.2 hdm.2.2.1 hdm.1 hsp
            $$ Hc Hs_3 Hs_1 Hs_0 Hs_2 Hn Hdb
          iintro %w %hw H18 H9 H8 H1 Hn Hdb
          sl_slots H : slots (x 2 - 192) 24
          iapply K $$ %w %((x 10 &&& ptrMask) :: S) %(T ++ [x 10 &&& ptrMask]) [] [H] HA
            [Hauth Hm Hcap Hn Hsk Hdh Hdp Hdb]
          · ipureintro
            exact ⟨hw, fun p h => List.mem_cons_of_mem _ h, fun _ _ _ _ => List.mem_cons_self⟩
          · iexact H
          · unfold markSt mstk mblock
            iframe Hauth Hm
            isplitr
            · ipureintro
              intro q hq
              rcases List.mem_append.1 hq with hq | hq
              · exact hT q hq
              · rw [List.mem_singleton.1 hq]; exact .inr hk
            iexists cap, d, rest.drop 8
            have hr := hdm.2.2.2
            simp only [List.length_append, wordsBytes_length] at hr
            iframe Hcap Hn Hsk Hdh Hdp Hdb
            ipureintro
            refine ⟨⟨by simp; omega, hc.2⟩, hdm.1, hdm.2.1, hdm.2.2.1, ?_⟩
            simp only [List.length_append, wordsBytes_length, List.length_drop, List.length_singleton]
            omega

end JuicySteak.Sep
