import JuicySteak.Sep.ToNum

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-! ## `strict_eq` (`40007ff4`) and `loose_eq` (`40009104`) -/

omit G HG in
theorem sext32_inj {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31)
    (h : (BitVec.ofNat 32 a).signExtend 64 = (BitVec.ofNat 32 b).signExtend 64) : a = b := by
  have : BitVec.ofNat 32 a = BitVec.ofNat 32 b := by
    revert h; generalize BitVec.ofNat 32 a = v; generalize BitVec.ofNat 32 b = w; bv_decide
  have := congrArg BitVec.toNat this
  simp at this; omega

omit G HG in
theorem sext_zext {b : Nat} (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 b).signExtend 64 <<< 32#6 >>> 32#6 = BitVec.ofNat 64 b := by
  have : ∀ v : BitVec 32, v.signExtend 64 <<< 32#6 >>> 32#6 = v.setWidth 64 := fun v => by bv_decide
  rw [this]; apply BitVec.eq_of_toNat_eq; simp; omega

/-- The continuation of a comparison returning `0` or `1`. -/
abbrev eqK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f' ∧ (x' 10 = 0 ∨ x' 10 = 1)⌝ -∗
    slots (x 2 - 16) 2 -∗ rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

set_option hygiene false in
macro "eq_fin" : tactic => `(tactic| (
  iapply K $$ %_ %_ [] Hs HW; ipureintro
  refine ⟨by unfold callerSaved; clobbers, fun r h1 h2 h3 => by simp [updF, h2, h3], ?_⟩
  simp only [updX]; simp
  try exact Classical.em _
  try exact (Classical.em _).symm
  try (split <;> simp_all)))

set_option maxHeartbeats 8000000 in
theorem strict_eq_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} (hx0 : x 0 = 0)
    (hsp : (x 2).toNat % 16 = 0) (hsl : 16 ≤ (x 2).toNat) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ □ valOk (x 11) -∗ slots (x 2 - 16) 2 -∗ rtWorld -∗ eqK x f Φ -∗
      WP (AExpr.run ⟨&strict_eq#64, x, f⟩) {{ Φ }} := by
  iintro #HC #Ha #Hb Hs HW K
  ihave #Hc := rtCtx_text $$ HC
  have hm : ∀ v : BitVec 64, v &&& 18446744073709551615#64 >>> 16#6 = v &&& ptrMask := fun v => by
    unfold ptrMask; bv_decide
  unfold valOk
  icases Ha with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
  · repeat' (first | sl_step Hc | sl_cases hb)
    all_goals first
      | (exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide)
      | eq_fin
  · repeat' (first | sl_step Hc | sl_cases hb)
    all_goals first
      | (exfalso; obtain ⟨h1, -⟩ := hs; bv_decide)
      | eq_fin
  ihave %hp := objAt_pure $$ Ho
  ihave ⟨%dq, Ht, Hret⟩ := rtWorld_ty $$ HW Ho
  cases k
  case str cs =>
    simp only [Kind.code]
    ihave %hla := objAt_str_len $$ Ho
    iterate 4 sl_step Hc
    sl_cases hb1 <;> try (exfalso; bv_decide)
    iterate 3 sl_step Hc
    sl_cases hb2 <;> try (exfalso; bv_decide)
    iterate 3 sl_step Hc
    rw [hm]; sl_step Hc with Ht
    ihave HW := Hret $$ Ht
    sl_step Hc
    sl_cases hb3 <;> try (exfalso; revert hb3; simp; done)
    sl_step Hc
    sl_step Hc
    sl_cases hb4
    · iterate 3 sl_step Hc
      eq_fin
    icases Hb with (%hn | %hs | ⟨%k', %ht', #Ho'⟩)
    · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
    · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
    ihave %hp' := objAt_pure $$ Ho'
    ihave ⟨%dq', Ht', Hret⟩ := rtWorld_ty $$ HW Ho'
    sl_step Hc
    rw [hm]; sl_step Hc with Ht'
    ihave HW := Hret $$ Ht'
    sl_step Hc
    cases k' with
    | str csb =>
      try simp only [Kind.code]
      ihave %hlb := objAt_str_len $$ Ho'
      sl_cases hb5 <;> try (exfalso; revert hb5; simp; done)
      ihave ⟨HH, HWc⟩ := rtWorld_heap $$ HW
      ihave ⟨%dqa, HH, Hta, Hla, Hba, HretA⟩ := heap_borrow_str (LS := []) $$ HH Ho
      ihave ⟨%dqb, HH, Htb, Hlb, Hbb, HretB⟩ := heap_borrow_str $$ HH Ho'
      sl_step Hc with Hla
      sl_step Hc with Hlb
      sl_step Hc
      sl_step Hc
      sl_cases hb6
      · ihave ⟨H0, H1⟩ := slots_succ.1 $$ Hs
        ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ H1
        iterate 5 sl_step Hc
        sl_step Hc with H1
        sl_step Hc
        sl_regs z hz
        have hlen := sext32_inj (by unfold maxStrLen at hlb; omega) (by unfold maxStrLen at hla; omega) hb6
        have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hx0
        have hz10 : z 10 = (x 10 &&& ptrMask) + 8#64 := by subst hz; sl_simp
        have hz11 : z 11 = (x 11 &&& ptrMask) + 8#64 := by subst hz; sl_simp
        have hz12 : (z 12).toNat = csb.length := by
          subst hz; sl_simp; rw [sext_zext (by unfold maxStrLen at hlb; omega)]; simp; unfold maxStrLen at hlb; omega
        have hzA : Clobbers x z (1 :: 2 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
        have hz2 : z 2 = x 2 - 16 := by subst hz; sl_simp; bv_omega
        iapply memcmp_spec z f dqa dqb rwPerm rwPerm rfl rfl (cs ++ [0]) (csb ++ [0])
          (by rw [hz12, hlen]; simp) (by rw [hz12]; simp) hz0 Φ $$ Hc [Hba] [Hbb] [K H0 H1 HH HWc HretA HretB Hta Hla Htb Hlb]
        · rw [hz10]; iexact Hba
        · rw [hz11]; iexact Hbb
        iintro Hba Hbb %x' %hc
        rw [hz10] at *; rw [hz11] at *
        ihave HH := HretB $$ Htb Hlb Hbb HH
        ihave HH := HretA $$ Hta Hla Hba HH
        ihave HW := HWc $$ HH
        rw [show z 1 &&& ~~~1#64 = &strict_eq+0xb0#64 by subst hz; sl_simp; try rfl]
        have hxA : Clobbers x x' (1 :: 2 :: callerSaved) := hzA.trans (hc.mono fun j hj =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (cmp_sub j hj)))
        have hx2 : x' 2 = x 2 - 16 := by rw [hc 2 (by decide)]; exact hz2
        sl_step Hc with H1
        iterate 3 sl_step Hc
        iapply K $$ %_ %_ [] [H0 H1] HW
        · ipureintro
          refine ⟨by restore_clob hxA, fun _ _ _ _ => rfl, ?_⟩
          simp only [updX]; simp
          try exact Classical.em _
          try exact (Classical.em _).symm
        · iapply slots_succ.2; isplitl [H0]; · iexact H0
          iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
          simp only [slots]; iempintro
      ihave HH := HretB $$ Htb Hlb Hbb HH
      ihave HH := HretA $$ Hta Hla Hba HH
      ihave HW := HWc $$ HH
      sl_step Hc
      eq_fin
    | _ =>
      try simp only [Kind.code]
      sl_cases hb5 <;> try (exfalso; revert hb5; simp; done)
      iterate 3 sl_step Hc
      eq_fin
  all_goals
    simp only [Kind.code]
    repeat' (first | sl_step Hc | sl_cases hb | (rw [hm]; sl_step Hc with Ht))
    all_goals first
      | (exfalso; bv_decide)
      | (ihave HW := Hret $$ Ht; eq_fin)

/-- `loose_eq`'s stack: its 4-word frame above `to_number`'s. -/
def leW (nj : Nat) : Nat := tnW nj + 4

/-- The continuation of `loose_eq`. -/
abbrev leK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f' ∧ (x' 10 = 0 ∨ x' 10 = 1)⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * leW nj)) (leW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})


/-- `loose_eq`'s frame: scratch, `fs0`'s slot and the saved `s0`, `ra`. -/
abbrev leF (x : Nat → BitVec 64) : IP :=
  iprop(word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

/-- The state inside `loose_eq`'s frame. -/
abbrev leM (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(leF x ∗ slots (x 2 - BitVec.ofNat 64 (8 * leW nj)) (tnW nj) ∗ rtWorld ∗ joinSt nj ∗
    leK x f nj Φ)

/-- Registers inside `loose_eq`'s frame. -/
def LE (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: callerSaved) ∧ y 2 = x 2 - 32

omit HG in
theorem le_close (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * leW nj ≤ (x 2).toNat) :
    leF x ∗ slots (x 2 - BitVec.ofNat 64 (8 * leW nj)) (tnW nj) ⊢
      slots (x 2 - BitVec.ofNat 64 (8 * leW nj)) (leW nj) := by
  have := tsW_le nj
  iintro ⟨⟨H0, H1, H2, H3⟩, Hl⟩
  unfold leW tnW at hsl ⊢
  iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * (tsW nj + 6 + 4))) (b := x 2 - 32) (tsW nj + 6) 4
    (by bv_omega)).2
  iframe Hl
  iapply slots_succ.2; isplitl [H0]; · iexact H0
  iapply slots_succ.2; isplitl [H1]; · icases H1 with ⟨%w, H1⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_succ.2; isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  simp only [slots]; iempintro

section le
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * leW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 8000000 in
/-- `40009174`: the epilogue, returning `a5`. -/
theorem le_ret {y g : Nat → BitVec 64} (hy : LE x y) (hg : FAgS f g) (h15 : y 15 = 0 ∨ y 15 = 1) :
    ⊢ □ textCode -∗ leM x f nj Φ -∗ WP (AExpr.run ⟨&loose_eq+0x70#64, y, g⟩) {{ Φ }} := by
  iintro #Hc ⟨⟨H0, H1, H2, H3⟩, Hl, HW, HJ, K⟩
  have hy2 := hy.2
  have hyA := hy.1
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hx2 : z 2 = x 2 := by subst hz; sl_simp; rw [hy2]; bv_omega
  iapply K $$ %z %g [] [H0 H1 H2 H3 Hl] HW HJ
  · ipureintro
    refine ⟨?_, hg, by subst hz; sl_simp; exact h15⟩
    subst hz
    intro j hj
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
    simp only [updX]
    repeat' split
    all_goals first
      | (next h => obtain ⟨rfl, -⟩ := h; first | with_reducible rfl | bv_omega | (exfalso; omega))
      | with_reducible rfl
      | (exfalso; omega)
      | (apply hyA; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or]
         omega)
  iapply le_close x nj hsl
  iframe Hl
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  iexact H3

set_option maxHeartbeats 8000000 in
/-- `40009154`: compare `to_number` of both sides. -/
theorem le_num {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : LE x y) (hg : FAgS f g)
    (h14 : y 14 = x 10) (h8 : y 8 = x 11) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ □ valOk (x 11) -∗ leM x f nj Φ -∗
      WP (AExpr.run ⟨&loose_eq+0x50#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha #Hb ⟨⟨H0, ⟨%w1, H1⟩, H2, H3⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  have hW' := tsW_le nj
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact (hyA 3 (by decide)).trans hgp
  have hz2 : z 2 = x 2 - 32 := by subst hz; sl_simp; exact hy2
  have hz10 : z 10 = x 10 := by subst hz; sl_simp; exact h14
  have hz8 : z 8 = x 11 := by subst hz; sl_simp; exact h8
  have hzA : Clobbers x z (1 :: 2 :: 8 :: callerSaved) := by subst hz; eclobu hyA
  iapply to_number_spec (x := z) (f := g) (pm := pm) (by rw [hz0]) (by rw [hz3]) (by rw [hz2]; unfold leW at hsl; bv_omega)
    (by rw [hz2]; unfold leW at hsl; bv_omega) hnj $$ HC HΦ [] [Hl] HW HJ [H0 H1 H2 H3 K]
  · rw [hz10]; iexact Ha
  · iapply slots_mv (by rw [hz2]; unfold leW; bv_omega) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1⟩ Hl HW HJ
  rw [show z 1 &&& 18446744073709551614#64 = &loose_eq+0x5c#64 by subst hz; sl_simp; try rfl]
  have hx1A : Clobbers x x1 (1 :: 2 :: 8 :: callerSaved) := hzA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
  have hx12 : x1 2 = x 2 - 32 := by rw [hc1 2 (by decide)]; exact hz2
  have hx18 : x1 8 = x 11 := by rw [hc1 8 (by decide)]; exact hz8
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have hu0 : u 0 = 0 := by subst hu; sl_simp; exact (hx1A 0 (by decide)).trans hx0
  have hu3 : u 3 = gpAddr := by subst hu; sl_simp; exact (hx1A 3 (by decide)).trans hgp
  have hu2 : u 2 = x 2 - 32 := by subst hu; sl_simp; exact hx12
  have hu10 : u 10 = x 11 := by subst hu; sl_simp; exact hx18
  have huA : Clobbers x u (1 :: 2 :: 8 :: callerSaved) := by subst hu; eclobu hx1A
  iapply to_number_spec (x := u) (pm := pm) (by rw [hu0]) (by rw [hu3]) (by rw [hu2]; unfold leW at hsl; bv_omega)
    (by rw [hu2]; unfold leW at hsl; bv_omega) hnj $$ HC HΦ [] [Hl] HW HJ [H0 H1 H2 H3 K]
  · rw [hu10]; iexact Hb
  · iapply slots_mv (by rw [hu2, hz2]) $$ Hl
  iintro %x2 %f2 %⟨hc2, hf2⟩ Hl HW HJ
  rw [show u 1 &&& 18446744073709551614#64 = &loose_eq+0x68#64 by subst hu hz; sl_simp; try rfl]
  have hx2A : Clobbers x x2 (1 :: 2 :: 8 :: callerSaved) := huA.trans (hc2.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
  have hx22 : x2 2 = x 2 - 32 := by rw [hc2 2 (by decide)]; exact hu2
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have hfg : FAgS f (updF f2 8 (g 8)) := fun r a b c => by
    by_cases h : r = 8
    · subst h; simp [updF]; exact hg 8 (by decide) (by decide) (by decide)
    · simp only [updF, h, if_false]
      rw [hf2 r a b c]; simp only [updF, h, if_false]; rw [hf1 r a b c, hg r a b c]
  iapply le_ret hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu hx2A, by subst hv; sl_simp; exact hx22⟩ hfg
    (by subst hv; sl_simp; split <;> simp) $$ Hc [H0 H1 H2 H3 Hl HW HJ K]
  isplitl [H0 H1 H2 H3]
  · isplitl [H0]; · iexact H0
    isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
    isplitl [H2]; · iapply ptsN_mv (by bv_omega) $$ H2
    iapply ptsN_mv (by bv_omega) $$ H3
  iframe
  iapply slots_mv (by rw [hu2]; unfold leW; bv_omega) $$ Hl

end le

set_option hygiene false in
/-- `400091b0`: two objects, not both strings: compare by identity. -/
macro "le_seqz" : tactic => `(tactic| (
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply le_ret hx0 hgp hsp hsl (y := z) ⟨by subst hz; eclobu (fun _ _ => rfl), by subst hz; sl_simp; bv_omega⟩ hf
    (by subst hz; sl_simp; split <;> simp) $$ Hc [H0 H1 H2 H3 Hl HW HJ K]
  isplitl [H0 H1 H2 H3]
  · isplitl [H0]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H0
    isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
    isplitl [H2]; · iapply ptsN_mv (by bv_omega) $$ H2
    iapply ptsN_mv (by bv_omega) $$ H3
  iframe))

set_option hygiene false in
macro "le_fin" : tactic => `(tactic| (
  iapply K $$ %_ %_ [] Hl HW HJ; ipureintro
  refine ⟨by unfold callerSaved; clobbers, fun _ _ _ _ => rfl, ?_⟩
  simp only [updX]; simp
  try assumption
  try exact Classical.em _
  try exact (Classical.em _).symm
  try (split <;> simp_all)))

set_option maxHeartbeats 8000000 in
theorem loose_eq_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {nj : Nat} (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * leW nj ≤ (x 2).toNat) (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ □ valOk (x 11) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * leW nj)) (leW nj) -∗ rtWorld -∗ joinSt nj -∗ leK x f nj Φ -∗
      WP (AExpr.run ⟨&loose_eq#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha #Hb Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  generalize hc1 : (if x 10 + (3#64 <<< 49#6 + 18446744073709551614#64) < 2#64 then (1:BitVec 64) else 0) = c1
  generalize hc2 : (if x 11 + (3#64 <<< 49#6 + 18446744073709551614#64) < 2#64 then (1:BitVec 64) else 0) = c2
  have hc2' : c2 = 0#64 ∨ c2 = 1#64 := by subst hc2; split <;> simp
  sl_step Hc
  sl_cases n1
  · iterate 2 sl_step Hc
    sl_cases n2
    · iterate 2 sl_step Hc
      le_fin
    iterate 3 sl_step Hc
    le_fin
  sl_step Hc
  sl_cases n2
  · iterate 2 sl_step Hc
    sl_cases n3
    · iterate 2 sl_step Hc
      le_fin
    iterate 3 sl_step Hc
    le_fin
  clear n1 n2 hc2' hc1 hc2
  have hW' := tsW_le nj
  have hm : ∀ v : BitVec 64, v &&& 18446744073709551615#64 >>> 16#6 = v &&& ptrMask := fun v => by
    unfold ptrMask; bv_decide
  ihave ⟨Hl, Hs⟩ := (show slots (x 2 - BitVec.ofNat 64 (8 * leW nj)) (leW nj) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * leW nj)) (tnW nj) ∗ slots (x 2 - 32) 4 from
    (slots_split (tnW nj) 4 (by unfold leW tnW at hsl ⊢; bv_omega)).1) $$ Hl
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have hf : FAgS f f := fun _ _ _ _ => rfl
  sl_cases t1
  · sl_regs z hz
    iapply le_num hx0 hgp hsp hsl (y := z) hnj ⟨by subst hz; eclobu (fun _ _ => rfl), by subst hz; sl_simp; bv_omega⟩ hf
      (by subst hz; sl_simp) (by subst hz; sl_simp) $$ HC HΦ Ha Hb [H0 H1 H2 H3 Hl HW HJ K]
    isplitl [H0 H1 H2 H3]
    · isplitl [H0]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H0
      isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
      isplitl [H2]; · iapply ptsN_mv (by bv_omega) $$ H2
      iapply ptsN_mv (by bv_omega) $$ H3
    iframe
  sl_step Hc
  sl_step Hc
  sl_cases t2
  · ihave #Ha2 := Ha
    ihave #Hb2 := Hb
    unfold valOk
    icases Ha with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
    · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
    · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
    ihave %hp := objAt_pure $$ Ho
    ihave ⟨%dq, Ht, Hret⟩ := rtWorld_ty $$ HW Ho
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [hm]; sl_step Hc with Ht
    ihave HW := Hret $$ Ht
    sl_step Hc
    cases k with
    | str cs =>
      sl_cases o1 <;> try (exfalso; revert o1; simp [Kind.code]; done)
      icases Hb with (%hn | %hs | ⟨%k', %ht', #Ho'⟩)
      · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
      · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
      ihave %hp' := objAt_pure $$ Ho'
      ihave ⟨%dq', Ht', Hret⟩ := rtWorld_ty $$ HW Ho'
      sl_step Hc
      rw [hm]; sl_step Hc with Ht'
      ihave HW := Hret $$ Ht'
      sl_step Hc
      cases k' with
      | str csb =>
        sl_cases o2 <;> try (exfalso; revert o2; simp [Kind.code]; done)
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_regs z hz
        have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hx0
        have hz1 : z 1 = x 1 := by subst hz; sl_simp
        have hz2 : z 2 = x 2 := by subst hz; sl_simp; bv_omega
        have hz10 : z 10 = x 10 := by subst hz; sl_simp
        have hz11 : z 11 = x 11 := by subst hz; sl_simp
        have hzC : Clobbers x z callerSaved := by
          intro j hj; subst hz
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
          rcases (show j = 2 ∨ j = 1 ∨ j = 8 ∨ (j ≠ 2 ∧ j ≠ 1 ∧ j ≠ 8) by omega) with rfl | rfl | rfl | ⟨a, b, c⟩
          · simp [updX]; bv_omega
          · simp [updX]
          · simp [updX]
          · simp only [updX]; simp [hj, a, b, c]
        iapply strict_eq_spec (x := z) (f := f) (Φ := Φ) hz0 (by rw [hz2]; exact hsp)
          (by rw [hz2]; unfold leW at hsl; omega) $$ HC [] [] [H2 H3] HW [H0 H1 Hl HJ K]
        · rw [hz10]; unfold valOk objAt objRo; iexact Ha2
        · rw [hz11]; unfold valOk objAt objRo; iexact Hb2
        · iapply slots_succ.2; isplitl [H2]; · iexists _; iapply ptsN_mv (by rw [hz2]; bv_omega) $$ H2
          iapply slots_succ.2; isplitl [H3]; · iexists _; iapply ptsN_mv (by rw [hz2]; bv_omega) $$ H3
          simp only [slots]; iempintro
        iintro %x' %f' %⟨hc, hf', h10⟩ Hs HW
        rw [hz1]
        iapply K $$ %x' %f' [] [H0 H1 Hs Hl] HW HJ
        · ipureintro; exact ⟨hzC.trans hc, hf', h10⟩
        iapply (show slots (x 2 - BitVec.ofNat 64 (8 * leW nj)) (tnW nj) ∗ slots (x 2 - 32) 4 ⊢
          slots (x 2 - BitVec.ofNat 64 (8 * leW nj)) (leW nj) from
          (slots_split (tnW nj) 4 (by unfold leW tnW at hsl ⊢; bv_omega)).2)
        iframe Hl
        iapply slots_succ.2; isplitl [H0]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H0
        iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
        iapply slots_mv (by rw [hz2]; bv_omega) $$ Hs
      | _ =>
        sl_cases o2 <;> try (exfalso; revert o2; simp [Kind.code]; done)
        le_seqz
    | _ =>
      sl_cases o1 <;> try (exfalso; revert o1; simp [Kind.code]; done)
      le_seqz
  sl_regs z hz
  iapply le_num hx0 hgp hsp hsl (y := z) hnj ⟨by subst hz; eclobu (fun _ _ => rfl), by subst hz; sl_simp; bv_omega⟩ hf
    (by subst hz; sl_simp) (by subst hz; sl_simp) $$ HC HΦ Ha Hb [H0 H1 H2 H3 Hl HW HJ K]
  isplitl [H0 H1 H2 H3]
  · isplitl [H0]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H0
    isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
    isplitl [H2]; · iapply ptsN_mv (by bv_omega) $$ H2
    iapply ptsN_mv (by bv_omega) $$ H3
  iframe
