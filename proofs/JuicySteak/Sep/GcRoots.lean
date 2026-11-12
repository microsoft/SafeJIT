/-
`gc`'s root loops: the VM stack, the globals and the constants of all functions.
-/
import JuicySteak.Sep.GcMark

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

omit HG in
theorem ptsN_at {a b : Addr} {dq : DFrac} {p : Perm} {n : Nat} {w : BitVec (8 * n)} (h : a = b) :
    ptsN a dq p n w ⊢ ptsN b dq p n w := h ▸ .rfl

/-- Value `i` on the VM stack. -/
theorem vstk_acc : ∀ (R : List (BitVec 64)) (a : Addr) (i : Nat) (h : i < R.length),
    vstk a R ⊢ ptsN (a + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 R[i] ∗ □ valOk R[i] ∗
      (ptsN (a + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 R[i] -∗ vstk a R)
  | [], _, _, h => absurd h (by simp)
  | v :: vs, a, 0, _ => by
    simp only [vstk, List.getElem_cons_zero]
    iintro ⟨H, #Hv, Hr⟩
    ihave H := ptsN_at (b := a + BitVec.ofNat 64 (8 * 0)) (by simp) $$ H
    iframe H Hv
    iintro H; iframe Hr
    iapply ptsN_at (by simp) $$ H
  | v :: vs, a, i + 1, h => by
    simp only [vstk, List.getElem_cons_succ]
    iintro ⟨H, #Hv, Hr⟩
    have e : a + 8 + BitVec.ofNat 64 (8 * i) = a + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    ihave ⟨Hi, #Hiv, Hc⟩ := vstk_acc vs (a + 8) i (by simp at h; omega) $$ Hr
    rw [e]
    iframe Hi Hiv
    iintro Hi; iframe H Hv; iapply Hc; iexact Hi

set_option maxHeartbeats 8000000 in
/-- The VM-stack loop at `0x400045e0`: marks every value of `Rs`, which lies at `s0`. -/
theorem gc_stk_loop {M : MemF Kind} {L FS : List Addr} {f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} (hok : GcOk M L FS) : ∀ (Rs : List (BitVec 64)) (y : Nat → BitVec 64) (S T : List Addr),
    Rs ≠ [] → y 0 = 0 → y 3 = gpAddr → (y 2).toNat % 16 = 0 →
    y 9 = y 8 + BitVec.ofNat 64 (8 * Rs.length) → (y 8).toNat + 8 * Rs.length < 2 ^ 64 → (y 8).toNat % 8 = 0 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ vstk (y 8) Rs -∗ slots (y 2 - 192) 24 -∗ allocW -∗
      markSt M L S T none -∗
      (∀ y' S' T', ⌜Clobbers y y' (1 :: 8 :: callerSaved) ∧ y' 8 = y 9 ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ v ∈ Rs, MarkedV M S' v⌝ -∗
        vstk (y 8) Rs -∗ slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run ⟨0x40004ac4#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004ab4#64, y, f⟩) {{ Φ }}
  | [], _, _, _, h, _, _, _, _, _, _ => absurd rfl h
  | v :: vs, y, S, T, _, hy0, hgp, hsp, h9, hov, hal => by
    iintro #HC #HΦ Hv Hsl HA HM K
    ihave #Hc := rtCtx_text $$ HC
    simp only [vstk]
    icases Hv with ⟨Hp, #Hvv, Hvs⟩
    sl_step Hc with Hp
    sl_step Hc
    sl_step Hc
    sl_regs x hx
    have hx0 : x 0 = 0 := by rw [← hx]; sl_simp; try exact hy0
    have hx3 : x 3 = gpAddr := by rw [← hx]; sl_simp; try exact hgp
    have hx2 : x 2 = y 2 := by rw [← hx]; sl_simp
    have hx10 : x 10 = v := by rw [← hx]; sl_simp
    iapply gc_mark_spec (C := none) hok hx0 hx3 (by rw [hx2]; exact hsp) $$ HC HΦ [] [Hsl] HA HM
    · rw [hx10]; iexact Hvv
    · rw [hx2]; iexact Hsl
    iintro %z %S1 %T1 %⟨hcz, hS1, hm1⟩ Hsl HA HM
    sl_ret hx
    have hz8 : z 8 = y 8 + 8#64 := by rw [hcz 8 (by decide), ← hx]; sl_simp
    have hz9 : z 9 = y 9 := by rw [hcz 9 (by decide), ← hx]; sl_simp
    have hz0 : z 0 = 0 := (hcz 0 (by decide)).trans hx0
    have hz3 : z 3 = gpAddr := (hcz 3 (by decide)).trans hx3
    have hz2 : z 2 = y 2 := (hcz 2 (by decide)).trans hx2
    have hzc : Clobbers y z (1 :: 8 :: callerSaved) := by
      intro j hj
      simp only [List.mem_cons, not_or] at hj
      have h10 : j ≠ 10 := fun h => hj.2.2 (h ▸ by decide)
      rw [hcz j hj.2.2, ← hx]; sl_simp; simp [updX, hj.1, hj.2.1, h10]
    sl_step Hc
    simp only [List.length_cons] at h9 hov
    have hz8n : (z 8).toNat = (y 8).toNat + 8 := by
      rw [hz8, BitVec.toNat_add]; simp; omega
    have hz9n : (z 9).toNat = (y 8).toNat + 8 * (vs.length + 1) := by
      rw [hz9, h9, BitVec.toNat_add]; simp; omega
    sl_cases hlt
    · have hne : vs ≠ [] := by
        rintro rfl; rw [BitVec.lt_def] at hlt; simp at hz9n; omega
      have h9' : z 9 = z 8 + BitVec.ofNat 64 (8 * vs.length) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hz8n, hz9n]; simp; omega
      iapply gc_stk_loop hok vs z S1 T1 hne hz0 hz3 (by rw [hz2]; exact hsp) h9' (by omega)
        (by omega) $$ HC HΦ [Hvs] [Hsl] HA HM [Hp K]
      · rw [hz8]; iexact Hvs
      · rw [hz2, ← hx2]; iexact Hsl
      iintro %y' %S' %T' %⟨hc', h8', hS', hm'⟩ Hvs Hsl HA HM
      iapply K $$ %y' %S' %T' [] [Hp Hvs] [Hsl] HA HM
      · ipureintro
        refine ⟨hzc.trans (hc'.mono fun j hj => ?_), by rw [h8', hz9], fun p h => hS' p (hS1 p h), ?_⟩
        · exact hj
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · rw [← hx10]; exact hm1.mono hS'
          · exact hm' w hw
      · iframe Hp Hvv; rw [hz8]; iexact Hvs
      · rw [hz2, ← hx2]; iexact Hsl
    · have hnil : vs = [] := by
        cases vs with
        | nil => rfl
        | cons _ _ => exfalso; apply hlt; rw [BitVec.lt_def]; simp at hz9n; omega
      subst hnil
      iapply K $$ %z %S1 %T1 [] [Hp Hvs] [Hsl] HA HM
      · ipureintro
        refine ⟨hzc, by rw [hz8, h9]; simp, hS1, ?_⟩
        intro w hw; simp at hw; subst hw; rw [← hx10]; exact hm1
      · iframe Hp Hvv; iexact Hvs
      · rw [← hx2]; iexact Hsl

omit HG in
theorem words_cons_iff {dq : DFrac} {p : Perm} (a : Addr) (w : BitVec 64) (ws : List (BitVec 64)) :
    bytesQ a dq p (wordsBytes (w :: ws)) ⊣⊢ ptsN a dq p 8 w ∗ bytesQ (a + 8) dq p (wordsBytes ws) := by
  unfold wordsBytes
  rw [List.flatMap_cons, ptsN_eq_bytes]
  have := bytesQ_append (a := a) (dq := dq) (p := p) (bytesOf 8 w) (ws.flatMap fun w => bytesOf 8 w)
  rw [bytesOf_length] at this; exact this

/-- Words with valid values are a `vstk`. -/
theorem vstk_words : ∀ (a : Addr) (vs : List (BitVec 64)),
    bytesQ a (.own 1) rwPerm (wordsBytes vs) ∗ □ ([∗list] v ∈ vs, valOk v) ⊣⊢ vstk a vs
  | a, [] => by
    simp only [vstk, wordsBytes, List.flatMap_nil, bytesQ_nil]
    constructor
    · iintro ⟨-, -⟩; iempintro
    · iintro -; isplitl []; · iempintro
      imodintro; iempintro
  | a, v :: vs => by
    simp only [vstk]
    constructor
    · iintro ⟨Hb, #Hv, #Hvs⟩
      ihave ⟨Hp, Hr⟩ := (words_cons_iff a v vs).1 $$ Hb
      iframe Hp Hv; iapply (vstk_words (a + 8) vs).1; iframe Hr Hvs
    · iintro ⟨Hp, #Hv, Hr⟩
      ihave ⟨Hr, #Hvs⟩ := (vstk_words (a + 8) vs).2 $$ Hr
      isplitl [Hp Hr]
      · iapply (words_cons_iff a v vs).2; iframe Hp Hr
      imodintro; iframe Hv Hvs

set_option maxHeartbeats 8000000 in
/-- The globals loop at `0x40004600`: marks every value of `Rs`, which lies at `s0`. -/
theorem gc_glob_loop {M : MemF Kind} {L FS : List Addr} {f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} (hok : GcOk M L FS) : ∀ (Rs : List (BitVec 64)) (y : Nat → BitVec 64) (S T : List Addr),
    Rs ≠ [] → y 0 = 0 → y 3 = gpAddr → (y 2).toNat % 16 = 0 →
    y 9 = y 8 + BitVec.ofNat 64 (8 * Rs.length) → (y 8).toNat + 8 * Rs.length < 2 ^ 64 → (y 8).toNat % 8 = 0 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ vstk (y 8) Rs -∗ slots (y 2 - 192) 24 -∗ allocW -∗
      markSt M L S T none -∗
      (∀ y' S' T', ⌜Clobbers y y' (1 :: 8 :: callerSaved) ∧ y' 8 = y 9 ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ v ∈ Rs, MarkedV M S' v⌝ -∗
        vstk (y 8) Rs -∗ slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run ⟨0x40004ae4#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004ad4#64, y, f⟩) {{ Φ }}
  | [], _, _, _, h, _, _, _, _, _, _ => absurd rfl h
  | v :: vs, y, S, T, _, hy0, hgp, hsp, h9, hov, hal => by
    iintro #HC #HΦ Hv Hsl HA HM K
    ihave #Hc := rtCtx_text $$ HC
    simp only [vstk]
    icases Hv with ⟨Hp, #Hvv, Hvs⟩
    sl_step Hc with Hp
    sl_step Hc
    sl_step Hc
    sl_regs x hx
    have hx0 : x 0 = 0 := by rw [← hx]; sl_simp; try exact hy0
    have hx3 : x 3 = gpAddr := by rw [← hx]; sl_simp; try exact hgp
    have hx2 : x 2 = y 2 := by rw [← hx]; sl_simp
    have hx10 : x 10 = v := by rw [← hx]; sl_simp
    iapply gc_mark_spec (C := none) hok hx0 hx3 (by rw [hx2]; exact hsp) $$ HC HΦ [] [Hsl] HA HM
    · rw [hx10]; iexact Hvv
    · rw [hx2]; iexact Hsl
    iintro %z %S1 %T1 %⟨hcz, hS1, hm1⟩ Hsl HA HM
    sl_ret hx
    have hz8 : z 8 = y 8 + 8#64 := by rw [hcz 8 (by decide), ← hx]; sl_simp
    have hz9 : z 9 = y 9 := by rw [hcz 9 (by decide), ← hx]; sl_simp
    have hz0 : z 0 = 0 := (hcz 0 (by decide)).trans hx0
    have hz3 : z 3 = gpAddr := (hcz 3 (by decide)).trans hx3
    have hz2 : z 2 = y 2 := (hcz 2 (by decide)).trans hx2
    have hzc : Clobbers y z (1 :: 8 :: callerSaved) := by
      intro j hj
      simp only [List.mem_cons, not_or] at hj
      have h10 : j ≠ 10 := fun h => hj.2.2 (h ▸ by decide)
      rw [hcz j hj.2.2, ← hx]; sl_simp; simp [updX, hj.1, hj.2.1, h10]
    sl_step Hc
    simp only [List.length_cons] at h9 hov
    have hz8n : (z 8).toNat = (y 8).toNat + 8 := by
      rw [hz8, BitVec.toNat_add]; simp; omega
    have hz9n : (z 9).toNat = (y 8).toNat + 8 * (vs.length + 1) := by
      rw [hz9, h9, BitVec.toNat_add]; simp; omega
    sl_cases hlt
    · have hne : vs ≠ [] := by
        rintro rfl; apply hlt; apply BitVec.eq_of_toNat_eq; simp at hz9n; omega
      have h9' : z 9 = z 8 + BitVec.ofNat 64 (8 * vs.length) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hz8n, hz9n]; simp; omega
      iapply gc_glob_loop hok vs z S1 T1 hne hz0 hz3 (by rw [hz2]; exact hsp) h9' (by omega)
        (by omega) $$ HC HΦ [Hvs] [Hsl] HA HM [Hp K]
      · rw [hz8]; iexact Hvs
      · rw [hz2, ← hx2]; iexact Hsl
      iintro %y' %S' %T' %⟨hc', h8', hS', hm'⟩ Hvs Hsl HA HM
      iapply K $$ %y' %S' %T' [] [Hp Hvs] [Hsl] HA HM
      · ipureintro
        refine ⟨hzc.trans (hc'.mono fun j hj => ?_), by rw [h8', hz9], fun p h => hS' p (hS1 p h), ?_⟩
        · exact hj
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · rw [← hx10]; exact hm1.mono hS'
          · exact hm' w hw
      · iframe Hp Hvv; rw [hz8]; iexact Hvs
      · rw [hz2, ← hx2]; iexact Hsl
    · have hnil : vs = [] := by
        cases vs with
        | nil => rfl
        | cons _ _ =>
          exfalso; have := congrArg BitVec.toNat (show z 9 = z 8 by simpa using hlt)
          simp at hz9n; omega
      subst hnil
      iapply K $$ %z %S1 %T1 [] [Hp Hvs] [Hsl] HA HM
      · ipureintro
        refine ⟨hzc, by rw [hz8, h9]; simp, hS1, ?_⟩
        intro w hw; simp at hw; subst hw; rw [← hx10]; exact hm1
      · iframe Hp Hvv; iexact Hvs
      · rw [← hx2]; iexact Hsl

omit G HG in
theorem slt32 (x y : BitVec 32) (hx : x < 0x80000000#32) (hy : y < 0x80000000#32) :
    (BitVec.signExtend 64 x).slt (BitVec.signExtend 64 y) = decide (x < y) := by
  bv_decide

omit G HG in
theorem slt_small (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a))).slt
      (BitVec.signExtend 64 (BitVec.ofNat 32 b)) = decide (a < b) := by
  have e : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, slt32 _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega)]
  simp [BitVec.lt_def]; omega

omit HG in
theorem fnReg_nil {c : Addr} : fnReg c [] ⊢ ⌜c = 0⌝ := by rw [fnReg]

omit HG in
theorem fnReg_ne {c : Addr} {g : Addr} {fs : List Addr} : fnReg c (g :: fs) ⊢ ⌜c ≠ 0⌝ := by
  rw [fnReg]; iintro ⟨%c', %h, -⟩; ipureintro; exact h.1

omit G HG in
theorem slt0_32 (y : BitVec 32) (hy : y < 0x80000000#32) :
    BitVec.slt (0 : BitVec 64) (BitVec.signExtend 64 y) = decide ((0 : BitVec 32) < y) := by
  bv_decide

omit G HG in
theorem slt0_small (n : Nat) (h : n < 2 ^ 31) :
    BitVec.slt (0 : BitVec 64) (BitVec.signExtend 64 (BitVec.ofNat 32 n)) = decide (0 < n) := by
  rw [slt0_32 _ (by rw [BitVec.lt_def]; simp; omega)]
  simp [BitVec.lt_def]; omega

/-- A function's read-only fields and the validity of its constants, from its entry. -/
theorem mEnt_fn {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {C : Option Addr}
    {p : Addr} {fi : FnInfo} (hk : get? M p = some (.fn fi)) :
    ([∗map] q ↦ k ∈ M, mEnt M H S T C q k) ⊢
      □ (fnRo p fi ∗ [∗list] v ∈ fi.consts, valOk v) ∗ [∗map] q ↦ k ∈ M, mEnt M H S T C q k := by
  iintro Hm
  icases (BigSepM.bigSepM_lookup_acc hk).1 $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, Hb, Hk⟩
  simp only [mBody, objBody, fnBody, objRo, objRest]
  icases Hb with ⟨⟨%fb, %ca, %lo, %de, %j, %nj, Hb1, Hb2, Hb3, Hb4, Hb5, Hb6, Hb7, Hb8, #Hcs⟩, Hi⟩
  icases Hro with ⟨#Hty, #Hn, #Hf, #Hic⟩
  isplitr
  · imodintro; iframe Hf Hcs
  iapply Hcl
  iframe Hty Hn Hf Hic Hmem Hk
  isplitr [Hi]; rotate_left; · iexact Hi
  iexists fb, ca, lo, de, j, nj; iframe; imodintro; iexact Hcs

set_option maxHeartbeats 8000000 in
/-- The loop over the constants of the function `g` at `0x40004628`, from constant `i` on. -/
theorem gc_fc_loop {M : MemF Kind} {L FS : List Addr} {f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} {g : Addr} {fi : FnInfo} (hok : GcOk M L FS) : ∀ (k i : Nat) (y : Nat → BitVec 64)
    (S T : List Addr), i + k + 1 = fi.consts.length → y 0 = 0 → y 3 = gpAddr →
    (y 2).toNat % 16 = 0 → y 8 = BitVec.ofNat 64 i → y 15 = g → g.toNat % 8 = 0 →
    (y 9).toNat % 8 = 0 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo g fi -∗ □ ([∗list] v ∈ fi.consts, valOk v) -∗
      □ ptsN (y 9) .discard rwPerm 8 g -∗ slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S T none -∗
      (∀ y' S' T', ⌜Clobbers y y' (1 :: 8 :: callerSaved) ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ j (h : j < fi.consts.length), i ≤ j → MarkedV M S' fi.consts[j]⌝ -∗
        slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run ⟨0x40004b24#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004afc#64, y, f⟩) {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i y S T hik hy0 hgp hsp hy8 hg hga h9a
    subst hg
    iintro #HC #HΦ #Hf #Hcs #Hc9 Hsl HA HM K
    ihave #Hc := rtCtx_text $$ HC
    unfold fnRo
    icases Hf with ⟨%hf, -, -, -, -, -, #H48, #H56, -, -, -, -, #Hcb, -, -⟩
    have hi : i < fi.consts.length := by omega
    have he := arr_elem (dq := .discard) (p := rwPerm) (rest := []) fi.consts i fi.constsP hi
    rw [List.append_nil] at he
    ihave ⟨#He, -⟩ := he $$ Hcb
    sl_step Hc with H48
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [hy8, shl3]
    sl_step Hc with He
    sl_step Hc
    sl_regs x hx
    have hx0 : x 0 = 0 := by rw [← hx]; sl_simp; try exact hy0
    have hx3 : x 3 = gpAddr := by rw [← hx]; sl_simp; try exact hgp
    have hx2 : x 2 = y 2 := by rw [← hx]; sl_simp
    have hx10 : x 10 = fi.consts[i] := by rw [← hx]; sl_simp
    iapply gc_mark_spec (C := none) hok hx0 hx3 (by rw [hx2]; exact hsp) $$ HC HΦ [] [Hsl] HA HM
    · rw [hx10]; iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hi)) $$ Hcs
    · rw [hx2]; iexact Hsl
    iintro %z %S1 %T1 %⟨hcz, hS1, hm1⟩ Hsl HA HM
    sl_ret hx
    have hz8 : z 8 = BitVec.ofNat 64 i + 1#64 := by rw [hcz 8 (by decide), ← hx]; sl_simp; try rw [hy8]
    have hz9 : z 9 = y 9 := by rw [hcz 9 (by decide), ← hx]; sl_simp
    have hz0 : z 0 = 0 := (hcz 0 (by decide)).trans hx0
    have hz3 : z 3 = gpAddr := (hcz 3 (by decide)).trans hx3
    have hz2 : z 2 = y 2 := (hcz 2 (by decide)).trans hx2
    rw [← hz9]
    sl_step Hc with Hc9
    sl_step Hc
    sl_step Hc with H56
    sl_step Hc
    have hn := hf.2.2.1
    have hn' := hf.2.2.2.2.2.2.2.2.2
    have e8 : z 8 = BitVec.ofNat 64 (i + 1) := by
      rw [hz8]; apply BitVec.eq_of_toNat_eq; simp; try omega
    rw [e8, slt_small _ _ (by omega) (by omega)]
    rw [if_neg (by simp; omega)]
    sl_regs w hw
    iapply K $$ %w %S1 %T1 [] [Hsl] HA HM
    · ipureintro
      refine ⟨?_, hS1, fun j hj hij => ?_⟩
      · intro j hj
        have hj' : j ∉ callerSaved := fun h => hj (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        have hcj := hcz j hj'
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
        rw [← hw]; simp [updX, hj]; rw [hcj, ← hx]; simp [updX, hj]
      · have : j = i := by omega
        subst this; rw [← hx10]; exact hm1
    · rw [← hx2]; iexact Hsl
  | succ k ih =>
    intro i y S T hik hy0 hgp hsp hy8 hg hga h9a
    subst hg
    iintro #HC #HΦ #Hf #Hcs #Hc9 Hsl HA HM K
    ihave #Hc := rtCtx_text $$ HC
    ihave #Hfk := Hf
    unfold fnRo
    icases Hf with ⟨%hf, -, -, -, -, -, #H48, #H56, -, -, -, -, #Hcb, -, -⟩
    have hi : i < fi.consts.length := by omega
    have he := arr_elem (dq := .discard) (p := rwPerm) (rest := []) fi.consts i fi.constsP hi
    rw [List.append_nil] at he
    ihave ⟨#He, -⟩ := he $$ Hcb
    sl_step Hc with H48
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [hy8, shl3]
    sl_step Hc with He
    sl_step Hc
    sl_regs x hx
    have hx0 : x 0 = 0 := by rw [← hx]; sl_simp; try exact hy0
    have hx3 : x 3 = gpAddr := by rw [← hx]; sl_simp; try exact hgp
    have hx2 : x 2 = y 2 := by rw [← hx]; sl_simp
    have hx10 : x 10 = fi.consts[i] := by rw [← hx]; sl_simp
    iapply gc_mark_spec (C := none) hok hx0 hx3 (by rw [hx2]; exact hsp) $$ HC HΦ [] [Hsl] HA HM
    · rw [hx10]; iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hi)) $$ Hcs
    · rw [hx2]; iexact Hsl
    iintro %z %S1 %T1 %⟨hcz, hS1, hm1⟩ Hsl HA HM
    sl_ret hx
    have hz8 : z 8 = BitVec.ofNat 64 i + 1#64 := by rw [hcz 8 (by decide), ← hx]; sl_simp; try rw [hy8]
    have hz9 : z 9 = y 9 := by rw [hcz 9 (by decide), ← hx]; sl_simp
    have hz0 : z 0 = 0 := (hcz 0 (by decide)).trans hx0
    have hz3 : z 3 = gpAddr := (hcz 3 (by decide)).trans hx3
    have hz2 : z 2 = y 2 := (hcz 2 (by decide)).trans hx2
    rw [← hz9]
    sl_step Hc with Hc9
    sl_step Hc
    sl_step Hc with H56
    sl_step Hc
    have hn := hf.2.2.1
    have hn' := hf.2.2.2.2.2.2.2.2.2
    have e8 : z 8 = BitVec.ofNat 64 (i + 1) := by
      rw [hz8]; apply BitVec.eq_of_toNat_eq; simp; try omega
    rw [e8, slt_small _ _ (by omega) (by omega)]
    rw [if_pos (by simp; omega)]
    sl_regs w hw
    have hwc : Clobbers z w callerSaved := by
      intro j hj
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
      rw [← hw]; simp [updX, hj]
    have hw15 : w 15 = y 15 := by rw [← hw]; simp [updX]
    have hw8 : w 8 = BitVec.ofNat 64 (i + 1) := by rw [hwc 8 (by decide), e8]
    have hw9 : w 9 = y 9 := by rw [hwc 9 (by decide), hz9]
    have hw0 : w 0 = 0 := by rw [hwc 0 (by decide), hz0]
    have hw3 : w 3 = gpAddr := by rw [hwc 3 (by decide), hz3]
    have hw2 : w 2 = y 2 := by rw [hwc 2 (by decide), hz2]
    iapply ih (i + 1) w S1 T1 (by omega) hw0 hw3 (by rw [hw2]; exact hsp) hw8 hw15 hga
      (by rw [hw9]; exact h9a) $$ HC HΦ [] Hcs [] [Hsl] HA HM [K]
    · unfold fnRo; iexact Hfk
    · rw [hw9, ← hz9]; iexact Hc9
    · rw [hw2, ← hx2]; iexact Hsl
    iintro %y' %S' %T' %⟨hc', hS', hm'⟩ Hsl HA HM
    iapply K $$ %y' %S' %T' [] [Hsl] HA HM
    · ipureintro
      refine ⟨?_, fun p h => hS' p (hS1 p h), fun j hj hij => ?_⟩
      · intro j hj
        have hj' : j ∉ callerSaved := fun h => hj (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        have hcj := hcz j hj'
        have hwj := hwc j hj'
        rw [hc' j hj, hwj]
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
        rw [hcj, ← hx]; simp [updX, hj]
      · rcases Nat.lt_or_ge i j with h | h
        · exact hm' j hj (by omega)
        · have : j = i := by omega
          subst this; rw [← hx10]; exact hm1.mono hS'
    · rw [hw2]; iexact Hsl

set_option maxHeartbeats 8000000 in
/-- The loop over the function registry at `0x40004618`, from the cell `s1`, listing `FS'`. -/
theorem gc_reg_loop {M : MemF Kind} {L FS : List Addr} {f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} (hok : GcOk M L FS) : ∀ (FS' : List Addr) (y : Nat → BitVec 64) (S T : List Addr),
    FS' ≠ [] → y 0 = 0 → y 3 = gpAddr → (y 2).toNat % 16 = 0 →
    (∀ g ∈ FS', ∃ fi, get? M g = some (.fn fi)) →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnReg (y 9) FS' -∗ slots (y 2 - 192) 24 -∗ allocW -∗
      markSt M L S T none -∗
      (∀ y' S' T', ⌜Clobbers y y' (1 :: 8 :: 9 :: callerSaved) ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ g ∈ FS', ∀ fi, get? M g = some (.fn fi) → ∀ v ∈ fi.consts, MarkedV M S' v⌝ -∗
        slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run ⟨0x40004b2c#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004aec#64, y, f⟩) {{ Φ }}
  | [], _, _, _, h, _, _, _, _ => absurd rfl h
  | g :: fs, y, S, T, _, hy0, hgp, hsp, hfs => by
    rw [fnReg]
    iintro #HC #HΦ #Hr Hsl HA HM K
    ihave #Hc := rtCtx_text $$ HC
    obtain ⟨fi, hk⟩ := hfs g List.mem_cons_self
    icases Hr with ⟨%c', %hc, #Hg, #Hn, #Hr⟩
    unfold markSt
    icases HM with ⟨Hauth, Hm, %hT, Hstk⟩
    icases mEnt_fn hk $$ Hm with ⟨#Hf, Hm⟩
    icases Hf with ⟨#Hf, #Hcs⟩
    ihave #Hfk := Hf
    unfold fnRo
    icases Hf with ⟨%hf, -, -, -, -, -, -, #H56, -, -, -, -, -, -, -⟩
    sl_step Hc with Hg
    sl_step Hc
    sl_step Hc with H56
    sl_step Hc
    have hn := hf.2.2.1
    have hn' := hf.2.2.2.2.2.2.2.2.2
    rw [slt0_small _ (by omega)]
    sl_regs w hw
    have hwc : Clobbers y w (1 :: 8 :: callerSaved) := by
      intro j hj
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
      rw [← hw]; simp [updX, hj]
    ihave Kt : (∀ u S1 T1, ⌜Clobbers y u (1 :: 8 :: callerSaved) ∧ (∀ p ∈ S, p ∈ S1) ∧
        ∀ v ∈ fi.consts, MarkedV M S1 v⌝ -∗ slots (y 2 - 192) 24 -∗ allocW -∗
        markSt M L S1 T1 none -∗ WP (AExpr.run ⟨0x40004b24#64, u, f⟩) {{ Φ }}) $$ [K]
    · iintro %u %S1 %T1 %⟨hcu, hS1, hm1⟩ Hsl HA HM
      have hu9 : u 9 = y 9 := hcu 9 (by decide)
      have hu0 : u 0 = 0 := (hcu 0 (by decide)).trans hy0
      rw [← hu9]
      sl_step Hc with Hn
      sl_step Hc
      sl_regs v hv
      have hvc : Clobbers y v (1 :: 8 :: 9 :: callerSaved) := by
        intro j hj
        simp only [List.mem_cons, not_or] at hj
        rw [← hv]; simp [updX, hj.2.2.1]
        exact hcu j (by simp only [List.mem_cons, not_or]; exact ⟨hj.1, hj.2.1, hj.2.2.2⟩)
      have hmk : ∀ S', (∀ p ∈ S1, p ∈ S') → ∀ fj, get? M g = some (.fn fj) →
          ∀ w ∈ fj.consts, MarkedV M S' w := by
        intro S' hS' fj hfj w hw
        rw [hk] at hfj; cases hfj; exact (hm1 w hw).mono hS'
      cases fs with
      | nil =>
        icases fnReg_nil $$ Hr with %h0
        rw [if_neg (by simp [h0])]
        iapply K $$ %v %S1 %T1 [] [Hsl] HA [HM]
        · ipureintro
          refine ⟨hvc, hS1, fun g' hg' => ?_⟩
          simp only [List.mem_singleton] at hg'; subst hg'
          exact hmk S1 (fun _ h => h)
        · iexact Hsl
        · unfold markSt; iexact HM
      | cons g' fs' =>
        ihave %hc0 := fnReg_ne $$ Hr
        rw [if_pos (by simpa using hc0)]
        have hv9 : v 9 = c' := by rw [← hv]; simp [updX]
        have hv0 : v 0 = 0 := (hvc 0 (by decide)).trans hy0
        have hv3 : v 3 = gpAddr := (hvc 3 (by decide)).trans hgp
        have hv2 : v 2 = y 2 := hvc 2 (by decide)
        iapply gc_reg_loop hok (g' :: fs') v S1 T1 (by simp) hv0 hv3 (by rw [hv2]; exact hsp)
          (fun g'' h => hfs g'' (List.mem_cons_of_mem _ h)) $$ HC HΦ [] [Hsl] HA HM [K]
        · rw [hv9]; iexact Hr
        · rw [hv2]; iexact Hsl
        iintro %y' %S' %T' %⟨hc', hS', hm'⟩ Hsl HA HM
        iapply K $$ %y' %S' %T' [] [Hsl] HA [HM]
        · ipureintro
          refine ⟨hvc.trans hc', fun p h => hS' p (hS1 p h), fun g'' hg'' => ?_⟩
          rcases List.mem_cons.1 hg'' with rfl | hg''
          · exact hmk S' hS'
          · exact hm' g'' hg''
        · rw [hv2]; iexact Hsl
        · unfold markSt; iexact HM
    by_cases h0 : fi.fc.nconsts = 0
    · rw [if_pos (by simp; omega)]
      iapply Kt $$ %w %S %T [] [Hsl] HA [Hauth Hm Hstk]
      · ipureintro
        refine ⟨hwc, fun p h => h, fun v hv => ?_⟩
        have : fi.consts = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [this] at hv; simp at hv
      · iexact Hsl
      · unfold markSt; iframe Hauth Hm Hstk; ipureintro; exact hT
    · rw [if_neg (by simp; omega)]
      have hw9 : w 9 = y 9 := hwc 9 (by decide)
      have hw0 : w 0 = 0 := (hwc 0 (by decide)).trans hy0
      have hw3 : w 3 = gpAddr := (hwc 3 (by decide)).trans hgp
      have hw2 : w 2 = y 2 := hwc 2 (by decide)
      have hw8 : w 8 = BitVec.ofNat 64 0 := by rw [← hw]; simp [updX]
      have hw15 : w 15 = g := by rw [← hw]; simp [updX]
      iapply gc_fc_loop (g := g) (fi := fi) hok (fi.consts.length - 1) 0 w S T (by omega) hw0 hw3
        (by rw [hw2]; exact hsp) hw8 hw15 hc.2.2 (by rw [hw9]; exact hc.2.1)
        $$ HC HΦ [] Hcs [] [Hsl] HA [Hauth Hm Hstk] [Kt]
      · unfold fnRo; iexact Hfk
      · rw [hw9]; iexact Hg
      · rw [hw2]; iexact Hsl
      · unfold markSt; iframe Hauth Hm Hstk; ipureintro; exact hT
      iintro %u %S1 %T1 %⟨hcu, hS1, hm1⟩ Hsl HA HM
      iapply Kt $$ %u %S1 %T1 [] [Hsl] HA HM
      · ipureintro
        refine ⟨hwc.trans hcu, hS1, fun v hv => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
        exact hm1 j hj (Nat.zero_le _)
      · rw [hw2]; iexact Hsl

end JuicySteak.Sep
