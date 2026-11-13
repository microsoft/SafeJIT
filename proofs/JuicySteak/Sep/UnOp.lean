/-
`rt_unop` (`400099c0`): `-`, `!`, `~`, `+`, `++`, `--` on a value.
-/
import JuicySteak.Sep.BinopT

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-- `rt_unop`'s stack: its 2-word frame above `to_int32`'s. -/
def uoW (nj : Nat) : Nat := t32W nj + 2

/-- The continuation of `rt_unop`: a valid value in `a0`, of which `P` holds. -/
abbrev uoK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) (P : BitVec 64 → Prop := fun _ => True) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ □ valOk (x' 10) -∗ ⌜P (x' 10)⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (uoW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

theorem uoK_mono {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {P Q : BitVec 64 → Prop}
    (h : ∀ r, Q r → P r) : uoK x f nj Φ P ⊢ uoK x f nj Φ Q := by
  iintro K %x' %f' %hc #Hv %hq
  iapply K $$ %x' %f' %hc Hv %(h _ hq)

/-- `rt_unop`'s result predicate: `!` returns a boolean. -/
def uoP (o r : BitVec 64) : Prop := o.toNat = 28 → isBoolV r

/-- The state inside `rt_unop`'s frame. -/
abbrev uoM (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) (P : BitVec 64 → Prop := fun _ => True) : IP :=
  iprop(word8 (x 2 - 16) ∗ sv (x 2 - 8) (x 1) ∗ slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (t32W nj) ∗
    rtWorld ∗ joinSt nj ∗ uoK x f nj Φ P)

/-- Registers inside `rt_unop`'s frame. -/
def UO (x y : Nat → BitVec 64) : Prop := Clobbers x y (1 :: 2 :: callerSaved) ∧ y 2 = x 2 - 16

theorem uo_open (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * uoW nj ≤ (x 2).toNat) :
    slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (uoW nj) ⊢
      (word8 (x 2 - 16) ∗ word8 (x 2 - 8)) ∗ slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (t32W nj) := by
  have e := slots_split (a := x 2 - BitVec.ofNat 64 (8 * uoW nj)) (t32W nj) 2 (b := x 2 - 16)
    (by unfold uoW at hsl ⊢; bv_omega)
  rw [show t32W nj + 2 = uoW nj from rfl] at e
  iintro Hl
  ihave ⟨Hl, Hs⟩ := e.1 $$ Hl
  iframe Hl
  ihave ⟨H0, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hs
  iframe H0
  iexists _; iapply ptsN_mv (by bv_omega) $$ H1

theorem uo_close (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * uoW nj ≤ (x 2).toNat) {c : BitVec 64} :
    (word8 (x 2 - 16) ∗ sv (x 2 - 8) c) ∗ slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (t32W nj) ⊢
      slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (uoW nj) := by
  have e := slots_split (a := x 2 - BitVec.ofNat 64 (8 * uoW nj)) (t32W nj) 2 (b := x 2 - 16)
    (by unfold uoW at hsl ⊢; bv_omega)
  rw [show t32W nj + 2 = uoW nj from rfl] at e
  iintro ⟨⟨H0, H1⟩, Hl⟩
  iapply e.2
  iframe Hl
  iapply slots_succ.2; iframe H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  simp only [slots]; iempintro

omit HG in
/-- Split `rt_unop`'s callee area into 4 low words and `to_number`'s stack. -/
theorem uo_lo (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * uoW nj ≤ (x 2).toNat) :
    slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (t32W nj) ⊣⊢
      slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) 4 ∗
      slots (x 2 - 16 - BitVec.ofNat 64 (8 * tnW nj)) (tnW nj) := by
  have := tsW_ge nj
  rw [show t32W nj = 4 + tnW nj by unfold t32W; omega]
  exact slots_split 4 (tnW nj) (by unfold uoW t32W tnW at hsl ⊢; bv_omega)

omit G HG in
theorem FKeep.updk {f g : Nat → BitVec 64} (h : FKeep f g) (k : Nat) (hk : k = 10 ∨ k = 14 ∨ k = 15)
    (v : BitVec 64) : FKeep f (updF g k v) := by
  intro r hr; simp only [updF]; rw [if_neg (by omega)]; exact h r hr

section uo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * uoW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 8000000 in
/-- After the epilogue: tail-call `mk_number(fa0)`. -/
theorem uo_mk {z g : Nat → BitVec 64} {c : BitVec 64} (hz : Clobbers x z callerSaved) (hg : FKeep f g) :
    ⊢ □ rtCtx pm -∗ word8 (x 2 - 16) -∗ sv (x 2 - 8) c -∗
      slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (t32W nj) -∗ rtWorld -∗ joinSt nj -∗ uoK x f nj Φ -∗
      WP (AExpr.run ⟨&mk_number#64, z, g⟩) {{ Φ }} := by
  iintro #HC H0 H1 Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave #HM := rtCtx_mk $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  iapply mk_number_spec (x := z) (f := g) (pm := rwPerm) (by rw [hz 0 (by decide)]; exact hx0) rfl $$ Hc HM
  iintro %x' %f' %⟨hc, hf, hn⟩
  rw [show z 1 = x 1 from hz 1 (by decide)]
  iapply K $$ %x' %f' [] [] [] [H0 H1 Hl] HW HJ
  · ipureintro; exact ⟨hz.trans hc, hg.trans hf⟩
  · iapply isNum_valOk hn
  · ipureintro; trivial
  iapply uo_close x nj hsl
  iframe Hl H0 H1

set_option hygiene false in
/-- `jal to_number` on `a0`, continuing after the call with registers `x1`. -/
macro "uo_tn" : tactic => `(tactic| (
  ihave ⟨Hlo, Hl⟩ := (uo_lo x nj hsl).1 $$ Hl
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; exact (hyA 0 (by decide)).trans hx0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact (hyA 3 (by decide)).trans hgp
  have hz2 : z 2 = x 2 - 16 := by subst hz; sl_simp; exact hy2
  have hz10 : z 10 = x 11 := by subst hz; sl_simp; exact h10
  have hzA : Clobbers x z (1 :: 2 :: callerSaved) := by subst hz; eclobu hyA
  iapply to_number_spec (x := z) (pm := pm) hz0 hz3 (by rw [hz2]; bv_omega)
    (by rw [hz2]; unfold uoW t32W at hsl; bv_omega) hnj $$ HC HΦ [] [Hl] HW HJ [H0 H1 Hlo K]
  · rw [hz10]; iexact Ha
  · iapply slots_mv (by rw [hz2]) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1⟩ Hl HW HJ
  sl_ret hz
  have hx1A : Clobbers x x1 (1 :: 2 :: callerSaved) := hzA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
  have hx12 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide)]; exact hz2
  ihave Hl := (uo_lo x nj hsl).2 $$ [Hlo Hl]
  · iframe Hlo; iapply slots_mv (by rw [hz2]) $$ Hl))

set_option hygiene false in
/-- At `j mk_number` (after `ld ra; …; addi sp`), close via `uo_mk`. -/
macro "uo_tn_fin" : tactic => `(tactic| (
  sl_step Hc
  sl_regs v hv
  sl_fregs gv hgv
  have hvA : Clobbers x v callerSaved := by subst hv; restore_clob hx1A
  have hfk : FKeep f gv := hg.trans (by
    subst hgv
    first
      | exact FAgS.fkeep hf1
      | exact (FAgS.fkeep hf1).updk 10 (by decide) _
      | exact ((FAgS.fkeep hf1).updk 15 (by decide) _).updk 10 (by decide) _)
  iapply uo_mk hx0 hgp hsp hsl hvA hfk $$ HC H0 H1 Hl HW HJ K))

set_option maxHeartbeats 16000000 in
/-- The numeric operators `-`, `+`, `++`, `--`. -/
theorem uo_num {y g : Nat → BitVec 64} {pc : Addr} (hnj : nj ≤ 1000) (hy : UO x y) (hg : FKeep f g)
    (h10 : y 10 = x 11)
    (hpc : pc = &rt_unop+0x68#64 ∨ pc = &rt_unop+0xd4#64 ∨ pc = &rt_unop+0x38#64 ∨ pc = &rt_unop+0x50#64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ uoM x f nj Φ -∗ WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha ⟨H0, H1, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave #HN := rtCtx_num $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  rcases hpc with rfl | rfl | rfl | rfl
  · uo_tn
    sl_step Hc with H1
    sl_step Hc
    sl_step Hc
    uo_tn_fin
  · uo_tn
    sl_step Hc with H1
    sl_step Hc
    uo_tn_fin
  all_goals
    uo_tn
    ihave ⟨%wa, #Hna⟩ := numRo_at &sdata+0x38#64 (by simp) $$ HN
    have hx13 : x1 3 = gpAddr := (hx1A 3 (by decide)).trans hgp
    sl_step Hc with Hna
    sl_step Hc with H1
    sl_step Hc
    sl_step Hc
    uo_tn_fin

set_option maxHeartbeats 8000000 in
/-- `!`: `rt_truthy`, then box the negated boolean. -/
theorem uo_not {y g : Nat → BitVec 64} (hy : UO x y) (hg : FKeep f g) (h10 : y 10 = x 11) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 11) -∗ uoM x f nj Φ isBoolV -∗
      WP (AExpr.run ⟨&rt_unop+0x7c#64, y, g⟩) {{ Φ }} := by
  iintro #HC #Ha ⟨H0, H1, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; exact (hyA 0 (by decide)).trans hx0
  have hz10 : z 10 = x 11 := by subst hz; sl_simp; exact h10
  have hz2 : z 2 = x 2 - 16 := by subst hz; sl_simp; exact hy2
  have hzA : Clobbers x z (1 :: 2 :: callerSaved) := by subst hz; eclobu hyA
  iapply rt_truthy_spec (x := z) (pm := pm) hz0 $$ HC [] HW [H0 H1 Hl HJ K]
  · rw [hz10]; iexact Ha
  iintro %x1 %f1 %⟨hc1, hf1, hb⟩ HW
  sl_ret hz
  have hx1A : Clobbers x x1 (1 :: 2 :: callerSaved) := hzA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
  have hx12 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide)]; exact hz2
  have hx10 : x1 0 = 0 := (hx1A 0 (by decide)).trans hx0
  sl_step Hc with H1
  iterate 6 sl_step Hc
  sl_regs v hv
  iapply K $$ %v %_ [] [] [] [H0 H1 Hl] HW HJ
  · ipureintro; exact ⟨by subst hv; restore_clob hx1A, hg.trans (FAgS.fkeep hf1)⟩
  · iapply special_valOk
    subst hv; sl_simp
    rcases hb with h | h <;> (simp only [h, hx10]; unfold IsSpecial ptrMask; decide)
  · ipureintro
    subst hv; sl_simp
    rcases hb with h | h <;> (simp only [h, hx10]; unfold isBoolV; decide)
  iapply uo_close x nj hsl
  iframe Hl H0
  iapply ptsN_mv (by bv_omega) $$ H1

set_option hygiene false in
/-- At `40009a70`: `~a0`, boxed as an `int32`, and return. -/
macro "uo_bn_fin" hxA:ident hf:term : tactic => `(tactic| (
  sl_step Hc with H1
  iterate 8 sl_step Hc
  sl_regs v hv
  iapply K $$ %v %_ [] [] [] [H0 H1 Hl] HW HJ
  · ipureintro; exact ⟨by subst hv; restore_clob $hxA, $hf⟩
  · iapply isNum_valOk
    subst hv; sl_simp; unfold IsNum; right; bv_decide
  · ipureintro; trivial
  iapply uo_close x nj hsl
  iframe Hl H0
  iapply ptsN_mv (by bv_omega) $$ H1))

set_option maxHeartbeats 8000000 in
/-- `~`: an `int32` directly, anything else through `to_int32`. -/
theorem uo_bnot {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : UO x y) (hg : FKeep f g)
    (h10 : y 10 = x 11) (h11 : y 11 = x 11) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ uoM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_unop+0x9c#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha ⟨H0, H1, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  iterate 4 sl_step Hc
  sl_cases hi
  · sl_step Hc
    sl_step Hc
    uo_bn_fin hyA hg
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact (hyA 0 (by decide)).trans hx0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact (hyA 3 (by decide)).trans hgp
  have hz10 : z 10 = x 11 := by subst hz; sl_simp; exact h10
  have hz2 : z 2 = x 2 - 16 := by subst hz; sl_simp; exact hy2
  have hzA : Clobbers x z (1 :: 2 :: callerSaved) := by subst hz; eclobu hyA
  iapply to_int32_spec (x := z) (pm := pm) hz0 hz3 (by rw [hz2]; bv_omega)
    (by rw [hz2]; unfold uoW at hsl; bv_omega) hnj $$ HC HΦ [] [Hl] HW HJ [H0 H1 K]
  · rw [hz10]; iexact Ha
  · iapply slots_mv (by rw [hz2]; try (unfold uoW; bv_omega)) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1⟩ Hl HW HJ
  sl_ret hz
  have hx1A : Clobbers x x1 (1 :: 2 :: callerSaved) := hzA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
  have hx12 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide)]; exact hz2
  ihave Hl := slots_mv (b := x 2 - BitVec.ofNat 64 (8 * uoW nj)) (by rw [hz2]; unfold uoW; bv_omega) $$ Hl
  have hx10 : x1 0 = 0 := (hx1A 0 (by decide)).trans hx0
  uo_bn_fin hx1A (hg.trans (FAg4.fkeep hf1))

end uo

/-- `rt_unop`'s jump table at `4000fe6c`, indexed by `op - 27`. -/
def uoTgtL : List (BitVec 32) :=
  [&rt_unop+0x68, &rt_unop+0x7c, &rt_unop+0x9c, &rt_unop+0xd4, &rt_unop+0x38, &rt_unop+0x50]

def uoTgt (k : Nat) : BitVec 32 := uoTgtL.getD k 0

omit G HG in
theorem uoTgt_img : (postText.drop 8004).take (tblB uoTgt 6).length = tblB uoTgt 6 := by
  decide +kernel

omit G HG in
theorem uoTgt_cases : ∀ j < 6, let p := BitVec.signExtend 64 (uoTgt j) &&& 18446744073709551614#64;
    (p = &rt_unop+0x68#64 ∨ p = &rt_unop+0xd4#64 ∨ p = &rt_unop+0x38#64 ∨ p = &rt_unop+0x50#64) ∨
    p = &rt_unop+0x7c#64 ∨ p = &rt_unop+0x9c#64 := by
  decide +kernel

omit G HG in
theorem uoT_addr (t : BitVec 32) (h : t ≤ 5#32) :
    BitVec.signExtend 64 t <<< 32#6 >>> 30#6 + &rodata+0x1f44#64 = &rodata+0x1f44#64 + BitVec.ofNat 64 (4 * t.toNat) := by
  rw [BitVec.le_def] at h; simp at h
  have : t = BitVec.ofNat 32 t.toNat := by simp
  generalize t.toNat = n at h this; subst this
  rcases n with _|_|_|_|_|_|n <;> first | omega | decide

omit G HG in
theorem uoT_B : (&_etext#64 + BitVec.ofNat 64 8004) = &rodata+0x1f44#64 := by decide

omit G HG in
theorem uoT_al : ∀ n < 6, (&rodata+0x1f44#64 + BitVec.ofNat 64 (4 * n)).toNat % 4 = 0 := by decide

/-- `"internal error: bad unop "`. -/
def badUnPre : List Byte :=
  "internal error: bad unop ".toList.map fun ch => BitVec.ofNat 8 ch.toNat

omit G HG in
theorem badUn_img : (postText.drop 3288).take ((badUnPre ++ [37, 100]).length + 1) =
    (badUnPre ++ [37, 100]) ++ [0] := by
  decide +kernel

omit G HG in
theorem badUn_fmt (a : List (BitVec 64)) (h : 1 ≤ a.length) :
    ∃ mr, FmtS (badUnPre ++ [37, 100]) a [] mr ∧ mr < 2 ^ 64 := by
  obtain ⟨mr, hf, hmr⟩ := fmt_d a h
  exact ⟨_, FmtS.lits _ (by decide) hf, by simp [badUnPre]; omega⟩

set_option hygiene false in
/-- Assemble `uoM` from the frame pieces. -/
local macro "uo_asm" : tactic => `(tactic| (
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [Hl]; · iexact Hl
  isplitl [HW]; · iexact HW
  isplitl [HJ]; · iexact HJ
  iexact K))

set_option maxHeartbeats 16000000 in
/-- `rt_unop(op, a)`: for a valid value `a`, return a valid value (or exit). -/
theorem rt_unop_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * uoW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (uoW nj) -∗ rtWorld -∗ joinSt nj -∗
      uoK x f nj Φ (uoP (x 10)) -∗
      WP (AExpr.run ⟨&rt_unop#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨⟨H0, ⟨%w1, H1⟩⟩, Hl⟩ := uo_open x nj hsl $$ Hl
  have := tsW_ge nj
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hbad
  · -- an unknown operator
    iterate 4 sl_step Hc
    sl_regs v hv
    have hv0 : v 0 = 0 := by subst hv; sl_simp; try exact hx0
    have hv3 : v 3 = gpAddr := by subst hv; sl_simp; exact hgp
    have hv2 : v 2 = x 2 - 16 := by subst hv; sl_simp; bv_omega
    have hv10 : v 10 = &_etext#64 + BitVec.ofNat 64 3288 := by subst hv; sl_simp
    ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
    ihave HM := roImg_str (pm := pm) 3288 _ badUn_img (by decide) $$ HI
    ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
    ihave ⟨-, Hl⟩ := (slots_split_top 170 (by unfold t32W tnW; omega) (k := t32W nj)
      (a := x 2 - BitVec.ofNat 64 (8 * uoW nj))
      (b := x 2 - 16 - 1360) (by unfold uoW t32W tnW at hsl ⊢; bv_omega)).1 $$ Hl
    iapply js_error_spec (x := v) (ss := []) (fs := badUnPre ++ [37, 100]) hv0 hv3
      (by rw [hv2]; bv_omega) (by rw [hv2]; unfold uoW t32W tnW at hsl; bv_omega) hpm hpm
      (by decide) (by decide) (badUn_fmt _ (by simp)) $$ Hc HF HR [Hl] Hos HS [HM] [] Hbn Hd HΦ
    · rw [hv2]; iexact Hl
    · rw [hv10]; iexact HM
    · simp only [strsAt]; iempintro
  generalize ht : BitVec.extractLsb' 0 32 (x 10 + 18446744073709551589#64) = t at hbad ⊢
  have htl : t ≤ 5#32 := by bv_decide
  have hj : t.toNat < 6 := by rw [BitVec.le_def] at htl; simp at htl; omega
  have hcm : (x 10).toNat = 28 →
      BitVec.signExtend 64 (uoTgt t.toNat) &&& 18446744073709551614#64 = &rt_unop+0x7c#64 := by
    intro h
    have e : x 10 = 28#64 := BitVec.eq_of_toNat_eq (by simp [h])
    rw [e] at ht; subst ht; decide
  iterate 5 sl_step Hc
  ihave ⟨%hpm, -, -, HI⟩ := rtCtx_open $$ HC
  ihave HT := roImg_bytes (pm := pm) 8004 _ uoTgt_img (by decide) $$ HI
  sl_regs v hv
  have hva : v 15 = &rodata+0x1f44#64 + BitVec.ofNat 64 (4 * t.toNat) := by
    subst hv; sl_simp; exact uoT_addr t htl
  have hal : (v 15).toNat % 4 = 0 := by rw [hva]; exact uoT_al _ hj
  ihave ⟨Ht, -⟩ := tbl_rd _ 6 _ hj (&_etext#64 + BitVec.ofNat 64 8004) (v 15) (by rw [hva, uoT_B]) $$ HT
  have hP := uoTgt_cases _ hj
  generalize uoTgt t.toNat = w at hP hcm ⊢
  clear hva hj htl hbad ht
  iapply (wp_text_load 10753 (by decide) rfl (by exact (by decide : (&rt_unop+0x2c#64 : BitVec 64) = textAddr 10753)) rfl
    ?ha ?haa (Or.inr (Or.inr (Or.inl rfl))) hal hpm) $$ Hc Ht
  case ha => simp only [Instr.access]; sl_simp; with_reducible rfl
  case haa => sl_simp
  iintro !> Ht %fl %m %hld
  sl_simp
  sl_simp at hld
  -- (`simp only [hld]` here makes the kernel recurse too deeply)
  rw [hld, Option.getD_some]
  sl_step Hc
  sl_step Hc
  have hxA : Clobbers x x (1 :: 2 :: callerSaved) := fun _ _ => rfl
  sl_regs y hy
  have hyU : UO x y := ⟨by subst hy hv; eclobu hxA, by subst hy hv; sl_simp; bv_omega⟩
  have h10 : y 10 = x 11 := by subst hy hv; sl_simp
  have h11 : y 11 = x 11 := by subst hy hv; sl_simp
  have hg : FKeep f f := fun _ _ => rfl
  generalize BitVec.signExtend 64 w &&& 18446744073709551614#64 = p at hP hcm ⊢
  rcases hP with hpc | rfl | rfl
  · ihave K := uoK_mono (P := uoP (x 10)) (Q := fun _ => True) (fun r _ h => absurd (hcm h) (by
      rcases hpc with rfl | rfl | rfl | rfl <;> decide)) $$ K
    iapply uo_num hx0 hgp hsp hsl hnj hyU hg h10 hpc $$ HC HΦ Ha [H0 H1 Hl HW HJ K]
    uo_asm
  · ihave K := uoK_mono (P := uoP (x 10)) (Q := isBoolV) (fun r hb _ => hb) $$ K
    iapply uo_not hx0 hgp hsp hsl hyU hg h10 $$ HC Ha [H0 H1 Hl HW HJ K]
    uo_asm
  · ihave K := uoK_mono (P := uoP (x 10)) (Q := fun _ => True) (fun r _ h => absurd (hcm h) (by decide)) $$ K
    iapply uo_bnot hx0 hgp hsp hsl hnj hyU hg h10 h11 $$ HC HΦ Ha [H0 H1 Hl HW HJ K]
    uo_asm

end JuicySteak.Sep
