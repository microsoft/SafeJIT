/-
`rt_unop` (`400099c0`): `-`, `!`, `~`, `+`, `++`, `--` on a value.
-/
import SafeJIT.RV.Sep.Intf.UnOp
import SafeJIT.RV.Sep.Intf.BinopT

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.js_error_spec.Stmt]
variable [Holds SafeJIT.Sep.mk_number_spec.Stmt]
variable [Holds SafeJIT.Sep.rt_truthy_spec.Stmt]
variable [Holds SafeJIT.Sep.to_int32_spec.Stmt]
variable [Holds SafeJIT.Sep.to_number_spec.Stmt]
variable [HG : HeapGS]

theorem uoK_mono {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {P Q : BitVec 64 → Prop}
    (h : ∀ r, Q r → P r) : uoK x f nj Φ P ⊢ uoK x f nj Φ Q := by
  iintro K %x' %f' %hc #Hv %hq
  iapply K $$ %x' %f' %hc Hv %(h _ hq)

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

section uo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * uoW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 8000000 in
/-- After the epilogue: tail-call `mk_number(fa0)`. -/
theorem uo_mk {z g : Nat → BitVec 64} {c : BitVec 64} {P : BitVec 64 → Prop} (hz : Clobbers x z callerSaved)
    (hg : FKeep f g) (hP : ∀ r, MkEx (g 10) r → P r) :
    ⊢ □ rtCtx pm -∗ word8 (x 2 - 16) -∗ sv (x 2 - 8) c -∗
      slots (x 2 - BitVec.ofNat 64 (8 * uoW nj)) (t32W nj) -∗ rtWorld -∗ joinSt nj -∗ uoK x f nj Φ P -∗
      WP (AExpr.run ⟨&mk_number#64, z, g⟩) {{ Φ }} := by
  iintro #HC H0 H1 Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave #HM := rtCtx_mk $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  iapply mk_number_spec (x := z) (f := g) (pm := rwPerm) (by rw [hz 0 (by decide)]; exact hx0) rfl $$ Hc HM
  iintro %x' %f' %⟨hc, hf, hn, hm⟩
  rw [show z 1 = x 1 from hz 1 (by decide)]
  iapply K $$ %x' %f' [] [] [] [H0 H1 Hl] HW HJ
  · ipureintro; exact ⟨hz.trans hc, hg.trans hf⟩
  · iapply isNum_valOk hn
  · ipureintro; exact hP _ hm
  iapply uo_close x nj hsl
  iframe Hl H0 H1

set_option hygiene false in
/-- At `j mk_number` (after `ld ra; …; addi sp`), close via `uo_mk` (`tac` proves `unQ o`). -/
macro "uo_tn_fin" tac:tacticSeq : tactic => `(tactic| (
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
  iapply uo_mk hx0 hgp hsp hsl hvA hfk (P := unQ o (x 11)) (by $tac) $$ HC H0 H1 Hl HW HJ K))

set_option hygiene false in
/-- `unQ o` of `mk_number` of the floating-point result. -/
local macro "uo_unP" : tactic => `(tactic| (
  intro r hm hF ha v hv hi
  refine (hm hF v (Bc.i32_exact v hi) ?_).2 hi
  have e1 := hn1 (by rw [hz10]; exact ha)
  rw [hz10] at e1
  subst hgv ho
  try simp only [updF, if_true]
  rw [e1, hF.cvt]
  have hE := hF.un_eq hv hi
  rw [Bc.dbl_one] at hE
  first | exact hE.1 rfl | exact hE.2.1 rfl | exact hE.2.2.1 rfl | exact hE.2.2.2 rfl))

set_option maxHeartbeats 16000000 in
/-- The numeric operators `-`, `+`, `++`, `--`. -/
theorem uo_num {y g : Nat → BitVec 64} {pc : Addr} {o : Nat} (hnj : nj ≤ 1000) (hy : UO x y) (hg : FKeep f g)
    (h10 : y 10 = x 11)
    (hpc : (pc = &rt_unop+0x68#64 ∧ o = 27) ∨ (pc = &rt_unop+0xd4#64 ∧ o = 30) ∨
      (pc = &rt_unop+0x38#64 ∧ o = 31) ∨ (pc = &rt_unop+0x50#64 ∧ o = 32)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ uoM x f nj Φ (unQ o (x 11)) -∗
      WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha ⟨H0, H1, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave #HN := rtCtx_num $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  rcases hpc with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩
  · uo_tn
    sl_step Hc with H1
    sl_step Hc
    sl_step Hc
    uo_tn_fin uo_unP
  · uo_tn
    sl_step Hc with H1
    sl_step Hc
    uo_tn_fin uo_unP
  all_goals
    uo_tn
    ihave #Hna := numRo_one $$ HN
    have hx13 : x1 3 = gpAddr := (hx1A 3 (by decide)).trans hgp
    sl_step Hc with Hna
    sl_step Hc with H1
    sl_step Hc
    sl_step Hc
    uo_tn_fin uo_unP

set_option maxHeartbeats 8000000 in
/-- `!`: `rt_truthy`, then box the negated boolean. -/
theorem uo_not {y g : Nat → BitVec 64} (hy : UO x y) (hg : FKeep f g) (h10 : y 10 = x 11) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 11) -∗ uoM x f nj Φ (fun r => isBoolV r ∧ Bc.NotRes (x 11) r) -∗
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
    obtain ⟨h01, ht⟩ := hb
    rw [hz10] at ht
    subst hv; sl_simp
    refine ⟨?_, _, ht, ?_⟩ <;> rcases h01 with h | h <;>
      (simp only [h, isBoolV, Bc.vTrue, Bc.vFalse]; decide)
  iapply uo_close x nj hsl
  iframe Hl H0
  iapply ptsN_mv (by bv_omega) $$ H1

set_option maxHeartbeats 8000000 in
/-- `~`: an `int32` directly, anything else through `to_int32`. -/
theorem uo_bnot {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : UO x y) (hg : FKeep f g)
    (h10 : y 10 = x 11) (h11 : y 11 = x 11) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗
      uoM x f nj Φ (fun r => Bc.IsInt (x 11) → r = Bc.mkInt (~~~ Bc.lo32 (x 11))) -∗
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
    uo_bn_fin hyA hg (intro _; subst hv; sl_simp; rw [h11]; unfold Bc.mkInt Bc.lo32; bv_decide)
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
  uo_bn_fin hx1A (hg.trans (FAg4.fkeep hf1)) (intro ha; exfalso; unfold Bc.IsInt at ha; rw [h11] at hi; exact hi ha)

end uo

/-- `rt_unop`'s jump table at `4000fe6c`, indexed by `op - 27`. -/
def uoTgtL : List (BitVec 32) :=
  [&rt_unop+0x68, &rt_unop+0x7c, &rt_unop+0x9c, &rt_unop+0xd4, &rt_unop+0x38, &rt_unop+0x50]

def uoTgt (k : Nat) : BitVec 32 := uoTgtL.getD k 0

omit G HG in
theorem uoTgt_img : (postText.drop 7364).take (tblB uoTgt 6).length = tblB uoTgt 6 := by
  decide +kernel

omit G HG in
theorem uoTgt_cases : ∀ j < 6, let p := BitVec.signExtend 64 (uoTgt j) &&& 18446744073709551614#64;
    (p = &rt_unop+0x68#64 ∨ p = &rt_unop+0xd4#64 ∨ p = &rt_unop+0x38#64 ∨ p = &rt_unop+0x50#64) ∨
    p = &rt_unop+0x7c#64 ∨ p = &rt_unop+0x9c#64 := by
  decide +kernel

omit G HG in
theorem uoT_addr (t : BitVec 32) (h : t ≤ 5#32) :
    BitVec.signExtend 64 t <<< 32#6 >>> 30#6 + &rodata+0x1cc4#64 = &rodata+0x1cc4#64 + BitVec.ofNat 64 (4 * t.toNat) := by
  rw [BitVec.le_def] at h; simp at h
  have : t = BitVec.ofNat 32 t.toNat := by simp
  generalize t.toNat = n at h this; subst this
  rcases n with _|_|_|_|_|_|n <;> first | omega | decide

omit G HG in
theorem uoT_B : (&_etext#64 + BitVec.ofNat 64 7364) = &rodata+0x1cc4#64 := by decide

omit G HG in
theorem uoT_al : ∀ n < 6, (&rodata+0x1cc4#64 + BitVec.ofNat 64 (4 * n)).toNat % 4 = 0 := by decide

/-- `"internal error: bad unop "`. -/
def badUnPre : List Byte :=
  "internal error: bad unop ".toList.map fun ch => BitVec.ofNat 8 ch.toNat

omit G HG in
theorem badUn_img : (postText.drop 3008).take ((badUnPre ++ [37, 100]).length + 1) =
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

spec_holds rt_unop_spec := by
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
    have hv10 : v 10 = &_etext#64 + BitVec.ofNat 64 3008 := by subst hv; sl_simp
    ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
    ihave HM := roImg_str (pm := pm) 3008 _ badUn_img (by decide) $$ HI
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
  have hcb : (x 10).toNat = 29 →
      BitVec.signExtend 64 (uoTgt t.toNat) &&& 18446744073709551614#64 = &rt_unop+0x9c#64 := by
    intro h
    have e : x 10 = 29#64 := BitVec.eq_of_toNat_eq (by simp [h])
    rw [e] at ht; subst ht; decide
  have hcN : ∀ c, (x 10).toNat = c → c = 27 ∨ c = 30 ∨ c = 31 ∨ c = 32 →
      BitVec.signExtend 64 (uoTgt t.toNat) &&& 18446744073709551614#64 =
        (if c = 27 then &rt_unop+0x68#64 else if c = 30 then &rt_unop+0xd4#64
          else if c = 31 then &rt_unop+0x38#64 else &rt_unop+0x50#64) := by
    intro c h hc
    have e : x 10 = BitVec.ofNat 64 c := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt (x 10).isLt])
    rw [e] at ht
    rcases hc with rfl | rfl | rfl | rfl <;> (subst ht; decide)
  iterate 5 sl_step Hc
  ihave ⟨%hpm, -, -, HI⟩ := rtCtx_open $$ HC
  ihave HT := roImg_bytes (pm := pm) 7364 _ uoTgt_img (by decide) $$ HI
  sl_regs v hv
  have hva : v 15 = &rodata+0x1cc4#64 + BitVec.ofNat 64 (4 * t.toNat) := by
    subst hv; sl_simp; exact uoT_addr t htl
  have hal : (v 15).toNat % 4 = 0 := by rw [hva]; exact uoT_al _ hj
  ihave ⟨Ht, -⟩ := tbl_rd _ 6 _ hj (&_etext#64 + BitVec.ofNat 64 7364) (v 15) (by rw [hva, uoT_B]) $$ HT
  have hP := uoTgt_cases _ hj
  generalize uoTgt t.toNat = w at hP hcm hcb hcN ⊢
  clear hva hj htl hbad ht
  iapply (wp_text_load 7384 (by decide) rfl (by exact (by decide : (&rt_unop+0x2c#64 : BitVec 64) = textAddr 7384)) rfl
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
  generalize BitVec.signExtend 64 w &&& 18446744073709551614#64 = p at hP hcm hcb hcN ⊢
  have hnu : ∀ r, p ≠ &rt_unop+0x68#64 → p ≠ &rt_unop+0xd4#64 → p ≠ &rt_unop+0x38#64 →
      p ≠ &rt_unop+0x50#64 → unQ (x 10).toNat (x 11) r := by
    intro r n1 n2 n3 n4 _ _ v hv
    rcases Bc.unArith_some hv with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      (have := hcN _ h (by omega); simp at this; simp_all)
  rcases hP with hpc | rfl | rfl
  · have ho : ∃ o, (p = &rt_unop+0x68#64 ∧ o = 27) ∨ (p = &rt_unop+0xd4#64 ∧ o = 30) ∨
        (p = &rt_unop+0x38#64 ∧ o = 31) ∨ (p = &rt_unop+0x50#64 ∧ o = 32) := by
      rcases hpc with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨o, hpo⟩ := ho
    ihave K := uoK_mono (P := uoQ (x 10) (x 11)) (Q := unQ o (x 11)) (fun r hq => ⟨fun h => absurd (hcm h) (by
      rcases hpo with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide), fun h => absurd (hcb h) (by
      rcases hpo with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide), fun hF ha v hv hi => hq hF ha v (by
      rcases Bc.unArith_some hv with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
        (have := hcN _ h (by omega); rw [h] at hv
         rcases hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
           first | exact hv | exact absurd this (by decide))) hi⟩) $$ K
    iapply uo_num hx0 hgp hsp hsl hnj hyU hg h10 hpo $$ HC HΦ Ha [H0 H1 Hl HW HJ K]
    uo_asm
  · ihave K := uoK_mono (P := uoQ (x 10) (x 11)) (Q := fun r => isBoolV r ∧ Bc.NotRes (x 11) r)
      (fun r hb => ⟨fun _ => hb, fun h => absurd (hcb h) (by decide), hnu r (by decide) (by decide) (by decide)
        (by decide)⟩) $$ K
    iapply uo_not hx0 hgp hsp hsl hyU hg h10 $$ HC Ha [H0 H1 Hl HW HJ K]
    uo_asm
  · ihave K := uoK_mono (P := uoQ (x 10) (x 11)) (Q := fun r => Bc.IsInt (x 11) → r = Bc.mkInt (~~~ Bc.lo32 (x 11)))
      (fun r hr => ⟨fun h => absurd (hcm h) (by decide), fun _ => hr, hnu r (by decide) (by decide) (by decide)
        (by decide)⟩) $$ K
    iapply uo_bnot hx0 hgp hsp hsl hnj hyU hg h10 h11 $$ HC HΦ Ha [H0 H1 Hl HW HJ K]
    uo_asm

end SafeJIT.Sep
