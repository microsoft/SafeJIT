/-
`rt_binop` (`400093ec`): the prologue and the jump table over the operators.
-/
import JuicySteak.Sep.BinopD
import JuicySteak.Sep.BinopI

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

omit HG in
/-- Bytes at offset `j` of the read-only data. -/
theorem roImg_bytes {pm : Perm} (j : Nat) (s : List Byte)
    (h : (postText.drop j).take s.length = s) (hj : j ≤ 18560) :
    roImg pm ⊢ bytesQ (&_etext#64 + BitVec.ofNat 64 j) .discard pm s := by
  unfold roImg
  refine (bytesQ_split postText j _).1.trans (sep_elim_right.trans ?_)
  rw [postText_length, Nat.min_eq_left hj]
  refine (bytesQ_split _ s.length _).1.trans (sep_elim_left.trans ?_)
  rw [h]

/-- `rt_binop`'s jump table at `4000fe20`, indexed by `op - 8`. -/
def boTgtL : List (BitVec 32) :=
  [&rt_binop+0x304, &rt_binop+0x33c, &rt_binop+0x35c, &rt_binop+0xe8, &rt_binop+0x118, &rt_binop+0x140, &rt_binop+0x1a4,
   &rt_binop+0x1e4, &rt_binop+0x264, &rt_binop+0x224, &rt_binop+0x2a8, &rt_binop+0x48, &rt_binop+0x48, &rt_binop+0x48,
   &rt_binop+0x48, &rt_binop+0xc0, &rt_binop+0x37c, &rt_binop+0x398, &rt_binop+0x2e8]

def boTgt (k : Nat) : BitVec 32 := boTgtL.getD k 0

omit G HG in
theorem boTgt_img : (postText.drop 7596).take (tblB boTgt 19).length = tblB boTgt 19 := by
  decide +kernel

/-- `"internal error: bad binop "`. -/
def badBinPre : List Byte :=
  "internal error: bad binop ".toList.map fun ch => BitVec.ofNat 8 ch.toNat

omit G HG in
theorem boTgt_cases : ∀ j < 19, let p := BitVec.signExtend 64 (boTgt j) &&& 18446744073709551614#64;
    p = &rt_binop+0x304#64 ∨ (p = &rt_binop+0x31c#64 ∨ p = &rt_binop+0x33c#64 ∨ p = &rt_binop+0x35c#64 ∨ p = &rt_binop+0xe8#64) ∨
    p = &rt_binop+0x118#64 ∨
    (p = &rt_binop+0x140#64 ∨ p = &rt_binop+0x1a4#64 ∨ p = &rt_binop+0x1e4#64 ∨ p = &rt_binop+0x224#64 ∨ p = &rt_binop+0x264#64) ∨
    p = &rt_binop+0x2a8#64 ∨ p = &rt_binop+0x48#64 ∨
    (p = &rt_binop+0xc0#64 ∨ p = &rt_binop+0x37c#64 ∨ p = &rt_binop+0x398#64 ∨ p = &rt_binop+0x2e8#64) := by
  decide +kernel

/-- The jump table's targets for the comparisons. -/
def CmpT (p : BitVec 64) : Prop :=
  p = &rt_binop+0x48#64 ∨ p = &rt_binop+0xc0#64 ∨ p = &rt_binop+0x37c#64 ∨ p = &rt_binop+0x398#64 ∨ p = &rt_binop+0x2e8#64

omit G HG in
theorem boTgt_cmp : ∀ j, 11 ≤ j → j < 19 → CmpT (BitVec.signExtend 64 (boTgt j) &&& 18446744073709551614#64) := by
  intro j h1 h2
  rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;> first | omega | (unfold CmpT; decide)

/-- What `rt_binop(op, …)` returns besides a valid value: a boolean for the comparisons. -/
def boP (o r : BitVec 64) : Prop := 19 ≤ o.toNat ∧ o.toNat ≤ 26 → isBoolV r

omit G HG in
theorem boT_addr (t : BitVec 32) (h : t ≤ 18#32) :
    BitVec.signExtend 64 t <<< 32#6 >>> 30#6 + 1073806880#64 = 1073806880#64 + BitVec.ofNat 64 (4 * t.toNat) := by
  rw [BitVec.le_def] at h; simp at h
  have : t = BitVec.ofNat 32 t.toNat := by simp
  generalize t.toNat = n at h this; subst this
  rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|n <;> first | omega | decide

omit G HG in
theorem boT_B : (&_etext#64 + BitVec.ofNat 64 7596) = 1073806880#64 := by decide

omit G HG in
theorem boT_al : ∀ n < 19, (1073806880#64 + BitVec.ofNat 64 (4 * n)).toNat % 4 = 0 := by decide

omit G HG in
theorem badBin_img : (postText.drop 3044).take ((badBinPre ++ [37, 100]).length + 1) =
    (badBinPre ++ [37, 100]) ++ [0] := by
  decide +kernel

omit G HG in
theorem badBin_fmt (a : List (BitVec 64)) (h : 1 ≤ a.length) :
    ∃ mr, FmtS (badBinPre ++ [37, 100]) a [] mr ∧ mr < 2 ^ 64 := by
  obtain ⟨mr, hf, hmr⟩ := fmt_d a h
  exact ⟨_, FmtS.lits _ (by decide) hf, by simp [badBinPre]; omega⟩

set_option hygiene false in
/-- Assemble `boM` from the frame pieces. -/
local macro "bo_mk" : tactic => `(tactic| (
  isplitl [HU H1 HS H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexact H1
    isplitl [HS]; · iexact HS
    isplitl [H7]; · iexact H7
    isplitl [H8]; · iexact H8
    iexact H9
  isplitl [Hl]; · iexact Hl
  isplitl [HW]; · iexact HW
  isplitl [HJ]; · iexact HJ
  iexact K))

set_option hygiene false in
/-- For a non-comparison target: `boP` holds of anything. -/
local macro "bo_weak" : tactic => `(tactic| (
  ihave K := boK_mono (P := boP (x 10)) (Q := fun _ => True) (fun r _ h => absurd (hcm h) (by
    unfold CmpT
    first | decide | (rcases hpc with rfl | rfl | rfl | rfl | rfl <;> decide))) $$ K))

set_option maxHeartbeats 16000000 in
/-- `rt_binop(op, a, b)`: for valid values `a` and `b`, return a valid value (or exit). -/
theorem rt_binop_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (boW nj) -∗ rtWorld -∗ joinSt nj -∗ boK x f nj Φ (boP (x 10)) -∗
      WP (AExpr.run ⟨&rt_binop#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha #Hb Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨⟨HU, H1, HS, ⟨%w7, H7⟩, ⟨%w8, H8⟩, ⟨%w9, H9⟩⟩, Hl⟩ := bo_open x nj hsl $$ Hl
  have := tsW_ge nj
  sl_step Hc
  sl_step Hc
  sl_step Hc with H8
  sl_step Hc with H9
  sl_step Hc with H7
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hbad
  · -- an unknown operator
    icases HS with ⟨⟨%w1, HS1⟩, ⟨%w2, HS2⟩, ⟨%w3, HS3⟩, ⟨%w4, HS4⟩⟩
    icases H1 with ⟨%w0, H1⟩
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with HS4
    sl_step Hc with HS3
    sl_step Hc with HS2
    sl_step Hc with HS1
    sl_step Hc with H1
    sl_step Hc
    sl_regs v hv
    have hv0 : v 0 = 0 := by subst hv; sl_simp; try exact hx0
    have hv3 : v 3 = gpAddr := by subst hv; sl_simp; exact hgp
    have hv2 : v 2 = x 2 - 80 := by subst hv; sl_simp; bv_omega
    have hv10 : v 10 = &_etext#64 + BitVec.ofNat 64 3044 := by subst hv; sl_simp
    ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
    ihave HM := roImg_str (pm := pm) 3044 _ badBin_img (by decide) $$ HI
    ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
    ihave ⟨-, Hl⟩ := (slots_split_top 170 (by unfold t32W tnW; omega) (k := t32W nj)
      (a := x 2 - BitVec.ofNat 64 (8 * boW nj))
      (b := x 2 - 80 - 1360) (by unfold boW t32W tnW at hsl ⊢; bv_omega)).1 $$ Hl
    iapply js_error_spec (x := v) (ss := []) (fs := badBinPre ++ [37, 100]) hv0 hv3
      (by rw [hv2]; bv_omega) (by rw [hv2]; unfold boW t32W tnW at hsl; bv_omega) hpm hpm
      (by decide) (by decide) (badBin_fmt _ (by simp)) $$ Hc HF HR [Hl] Hos HS [HM] [] Hbn Hd HΦ
    · rw [hv2]; iexact Hl
    · rw [hv10]; iexact HM
    · simp only [strsAt]; iempintro
  generalize ht : BitVec.extractLsb' 0 32 (x 10 + 18446744073709551608#64) = t at hbad ⊢
  have htl : t ≤ 18#32 := by bv_decide
  have hj : t.toNat < 19 := by rw [BitVec.le_def] at htl; simp at htl; omega
  have hcm : 19 ≤ (x 10).toNat ∧ (x 10).toNat ≤ 26 →
      CmpT (BitVec.signExtend 64 (boTgt t.toNat) &&& 18446744073709551614#64) := by
    intro ⟨h1, h2⟩
    have e : 11 ≤ t.toNat ∧ t.toNat < 19 := by
      clear hbad htl
      generalize x 10 = v at h1 h2 ht
      obtain ⟨n, h1, h2, rfl⟩ : ∃ n, 19 ≤ n ∧ n ≤ 26 ∧ v = BitVec.ofNat 64 n := ⟨v.toNat, h1, h2, by simp⟩
      subst ht
      rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|n <;> first | omega | decide
    exact boTgt_cmp _ e.1 e.2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave ⟨%hpm, -, -, HI⟩ := rtCtx_open $$ HC
  ihave HT := roImg_bytes (pm := pm) 7596 _ boTgt_img (by decide) $$ HI
  sl_regs v hv
  have hva : v 15 = 1073806880#64 + BitVec.ofNat 64 (4 * t.toNat) := by
    subst hv; sl_simp; exact boT_addr t htl
  have hal : (v 15).toNat % 4 = 0 := by rw [hva]; exact boT_al _ hj
  ihave ⟨Ht, -⟩ := tbl_rd _ 19 _ hj (&_etext#64 + BitVec.ofNat 64 7596) (v 15) (by rw [hva, boT_B]) $$ HT
  have hP := boTgt_cases _ hj
  generalize boTgt t.toNat = w at hP hcm ⊢
  clear hva hj htl hbad ht
  iapply (wp_text_load 9386 (by decide) rfl (by exact (by decide : (1073779748 : BitVec 64) = textAddr 9386)) rfl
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
  sl_step Hc
  have hxA : Clobbers x x (1 :: 2 :: 8 :: 9 :: callerSaved) := fun _ _ => rfl
  sl_regs y hy
  have hyB : BO x y := ⟨by subst hy hv; eclobu hxA, by subst hy hv; sl_simp; bv_omega⟩
  have h9 : y 9 = x 12 := by subst hy hv; sl_simp
  have h10 : y 10 = x 11 := by subst hy hv; sl_simp
  have h11 : y 11 = x 11 := by subst hy hv; sl_simp
  have h12 : y 12 = x 12 := by subst hy hv; sl_simp
  have hg : FKeep f f := fun _ _ => rfl
  generalize BitVec.signExtend 64 w &&& 18446744073709551614#64 = p at hP hcm ⊢
  rcases hP with rfl | hpc | rfl | hpc | rfl | rfl | hpc
  · bo_weak
    iapply bo_add hx0 hgp hsp hsl hnj hyB hg h9 h10 h11 h12 $$ HC HΦ Ha Hb; bo_mk
  · bo_weak
    iapply bo_arith hx0 hgp hsp hsl hnj hyB hg h9 h10 hpc $$ HC HΦ Ha Hb; bo_mk
  · bo_weak
    iapply bo_mod hx0 hgp hsp hsl hnj hyB hg h9 h10 $$ HC HΦ Ha Hb; bo_mk
  · bo_weak
    iapply bo_iop hx0 hgp hsp hsl hnj hyB hg h9 h10 hpc $$ HC HΦ Ha Hb; bo_mk
  · bo_weak
    iapply bo_ushr hx0 hgp hsp hsl hnj hyB hg h9 h10 $$ HC HΦ Ha Hb; bo_mk
  · ihave K := boK_mono (P := boP (x 10)) (Q := isBoolV) (fun r hb _ => hb) $$ K
    iapply bo_cmp hx0 hgp hsp hsl hnj hyB hg h9 h10 h11 $$ HC HΦ Ha Hb; bo_mk
  · ihave K := boK_mono (P := boP (x 10)) (Q := isBoolV) (fun r hb _ => hb) $$ K
    iapply bo_eq hx0 hgp hsp hsl hnj hyB hg h10 h12 hpc $$ HC HΦ Ha Hb; bo_mk

end JuicySteak.Sep
