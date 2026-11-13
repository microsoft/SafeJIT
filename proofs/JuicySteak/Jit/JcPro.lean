import JuicySteak.Jit.JcIter

/-! `jit_compile`: emitting the prologue, deopt exit and epilogue (`40006768`–`4000694c`). -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The registers before the main loop of `jit_compile` (entry registers `x`, stack pointer `S`,
function `fp`). -/
structure JcE (x y : Nat → BitVec 64) (S fp : Addr) : Prop where
  r0 : y 0 = 0
  r2 : y 2 = S
  r3 : y 3 = gpAddr
  r8 : y 8 = fp
  ro : ∀ j, j ∉ callerSaved → j ∉ jcSaved → y j = x j

theorem JcE.toH {x y : Nat → BitVec 64} {S fp : Addr} {pc : Nat} (h : JcE x y S fp)
    (h20 : y 20 = &op_operand_bytes#64) (h21 : y 21 = fbMask) (h22 : y 22 = 41#64)
    (h25 : y 25 = BitVec.ofNat 64 pc) (h26 : y 26 = 18446744073709551615#64) : JcH x y S fp pc :=
  ⟨h.r0, h.r2, h.r3, h.r8, h20, h21, h22, h25, h26, h.ro⟩

def jeFree : List Nat := [1, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
  28, 29, 30, 31]

theorem JcE.upd {x y : Nat → BitVec 64} {S fp : Addr} (h : JcE x y S fp) {r : Nat}
    (v : BitVec 64) (hr : r ∈ jeFree) : JcE x (updX y r v) S fp := by
  have hn : ∀ j ∈ [0, 2, 3, 8], j ≠ r := (show ∀ r ∈ jeFree, ∀ j ∈ [0, 2, 3, 8], j ≠ r by decide) r hr
  have e : ∀ j ∈ [0, 2, 3, 8], updX y r v j = y j := fun j hj => by simp [updX, hn j hj]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e 0 (by decide)]; exact h.r0
  · rw [e 2 (by decide)]; exact h.r2
  · rw [e 3 (by decide)]; exact h.r3
  · rw [e 8 (by decide)]; exact h.r8
  · intro j h1 h2
    have : j ≠ r := by
      rintro rfl
      exact (show ∀ r ∈ jeFree, r ∈ callerSaved ∨ r ∈ jcSaved by decide) j hr |>.elim h1 h2
    simp [updX, this]; exact h.ro j h1 h2

theorem JcE.clob {x y y' : Nat → BitVec 64} {S fp : Addr} (h : JcE x y S fp)
    (hc : Clobbers y y' callerSaved) : JcE x y' S fp :=
  ⟨by rw [hc 0 (by decide)]; exact h.r0, by rw [hc 2 (by decide)]; exact h.r2,
   by rw [hc 3 (by decide)]; exact h.r3, by rw [hc 8 (by decide)]; exact h.r8,
   fun j h1 h2 => by rw [hc j h1]; exact h.ro j h1 h2⟩

/-- Peel register updates off a `JcE` goal. -/
macro "jce" : tactic => `(tactic| (repeat (apply JcE.upd <;> try decide)))

/-- `saved` at `4000fd68`: the registers the prologue saves. -/
def svTbl (k : Nat) : BitVec 32 := BitVec.ofNat 32 (savedRegs.getD k 0)

theorem svTbl_img : (postText.drop 7720).take (tblB svTbl 8).length = tblB svTbl 8 := by
  decide +kernel

/-- The first `k` words of `saveCode 0 savedRegs`. -/
def svW (k : Nat) : List W := (List.range k).map fun k => wSD (savedRegs.getD k 0) SP (k * 8)
/-- The first `k` words of `restoreCode 0 savedRegs`. -/
def rsW (k : Nat) : List W := (List.range k).map fun k => wLD (savedRegs.getD k 0) SP (k * 8)

theorem svW_8 : svW 8 = saveCode 0 savedRegs := by decide
theorem rsW_8 : rsW 8 = restoreCode 0 savedRegs := by decide

theorem svW_succ (k : Nat) : svW (k + 1) = svW k ++ [wSD (savedRegs.getD k 0) SP (k * 8)] := by
  simp [svW, List.range_succ]
theorem rsW_succ (k : Nat) : rsW (k + 1) = rsW k ++ [wLD (savedRegs.getD k 0) SP (k * 8)] := by
  simp [rsW, List.range_succ]

theorem sv_word : ∀ k, k < 8 → BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      ((BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (8 * k))).sshiftRight 5)) <<< 25) |||
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (svTbl k)) <<< 20) |||
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (8 * k)) <<< 7) &&& 3968#64 |||
    77859#64))) = wSD (savedRegs.getD k 0) SP (k * 8) := by decide +kernel

theorem sv_cnt : ∀ k, k < 8 → BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (8 * k) + 8#64)) =
    BitVec.ofNat 64 (8 * (k + 1)) := by decide +kernel

theorem rs_word : ∀ k, k < 8 → BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.ofNat 64 (k * 8388608) ||| BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (svTbl k)) <<< 7) ||| 77827#64))) = wLD (savedRegs.getD k 0) SP (k * 8) := by
  decide +kernel

theorem rs_cnt : ∀ k, k < 8 → BitVec.signExtend 64 (BitVec.extractLsb' 0 32 8388608#64 +
    BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (k * 8388608))) = BitVec.ofNat 64 ((k + 1) * 8388608) := by
  decide +kernel

theorem pw_1 : wADDI S5 A0 0 = 0x50a93#32 := by decide
theorem pw_2 : wLD S1 A0 F_SLOTS = 0x853483#32 := by decide
theorem pw_3 : wJALR ZERO A1 0 = 0x58067#32 := by decide
theorem pw_4 : wSW T0 S5 F_PC = 0x5aa823#32 := by decide
theorem pw_5 : wSW T1 S5 F_SP = 0x6aaa23#32 := by decide
theorem pw_6 : wADDI A0 ZERO 1 = 0x100513#32 := by decide
theorem pw_0 : wADDI SP SP (-64) = 0xfc010113#32 := by decide
theorem pw_7 : wADDI SP SP 64 = 0x4010113#32 := by decide
theorem pw_8 : wJALR ZERO RA 0 = 0x8067#32 := by decide

/-- The words of the prologue after the register saves. -/
def midCode (i : JIn) : List W :=
  [wADDI S5 A0 0, wLD S1 A0 F_SLOTS] ++ liCode S2 INT_BOX.toInt ++ liCode S3 V_FALSE.toInt ++
    liCode S4 TAG_INT ++ liCode S6 i.helpers.toInt ++ liCode S7 i.globals.toInt ++ [wJALR ZERO A1 0]

/-- The state after emitting the deopt exit. -/
theorem exsx32 (v : BitVec 32) : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v) = v := by bv_decide

def deState (s : JS) : JS :=
  { s with buf := s.buf ++ deoptCode, deoptExit := s.buf.length, epilogue := s.buf.length + 3 }

/-- The state after emitting the prologue, deopt exit and epilogue from `s`. -/
def proState (i : JIn) (s : JS) : JS :=
  { s with buf := s.buf ++ (proCode i ++ deoptCode ++ epiCode), deoptExit := s.buf.length + (proCode i).length,
           epilogue := s.buf.length + (proCode i).length + 3 }

theorem proCode_eq (i : JIn) : proCode i = [wADDI SP SP (-64)] ++ svW 8 ++ midCode i := by
  simp [proCode, midCode, svW_8]

theorem startState_pro (i : JIn) : startState i = proState i (faState i (initState i)) := by
  rw [startState_eq]; simp [proState, faState, initState]

section
variable [G : JuicyGS]

set_option maxHeartbeats 16000000 in
/-- An iteration of the loop at `4000679c`, emitting `sd r, 8k(sp)` for the `k`th saved register. -/
theorem pro_save1 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {S fp : Addr}
    {s : JS} {k : Nat} (hk : k < 8) (g : JcE x y S fp) (h18 : y 18 = BitVec.ofNat 64 (8 * k))
    (h22 : y 22 = &saved#64 + BitVec.ofNat 64 (4 * k))
    (h20 : y 20 = 0xf80#64) (h19 : y 19 = 0x13023#64) (h21 : y 21 = 64#64)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hbl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ gbW os (S + 32) fp (.own 1) S s -∗
      (∀ y', ⌜JcE x y' S fp ∧ y' 9 = y 9 ∧ y' 18 = BitVec.ofNat 64 (8 * (k + 1)) ∧
          y' 22 = &saved#64 + BitVec.ofNat 64 (4 * (k + 1)) ∧
          y' 20 = 0xf80#64 ∧ y' 19 = 0x13023#64 ∧ y' 21 = 64#64⌝ -∗
        gbW os (S + 32) fp (.own 1) S { s with buf := s.buf ++ [wSD (savedRegs.getD k 0) SP (k * 8)] } -∗
        WP (AExpr.run ⟨if k + 1 < 8 then &jit_compile+0xd8#64 else &jit_compile+0x114#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0xd8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HI #HΦ HW K
  ihave HT := roImg_bytes (pm := pm) 7720 _ svTbl_img (by decide) $$ HI
  ihave ⟨#Ht, -⟩ := tbl_rd _ 8 k hk (&_etext#64 + BitVec.ofNat 64 7720)
    (&saved#64 + BitVec.ofNat 64 (4 * k)) (by bv_omega) $$ HT
  sl_step Hc with Ht
  all_goals try (rw [h22]; bv_omega)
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
  sl_regs y1 hy1
  have g1 : JcE x y1 S fp := by subst hy1; jce; exact g
  have hw : (y1 11).setWidth 32 = wSD (savedRegs.getD k 0) SP (k * 8) := by
    subst hy1; simp only [updX, h18, h19, h20]; simp
    exact sv_word k hk
  iapply w_put (i := i) (j := S + 32#64) (fp := fp) (dq := .own 1) (s := s) (P := &jit_compile+0x10c#64) g1.r0 g1.r3
    (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by subst hy1; simp [updX, g.r2]) hw
    (by subst hy1; simp [updX]) (by decide) hbl $$ Hc HR HΦ [HW]
  · rw [g1.r2]; iexact HW
  iintro %y2 %hc2 HW
  have g2 := g1.clob hc2
  sl_step Hc
  sl_step Hc
  have ey : ∀ r, r ∉ callerSaved → r ≠ 1 → r ≠ 10 → r ≠ 11 → r ≠ 14 → r ≠ 15 → r ≠ 18 → y2 r = y r := by
    intro r h1 h2 h3 h4 h5 h6 h7; rw [hc2 r h1]; subst hy1; simp [updX, h2, h3, h4, h5, h6, h7]
  have e18 : y2 18 = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hc2 18 (by decide)]; subst hy1; simp only [updX, h18]; simp; exact sv_cnt k hk
  have e21 : y2 21 = 64#64 := by rw [ey 21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), h21]
  have eif : (if ¬y2 18 = y2 21 then &jit_compile+0xd8#64 else &jit_compile+0x114#64) =
      (if k + 1 < 8 then &jit_compile+0xd8#64 else &jit_compile+0x114#64) := by
    rw [e18, e21]
    by_cases hk1 : k + 1 < 8
    · rw [if_pos hk1, if_pos (by bv_omega)]
    · rw [if_neg hk1, if_neg (by simp only [Decidable.not_not]; bv_omega)]
  rw [eif]
  iapply K
  · ipureintro
    refine ⟨g2.upd _ (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [updX]; simp
    · exact ey 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact e18
    · rw [ey 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h22]
      bv_omega
    · rw [ey 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h20]
    · rw [ey 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h19]
    · exact e21
  rw [exec_put, g1.r2]
  iexact HW
set_option maxHeartbeats 8000000 in
theorem pro_save {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {S fp : Addr}
    {b : List W} {s0 : JS} (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hbl : b.length + 8 < 2 ^ 28) :
    ∀ (n k : Nat) (y : Nat → BitVec 64) (s : JS), k + n = 8 → 0 < n → JcE x y S fp →
    y 18 = BitVec.ofNat 64 (8 * k) → y 22 = &saved#64 + BitVec.ofNat 64 (4 * k) →
    y 20 = 0xf80#64 → y 19 = 0x13023#64 → y 21 = 64#64 → s = { s0 with buf := b ++ svW k } →
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ gbW os (S + 32) fp (.own 1) S s -∗
      (∀ y', ⌜JcE x y' S fp ∧ y' 9 = y 9⌝ -∗ gbW os (S + 32) fp (.own 1) S { s0 with buf := b ++ svW 8 } -∗
        WP (AExpr.run ⟨&jit_compile+0x114#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0xd8#64, y, f⟩) {{ Φ }} := by
  intro n
  induction n with
  | zero => intro k y s _ h; omega
  | succ n ih =>
  intro k y s hk _ g h18 h22 h20 h19 h21 hs
  iintro #Hc #HR #HI #HΦ HW K
  iapply pro_save1 (i := i) (k := k) (by omega) g h18 h22 h20 h19 h21 hS hpm
    (by subst hs; simp [svW]; omega) $$ Hc HR HI HΦ HW
  iintro %y' %⟨g', h9, h18', h22', h20', h19', h21'⟩ HW
  have hs' : { s with buf := s.buf ++ [wSD (savedRegs.getD k 0) SP (k * 8)] } =
      { s0 with buf := b ++ svW (k + 1) } := by subst hs; simp [svW_succ]
  rw [hs']
  by_cases hk1 : k + 1 < 8
  · rw [if_pos hk1]
    iapply ih (k + 1) y' _ (by omega) (by omega) g' h18' h22' h20' h19' h21' rfl $$ Hc HR HI HΦ HW
    iintro %y'' %⟨g'', h9'⟩ HW
    iapply K $$ %y'' %⟨g'', h9'.trans h9⟩ HW
  · rw [if_neg hk1, show k + 1 = 8 by omega]
    iapply K $$ %y' %⟨g', h9⟩ HW

set_option maxHeartbeats 16000000 in
/-- An iteration of the loop at `400068c4`, emitting `ld r, 8k(sp)` for the `k`th saved register. -/
theorem pro_rest1 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {S fp : Addr}
    {s : JS} {k : Nat} (hk : k < 8) (g : JcE x y S fp) (h9 : y 9 = &saved#64 + BitVec.ofNat 64 (4 * k))
    (h18 : y 18 = BitVec.ofNat 64 (k * 0x800000))
    (h19 : y 19 = 0x13003#64) (h20 : y 20 = 0x4000000#64) (h21 : y 21 = 0x800000#64)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hbl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ gbW os (S + 32) fp (.own 1) S s -∗
      (∀ y', ⌜JcE x y' S fp ∧ y' 9 = &saved#64 + BitVec.ofNat 64 (4 * (k + 1)) ∧
          y' 18 = BitVec.ofNat 64 ((k + 1) * 0x800000) ∧
          y' 19 = 0x13003#64 ∧ y' 20 = 0x4000000#64 ∧ y' 21 = 0x800000#64⌝ -∗
        gbW os (S + 32) fp (.own 1) S { s with buf := s.buf ++ [wLD (savedRegs.getD k 0) SP (k * 8)] } -∗
        WP (AExpr.run ⟨if k + 1 < 8 then &jit_compile+0x200#64 else &jit_compile+0x228#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x200#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HI #HΦ HW K
  ihave HT := roImg_bytes (pm := pm) 7720 _ svTbl_img (by decide) $$ HI
  ihave ⟨#Ht, -⟩ := tbl_rd _ 8 k hk (&_etext#64 + BitVec.ofNat 64 7720)
    (&saved#64 + BitVec.ofNat 64 (4 * k)) (by bv_omega) $$ HT
  sl_step Hc with Ht
  all_goals try (rw [h9]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcE x y1 S fp := by subst hy1; jce; exact g
  have hw : (y1 11).setWidth 32 = wLD (savedRegs.getD k 0) SP (k * 8) := by
    subst hy1; simp only [updX, h18, h19]; simp
    exact rs_word k hk
  iapply w_put (i := i) (j := S + 32#64) (fp := fp) (dq := .own 1) (s := s) (P := &jit_compile+0x224#64) g1.r0 g1.r3
    (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by subst hy1; simp [updX, g.r2]) hw
    (by subst hy1; simp [updX]) (by decide) hbl $$ Hc HR HΦ [HW]
  · rw [g1.r2]; iexact HW
  iintro %y2 %hc2 HW
  have g2 := g1.clob hc2
  sl_step Hc
  have ey : ∀ r, r ∉ callerSaved → r ≠ 1 → r ≠ 9 → r ≠ 18 → y2 r = y r := by
    intro r h1 h2 h3 h4
    have h5 : r ≠ 10 := by rintro rfl; exact h1 (by decide)
    have h6 : r ≠ 11 := by rintro rfl; exact h1 (by decide)
    rw [hc2 r h1]; subst hy1; simp [updX, h2, h3, h4, h5, h6]
  have e18 : y2 18 = BitVec.ofNat 64 ((k + 1) * 0x800000) := by
    rw [hc2 18 (by decide)]; subst hy1; simp only [updX, h18, h21]; simp; exact rs_cnt k hk
  have e20 : y2 20 = 0x4000000#64 := by rw [ey 20 (by decide) (by decide) (by decide) (by decide), h20]
  have eif : (if ¬y2 18 = y2 20 then &jit_compile+0x200#64 else &jit_compile+0x228#64) =
      (if k + 1 < 8 then &jit_compile+0x200#64 else &jit_compile+0x228#64) := by
    rw [e18, e20]
    by_cases hk1 : k + 1 < 8
    · rw [if_pos hk1, if_pos (by bv_omega)]
    · rw [if_neg hk1, if_neg (by simp only [Decidable.not_not]; bv_omega)]
  rw [eif]
  iapply K
  · ipureintro
    refine ⟨g2, ?_, e18, ?_, e20, ?_⟩
    · rw [hc2 9 (by decide)]; subst hy1; simp [updX, h9]; bv_omega
    · rw [ey 19 (by decide) (by decide) (by decide) (by decide), h19]
    · rw [ey 21 (by decide) (by decide) (by decide) (by decide), h21]
  rw [exec_put, g1.r2]
  iexact HW

set_option maxHeartbeats 8000000 in
theorem pro_rest {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {S fp : Addr}
    {b : List W} {s0 : JS} (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hbl : b.length + 8 < 2 ^ 28) :
    ∀ (n k : Nat) (y : Nat → BitVec 64) (s : JS), k + n = 8 → 0 < n → JcE x y S fp →
    y 9 = &saved#64 + BitVec.ofNat 64 (4 * k) → y 18 = BitVec.ofNat 64 (k * 0x800000) →
    y 19 = 0x13003#64 → y 20 = 0x4000000#64 → y 21 = 0x800000#64 → s = { s0 with buf := b ++ rsW k } →
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ gbW os (S + 32) fp (.own 1) S s -∗
      (∀ y', ⌜JcE x y' S fp⌝ -∗ gbW os (S + 32) fp (.own 1) S { s0 with buf := b ++ rsW 8 } -∗
        WP (AExpr.run ⟨&jit_compile+0x228#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x200#64, y, f⟩) {{ Φ }} := by
  intro n
  induction n with
  | zero => intro k y s _ h; omega
  | succ n ih =>
  intro k y s hk _ g h9 h18 h19 h20 h21 hs
  iintro #Hc #HR #HI #HΦ HW K
  iapply pro_rest1 (i := i) (k := k) (by omega) g h9 h18 h19 h20 h21 hS hpm
    (by subst hs; simp [rsW]; omega) $$ Hc HR HI HΦ HW
  iintro %y' %⟨g', h9', h18', h19', h20', h21'⟩ HW
  have hs' : { s with buf := s.buf ++ [wLD (savedRegs.getD k 0) SP (k * 8)] } =
      { s0 with buf := b ++ rsW (k + 1) } := by subst hs; simp [rsW_succ]
  rw [hs']
  by_cases hk1 : k + 1 < 8
  · rw [if_pos hk1]
    iapply ih (k + 1) y' _ (by omega) (by omega) g' h9' h18' h19' h20' h21' rfl $$ Hc HR HI HΦ HW K
  · rw [if_neg hk1, show k + 1 = 8 by omega]
    iapply K $$ %y' %g' HW

set_option maxHeartbeats 8000000 in
/-- A call of `put(j, w)` on `jcW`. -/
theorem x_put {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {w : W} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy2 : y 2 = S) (hS : S.toNat % 16 = 0) (hpm : pm.r = true)
    (h10 : y 10 = S + 32#64) (h11 : (y 11).setWidth 32 = w) (h1 : y 1 = P)
    (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ jcW os S fp fbp fb { s with buf := s.buf ++ [w] } -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&put#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  unfold jcW
  icases HW with ⟨HG, HX⟩
  iapply w_put (i := i) (j := S + 32#64) (fp := fp) (dq := .own 1) (s := s) (P := P) hy0 hy3
    (by rw [hy2]; exact hS) hpm (by bv_omega) h10 h11 h1 hP hl $$ Hc HR HΦ [HG]
  · rw [hy2]; iexact HG
  iintro %y' %hc HG
  iapply K $$ %y' %hc
  rw [exec_put, hy2]
  iframe HG
  have e := jcX_of (S := S) (fbp := fbp) (fb := fb) (s := s) (s' := { s with buf := s.buf ++ [w] }) rfl rfl rfl
  iapply e
  iexact HX

set_option maxHeartbeats 8000000 in
/-- A call of `LI(j, rd, v)` on `jcW`. -/
theorem x_li {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {rd : Nat} {v : BitVec 64} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy2 : y 2 = S) (hS : S.toNat % 16 = 0) (hpm : pm.r = true)
    (h10 : y 10 = S + 32#64) (h11 : y 11 = BitVec.ofNat 64 rd) (hrd : rd < 32) (h12 : y 12 = v)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ jcW os S fp fbp fb { s with buf := s.buf ++ liCode rd v.toInt } -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&LI#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  iapply w_lix (i := i) (s := s) hy0 hy3 hy2 hS hpm h10 h11 hrd h1 hP hl $$ Hc HR HΦ HW
  rw [h12, exec_LI hrd _ (BitVec.le_toInt v) (BitVec.toInt_lt (x := v)) i s]
  iexact K

set_option maxHeartbeats 16000000 in
/-- `400067d8`–`40006870`: `addi s5, a0, 0; ld s1, 8(a0)`, the pinned constants and `jr a1`. -/
theorem pro_mid {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {S fp fbp : Addr}
    {fb : List Byte} {s : JS} (g : JcE x y S fp) (hh : i.helpers = helpersAddr) (hg : i.globals = globalsAddr)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hbl : s.buf.length + 60 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜JcE x y' S fp ∧ y' 9 = y 9⌝ -∗ jcW os S fp fbp fb { s with buf := s.buf ++ midCode i } -∗
        WP (AExpr.run ⟨&jit_compile+0x1ac#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x114#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcE x y1 S fp := by subst hy1; jce; exact g
  iapply x_put (i := i) (s := s) (w := wADDI S5 A0 0) (P := &jit_compile+0x124#64) g1.r0 g1.r3 g1.r2 hS hpm
    (by subst hy1; simp [updX, g.r2]) (by subst hy1; simp [updX]; rw [pw_1])
    (by subst hy1; simp [updX]) (by decide) (by omega) $$ Hc HR HΦ HW
  iintro %y2 %hc2 HW
  have g2 := g1.clob hc2
  have e2 : y2 9 = y 9 := by rw [hc2 9 (by decide)]; subst hy1; simp [updX]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcE x y3 S fp := by subst hy3; jce; exact g2
  iapply x_put (i := i) (w := wLD S1 A0 F_SLOTS) (P := &jit_compile+0x134#64) g3.r0 g3.r3 g3.r2 hS hpm
    (by subst hy3; simp [updX, g2.r2]) (by subst hy3; simp [updX]; rw [pw_2])
    (by subst hy3; simp [updX]) (by decide) (by simp; omega) $$ Hc HR HΦ HW
  iintro %y4 %hc4 HW
  have g4 := g3.clob hc4
  have e4 : y4 9 = y 9 := by rw [hc4 9 (by decide), ← e2]; subst hy3; simp [updX]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have g5 : JcE x y5 S fp := by subst hy5; jce; exact g4
  iapply x_li (i := i) (rd := S2) (v := INT_BOX) (P := &jit_compile+0x148#64) g5.r0 g5.r3 g5.r2 hS hpm
    (by subst hy5; simp [updX, g4.r2]) (by subst hy5; simp [updX, g4.r0]; try rfl) (by decide)
    (by subst hy5; simp [updX, g4.r0]; try decide) (by subst hy5; simp [updX]) (by decide) (by simp; omega) $$ Hc HR HΦ HW
  iintro %y6 %hc6 HW
  have g6 := g5.clob hc6
  have e6 : y6 9 = y 9 := by rw [hc6 9 (by decide), ← e4]; subst hy5; simp [updX]
  have l1 := liCode_le (le_refl 64) S2 (by decide) INT_BOX i s
  have l2 := liCode_le (le_refl 64) S3 (by decide) V_FALSE i s
  have l3 := liCode_le (le_refl 64) S4 (by decide) (0xfff9#64) i s
  simp at l3
  have l4 := liCode_le (le_refl 64) S6 (by decide) helpersAddr i s
  have l5 := liCode_le (le_refl 64) S7 (by decide) globalsAddr i s
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y7 hy7
  have g7 : JcE x y7 S fp := by subst hy7; jce; exact g6
  iapply x_li (i := i) (rd := S3) (v := V_FALSE) (P := &jit_compile+0x15c#64) g7.r0 g7.r3 g7.r2 hS hpm
    (by subst hy7; simp [updX, g6.r2]) (by subst hy7; simp [updX, g6.r0]; try rfl) (by decide)
    (by subst hy7; simp [updX, g6.r0]; try decide) (by subst hy7; simp [updX]) (by decide) (by simp; omega)
    $$ Hc HR HΦ HW
  iintro %y8 %hc8 HW
  have g8 := g7.clob hc8
  have e8 : y8 9 = y 9 := by rw [hc8 9 (by decide), ← e6]; subst hy7; simp [updX]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y9 hy9
  have g9 : JcE x y9 S fp := by subst hy9; jce; exact g8
  iapply x_li (i := i) (rd := S4) (v := 0xfff9#64) (P := &jit_compile+0x170#64) g9.r0 g9.r3 g9.r2 hS hpm
    (by subst hy9; simp [updX, g8.r2]) (by subst hy9; simp [updX, g8.r0]; try rfl) (by decide)
    (by subst hy9; simp [updX, g8.r0]; try decide) (by subst hy9; simp [updX]) (by decide) (by simp; omega)
    $$ Hc HR HΦ HW
  iintro %y10 %hc10 HW
  have g10 := g9.clob hc10
  have e10 : y10 9 = y 9 := by rw [hc10 9 (by decide), ← e8]; subst hy9; simp [updX]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y11 hy11
  have g11 : JcE x y11 S fp := by subst hy11; jce; exact g10
  iapply x_li (i := i) (rd := S6) (v := helpersAddr) (P := &jit_compile+0x188#64) g11.r0 g11.r3 g11.r2 hS hpm
    (by subst hy11; simp [updX, g10.r2]) (by subst hy11; simp [updX, g10.r0]; try rfl) (by decide)
    (by subst hy11; simp [updX, g10.r0]; try decide) (by subst hy11; simp [updX]) (by decide) (by simp; omega)
    $$ Hc HR HΦ HW
  iintro %y12 %hc12 HW
  have g12 := g11.clob hc12
  have e12 : y12 9 = y 9 := by rw [hc12 9 (by decide), ← e10]; subst hy11; simp [updX]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y13 hy13
  have g13 : JcE x y13 S fp := by subst hy13; jce; exact g12
  iapply x_li (i := i) (rd := S7) (v := globalsAddr) (P := &jit_compile+0x19c#64) g13.r0 g13.r3 g13.r2 hS hpm
    (by subst hy13; simp [updX, g12.r2]) (by subst hy13; simp [updX, g12.r0]; try rfl) (by decide)
    (by subst hy13; simp [updX, g12.r0]; try decide) (by subst hy13; simp [updX]) (by decide) (by simp; omega)
    $$ Hc HR HΦ HW
  iintro %y14 %hc14 HW
  have g14 := g13.clob hc14
  have e14 : y14 9 = y 9 := by rw [hc14 9 (by decide), ← e12]; subst hy13; simp [updX]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y15 hy15
  have g15 : JcE x y15 S fp := by subst hy15; jce; exact g14
  iapply x_put (i := i) (w := wJALR ZERO A1 0) (P := &jit_compile+0x1ac#64) g15.r0 g15.r3 g15.r2 hS hpm
    (by subst hy15; simp [updX, g14.r2]) (by subst hy15; simp [updX]; rw [pw_3])
    (by subst hy15; simp [updX]) (by decide) (by simp; omega) $$ Hc HR HΦ HW
  iintro %y16 %hc16 HW
  have g16 := g15.clob hc16
  have e16 : y16 9 = y 9 := by rw [hc16 9 (by decide), ← e14]; subst hy15; simp [updX]
  have et : TAG_INT = (0xfff9#64 : BitVec 64).toInt := by decide
  iapply K $$ %y16 %⟨g16, e16⟩
  simp only [midCode, hh, hg, et, List.append_assoc, List.cons_append, List.nil_append]
  iexact HW

theorem jcW_de {os : OS} {S fp fbp : Addr} {fb : List Byte} {s : JS} :
    jcW os S fp fbp fb s ⊢ ptsN (S + 32#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      ptsN (S + 32#64 + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.deoptExit) ∗
      (∀ n, ptsN (S + 32#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        ptsN (S + 32#64 + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗
        jcW os S fp fbp fb { s with deoptExit := n }) := by
  unfold jcW jcX jDE
  iintro ⟨HG, Hx, Hsp, HPM, ⟨HD, HE⟩, Hfb⟩
  ihave ⟨HL, HG⟩ := gbW_len $$ HG
  iframe HL HD
  iintro %n HL HD
  ispecialize HG $$ HL
  rw [show gbW os (S + 32) fp (.own 1) S { s with deoptExit := n } = gbW os (S + 32) fp (.own 1) S s from rfl]
  isplitl [HG]
  · iexact HG
  iframe Hx Hsp HPM HD HE Hfb

theorem jcW_ep {os : OS} {S fp fbp : Addr} {fb : List Byte} {s : JS} :
    jcW os S fp fbp fb s ⊢ ptsN (S + 32#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      ptsN (S + 32#64 + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.epilogue) ∗
      (∀ n, ptsN (S + 32#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        ptsN (S + 32#64 + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗
        jcW os S fp fbp fb { s with epilogue := n }) := by
  unfold jcW jcX jDE
  iintro ⟨HG, Hx, Hsp, HPM, ⟨HD, HE⟩, Hfb⟩
  ihave ⟨HL, HG⟩ := gbW_len $$ HG
  iframe HL HE
  iintro %n HL HE
  ispecialize HG $$ HL
  rw [show gbW os (S + 32) fp (.own 1) S { s with epilogue := n } = gbW os (S + 32) fp (.own 1) S s from rfl]
  isplitl [HG]
  · iexact HG
  iframe Hx Hsp HPM HD HE Hfb

set_option maxHeartbeats 16000000 in
/-- `40006870`–`400068c4`: emit the deopt exit, recording `deopt_exit` and `epilogue`. -/
theorem pro_de {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {S fp fbp : Addr}
    {fb : List Byte} {s : JS} (g : JcE x y S fp)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hbl : s.buf.length + 4 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜JcE x y' S fp ∧ y' 9 = y 9 ∧ y' 18 = 0#64 ∧ y' 19 = 0x13003#64 ∧ y' 20 = 0x4000000#64 ∧
          y' 21 = 0x800000#64⌝ -∗
        jcW os S fp fbp fb (deState s) -∗
        WP (AExpr.run ⟨&jit_compile+0x200#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x1ac#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  ihave ⟨HL, HD, HW⟩ := jcW_de $$ HW
  sl_step Hc with HL
  all_goals try (rw [g.r2]; done)
  all_goals try (rw [g.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with HD
  all_goals try (rw [g.r2]; done)
  all_goals try (rw [g.r2]; bv_omega)
  rw [exsx32]
  ispecialize HW $$ %s.buf.length HL HD
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcE x y1 S fp := by subst hy1; jce; exact g
  iapply x_put (i := i) (w := wSW T0 S5 F_PC) (P := &jit_compile+0x1c4#64) g1.r0 g1.r3 g1.r2 hS hpm
    (by subst hy1; simp [updX, g.r2]) (by subst hy1; simp [updX]; rw [pw_4])
    (by subst hy1; simp [updX]) (by decide) (by simp; omega) $$ Hc HR HΦ HW
  iintro %y2 %hc2 HW
  have g2 := g1.clob hc2
  have e2 : y2 9 = y 9 := by rw [hc2 9 (by decide)]; subst hy1; simp [updX]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcE x y3 S fp := by subst hy3; jce; exact g2
  iapply x_put (i := i) (w := wSW T1 S5 F_SP) (P := &jit_compile+0x1d4#64) g3.r0 g3.r3 g3.r2 hS hpm
    (by subst hy3; simp [updX, g2.r2]) (by subst hy3; simp [updX]; rw [pw_5])
    (by subst hy3; simp [updX]) (by decide) (by simp; omega) $$ Hc HR HΦ HW
  iintro %y4 %hc4 HW
  have g4 := g3.clob hc4
  have e4 : y4 9 = y 9 := by rw [hc4 9 (by decide), ← e2]; subst hy3; simp [updX]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have g5 : JcE x y5 S fp := by subst hy5; jce; exact g4
  iapply x_put (i := i) (w := wADDI A0 ZERO 1) (P := &jit_compile+0x1e4#64) g5.r0 g5.r3 g5.r2 hS hpm
    (by subst hy5; simp [updX, g4.r2]) (by subst hy5; simp [updX]; rw [pw_6])
    (by subst hy5; simp [updX]) (by decide) (by simp; omega) $$ Hc HR HΦ HW
  iintro %y6 %hc6 HW
  have g6 := g5.clob hc6
  have e6 : y6 9 = y 9 := by rw [hc6 9 (by decide), ← e4]; subst hy5; simp [updX]
  ihave ⟨HL, HE, HW⟩ := jcW_ep $$ HW
  sl_step Hc with HL
  all_goals try (rw [g6.r2]; done)
  all_goals try (rw [g6.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HE
  all_goals try (rw [g6.r2]; done)
  all_goals try (rw [g6.r2]; bv_omega)
  rw [exsx32]
  ispecialize HW $$ %_ HL HE
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y7 hy7
  have g7 : JcE x y7 S fp := by subst hy7; jce; exact g6
  iapply K
  · ipureintro
    refine ⟨g7, ?_, ?_, ?_, ?_, ?_⟩ <;> subst hy7 <;> simp [updX, g6.r0, e6]
  simp only [deState, deoptCode, List.append_assoc, List.cons_append, List.nil_append, List.length_append,
    List.length_cons, List.length_nil]
  iexact HW

set_option maxHeartbeats 8000000 in
/-- `put(j, w)` on `gbW` at the stack pointer `S`. -/
theorem s_put {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {w : W} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy2 : y 2 = S) (hS : S.toNat % 16 = 0) (hpm : pm.r = true)
    (h10 : y 10 = S + 32#64) (h11 : (y 11).setWidth 32 = w) (h1 : y 1 = P)
    (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os (S + 32) fp (.own 1) S s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os (S + 32) fp (.own 1) S { s with buf := s.buf ++ [w] } -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&put#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HG K
  iapply w_put (i := i) (j := S + 32#64) (fp := fp) (dq := .own 1) (s := s) (P := P) hy0 hy3
    (by rw [hy2]; exact hS) hpm (by bv_omega) h10 h11 h1 hP hl $$ Hc HR HΦ [HG]
  · rw [hy2]; iexact HG
  iintro %y' %hc HG
  iapply K $$ %y' %hc
  rw [exec_put, hy2]
  iexact HG

theorem pro_save0 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {S fp : Addr}
    {s : JS} (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hbl : s.buf.length + 8 < 2 ^ 28) (g : JcE x y S fp)
    (h18 : y 18 = 0#64) (h22 : y 22 = &saved#64) (h20 : y 20 = 0xf80#64) (h19 : y 19 = 0x13023#64)
    (h21 : y 21 = 64#64) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ gbW os (S + 32) fp (.own 1) S s -∗
      (∀ y', ⌜JcE x y' S fp ∧ y' 9 = y 9⌝ -∗ gbW os (S + 32) fp (.own 1) S { s with buf := s.buf ++ svW 8 } -∗
        WP (AExpr.run ⟨&jit_compile+0x114#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0xd8#64, y, f⟩) {{ Φ }} :=
  pro_save (i := i) (b := s.buf) (s0 := s) hS hpm hbl 8 0 y s rfl (by omega) g (by rw [h18]; try rfl)
    (by rw [h22]; try rfl) h20 h19 h21 (by cases s; simp [svW])

theorem pro_rest0 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {S fp : Addr}
    {s : JS} (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hbl : s.buf.length + 8 < 2 ^ 28) (g : JcE x y S fp)
    (h9 : y 9 = &saved#64) (h18 : y 18 = 0#64) (h19 : y 19 = 0x13003#64) (h20 : y 20 = 0x4000000#64)
    (h21 : y 21 = 0x800000#64) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ gbW os (S + 32) fp (.own 1) S s -∗
      (∀ y', ⌜JcE x y' S fp⌝ -∗ gbW os (S + 32) fp (.own 1) S { s with buf := s.buf ++ rsW 8 } -∗
        WP (AExpr.run ⟨&jit_compile+0x228#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x200#64, y, f⟩) {{ Φ }} :=
  pro_rest (i := i) (b := s.buf) (s0 := s) hS hpm hbl 8 0 y s rfl (by omega) g (by rw [h9]; try rfl)
    (by rw [h18]; try rfl) h19 h20 h21 (by cases s; simp [rsW])

theorem jcW_un {os : OS} {S fp fbp : Addr} {fb : List Byte} {s : JS} :
    jcW os S fp fbp fb s ⊢ gbW os (S + 32) fp (.own 1) S s ∗ jcX S fbp fb s := by
  unfold jcW; exact .rfl

theorem jcW_mk {os : OS} {S fp fbp : Addr} {fb : List Byte} {s s' t : JS} (h1 : t = s)
    (h2 : t.pcMap = s'.pcMap) (h3 : t.deoptExit = s'.deoptExit) (h4 : t.epilogue = s'.epilogue) :
    gbW os (S + 32) fp (.own 1) S s ∗ jcX S fbp fb s' ⊢ jcW os S fp fbp fb t := by
  subst h1; unfold jcW
  iintro ⟨HG, HX⟩
  iframe HG
  iapply (jcX_of (s := s') (s' := t) h2 h3 h4)
  iexact HX

set_option maxHeartbeats 16000000 in
/-- `40006768`–`4000690c`: emit the prologue, the deopt exit and the epilogue. -/
theorem jc_pro {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {S fp fbp : Addr}
    {fb : List Byte} {s : JS} (g : JcE x y S fp) (hh : i.helpers = helpersAddr) (hg : i.globals = globalsAddr)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hbl : s.buf.length + 100 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜JcE x y' S fp⌝ -∗ jcW os S fp fbp fb (proState i s) -∗
        WP (AExpr.run ⟨&jit_compile+0x248#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0xa4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HI #HΦ HW K
  have l1 := liCode_le (le_refl 64) S2 (by decide) INT_BOX i s
  have l2 := liCode_le (le_refl 64) S3 (by decide) V_FALSE i s
  have l3 := liCode_le (le_refl 64) S4 (by decide) (0xfff9#64) i s
  have l4 := liCode_le (le_refl 64) S6 (by decide) i.helpers i s
  have l5 := liCode_le (le_refl 64) S7 (by decide) i.globals i s
  have et : TAG_INT = (0xfff9#64 : BitVec 64).toInt := by decide
  have lm : (midCode i).length ≤ 58 := by simp [midCode]; rw [et]; omega
  have ls : (svW 8).length = 8 := by decide
  have lr : (rsW 8).length = 8 := by decide
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcE x y1 S fp := by subst hy1; jce; exact g
  iapply x_put (i := i) (w := wADDI SP SP (-64)) (P := &jit_compile+0xc4#64) g1.r0 g1.r3 g1.r2 hS hpm
    (by subst hy1; simp [updX, g.r2]) (by subst hy1; simp [updX]; rw [pw_0])
    (by subst hy1; simp [updX]) (by decide) (by omega) $$ Hc HR HΦ HW
  iintro %y2 %hc2 HW
  have g2 := g1.clob hc2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcE x y3 S fp := by subst hy3; jce; exact g2
  have e9 : y3 9 = &saved#64 := by
    subst hy3; simp [updX]; rw [hc2 9 (by decide)]; subst hy1; simp [updX]
  have c22 : y2 22 = (0x40011000#64 : Addr) := by rw [hc2 22 (by decide)]; subst hy1; simp [updX]
  have c20 : y2 20 = 4096#64 := by rw [hc2 20 (by decide)]; subst hy1; simp [updX]
  have c19 : y2 19 = 77824#64 := by rw [hc2 19 (by decide)]; subst hy1; simp [updX]
  ihave ⟨HG, HX⟩ := jcW_un $$ HW
  iapply pro_save0 (i := i) hS hpm (by simp; omega) g3
    (by subst hy3; simp [updX, g2.r0]) (by subst hy3; simp [updX, c22]; try bv_decide)
    (by subst hy3; simp [updX, c20]; try bv_decide) (by subst hy3; simp [updX, c19]; try bv_decide)
    (by subst hy3; simp [updX, g2.r0]) $$ Hc HR HI HΦ HG
  iintro %y4 %⟨g4, e4⟩ HG
  iapply pro_mid (i := i) (os := os) (fbp := fbp) (fb := fb)
    (s := { s with buf := s.buf ++ [wADDI SP SP (-64)] ++ svW 8 }) g4 hh hg hS hpm (by simp; omega)
    $$ Hc HR HΦ [HG HX]
  · iapply jcW_mk ?_ ?_ ?_ ?_
    all_goals try (isplitl [HG]; iexact HG; iexact HX)
    all_goals rfl
  iintro %y5 %⟨g5, e5⟩ HW
  iapply pro_de (i := i) g5 hS hpm (by simp; omega) $$ Hc HR HΦ HW
  iintro %y6 %⟨g6, e6, h18, h19, h20, h21⟩ HW
  ihave ⟨HG, HX⟩ := jcW_un $$ HW
  iapply pro_rest0 (i := i) hS hpm (by simp [deState, deoptCode]; omega) g6
    (by rw [e6, e5, e4, e9]) h18 h19 h20 h21 $$ Hc HR HI HΦ HG
  iintro %y7 %g7 HG
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y8 hy8
  have g8 : JcE x y8 S fp := by subst hy8; jce; exact g7
  iapply s_put (i := i) (w := wADDI SP SP 64) (P := &jit_compile+0x238#64) g8.r0 g8.r3 g8.r2 hS hpm
    (by subst hy8; simp [updX, g7.r2]) (by subst hy8; simp [updX]; rw [pw_7]) (by subst hy8; simp [updX])
    (by decide) (by simp [deState, deoptCode]; omega) $$ Hc HR HΦ HG
  iintro %y9 %hc9 HG
  have g9 := g8.clob hc9
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y10 hy10
  have g10 : JcE x y10 S fp := by subst hy10; jce; exact g9
  iapply s_put (i := i) (w := wJALR ZERO RA 0) (P := &jit_compile+0x248#64) g10.r0 g10.r3 g10.r2 hS hpm
    (by subst hy10; simp [updX, g9.r2]) (by subst hy10; simp [updX]; rw [pw_8]) (by subst hy10; simp [updX])
    (by decide) (by simp [deState, deoptCode]; omega) $$ Hc HR HΦ HG
  iintro %y11 %hc11 HG
  iapply K $$ %y11 %(g10.clob hc11)
  iapply jcW_mk ?_ ?_ ?_ ?_
  all_goals try (isplitl [HG]; iexact HG; iexact HX)
  all_goals (simp [proState, proCode_eq, deState, deoptCode, epiCode, ← rsW_8]; try omega)

set_option maxHeartbeats 8000000 in
/-- `4000690c`–`4000694c`: the set-up of the main loop (`fn->len > 0`). -/
theorem jc_setup {x y f : Nat → BitVec 64} {Φ : Byte → IP} {S fp : Addr} {fi : FnInfo}
    (g : JcE x y S fp) (hl0 : 0 < fi.fc.len) (hfp : fp.toNat % 16 = 0) (hS : S.toNat % 16 = 0) :
    ⊢ textCode -∗ □ fnRo fp fi -∗ (∃ w : BitVec 64, ptsN (S + 8) (.own 1) rwPerm 8 w) -∗
      (∃ w : BitVec 64, ptsN (S + 16) (.own 1) rwPerm 8 w) -∗
      (∀ y', ⌜JcH x y' S fp 0⌝ -∗ jTbl S -∗ WP (AExpr.run ⟨&jit_compile+0x288#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x248#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #Hfn ⟨%w1, H8⟩ ⟨%w2, H16⟩ K
  ihave %hpure := fnRo_pure $$ Hfn
  have hlen : fi.fc.len ≤ 65535 := hpure.1.2.1
  ihave #Hl := fnRo_len $$ Hfn
  sl_step Hc with Hl
  all_goals try (rw [g.r8]; done)
  all_goals try (rw [g.r8]; bv_omega)
  sl_step Hc
  rw [g.r0, sext_ofNat (show fi.fc.len < 2 ^ 31 by omega)]
  have c1 : (!BitVec.slt (0 : BitVec 64) (BitVec.ofNat 64 fi.fc.len)) = false := by
    rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, slt_ofNat64 (by omega) (by omega)]; simp; omega
  rw [c1]; simp only [Bool.false_eq_true, if_false]
  have g1 := g.upd (BitVec.ofNat 64 fi.fc.len) (r := 15) (by decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H16
  all_goals try (simp [updX, g.r2]; done)
  all_goals try (simp [updX, g.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H8
  all_goals try (simp [updX, g.r2]; done)
  all_goals try (simp [updX, g.r2]; bv_omega)
  iapply K
  · ipureintro
    apply JcE.toH (by jce; exact g) (by simp [updX]) (by simp [updX, g.r0]; decide) (by simp [updX, g.r0])
      (by simp [updX, g.r0]) (by simp [updX, g.r0])
  unfold jTbl
  isplitl [H8]
  · iexact H8
  · iexact H16

theorem ex_pt {a v : BitVec 64} : ptsN a (.own 1) rwPerm 8 v ⊢ ∃ w : BitVec 64, ptsN a (.own 1) rwPerm 8 w := by
  iintro H; iexists v; iexact H

theorem fnRo_cn {fp : Addr} {fi : FnInfo} : fnRo fp fi ⊢ ⌜fi.consts.length = fi.fc.nconsts⌝ := by
  unfold fnRo
  iintro ⟨%h, -⟩
  ipureintro; exact h.2.2.1

theorem loopEnd_zero {i : JIn} (h : i.fc.len = 0) : loopEnd i = startState i := by
  rw [loopEnd, genFrom_exec, if_neg (by omega)]

set_option maxHeartbeats 8000000 in
/-- `40006768`–`40006a78`: the prologue emission and the main loop. -/
theorem jc_body {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} (g : JcE x y S fp)
    (hh : i.helpers = helpersAddr) (hg : i.globals = globalsAddr)
    (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hfb : i.fb = fb) (hcs : i.consts = fi.consts) (hics : i.ics = fi.icsP)
    (hfbl : fi.fc.len ≤ fb.length) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗
      (∃ w : BitVec 64, ptsN (S + 8) (.own 1) rwPerm 8 w) -∗
      (∃ w : BitVec 64, ptsN (S + 16) (.own 1) rwPerm 8 w) -∗ jS24 S -∗
      jcW os S fp fi.fbP fb (faState i (initState i)) -∗
      (∀ y', ⌜JcE x y' S fp⌝ -∗ (∃ w : BitVec 64, ptsN (S + 8) (.own 1) rwPerm 8 w) -∗
        (∃ w : BitVec 64, ptsN (S + 16) (.own 1) rwPerm 8 w) -∗ jS24 S -∗ jcW os S fp fi.fbP fb (loopEnd i) -∗
        WP (AExpr.run ⟨&jit_compile+0x3b0#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0xa4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HI #HΦ #Hfn H8 H16 H24 HW K
  ihave %hp := fnRo_pure $$ Hfn
  ihave %hcn := fnRo_cn $$ Hfn
  iapply jc_pro g hh hg hS hpm (by show 0 + 100 < 2 ^ 28; omega) $$ Hc HR HI HΦ HW
  iintro %y1 %g1 HW
  rw [← startState_pro]
  by_cases hl0 : 0 < fi.fc.len
  · iapply jc_setup g1 hl0 hfp hS $$ Hc Hfn H8 H16
    iintro %y2 %h2 HT
    iapply jc_loop h2 hl0 hfc hti hfb hcs hics hp.1 hcn hp.2.2 hfbl hS hpm hfp $$ Hc HR HI HΦ Hfn HT H24 HW
    iintro %y3 %h3 HT H24 HW
    unfold jTbl
    icases HT with ⟨H8, H16⟩
    ihave H8 := ex_pt $$ H8
    ihave H16 := ex_pt $$ H16
    iapply K $$ %_ %(JcE.mk h3.r0 h3.r2 h3.r3 h3.r8 h3.ro) H8 H16 H24 HW
  · have e : fi.fc.len = 0 := by omega
    rw [loopEnd_zero (by rw [hfc]; exact e)]
    ihave #Hl := fnRo_len $$ Hfn
    sl_step Hc with Hl
    all_goals try (rw [g1.r8]; done)
    all_goals try (rw [g1.r8]; bv_omega)
    sl_step Hc
    rw [g1.r0, e]
    simp only [show (!BitVec.slt (0 : BitVec 64) (BitVec.signExtend 64 (BitVec.ofNat 32 0))) = true from rfl,
      if_true]
    iapply K $$ %_ %(g1.upd _ (r := 15) (by decide)) H8 H16 H24 HW
end

end JuicySteak.Jit
