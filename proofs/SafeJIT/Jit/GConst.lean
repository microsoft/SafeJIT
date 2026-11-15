import SafeJIT.Jit.GCall

/-! `gen_const` and a general `LI`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

set_option maxHeartbeats 8000000 in
/-- `LI(j, rd, v)` for any 64-bit `v`. -/
theorem w_liAny {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {rd : Nat}
    (hn : 48 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 rd) (hrd : rd < 32)
    (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ GSpec e Φ n &LI#64 y f s (LI rd (y 12).toInt) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, -⟩ HW K
  gw_open 48 hn hn'
  have hx1 := BitVec.le_toInt (y 12)
  have hx2 := BitVec.toInt_lt (x := y 12)
  simp only [Nat.add_one_sub_one] at hx1 hx2
  iapply li_bin 3 (by omega) y f e.os Φ e.pm s.buf rd hc.r0 hc.r3 hc.sp e.hpm (by rw [hc.r10]; exact e.hj)
    hrd h11 (by omega) (by omega) $$ Hc HR HΦ Hk Hos HS He HA [HJ]
  · rw [hc.r10]; iexact HJ
  iintro %y' %L %hcl Hk Hos HS He HA HJ
  obtain ⟨hcl, hE, -⟩ := hcl
  iapply K $$ %y' %⟨hcl, trivial⟩
  rw [hE]
  gw_close 48 hn hn'

def constTy (v : BitVec 64) : Nat :=
  if v >>> 48 = 0xFFF9#64 then AT_INT else if v >>> 48 < 0xFFF9#64 then AT_DOUBLE
  else if v = V_TRUE ∨ v = V_FALSE then AT_BOOL else AT_UNKNOWN

/-- `gen_const(j, v, d)`. -/
def genConst (v : BitVec 64) (d : Int) : JM Unit := do
  if v >>> 48 = 0xFFF9#64 then
    LI T0 (v.setWidth 32).toInt
    boxInt T0
  else LI T0 v.toInt
  storeStack T0 d (constTy v)

def bxW (r : Nat) : List W := [encI 32 r 1 r 0x13, encI 32 r 5 r 0x13, encR 0 S2 r 6 r 0x33]

theorem exec_boxInt' (r : Nat) (i : JIn) (s : JS) :
    exec (boxInt r) i s = ((), { s with buf := s.buf ++ bxW r }) := by
  simp [boxInt, SLLI, SRLI, OR, exec_bind, exec_put, bxW]

/-- The code `gen_const` emits before `store_stack`. -/
def constW (v : BitVec 64) : List W :=
  if v >>> 48 = 0xFFF9#64 then liCode T0 (v.setWidth 32).toInt ++ bxW T0 else liCode T0 v.toInt

theorem liCode_le64 (rd : Nat) (hrd : rd < 32) (v : BitVec 64) (i : JIn) (s : JS) :
    (liCode rd v.toInt).length ≤ 11 := by
  have h1 := BitVec.le_toInt v
  have h2 := BitVec.toInt_lt (x := v)
  have := (LI_bv rd v (Nat.le_refl _)).le { i with fc := { i.fc with nlocals := 0 } } s (by simp)
  rw [exec_LI hrd _ (by omega) (by omega)] at this
  simp at this; omega

theorem constW_len (v : BitVec 64) (i : JIn) (s : JS) : (constW v).length ≤ 14 := by
  unfold constW; split
  · have h1 := BitVec.le_toInt (v.setWidth 32)
    have h2 := BitVec.toInt_lt (x := v.setWidth 32)
    have := liCode_short T0 (v.setWidth 32).toInt (by omega) (by omega)
    simp only [List.length_append, bxW, List.length_cons, List.length_nil]; omega
  · have := liCode_le64 T0 (by decide) v i s; omega

theorem exec_genConst (v : BitVec 64) (d : Int) (i : JIn) (s : JS) :
    exec (genConst v d) i s = exec (storeStack T0 d (constTy v)) i { s with buf := s.buf ++ constW v } := by
  unfold genConst constW
  have h1 : -2 ^ 63 ≤ v.toInt := BitVec.le_toInt v
  have h2 : v.toInt < 2 ^ 63 := BitVec.toInt_lt
  have h3 : -2 ^ 31 ≤ (v.setWidth 32).toInt := BitVec.le_toInt _
  have h4 : (v.setWidth 32).toInt < 2 ^ 31 := BitVec.toInt_lt
  split
  · simp only [exec_bind, exec_LI (show T0 < 32 by decide) (v.setWidth 32).toInt (by omega) (by omega), exec_boxInt',
      List.append_assoc]
  · simp only [exec_bind, exec_LI (show T0 < 32 by decide) v.toInt (by omega) (by omega)]

theorem constTy_int {v : BitVec 64} (h : v >>> 48 = 0xFFF9#64) : constTy v = AT_INT := by
  simp [constTy, h]

theorem constTy_dbl {v : BitVec 64} (h : ¬v >>> 48 = 0xFFF9#64) (hb : ¬65528#64 < v >>> 48) :
    constTy v = AT_DOUBLE := by
  have : v >>> 48 < 0xFFF9#64 := by bv_omega
  simp [constTy, h, this]

theorem constTy_unk {v : BitVec 64} (h : ¬v >>> 48 = 0xFFF9#64) (hb : 65528#64 < v >>> 48)
    (hb2 : 1#64 < v + 3#64 <<< 49) : constTy v = AT_UNKNOWN := by
  have : ¬v >>> 48 < 0xFFF9#64 := by bv_omega
  have h3 : ¬(v = V_TRUE ∨ v = V_FALSE) := by
    unfold V_TRUE V_FALSE; bv_decide
  simp only [constTy, h, this, h3, if_false]

theorem constTy_isBool {v : BitVec 64} (h : ¬v >>> 48 = 0xFFF9#64) (hb : 65528#64 < v >>> 48)
    (hb2 : ¬1#64 < v + 3#64 <<< 49) : constTy v = AT_BOOL := by
  have : ¬v >>> 48 < 0xFFF9#64 := by bv_omega
  have h3 : v = V_TRUE ∨ v = V_FALSE := by
    unfold V_TRUE V_FALSE; bv_decide
  simp only [constTy, h, this, h3, if_false, if_true]

omit G in
theorem ex32_eq (x : BitVec 64) : BitVec.extractLsb' 0 32 x = x.setWidth 32 := by
  ext i hi; simp

set_option maxHeartbeats 8000000 in
theorem w_const {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {d : Nat}
    (hn : 52 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h12 : y 12 = BitVec.ofNat 64 d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d < s.stype.length)
    (hl : s.buf.length + 21 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_const#64 y f s (genConst (y 11) (d : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  obtain ⟨v, hv⟩ : ∃ v, y 11 = v := ⟨_, rfl⟩
  rw [hv]
  have hcw := constW_len (v) e.i s
  have hx1 : -2 ^ 63 ≤ (v).toInt := BitVec.le_toInt _
  have hx2 : (v).toInt < 2 ^ 63 := BitVec.toInt_lt
  have hx3 : -2 ^ 31 ≤ ((v).setWidth 32).toInt := BitVec.le_toInt _
  have hx4 : ((v).setWidth 32).toInt < 2 ^ 31 := BitVec.toInt_lt
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z hz
  rcarry hz
  by_cases hi : v >>> 48 = 0xFFF9#64
  case' pos =>
    sl_step Hc
    rw [if_pos (by rw [r14, r15]; exact hi)]
    sl_steps Hc
    sl_step Hc
    sl_regs z1 hz1
    rcarry hz1
    have hti : (z1 12).toInt = ((v).setWidth 32).toInt := by
      rw [h12, BitVec.toInt_signExtend_of_le (by decide), ex32_eq]
    have hli := w_liAny (e := e) (Φ := Φ) (n := n - 4) (y := z1) (f := f) (s := s) (rd := T0)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by rw [hv]; rfl) (by decide) (by omega)
    unfold GSpec gP at hli
    rw [hti] at hli
    iapply hli $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    rcarry hcl
    rw [exec_LI (show T0 < 32 by decide) ((v).setWidth 32).toInt (by omega) (by omega)]
    have hl1 := liCode_short T0 ((v).setWidth 32).toInt (by omega) (by omega)
    sl_steps Hc
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    have hbx := w_boxInt (e := e) (Φ := Φ) (n := n - 4) (y := z2) (f := f) (r := T0)
      (s := { s with buf := s.buf ++ liCode T0 ((v).setWidth 32).toInt })
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by rfacts; rfl) (by decide) (by simp only [List.length_append]; omega)
    unfold GSpec gP at hbx
    iapply hbx $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %y2 %⟨hcl, -⟩ HW
    rcarry hcl
    rw [exec_boxInt']
    ihave HW := gW_congr (s' := { s with buf := s.buf ++ constW (v) }) rfl
      (by simp only [constW, if_pos hi, List.append_assoc]) $$ HW
    sl_steps Hc
    sl_step Hc
    sl_steps Hc
    all_goals try bv_omega
    sl_regs z5 hz5
    rcarry hz5
    have h13 : z5 13 = BitVec.ofNat 64 (constTy v) := by rw [r13, constTy_int hi]; rfl
  case' neg =>
    sl_step Hc
    rw [if_neg (by rw [r14, r15]; exact hi)]
    sl_steps Hc
    sl_regs z1 hz1
    rcarry hz1
    sl_step Hc
    by_cases hb : 65528#64 < v >>> 48
    case' neg =>
      rw [if_neg (by rw [r14, r15]; exact hb)]
      sl_steps Hc
      sl_step Hc
      sl_regs zL hzL
      rcarry hzL
      replace r18 : zL 18 = BitVec.ofNat 64 (constTy v) := by rw [r18, constTy_dbl hi hb]; rfl
    case' pos =>
      rw [if_pos (by rw [r14, r15]; exact hb)]
      sl_steps Hc
      sl_regs z2 hz2
      rcarry hz2
      sl_step Hc
      by_cases hb2 : 1#64 < v + 3#64 <<< 49
      case' pos =>
        rw [if_pos (by rfacts; exact hb2)]
        sl_steps Hc
        sl_step Hc
        sl_regs zL hzL
        rcarry hzL
        replace r18 : zL 18 = BitVec.ofNat 64 (constTy v) := by rw [r18, constTy_unk hi hb hb2]; rfl
      case' neg =>
        rw [if_neg (by rfacts; exact hb2)]
        sl_steps Hc
        sl_step Hc
        sl_steps Hc
        sl_step Hc
        sl_regs zL hzL
        rcarry hzL
        replace r18 : zL 18 = BitVec.ofNat 64 (constTy v) := by rw [r18, constTy_isBool hi hb hb2]; rfl
    all_goals
      have hli := w_liAny (e := e) (Φ := Φ) (n := n - 4) (y := zL) (f := f) (s := s) (rd := T0)
        (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
        (by rfacts; rfl) (by decide) (by omega)
      unfold GSpec gP at hli
      rw [show (zL 12).toInt = v.toInt by rfacts] at hli
      iapply hli $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
      iintro %y1 %⟨hcl, -⟩ HW
      rcarry hcl
      rw [exec_LI (show T0 < 32 by decide) v.toInt (by omega) (by omega)]
      ihave HW := gW_congr (s' := { s with buf := s.buf ++ constW v }) rfl
        (by simp only [constW, if_neg hi]) $$ HW
      sl_steps Hc
      all_goals try bv_omega
      sl_regs z5 hz5
      rcarry hz5
      have h13 : z5 13 = BitVec.ofNat 64 (constTy v) := by first | assumption | rfacts
  all_goals
    have hc5 : GC e z5 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hret : Clobbers y z5 callerSaved := by rret
    have hs := w_storeStack (e := e) (Φ := Φ) (n := n) (y := z5) (f := f) (rs := T0) (k := d)
      (t := constTy v) (s := { s with buf := s.buf ++ constW v }) (by omega) hn' hc5 (by rw [r11]; rfl)
      (by assumption) h13 (by decide) hd hds
      (by unfold constTy AT_INT AT_DOUBLE AT_BOOL AT_UNKNOWN; split <;> (try split) <;> (try split) <;> omega)
      (by simp only [List.length_append]; omega)
    unfold GSpec gP at hs
    sl_step Hc
    iapply hs $$ [] [HW F0 F1 F2 F3]
    · iframe Hc HR HΦ Hfi
    · rw [r2]
      iapply (gW_push 4 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
      isplitl [F0 F1 F2 F3]
      · rw [show y 2 + 18446744073709551584#64 + 32#64 = y 2 by bv_omega]
        iapply slots4_close (a := y 2); iframe F0
        isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
        isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
        iapply ptsN_mv (by bv_omega) $$ F3
      · iapply gW_congr (by bv_omega) rfl $$ HW
    iintro %y5 %⟨hcl5, -⟩ HW
    rw [r1]
    iapply K $$ %y5 %⟨hret.trans hcl5, trivial⟩
    rw [exec_genConst]
    iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW

end SafeJIT.Jit
