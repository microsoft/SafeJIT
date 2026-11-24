import SafeJIT.RV.Jit.GCall

/-! `gen_const`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

/-- `gen_const(j, v, d)`. -/
def genConst (v : BitVec 64) (d : Int) : JM Unit := do
  setPending d P_CONST v
  modify fun s => { s with stype := s.stype.set d.toNat (constTy v), ssrc := s.ssrc.set d.toNat (-1) }

def bxW (r : Nat) : List W := [encI 32 r 1 r 0x13, encI 32 r 5 r 0x13, encR 0 S2 r 6 r 0x33]

theorem exec_boxInt' (r : Nat) (i : JIn) (s : JS) :
    exec (boxInt r) i s = ((), { s with buf := s.buf ++ bxW r }) := by
  simp [boxInt, SLLI, SRLI, OR, exec_bind, exec_put, bxW]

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


theorem constTy_lt (v : BitVec 64) : constTy v < 256 := by
  unfold constTy; split <;> (try split) <;> (try split) <;> decide

set_option maxHeartbeats 8000000 in
/-- `gen_const` from `+0x68`: `stype[d] = t; ssrc[d] = -1`. -/
theorem const_fin {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {t : JS} {d ty : Nat}
    (hT : Clobbers y x [11, 13, 14, 15]) (hc : GC e y) (x0 : x 0 = 0) (x10 : x 10 = e.j)
    (x12 : x 12 = BitVec.ofNat 64 d) (x14 : x 14 = BitVec.ofNat 64 ty) (hty : ty < 256)
    (hds : d < t.stype.length) (hd : d < 2 ^ 20) :
    ⊢ gP e Φ -∗ gW e n (y 2) t -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ noRes () (y' 10)⌝ -∗
        gW e n (y 2) { t with stype := t.stype.set d ty, ssrc := t.ssrc.set d (-1) } -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_const+0x68#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  have hclT := hT
  clear hT
  have hpmr := e.hpm
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨%ps, %pq, %b0, %w4, %hpq, Hps, Hb, Hpq, Hw, Hcl⟩ := ty_store (e.j) d ty hds hty $$ HT
  sl_step Hc with Hps
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_steps Hc
  sl_step Hc with Hb
  all_goals try (rfacts; done)
  all_goals try (rfacts; bv_omega)
  sl_step Hc with Hpq
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_steps Hc
  sl_step Hc with Hw
  all_goals try (rfacts; rw [shl2]; done)
  all_goals try (rfacts; rw [shl2]; bv_omega)
  all_goals try (rfacts; bv_omega)
  sl_regs z hz
  rcarry hz
  try rfacts
  rw [show (4294967295#32 : W) = BitVec.ofInt 32 (-1) from rfl]
  try rw [ext8_ofNat hty]
  sl_step Hc
  have e1 : y 1 = z 1 := (hclT 1 (by decide)).symm
  rw [← e1]
  iapply K $$ %z %⟨by rret, trivial⟩
  ihave HT := Hcl $$ Hps Hb Hpq Hw
  iapply gW_close
  unfold gR jCore
  dsimp only
  iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB Hs
  ipureintro; unfold TL at hTL ⊢; simp only [List.length_set]; exact hTL

set_option maxHeartbeats 8000000 in
/-- `gen_const` from `+0x2c`: the type of the constant. -/
theorem const_tail {e : GEnv} {Φ : Byte → IP} {n : Nat} {f y x : Nat → BitVec 64} {t : JS} {d : Nat}
    (hT : Clobbers y x [13, 14, 15]) (hc : GC e y) (x0 : x 0 = 0) (x10 : x 10 = e.j)
    (x12 : x 12 = BitVec.ofNat 64 d) (hds : d < t.stype.length) (hd : d < 2 ^ 20) :
    ⊢ gP e Φ -∗ gW e n (y 2) t -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ noRes () (y' 10)⌝ -∗
        gW e n (y 2) { t with stype := t.stype.set d (constTy (x 11)), ssrc := t.ssrc.set d (-1) } -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_const+0x2c#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  have hclT := hT
  clear hT
  obtain ⟨v, hv⟩ : ∃ v, x 11 = v := ⟨_, rfl⟩
  have q0 : v = x 11 := hv.symm
  rw [hv]
  sl_steps Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have q1 : v = z 11 := hv.symm
  have q13 : v >>> 48#6 = z 13 := r13.symm
  sl_cases h1
  · have hi : v >>> 48 = 0xFFF9#64 := by simp only [← q0, ← q1, ← q13] at h1; simpa using h1
    iapply const_fin (e := e) (Φ := Φ) (n := n) (f := f) (y := y) (x := z) (t := t) (d := d) (ty := AT_INT)
      (Clobbers.mono hclT (by decide)) hc (by assumption) (by assumption) (by assumption)
      (by rfacts; rfl) (by decide) hds hd $$ [] HW [K]
    · unfold gP; iframe Hc HR HΦ Hfi
    · rw [constTy_int hi]; iexact K
  · have hi : ¬ v >>> 48 = 0xFFF9#64 := by simp only [← q0, ← q1, ← q13] at h1; simpa using h1
    sl_steps Hc
    sl_step Hc
    sl_regs z1 hz1
    rcarry hz1
    have q2 : v = z1 11 := hv.symm
    sl_cases h2
    · have hb : ¬65528#64 < v >>> 48 := by simp only [← q0, ← q1, ← q2, ← q13] at h2; simp at h2; bv_omega
      iapply const_fin (e := e) (Φ := Φ) (n := n) (f := f) (y := y) (x := z1) (t := t) (d := d) (ty := AT_DOUBLE)
        (Clobbers.mono hclT (by decide)) hc (by assumption) (by assumption) (by assumption)
        (by rfacts; rfl) (by decide) hds hd $$ [] HW [K]
      · unfold gP; iframe Hc HR HΦ Hfi
      · rw [constTy_dbl hi hb]; iexact K
    · have hb : 65528#64 < v >>> 48 := by simp only [← q0, ← q1, ← q2, ← q13] at h2; simp at h2; bv_omega
      sl_steps Hc
      sl_step Hc
      sl_regs z2 hz2
      rcarry hz2
      sl_cases h3
      · have hb2 : ¬1#64 < v + 3#64 <<< 49 := by
          intro hh; apply h3; rw [← q2]; exact hh
        sl_steps Hc
        sl_step Hc
        sl_regs z3 hz3
        rcarry hz3
        iapply const_fin (e := e) (Φ := Φ) (n := n) (f := f) (y := y) (x := z3) (t := t) (d := d) (ty := AT_BOOL)
          (Clobbers.mono hclT (by decide)) hc (by assumption) (by assumption) (by assumption)
          (by rfacts; rfl) (by decide) hds hd $$ [] HW [K]
        · unfold gP; iframe Hc HR HΦ Hfi
        · rw [constTy_isBool hi hb hb2]; iexact K
      · have hb2 : 1#64 < v + 3#64 <<< 49 := by
          rw [← q2] at h3; exact Classical.not_not.mp h3
        iapply const_fin (e := e) (Φ := Φ) (n := n) (f := f) (y := y) (x := z2) (t := t) (d := d) (ty := AT_UNKNOWN)
          (Clobbers.mono hclT (by decide)) hc (by assumption) (by assumption) (by assumption)
          (by rfacts; rfl) (by decide) hds hd $$ [] HW [K]
        · unfold gP; iframe Hc HR HΦ Hfi
        · rw [constTy_unk hi hb hb2]; iexact K

set_option maxHeartbeats 16000000 in
/-- `gen_const(j, v, d)`. -/
theorem w_const {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {d : Nat}
    (hn' : n < 2 ^ 60) (hc : GC e y) (h12 : y 12 = BitVec.ofNat 64 d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d < s.stype.length) :
    ⊢ GSpec e Φ n &gen_const#64 y f s (genConst (y 11) (d : Int)) noRes := by
  unfold GSpec
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  have hpmr := e.hpm
  have hj := e.hj
  obtain ⟨v, hv⟩ : ∃ v, y 11 = v := ⟨_, rfl⟩
  rw [hv]
  unfold genConst setPending
  simp only [exec_bind, exec_modify, Int.toNat_natCast, Int.ofNat_lt]
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  have hTL0 : TL e.i s := hTL
  have hkp : d < s.pkind.length := by have := hTL0.1; have := hTL0.2.2.2.1; omega
  ihave ⟨%ppk, %ppa, %b0, %w0', %⟨hppa, hpb⟩, Hppk, Hk, Hppa, Hw0, Hpb, HVcl⟩ :=
    jVirt_setp e.j d P_CONST v hkp (by decide) (fun h => by simp [P_CONST, P_LOCAL] at h) $$ HV
  have q12 : y 12 = BitVec.ofNat 64 d := h12
  have q11 : v = y 11 := hv.symm
  have q10 : y 10 = e.j := hc.r10
  rw [← hc.r10] at hj
  rinit y
  sl_step Hc with Hppk
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_steps Hc
  sl_step Hc with Hk
  all_goals try (rfacts; done)
  try rw [show BitVec.extractLsb' 0 8 (y 0 + 3#64) = 3#8 by rw [hc.r0]; rfl]
  sl_step Hc with Hppa
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_step Hc with Hpb
  all_goals try (have := e.hj; (try rfacts); bv_omega)
  sl_steps Hc
  sl_step Hc with Hw0
  all_goals try (rfacts; rw [shl3']; done)
  all_goals try (rfacts; rw [shl3']; bv_omega)
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  rw [q12, slt_sext_ofNat (by omega) hpb]
  sl_cases hb2
  · have hge : ¬ d < s.pb := by simp at hb2; omega
    ihave HV := HVcl $$ %s.pb %hpb Hppk [Hk] Hppa [Hw0] Hpb
    · unfold P_CONST; iexact Hk
    · rw [← q11]; iexact Hw0
    simp only [if_neg hge]
    iapply const_tail (e := e) (Φ := Φ) (n := n) (f := f) (y := y) (x := z2)
      (t := { s with pkind := s.pkind.set d P_CONST, parg := s.parg.set d v, pb := s.pb }) (d := d)
      (Clobbers.mono hclT (by decide)) hc (by assumption) (by assumption) (by assumption)
      (by exact hds) (by omega) $$ [] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB] [K]
    · unfold gP; iframe Hc HR HΦ Hfi
    · iapply gW_close; unfold gR jCore
      iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB Hs
      ipureintro; unfold TL at hTL0 ⊢; simp only [List.length_set]; exact hTL0
    · (try rw [hv]); iexact K
  · have hlt : d < s.pb := by simp at hb2; omega
    sl_step Hc with Hpb
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    rw [h12, ex32]
    ihave HV := HVcl $$ %d %(by omega) Hppk [Hk] Hppa [Hw0] Hpb
    · unfold P_CONST; iexact Hk
    · rw [← q11]; iexact Hw0
    simp only [if_pos hlt]
    iapply const_tail (e := e) (Φ := Φ) (n := n) (f := f) (y := y) (x := z2)
      (t := { s with pkind := s.pkind.set d P_CONST, parg := s.parg.set d v, pb := d }) (d := d)
      (Clobbers.mono hclT (by decide)) hc (by assumption) (by assumption) (by assumption)
      (by exact hds) (by omega) $$ [] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB] [K]
    · unfold gP; iframe Hc HR HΦ Hfi
    · iapply gW_close; unfold gR jCore
      iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB Hs
      ipureintro; unfold TL at hTL0 ⊢; simp only [List.length_set]; exact hTL0
    · (try rw [hv]); iexact K

end SafeJIT.Jit
