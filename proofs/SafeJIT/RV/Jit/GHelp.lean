import SafeJIT.RV.Jit.GTac

/-! The small helpers of the code generators: `refine`, `store_stack`, … -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem zextb_ofNat {t : Nat} (ht : t < 256) :
    BitVec.extractLsb' 0 8 (BitVec.ofNat 64 t &&& 255#64) = BitVec.ofNat 8 t := by
  have e : BitVec.ofNat 64 t = (BitVec.ofNat 8 t).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e]; generalize BitVec.ofNat 8 t = b; bv_decide

variable [G : EngineGS] [GDeps]

omit G in
theorem TL_refineRes {i : JIn} {s : JS} (k t : Nat) (h : TL i s) : TL i (refineRes k t s) := by
  rw [← exec_refine' k t i s]
  have := TL.refine_spec k t i s h
  simpa [exec, Std.Do.wp, Std.Do.Triple] using this

set_option maxHeartbeats 8000000 in
/-- `refine(j, k, t)`. -/
theorem w_refine {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {k t : Nat}
    (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 k) (h12 : y 12 = BitVec.ofNat 64 t)
    (hk : k < s.stype.length) (ht : t < 256) :
    ⊢ GSpec e Φ n &refine#64 y f s (refine (k : Int) t) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, -, -, -⟩ HW K
  rw [exec_refine']
  have hy0 := hc.r0
  gw_open 0 (Nat.zero_le n) hn'
  replace hTL := TL_refineRes k t hTL
  rw [← hc.r10] at *
  ihave ⟨%hinv, HT⟩ := ty_inv (y 10) $$ HT
  have hkq : k < s.ssrc.length := by rw [hinv.1]; exact hk
  have hsr := hinv.2.2.2.2.2.2 (s.ssrc.getD k (-1)) (by simp [List.getD_eq_getElem?_getD, hkq])
  by_cases hs : 0 ≤ s.ssrc.getD k (-1)
  · ihave ⟨%ps, %pq, %pl, %b0, %b1, %⟨hs28, hpq⟩, Hps, Hk, Hpq, Hw, Hpl, Hl, Hcl⟩ :=
      ty_refine_pos (y 10) k t hk ht hs $$ HT
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc with Hk
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    all_goals try (rw [h11]; done)
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc with Hw
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    all_goals try (rw [h11, shl2]; done)
    all_goals try bv_omega
    rw [sext_ofInt_pos hs (by omega)]
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_cases hneg
    · exfalso; rw [slt_ofNat_small (n := (s.ssrc.getD k (-1)).toNat) (by omega)] at hneg
      exact absurd hneg (by decide)
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc with Hl
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_regs z hz
    rw [h12, zextb_ofNat ht]
    ihave HT := Hcl $$ Hps Hk Hpq Hw Hpl Hl
    iapply K $$ %z %⟨by subst hz; unfold callerSaved; clobbers, trivial⟩
    unfold refineRes
    gw_close 0 (Nat.zero_le n) hn'
  · ihave ⟨%ps, %pq, %b0, %hpq, Hps, Hk, Hpq, Hw, Hcl⟩ :=
      ty_refine_neg (y 10) k t hk ht (by omega) $$ HT
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc with Hk
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    all_goals try (rw [h11]; done)
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc with Hw
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    all_goals try (rw [h11, shl2]; done)
    all_goals try bv_omega
    sl_step Hc
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_cases hneg
    · sl_step Hc
      sl_regs z hz
      rw [h12, zextb_ofNat ht]
      ihave HT := Hcl $$ Hps Hk Hpq Hw
      iapply K $$ %z %⟨by subst hz; unfold callerSaved; clobbers, trivial⟩
      unfold refineRes
      gw_close 0 (Nat.zero_le n) hn'
    · exfalso; exact hneg (sext_ofInt_neg (by omega) (by omega))

end SafeJIT.Jit

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The `pool` table. -/
def gPoolTbl (k : Nat) : BitVec 32 := BitVec.ofNat 32 (pool.getD k 0)

theorem gPoolTbl_img : (postText.drop 10600).take (tblB gPoolTbl 8).length = tblB gPoolTbl 8 := by
  decide +kernel

theorem mv_word {p r : Nat} (hp : p < 32) (hr : r < 32) :
    (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32
        (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 p)) <<< 7#5) |||
            BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 15#5) |||
          19#64))).setWidth 32 = wMV p r := by
  unfold wMV
  rw [← toNat_rg hp, ← toNat_rg hr]
  generalize rg p = x; generalize rg r = y
  simp only [BitVec.ofNat_toNat, Instr.encode]
  bv_decide

theorem shl3' (n : Nat) : BitVec.ofNat 64 n <<< 3#6 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem slt_sext_ofNat {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 64 a).slt (BitVec.signExtend 64 (BitVec.ofNat 32 b)) = decide (a < b) := by
  rw [sext_ofNat hb]
  have e : ∀ x y : BitVec 64, x < 2147483648#64 → y < 2147483648#64 → x.slt y = x.ult y := by
    intro x y hx hy; bv_decide
  rw [e _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega)]
  simp [BitVec.ult, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]

theorem gPoolTbl_preg (k : Nat) : gPoolTbl (k % 8) = BitVec.ofNat 32 (preg k) := rfl

theorem mod8_bv {k : Nat} (hk : k < 2 ^ 20) :
    BitVec.signExtend 64
          (BitVec.extractLsb' 0 32
              (BitVec.signExtend 64
                  (BitVec.extractLsb' 0 32
                      (BitVec.signExtend 64
                        (BitVec.extractLsb' 0 32
                            (BitVec.signExtend 64 ((BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k)).sshiftRight 31)) >>>
                          29#5)) +
                    BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k)) &&&
                7#64) -
            BitVec.extractLsb' 0 32
              (BitVec.signExtend 64
                (BitVec.extractLsb' 0 32
                    (BitVec.signExtend 64 ((BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k)).sshiftRight 31)) >>>
                  29#5))) <<<
        2#6 = BitVec.ofNat 64 (4 * (k % 8)) := by
  have e1 : BitVec.ofNat 64 (4 * (k % 8)) = (BitVec.ofNat 64 k &&& 7#64) <<< 2#6 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_and]
    rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hx : BitVec.ofNat 64 k < 1048576#64 := by
    rw [BitVec.lt_def]; simp; omega
  rw [e1]
  generalize BitVec.ofNat 64 k = x at hx ⊢
  bv_decide

variable [G : EngineGS] [GDeps]

omit G in
theorem ext8_ofNat {t : Nat} (ht : t < 256) : BitVec.extractLsb' 0 8 (BitVec.ofNat 64 t) = BitVec.ofNat 8 t := by
  apply BitVec.eq_of_toNat_eq; simp

omit G in
theorem stk_off {a b : Nat} (h : a + b < 2 ^ 20) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 a)) +
        BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b))) <<< 3#5) =
      BitVec.ofInt 64 (((a : Int) + b) * 8) := by
  rw [sext_ofNat (by omega), ex32, ex32, ← BitVec.ofNat_add, sext_ofNat (by omega), ls_e2 (by omega),
    show ((a : Int) + b) * 8 = ((8 * (a + b) : Nat) : Int) by push_cast; omega, BitVec.ofInt_natCast]

set_option maxHeartbeats 8000000 in
/-- `store_stack(j, rs, k, t)`. -/
theorem w_storeStack {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {rs k t : Nat}
    (hn : 44 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 rs)
    (h12 : y 12 = BitVec.ofNat 64 k) (h13 : y 13 = BitVec.ofNat 64 t) (hrs : rs < 32)
    (hk : e.i.fc.nlocals + k < 2 ^ 20) (hks : k < s.stype.length) (ht : t < 256)
    (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ GSpec e Φ n &store_stack#64 y f s (storeStack rs (k : Int) t) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave #Hnl := gRo_nl $$ Hfi
  ihave #HI := gRo_img $$ Hfi
  ihave HPT := roImg_bytes (pm := e.pm) 10600 _ gPoolTbl_img (by decide) $$ HI
  ihave ⟨#Hpt, -⟩ := tbl_rd _ 8 (k % 8) (by omega) (&_etext#64 + BitVec.ofNat 64 10600)
      (&_etext#64 + BitVec.ofNat 64 10600 + BitVec.ofNat 64 (4 * (k % 8))) rfl $$ HPT
  rw [← e.hfc]
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  have hkp : k < s.pkind.length := by have := hTL.1; have := hTL.2.2.2.1; omega
  ihave ⟨HVb, HVc⟩ := jVirt_virt $$ HV
  rinit y
  have hj0 : e.j = y 10 := hc.r10.symm
  have hsp0 := hc.sp
  have r0 : y 0 = 0 := hc.r0
  have hpmr := e.hpm
  rw [hj0]
  cases hv : s.virt
  · simp only [Bool.false_eq_true, if_false]
    sl_step Hc with HVb
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_steps Hc
    all_goals try bv_omega
    ihave HV := HVc $$ HVb
    sl_step Hc
    sl_cases hb
    rotate_left; · exact absurd rfl hb
    sl_step Hc with HX
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    sl_step Hc
    sl_step Hc with Hnl
    all_goals try (have := e.hfp; bv_omega)
    sl_steps Hc
    all_goals try (have := hc.sp; bv_omega)
    sl_step Hc
    sl_regs z hz
    rcarry hz
    rw [stk_off hk] at h13
    have ho : -2 ^ 31 ≤ ((e.i.fc.nlocals : Int) + k) * 8 ∧ ((e.i.fc.nlocals : Int) + k) * 8 < 2 ^ 31 := by omega
    have hsd := w_sdx (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (rd := rs) (base := 9)
      (off := ((e.i.fc.nlocals : Int) + k) * 8) (by omega) (by omega) hc h11 h12 h13 hrs (by decide) ho.1 ho.2 hl
    unfold GSpec gP at hsd
    rw [← hj0]
    iapply hsd $$ [] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
    · iframe Hc HR HΦ Hfi
    · iapply gW_close; unfold gR jCore; rw [r2, hv]
      iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
      isplitl [Hs]
      · iapply slots_mv (by bv_omega) $$ Hs
      ipureintro; exact hTL
    iintro %y1 %⟨hcl, -⟩ HW
    rcarry hcl
    ihave ⟨Hs, HG⟩ := gW_open $$ HW
    unfold gR jCore
    icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL2⟩
    rw [exec_SDX hrs (by decide) _ (by omega) (by omega)]
    dsimp only
    rw [hv]
    ihave ⟨%ps, %pq, %b0, %w4, %hpq, Hps, Hb, Hpq, Hw, Hcl⟩ := ty_store (e.j) k t hks ht $$ HT
    sl_step Hc
    sl_step Hc with Hps
    all_goals try (have := e.hj; bv_omega)
    sl_steps Hc
    sl_step Hc with Hb
    all_goals try (rfacts; done)
    sl_step Hc with Hpq
    all_goals try (have := e.hj; bv_omega)
    sl_steps Hc
    all_goals try (have := hc.sp; bv_omega)
    sl_step Hc with Hw
    all_goals try (rw [r9, shl2]; done)
    sl_steps Hc
    all_goals try (have := hc.sp; bv_omega)
    sl_regs z2 hz2
    rcarry hz2
    try rfacts
    rw [show (4294967295#32 : W) = BitVec.ofInt 32 (-1) from rfl]
    sl_step Hc
    rw [r1]
    iapply K $$ %z2 %⟨by rret, trivial⟩
    rw [exec_storeStack hrs _ (by unfold SmallS; omega) _ _, hv]
    try simp only [Bool.false_eq_true, if_false, false_and]
    try rw [ext8_ofNat ht]
    ihave HT := Hcl $$ Hps Hb Hpq Hw
    iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    sl_slots Hf : slots (y 2 - 32#64) 4
    iframe Hf
    iapply gW_close
    unfold gR jCore
    dsimp only
    simp only [ssW, Bool.false_eq_true, if_false, Int.toNat_natCast]
    rw [show (S1 : Nat) = 9 from rfl]
    iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
    isplitl [Hs]
    · iapply slots_mv (by bv_omega) $$ Hs
    ipureintro; tl_close
  · simp only [if_true]
    sl_step Hc with HVb
    all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
    ihave HV := HVc $$ HVb
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_cases hb
    · exact absurd hb (by decide)
    sl_steps Hc
    all_goals try bv_omega
    sl_regs z hz
    rcarry hz
    rw [mod8_bv (by omega)] at r14
    sl_step Hc with Hpt
    all_goals try (rw [r14]; bv_omega)
    all_goals try exact e.hpm
    sl_steps Hc
    sl_regs z1 hz1
    rcarry hz1
    rw [gPoolTbl_preg] at h11
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    have hw := mv_word (preg_lt k) hrs
    rw [← h11] at hw
    have hp := w_put (e := e) (Φ := Φ) (n := n - 4) (y := z2) (f := f) (s := s) (by omega) (by omega) hc (by omega)
    unfold GSpec gP at hp
    rw [← hj0]
    iapply hp $$ [] [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
    · iframe Hc HR HΦ Hfi
    · iapply gW_close; unfold gR jCore; rw [r2, hv]
      iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
      isplitl [Hs]
      · iapply slots_mv (by bv_omega) $$ Hs
      ipureintro; exact hTL
    iintro %y1 %⟨hcl, -⟩ HW
    rw [exec_put, hw]
    rcarry hcl
    try dsimp only
    ihave ⟨Hs, HG⟩ := gW_open $$ HW
    unfold gR jCore
    icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL2⟩
    rw [hv]
    ihave ⟨%ppk, %ppa, %b0, %w0, %⟨hppa, hpb⟩, Hppk, Hk, Hppa, Hw0, Hpb, HVcl⟩ :=
      jVirt_setp e.j k P_REG 0 hkp (by decide) (by decide) $$ HV
    sl_steps Hc
    all_goals try (have := e.hj; bv_omega)
    sl_step Hc with Hk
    all_goals try (rfacts; done)
    sl_step Hc with Hppa
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    sl_step Hc with Hpb
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    sl_step Hc
    sl_step Hc with Hw0
    all_goals try (rfacts; rw [shl3']; done)
    all_goals try (rfacts; rw [shl3']; bv_omega)
    sl_step Hc
    rw [r9, slt_sext_ofNat (by omega) hpb]
    unfold P_REG
    rw [exec_storeStack hrs _ (by unfold SmallS; omega) _ _, hv]
    simp only [ite_true, Int.toNat_natCast, ssW, P_REG, true_and]
    sl_cases hb2
    · have hge : ¬ ((k : Int) < s.pb) := by simp at hb2; omega
      ihave HV := HVcl $$ %s.pb %hpb Hppk Hk Hppa Hw0 Hpb
      simp only [hge, if_false]
      ihave ⟨%ps, %pq, %b1, %w4, %hpq, Hps, Hb, Hpq, Hw, Hcl⟩ := ty_store (e.j) k t hks ht $$ HT
      sl_step Hc with Hps
      all_goals try (have := e.hj; bv_omega)
      sl_steps Hc
      sl_step Hc with Hb
      all_goals try (rfacts; done)
      sl_step Hc with Hpq
      all_goals try (have := e.hj; bv_omega)
      sl_steps Hc
      all_goals try (have := hc.sp; bv_omega)
      sl_step Hc with Hw
      all_goals try (rw [r9, shl2]; done)
      sl_steps Hc
      all_goals try (have := hc.sp; bv_omega)
      sl_regs z3 hz3
      rcarry hz3
      try rfacts
      rw [show (4294967295#32 : W) = BitVec.ofInt 32 (-1) from rfl]
      sl_step Hc
      rw [r1]
      iapply K $$ %z3 %⟨by rret, trivial⟩
      try rw [ext8_ofNat ht]
      ihave HT := Hcl $$ Hps Hb Hpq Hw
      iapply (gW_push 4 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
      sl_slots Hf : slots (y 2 - 32#64) 4
      iframe Hf
      iapply gW_close
      unfold gR jCore
      dsimp only
      iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
      isplitl [Hs]
      · iapply slots_mv (by bv_omega) $$ Hs
      ipureintro; tl_close
    · have hlt : ((k : Int) < s.pb) := by simp at hb2; omega
      sl_step Hc with Hpb
      all_goals try (have := e.hj; (try rfacts); bv_omega)
      rw [r9, ex32]
      ihave HV := HVcl $$ %k %(by omega) Hppk Hk Hppa Hw0 Hpb
      simp only [hlt, if_true]
      ihave ⟨%ps, %pq, %b1, %w4, %hpq, Hps, Hb, Hpq, Hw, Hcl⟩ := ty_store (e.j) k t hks ht $$ HT
      sl_step Hc with Hps
      all_goals try (have := e.hj; bv_omega)
      sl_steps Hc
      sl_step Hc with Hb
      all_goals try (rfacts; done)
      sl_step Hc with Hpq
      all_goals try (have := e.hj; bv_omega)
      sl_steps Hc
      all_goals try (have := hc.sp; bv_omega)
      sl_step Hc with Hw
      all_goals try (rw [r9, shl2]; done)
      sl_steps Hc
      all_goals try (have := hc.sp; bv_omega)
      sl_regs z3 hz3
      rcarry hz3
      try rfacts
      rw [show (4294967295#32 : W) = BitVec.ofInt 32 (-1) from rfl]
      sl_step Hc
      rw [r1]
      iapply K $$ %z3 %⟨by rret, trivial⟩
      try rw [ext8_ofNat ht]
      ihave HT := Hcl $$ Hps Hb Hpq Hw
      iapply (gW_push 4 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
      sl_slots Hf : slots (y 2 - 32#64) 4
      iframe Hf
      iapply gW_close
      unfold gR jCore
      dsimp only
      iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
      isplitl [Hs]
      · iapply slots_mv (by bv_omega) $$ Hs
      ipureintro; tl_close

end SafeJIT.Jit
