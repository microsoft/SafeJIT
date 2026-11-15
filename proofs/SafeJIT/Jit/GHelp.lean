import SafeJIT.Jit.GTac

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
  rw [← e.hfc]
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, HD, HB⟩
  rinit y
  have hj0 : e.j = y 10 := hc.r10.symm
  have hsp0 := hc.sp
  rw [hj0]
  sl_step Hc with HX
  all_goals try (have := e.hj; rw [hc.r10]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try (have := hc.sp; bv_omega)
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
  iapply hsd $$ [] [Hs Hos HS He HA HJC HF HX HM HD HB]
  · iframe Hc HR HΦ Hfi
  · iapply gW_close; unfold gR; rw [r2]
    iframe Hos HS He HA HJC HF HX HM HD HB
    iapply slots_mv (by bv_omega) $$ Hs
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT⟩, HF, HX, HM, HD, HB⟩
  rw [exec_SDX hrs (by decide) _ (by omega) (by omega)]
  dsimp only
  ihave ⟨%ps, %pq, %b0, %w4, %hpq, Hps, Hb, Hpq, Hw, Hcl⟩ := ty_store (e.j) k t hks ht $$ HT
  sl_steps Hc
  all_goals try (have := e.hj; bv_omega)
  sl_steps Hc
  all_goals try (have := e.hj; bv_omega)
  sl_steps Hc
  all_goals try (have := e.hj; bv_omega)
  sl_step Hc with Hb
  all_goals try (rfacts; done)
  sl_steps Hc
  all_goals try (have := e.hj; bv_omega)
  sl_step Hc with Hw
  all_goals try (rw [r9, shl2]; done)
  all_goals try bv_omega
  sl_steps Hc
  sl_regs z2 hz2
  rcarry hz2
  rfacts
  rw [ext8_ofNat ht, show (4294967295#32 : W) = BitVec.ofInt 32 (-1) from rfl]
  sl_step Hc
  rw [r1]
  iapply K $$ %z2 %⟨by rret, trivial⟩
  rw [exec_storeStack hrs _ _ (by omega) (by omega)]
  ihave HT := Hcl $$ Hps Hb Hpq Hw
  iapply (gW_push 4 (by omega) hn').2
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  isplitl [F0 F1 F2 F3]
  · iapply slots4_close (a := y 2); iframe F0
    isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
    isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
    iapply ptsN_mv (by bv_omega) $$ F3
  iapply gW_close
  unfold gR jCore
  dsimp only
  simp only [Int.toNat_natCast]
  rw [show (S1 : Nat) = 9 from rfl]
  iframe Hos HS He HA HJ HFl HGd HT HF HX HM HD HB
  iapply slots_mv (by bv_omega) $$ Hs

end SafeJIT.Jit
