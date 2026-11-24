import SafeJIT.RV.Jit.GSetElem

/-! `gen_ic_check`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem addiw_m1'' {n : Nat} (h : n < 2 ^ 31) (h1 : 1 ≤ n) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 n) + 18446744073709551615#64))) = BitVec.ofNat 32 (n - 1) := by
  have e : ∀ b : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 b + 18446744073709551615#64))) = b - 1 := by intro b; bv_decide
  rw [e]; apply BitVec.eq_of_toNat_eq; simp; omega

/-- The state after the first `k` words of `genIcCheck A0 A1`. -/
def icS (s : JS) (k : Nat) : JS := { s with buf := s.buf ++ icW.take k }

theorem icS_len (s : JS) {k : Nat} (hk : k ≤ 11) : (icS s k).buf.length = s.buf.length + k := by
  simp [icS, icW]; omega

theorem icS_put (s : JS) (k : Nat) (i : JIn) (hk : k < icW.length) :
    (exec (put icW[k]) i (icS s k)).2 = icS s (k + 1) := by
  rw [exec_put]; simp [icS, List.take_add_one]
variable [G : EngineGS] [GDeps]

-- `put(j, icW[k])` from state `icS s k`.
set_option hygiene false in
local macro "ic_put " k:num : tactic => `(tactic| (
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs zp hzp
  rcarry hzp
  have hpt := w_put (e := e) (Φ := Φ) (n := n - 6) (y := zp) (f := f) (s := icS s $k)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rw [icS_len s (by decide)]; omega)
  rw [show (zp 11).setWidth 32 = icW[$k] by rfacts; first | rfl | decide | bv_decide] at hpt
  unfold GSpec gP at hpt
  iapply hpt $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %yd %⟨hcl, -⟩ HW
  rcarry hcl
  have hput := icS_put s $k e.i (by decide)
  ihave HW := gW_congr rfl hput $$ HW
  clear hput))

set_option maxHeartbeats 32000000 in
/-- `gen_ic_check(j, A0, A1, ms)`: emit `genIcCheck A0 A1`, storing the three miss branches in
`ms[0..2]`; returns 3. -/
theorem w_icCheck {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS}
    (hn : 30 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = 10#64) (h12 : y 12 = 11#64)
    (h13 : (y 13).toNat % 4 = 0) (hl : s.buf.length + 12 < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e n (y 2) s -∗ word4 (y 13) -∗ word4 (y 13 + 4#64) -∗ word4 (y 13 + 8#64) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ y' 10 = 3#64⌝ -∗ gW e n (y 2) { s with buf := s.buf ++ icW } -∗
        ptsN (y 13) (.own 1) rwPerm 4 (BitVec.ofNat 32 (s.buf.length + 2)) -∗
        ptsN (y 13 + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (s.buf.length + 7)) -∗
        ptsN (y 13 + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (s.buf.length + 10)) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_ic_check#64, y, f⟩) {{ Φ }} := by
  unfold gP
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW ⟨%u0, M0⟩ ⟨%u1, M1⟩ ⟨%u2, M2⟩ K
  ihave ⟨Hf, HW⟩ := (gW_push 6 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (6 * 8) = 48#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ Hf
  ihave HW := gW_congr rfl (show s = icS s 0 by simp [icS]) $$ HW
  rinit y
  have hsp0 := hc.sp
  ic_put 0
  ic_put 1
  ic_put 2
  ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
  rw [icS_len s (by decide)]
  have hj := e.hj
  rw [← r8] at hj ⊢
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  ihave HW := HWk $$ Hlen
  rw [addiw_m1'' (n := s.buf.length + (2 + 1)) (by omega) (by omega),
    show s.buf.length + (2 + 1) - 1 = s.buf.length + 2 by omega]
  ic_put 3
  ic_put 4
  ic_put 5
  ic_put 6
  ic_put 7
  ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
  rw [icS_len s (by decide)]
  have hj := e.hj
  rw [← r8] at hj ⊢
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  ihave HW := HWk $$ Hlen
  rw [addiw_m1'' (n := s.buf.length + (7 + 1)) (by omega) (by omega),
    show s.buf.length + (7 + 1) - 1 = s.buf.length + 7 by omega]
  ic_put 8
  ic_put 9
  ic_put 10
  ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
  rw [icS_len s (by decide)]
  have hj := e.hj
  rw [← r8] at hj ⊢
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  ihave HW := HWk $$ Hlen
  rw [addiw_m1'' (n := s.buf.length + (10 + 1)) (by omega) (by omega),
    show s.buf.length + (10 + 1) - 1 = s.buf.length + 10 by omega]
  sl_regs zt hzt
  rcarry hzt
  sl_step Hc
  rw [r1]
  iapply K $$ %zt %⟨by rret, by rfacts⟩ [HW F0 F1 F2 F3 F4 F5] M0 M1 M2
  iapply (gW_push 6 (by omega) hn').2
  rw [show BitVec.ofNat 64 (6 * 8) = 48#64 from rfl]
  isplitl [F0 F1 F2 F3 F4 F5]
  · iapply slots6_close (a := y 2 - 48#64)
    iframe F0 F1 F2 F3 F4 F5
  · iapply gW_congr (by bv_omega) (by unfold icS; rfl) $$ HW

theorem gRo_ics {e : GEnv} : gRo e ⊢ ptsN (e.fp + 120#64) .discard rwPerm 8 e.fi.icsP := by
  unfold gRo fnRo; iintro ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Hp⟩, -⟩; iexact Hp

set_option maxHeartbeats 8000000 in
/-- `LI(j, rd, v)` for any 64-bit `v`. -/
theorem w_li64 {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {rd : Nat}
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

end SafeJIT.Jit
