import SafeJIT.Jit.GSmall

/-! # Type guards: `guard_int`, `guard_bool`, `guard_array`, `load_double` -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

/-- Read `stype[k]` from the generator state. -/
theorem gW_ty {e : GEnv} {n : Nat} {sp : Addr} {s : JS} (k : Nat) (hk : k < s.stype.length) :
    gW e n sp s ⊢ ∃ ps : Addr, ⌜s.stype.getD k 0 < 256⌝ ∗ ptsN (e.j + 320#64) (.own 1) rwPerm 8 ps ∗
      (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (s.stype.getD k 0)⟩ ∗
      (ptsN (e.j + 320#64) (.own 1) rwPerm 8 ps -∗
        (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (s.stype.getD k 0)⟩ -∗ gW e n sp s) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨%ps, %ht, Hps, Hk, Hcl⟩ := ty_read e.j k hk $$ HT
  iexists ps
  isplitr; · ipureintro; exact ht
  iframe Hps Hk
  iintro Hps Hk
  ihave HT := Hcl $$ Hps Hk
  iapply gW_close
  unfold gR jCore
  iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
  ipureintro; exact hTL

theorem slots6_close {a : Addr} {w0 w1 w2 w3 w4 w5 : BitVec 64} :
    ptsN a (.own 1) rwPerm 8 w0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 w1 ∗ ptsN (a + 8 + 8) (.own 1) rwPerm 8 w2 ∗
      ptsN (a + 8 + 8 + 8) (.own 1) rwPerm 8 w3 ∗ ptsN (a + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w4 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w5 ⊢ slots a 6 := by
  iintro ⟨F0, F1, F2, F3, F4, F5⟩
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iexact F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iexact F3
  iapply slots_succ.2; isplitl [F4]; · iexists _; iexact F4
  iapply slots_succ.2; isplitl [F5]; · iexists _; iexact F5
  simp only [slots]; iempintro

omit G in
theorem sextw_word {r : Nat} (hr : r < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 7#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 15#5) ||| 27#64))) =
      encI 0 r 0 r 0x1b := by
  unfold encI
  rw [ofNat32_of_lt hr, show BitVec.ofInt 12 0 = 0#12 from rfl]
  have : BitVec.ofNat 64 r < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 r = A at *
  bv_decide

omit G in
theorem srli48_word {r : Nat} (hr : r < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (50352787#64 ||| BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 15#5)))) =
      encI 48 r 5 T0 0x13 := by
  unfold encI T0
  rw [ofNat32_of_lt hr, show BitVec.ofInt 12 48 = 48#12 from rfl]
  have : BitVec.ofNat 64 r < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 r = A at *
  bv_decide

omit G in
theorem exec_gIntChk (r k : Nat) (i : JIn) (s : JS) :
    (exec (gIntChk r (k : Int)) i s).2 =
      refineRes k 1 (deoptRes 1 5 20 { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] }) := by
  simp only [gIntChk, exec_bind, SRLI, exec_put]
  rw [exec_refine', exec_deoptIf']; rfl

omit G in
theorem refine_deopt_len (k t f3 a b : Nat) (s : JS) :
    (refineRes k t (deoptRes f3 a b s)).buf.length ≤ s.buf.length + 1 := by
  unfold refineRes deoptRes; split <;> simp

set_option maxHeartbeats 16000000 in
theorem w_guardInt {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {r k : Nat}
    (hn : 34 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 r)
    (h12 : y 12 = BitVec.ofNat 64 k) (hr : r < 32) (hk : k < s.stype.length)
    (hl : s.buf.length + 3 < 2 ^ 28) :
    ⊢ GSpec e Φ n &guard_int#64 y f s (guardInt r (k : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  ihave ⟨Hf, HW⟩ := (gW_push 6 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ Hf
  ihave ⟨%ps, %ht, Hps, Hk, HWk⟩ := gW_ty k hk $$ HW
  have hj := e.hj
  rw [← hc.r10] at hj ⊢
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with Hk
  all_goals try (rw [h12]; done)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  have ht1 : s.stype.getD k 0 = AT_INT ↔ BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD k 0)) = 1#64 := by
    constructor
    · intro e; rw [e]; rfl
    · intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; simp only [AT_INT]; omega
  have r0 : y 0 = 0 := hc.r0
  sl_cases hne
  · rw [r0, show (0 : BitVec 64) + 1#64 = 1#64 from rfl, ← ht1] at hne
    ihave HW := HWk $$ Hps Hk
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z hz
    rcarry hz
    have hret : Clobbers y z callerSaved := by rret
    have hw : (z 11).setWidth 32 = encI 0 r 0 r 0x1b := by rw [h11]; exact sextw_word hr
    rw [show exec (guardInt r (k : Int)) e.i s = exec (put ((z 11).setWidth 32)) e.i s by
      rw [hw, guardInt_eq, if_pos (by simpa using hne)]; rfl]
    iapply gspec_tail hret r1 (by rfacts; bv_omega)
      (w_put (e := e) (Φ := Φ) (n := n) (f := f) (s := s) (by omega) hn' hc (by omega)) $$ [] [HW F0 F1 F2 F3 F4 F5] K
    · unfold gP; iframe Hc HR HΦ Hfi
    · iapply (gW_push 6 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
      iframe HW
      iapply slots6_close; iframe F0 F1 F2 F3 F4 F5
  · have hne' : s.stype.getD k 0 ≠ AT_INT := fun h => hne (by rw [r0]; exact ht1.1 h)
    ihave HW := HWk $$ Hps Hk
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z hz
    rcarry hz
    have hw : (z 11).setWidth 32 = encI 48 r 5 T0 0x13 := by rw [h11]; exact srli48_word hr
    have hp := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z) (f := f) (s := s) (by omega) (by omega) hc
      (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    rw [exec_put, hw]
    rcarry hcl
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hp2 := w_deopt (e := e) (Φ := Φ) (n := n - 6) (y := z2) (f := f)
      (s := { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] }) (f3 := 1) (rs1 := 5) (rs2 := 20)
      (by omega) (by omega) hc2 r11 r12 r13 (by omega) (by omega) (by omega) (by simp; omega)
    unfold GSpec gP at hp2
    iapply hp2 $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]) rfl $$ HW
    iintro %y2 %⟨hcl2, -⟩ HW
    rw [exec_deoptIf']
    rcarry hcl2
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z3 hz3
    rcarry hz3
    have hc3 : GC e z3 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hk3 : k < (deoptRes 1 5 20 { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] }).stype.length := by
      unfold deoptRes; split <;> exact hk
    have hp3 := w_refine (e := e) (Φ := Φ) (n := n - 6) (y := z3) (f := f)
      (s := deoptRes 1 5 20 { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] }) (k := k) (t := 1)
      (by omega) hc3 r11 r12 hk3 (by omega)
    unfold GSpec gP at hp3
    iapply hp3 $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]) rfl $$ HW
    iintro %y3 %⟨hcl3, -⟩ HW
    rw [exec_refine']
    rcarry hcl3
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z4 hz4
    rcarry hz4
    have hret : Clobbers y z4 callerSaved := by rret
    have hc4 : GC e z4 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hw4 : (z4 11).setWidth 32 = encI 0 r 0 r 0x1b := by rw [r11]; exact sextw_word hr
    have hl4 := refine_deopt_len k 1 1 5 20 { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] }
    simp only [List.length_append, List.length_singleton] at hl4
    rw [show exec (guardInt r (k : Int)) e.i s = exec (put ((z4 11).setWidth 32)) e.i
        (refineRes k 1 (deoptRes 1 5 20 { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] })) by
      rw [hw4, guardInt_eq, if_neg (by simpa using hne'), exec_gIntChk]; rfl]
    ihave HW := gW_congr (sp' := y 2 - 48#64) (by bv_omega) rfl $$ HW
    iapply gspec_tail hret r1 (by rfacts; bv_omega)
      (w_put (e := e) (Φ := Φ) (n := n) (f := f) (by omega) hn' hc4 (by omega)) $$ [] [HW F0 F1 F2 F3 F4 F5] K
    · unfold gP; iframe Hc HR HΦ Hfi
    · iapply (gW_push 6 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
      iframe HW
      iapply slots6_close; iframe F0 F1 F2 F3 F4 F5

omit G in
theorem xor_word {r : Nat} (hr : r < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 15#5) ||| 19940019#64))) =
      encR 0 S3 r 4 T0 0x33 := by
  unfold encR S3 T0
  rw [ofNat32_of_lt hr]
  have : BitVec.ofNat 64 r < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 r = A at *
  bv_decide

omit G in
theorem exec_guardBool_r (r k : Nat) (i : JIn) (s : JS) (h : s.stype.getD k 0 ≠ AT_BOOL) :
    exec (guardBool r k) i s = exec (refine k 3) i
      (deoptRes 0 5 0 { s with buf := s.buf ++ [encR 0 S3 r 4 T0 0x33] ++ [encI 2 T0 3 T0 0x13] }) := by
  rw [guardBool_eq (by simpa using h)]
  simp only [exec_bind, XOR, SLTIU, exec_put]
  rw [← exec_deoptIf']; rfl

set_option maxHeartbeats 16000000 in
theorem w_guardBool {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {r k : Nat}
    (hn : 32 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 r)
    (h12 : y 12 = BitVec.ofNat 64 k) (hr : r < 32) (hk : k < s.stype.length)
    (hl : s.buf.length + 3 < 2 ^ 28) :
    ⊢ GSpec e Φ n &guard_bool#64 y f s (guardBool r (k : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  ihave ⟨%ps, %ht, Hps, Hk, HWk⟩ := gW_ty k hk $$ HW
  have hj := e.hj
  rw [← hc.r10] at hj ⊢
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with Hk
  all_goals try (rw [h12]; done)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  have ht1 : s.stype.getD k 0 = AT_BOOL ↔ BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD k 0)) = 3#64 := by
    constructor
    · intro e; rw [e]; rfl
    · intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; simp only [AT_BOOL]; omega
  have r0 : y 0 = 0 := hc.r0
  sl_cases hne
  · rw [r0, show (0 : BitVec 64) + 3#64 = 3#64 from rfl, ← ht1] at hne
    ihave HW := HWk $$ Hps Hk
    sl_regs z hz
    have r1' : z 1 = y 1 := by rw [← hz]; rfl
    rcarry hz
    sl_step Hc
    rw [r1']
    iapply K $$ %z %⟨by rret, trivial⟩
    rw [exec_guardBool_triv (by simpa using hne)]
    iexact HW
  · have hne' : s.stype.getD k 0 ≠ AT_BOOL := fun h => hne (by rw [r0]; exact ht1.1 h)
    ihave HW := HWk $$ Hps Hk
    ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
    ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z hz
    rcarry hz
    have hw : (z 11).setWidth 32 = encR 0 S3 r 4 T0 0x33 := by rw [h11]; exact xor_word hr
    have hp := w_put (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (by omega) (by omega) hc
      (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    rw [exec_put, hw]
    rcarry hcl
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hw2 : (z2 11).setWidth 32 = encI 2 T0 3 T0 0x13 := by rw [r11]; decide
    have hp2 := w_put (e := e) (Φ := Φ) (n := n - 4) (y := z2) (f := f)
      (s := { s with buf := s.buf ++ [encR 0 S3 r 4 T0 0x33] }) (by omega) (by omega) hc2 (by simp; omega)
    unfold GSpec gP at hp2
    iapply hp2 $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]) rfl $$ HW
    iintro %y2 %⟨hcl2, -⟩ HW
    rw [exec_put, hw2]
    rcarry hcl2
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z3 hz3
    rcarry hz3
    have hc3 : GC e z3 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hp3 := w_deopt (e := e) (Φ := Φ) (n := n - 4) (y := z3) (f := f)
      (s := { s with buf := s.buf ++ [encR 0 S3 r 4 T0 0x33] ++ [encI 2 T0 3 T0 0x13] })
      (f3 := 0) (rs1 := 5) (rs2 := 0)
      (by omega) (by omega) hc3 r11 r12 r13 (by omega) (by omega) (by omega) (by simp; omega)
    unfold GSpec gP at hp3
    iapply hp3 $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]) rfl $$ HW
    iintro %y3 %⟨hcl3, -⟩ HW
    rw [exec_deoptIf']
    rcarry hcl3
    sl_steps Hc
    all_goals try bv_omega
    sl_regs z4 hz4
    rcarry hz4
    have hret : Clobbers y z4 callerSaved := by rret
    have hc4 : GC e z4 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hk4 : k < (deoptRes 0 5 0
        { s with buf := s.buf ++ [encR 0 S3 r 4 T0 0x33] ++ [encI 2 T0 3 T0 0x13] }).stype.length := by
      unfold deoptRes; split <;> exact hk
    rw [exec_guardBool_r r k e.i s hne']
    ihave HW := gW_congr (sp' := y 2 - 32#64) (by bv_omega) rfl $$ HW
    sl_step Hc
    iapply gspec_tail hret r1 (by rfacts; bv_omega)
      (w_refine (e := e) (Φ := Φ) (n := n) (f := f) hn' hc4 r11 r12 hk4 (by omega)) $$ [] [HW F0 F1 F2 F3] K
    · unfold gP; iframe Hc HR HΦ Hfi
    · iapply (gW_push 4 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
      iframe HW
      iapply slots4_close (a := y 2); iframe F0
      isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
      isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
      iapply ptsN_mv (by bv_omega) $$ F3

omit G in
@[simp] theorem deoptRes_stype (f3 a b : Nat) (s : JS) : (deoptRes f3 a b s).stype = s.stype := by
  unfold deoptRes; split <;> rfl

omit G in
theorem deoptRes_buf_len (f3 a b : Nat) (s : JS) :
    (deoptRes f3 a b s).buf.length ≤ s.buf.length + 1 := by
  unfold deoptRes; split <;> simp

omit G in
theorem exec_guardArray_pos (r k : Nat) (i : JIn) (s : JS) (h : s.stype.getD k 0 = AT_ARRAY) :
    exec (guardArray r k) i s = ((), { s with buf := s.buf ++ [encI 16 r 1 r 0x13] ++ [encI 16 r 5 r 0x13] }) := by
  simp only [List.getD_eq_getElem?_getD] at h
  simp [guardArray, exec_bind, exec_get, stypeAt, h, SLLI, SRLI, exec_put]

def gaS1 (r : Nat) (s : JS) : JS :=
  let s1 := deoptRes 1 5 6 { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] ++ [encI 3 20 0 6 0x13] }
  { s1 with buf := s1.buf ++ [encI 16 r 1 r 0x13] ++ [encI 16 r 5 r 0x13] }

omit G in
theorem exec_guardArray_neg (r k : Nat) (i : JIn) (s : JS) (h : s.stype.getD k 0 ≠ AT_ARRAY) :
    exec (guardArray r k) i s = exec (refine k 4) i
      (deoptRes 1 5 6 { gaS1 r s with buf := (gaS1 r s).buf ++ [encI 0 r 6 T0 0x03] ++ [encI 1 0 0 6 0x13] }) := by
  simp only [List.getD_eq_getElem?_getD] at h
  simp only [guardArray, exec_bind, exec_get, stypeAt, exec_pure, Int.toNat_natCast, if_pos h, SRLI, ADDI, SLLI, LWU,
    exec_put, List.getD_eq_getElem?_getD]
  rw [exec_deoptIf', if_pos (by rw [deoptRes_stype]; exact h)]
  simp only [exec_bind, exec_put]
  rw [exec_deoptIf']
  rfl

abbrev rr7 (r : Nat) : BitVec 64 :=
  BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 7#5) |||
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 15#5)))

omit G in
theorem ga_words {r : Nat} (hr : r < 32) :
    BitVec.setWidth 32 (rr7 r ||| 16781331#64) = encI 16 r 1 r 0x13 ∧
    BitVec.setWidth 32 (rr7 r ||| 16797715#64) = encI 16 r 5 r 0x13 := by
  unfold rr7 encI
  rw [ofNat32_of_lt hr, show BitVec.ofInt 12 16 = 16#12 from rfl]
  have : BitVec.ofNat 64 r < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 r = A at *
  constructor <;> bv_decide

omit G in
theorem lwu_word {r : Nat} (hr : r < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (25219#64 ||| BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 15#5)))) =
      encI 0 r 6 T0 0x03 := by
  unfold encI T0
  rw [ofNat32_of_lt hr, show BitVec.ofInt 12 0 = 0#12 from rfl]
  have : BitVec.ofNat 64 r < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 r = A at *
  bv_decide

set_option maxHeartbeats 32000000 in
theorem w_guardArray {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {r k : Nat}
    (hn : 34 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 r)
    (h12 : y 12 = BitVec.ofNat 64 k) (hr : r < 32) (hk : k < s.stype.length)
    (hl : s.buf.length + 8 < 2 ^ 28) :
    ⊢ GSpec e Φ n &guard_array#64 y f s (guardArray r (k : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  ihave ⟨Hf, HW⟩ := (gW_push 6 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ Hf
  ihave ⟨%ps, %ht, Hps, Hk, HWk⟩ := gW_ty k hk $$ HW
  have hj := e.hj
  rw [← hc.r10] at hj ⊢
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with Hk
  all_goals try (rw [h12]; done)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  have ht1 : ∀ v : Nat, v < 256 → (v = AT_ARRAY ↔ BitVec.setWidth 64 (BitVec.ofNat 8 v) = 4#64) := by
    intro v hv; constructor
    · intro e; rw [e]; rfl
    · intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; simp only [AT_ARRAY]; omega
  have r0 : y 0 = 0 := hc.r0
  sl_cases hne
  · rw [r0, show (0 : BitVec 64) + 4#64 = 4#64 from rfl, ← ht1 _ ht] at hne
    ihave HW := HWk $$ Hps Hk
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z hz
    rcarry hz
    have hw : (z 11).setWidth 32 = encI 16 r 1 r 0x13 := by rw [h11]; exact (ga_words hr).1
    have hp := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z) (f := f) (s := s) (by omega) (by omega) hc
      (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    rw [exec_put, hw]
    rcarry hcl
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hw2 : (z2 11).setWidth 32 = encI 16 r 5 r 0x13 := by rw [r11]; exact (ga_words hr).2
    have hp2 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z2) (f := f)
      (s := { s with buf := s.buf ++ [encI 16 r 1 r 0x13] }) (by omega) (by omega) hc2 (by simp; omega)
    unfold GSpec gP at hp2
    iapply hp2 $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]) rfl $$ HW
    iintro %y2 %⟨hcl2, -⟩ HW
    rw [exec_put, hw2]
    rcarry hcl2
    ihave ⟨%ps2, %ht2, Hps, Hk, HWk⟩ := gW_ty k (by simpa using hk) $$ HW
    have hj := e.hj
    rw [← r9] at hj ⊢
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc with Hk
    all_goals try (rw [r18]; done)
    sl_step Hc
    sl_cases hne2
    · exfalso; apply hne2; simp only at ht2 ⊢; rw [← ht1 _ ht2]; exact hne
    · ihave HW := HWk $$ Hps Hk
      sl_steps Hc
      all_goals try bv_omega
      sl_regs z3 hz3
      rcarry hz3
      sl_step Hc
      rw [r1]
      iapply K $$ %z3 %⟨by rret, trivial⟩
      rw [exec_guardArray_pos r k e.i s hne]
      iapply (gW_push 6 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
      isplitl [F0 F1 F2 F3 F4 F5]
      · iapply slots6_close; iframe F0 F1 F2 F3 F4 F5
      · iapply gW_congr (by bv_omega) rfl $$ HW
  · have hne' : s.stype.getD k 0 ≠ AT_ARRAY := fun h => hne (by rw [r0]; exact (ht1 _ ht).1 h)
    ihave HW := HWk $$ Hps Hk
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z hz
    rcarry hz
    have hd3 := deoptRes_buf_len 1 5 6 { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] ++ [encI 3 20 0 6 0x13] }
    simp only [List.length_append, List.length_singleton] at hd3
    have hga : (gaS1 r s).buf.length ≤ s.buf.length + 5 := by
      simp only [gaS1, List.length_append, List.length_singleton]; omega
    have hgs : (gaS1 r s).stype = s.stype := by simp [gaS1]
    have hw1 : (z 11).setWidth 32 = encI 48 r 5 T0 0x13 := by rw [h11]; exact srli48_word hr
    have hp1 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z) (f := f) (s := s) (by omega) (by omega) hc
      (by omega)
    unfold GSpec gP at hp1
    iapply hp1 $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
    iintro %y1 %⟨hcl1, -⟩ HW
    rw [exec_put, hw1]
    rcarry hcl1
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hw2 : (z2 11).setWidth 32 = encI 3 20 0 6 0x13 := by rw [r11]; decide
    have hp2 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z2) (f := f)
      (s := { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] }) (by omega) (by omega) hc2 (by simp; omega)
    unfold GSpec gP at hp2
    iapply hp2 $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]) rfl $$ HW
    iintro %y2 %⟨hcl2, -⟩ HW
    rw [exec_put, hw2]
    rcarry hcl2
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z3 hz3
    rcarry hz3
    have hc3 : GC e z3 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hp3 := w_deopt (e := e) (Φ := Φ) (n := n - 6) (y := z3) (f := f)
      (s := { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] ++ [encI 3 20 0 6 0x13] }) (f3 := 1) (rs1 := 5) (rs2 := 6)
      (by omega) (by omega) hc3 r11 r12 r13 (by omega) (by omega) (by omega) (by simp; omega)
    unfold GSpec gP at hp3
    iapply hp3 $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]) rfl $$ HW
    iintro %y3 %⟨hcl3, -⟩ HW
    rw [exec_deoptIf']
    rcarry hcl3
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z4 hz4
    rcarry hz4
    have hc4 : GC e z4 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hw4 : (z4 11).setWidth 32 = encI 16 r 1 r 0x13 := by rw [r11]; exact (ga_words hr).1
    have hp4 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z4) (f := f)
      (s := deoptRes 1 5 6 { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] ++ [encI 3 20 0 6 0x13] }) (by omega) (by omega) hc4 (by omega)
    unfold GSpec gP at hp4
    iapply hp4 $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]) rfl $$ HW
    iintro %y4 %⟨hcl4, -⟩ HW
    rw [exec_put, hw4]
    rcarry hcl4
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z5 hz5
    rcarry hz5
    have hc5 : GC e z5 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hw5 : (z5 11).setWidth 32 = encI 16 r 5 r 0x13 := by rw [r11]; exact (ga_words hr).2
    have hp5 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z5) (f := f)
      (s := { deoptRes 1 5 6 { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] ++ [encI 3 20 0 6 0x13] } with buf := (deoptRes 1 5 6 { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] ++ [encI 3 20 0 6 0x13] }).buf ++ [encI 16 r 1 r 0x13] }) (by omega) (by omega) hc5 (by simp only [List.length_append, List.length_singleton]; omega)
    unfold GSpec gP at hp5
    iapply hp5 $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]) rfl $$ HW
    iintro %y5 %⟨hcl5, -⟩ HW
    rw [exec_put, hw5]
    rcarry hcl5
    ihave HW := gW_congr (s := { deoptRes 1 5 6 { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] ++ [encI 3 20 0 6 0x13] } with buf := (deoptRes 1 5 6 { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] ++ [encI 3 20 0 6 0x13] }).buf ++ [encI 16 r 1 r 0x13] ++ [encI 16 r 5 r 0x13] })
      (s' := gaS1 r s) rfl rfl $$ HW
    ihave ⟨%ps2, %ht2, Hps, Hk, HWk⟩ := gW_ty (s := gaS1 r s) k (by rw [hgs]; exact hk) $$ HW
    have hj := e.hj
    rw [← r9] at hj ⊢
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc with Hk
    all_goals try (rw [r18]; done)
    sl_step Hc
    sl_cases hne2
    · ihave HW := HWk $$ Hps Hk
      sl_steps Hc
      all_goals try bv_omega
      sl_step Hc
      sl_regs z6 hz6
      rcarry hz6
      have hc6 : GC e z6 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hw6 : (z6 11).setWidth 32 = encI 0 r 6 T0 0x03 := by rw [r11]; exact lwu_word hr
      have hp6 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z6) (f := f)
        (s := gaS1 r s) (by omega) (by omega) hc6 (by omega)
      unfold GSpec gP at hp6
      iapply hp6 $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rw [r2]) rfl $$ HW
      iintro %y6 %⟨hcl6, -⟩ HW
      rw [exec_put, hw6]
      rcarry hcl6
      sl_steps Hc
      all_goals try bv_omega
      sl_step Hc
      sl_regs z7 hz7
      rcarry hz7
      have hc7 : GC e z7 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hw7 : (z7 11).setWidth 32 = encI 1 0 0 6 0x13 := by rw [r11]; decide
      have hp7 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z7) (f := f)
        (s := { gaS1 r s with buf := (gaS1 r s).buf ++ [encI 0 r 6 T0 0x03] }) (by omega) (by omega) hc7 (by simp; omega)
      unfold GSpec gP at hp7
      iapply hp7 $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rw [r2]) rfl $$ HW
      iintro %y7 %⟨hcl7, -⟩ HW
      rw [exec_put, hw7]
      rcarry hcl7
      sl_steps Hc
      all_goals try bv_omega
      sl_step Hc
      sl_regs z8 hz8
      rcarry hz8
      have hc8 : GC e z8 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hp8 := w_deopt (e := e) (Φ := Φ) (n := n - 6) (y := z8) (f := f)
        (s := { gaS1 r s with buf := (gaS1 r s).buf ++ [encI 0 r 6 T0 0x03] ++ [encI 1 0 0 6 0x13] }) (f3 := 1) (rs1 := 5) (rs2 := 6)
        (by omega) (by omega) hc8 r11 r12 r13 (by omega) (by omega) (by omega) (by simp only [List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hp8
      iapply hp8 $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rw [r2]) rfl $$ HW
      iintro %y8 %⟨hcl8, -⟩ HW
      rw [exec_deoptIf']
      rcarry hcl8
      sl_steps Hc
      all_goals try bv_omega
      sl_regs z9 hz9
      rcarry hz9
      have hret : Clobbers y z9 callerSaved := by rret
      have hc9 : GC e z9 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hk9 : k < (deoptRes 1 5 6 { gaS1 r s with buf := (gaS1 r s).buf ++ [encI 0 r 6 T0 0x03] ++ [encI 1 0 0 6 0x13] }).stype.length := by
        rw [deoptRes_stype]; simp only [gaS1, deoptRes_stype]; exact hk
      rw [exec_guardArray_neg r k e.i s hne']
      ihave HW := gW_congr (sp' := y 2 - 48#64) (by bv_omega) rfl $$ HW
      sl_step Hc
      iapply gspec_tail hret r1 (by rfacts; bv_omega)
        (w_refine (e := e) (Φ := Φ) (n := n) (f := f) hn' hc9 r11 r12 hk9 (by omega)) $$ [] [HW F0 F1 F2 F3 F4 F5] K
      · unfold gP; iframe Hc HR HΦ Hfi
      · iapply (gW_push 6 (by omega) hn').2
        rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
        iframe HW
        iapply slots6_close; iframe F0 F1 F2 F3 F4 F5
    · exfalso; rw [hgs] at hne2 ht2; exact hne' ((ht1 _ ht2).2 (Classical.not_not.1 hne2))

omit G in
theorem ty_eq_iff {v c : Nat} (hv : v < 256) (hc : c < 256) :
    v = c ↔ BitVec.setWidth 64 (BitVec.ofNat 8 v) = BitVec.ofNat 64 c := by
  constructor
  · intro e; subst e; apply BitVec.eq_of_toNat_eq; simp; omega
  · intro e; have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega

omit G in
theorem ld_words {fr : Nat} (hfr : fr < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (18446744073474867283#64 ||| BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 fr) <<< 7#5)))) =
      encR 0x79 0 T1 0 fr 0x53 ∧
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (18446744072937996371#64 ||| BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 fr) <<< 7#5)))) =
      encR 0x69 0 T1 0 fr 0x53 := by
  unfold encR T1
  rw [ofNat32_of_lt hfr]
  have : BitVec.ofNat 64 fr < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 fr = A at *
  constructor <;> bv_decide

/-- States of the general path of `loadDouble`. -/
def ldS5 (fr : Nat) (s1 : JS) : JS :=
  { s1 with buf := s1.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++ [encI 0 T1 0 T1 0x1b] ++
      [encR 0x69 0 T1 0 fr 0x53] ++ [encJ 0 ZERO] }

def ldS8 (fr : Nat) (i : JIn) (s1 : JS) : JS :=
  let s7 := deoptRes 7 5 20 (exec (patchTo (s1.buf.length + 1) (s1.buf.length + 5)) i (ldS5 fr s1)).2
  { s7 with buf := s7.buf ++ [encR 0x79 0 T1 0 fr 0x53] }

omit G in
theorem exec_ldRest_gen (fr t : Nat) (i : JIn) (s1 : JS) (hA : t ≠ AT_INT) (hB : t ≠ AT_DOUBLE) :
    exec (ldRest fr t) i s1 = exec (patchTo (s1.buf.length + 4) (ldS8 fr i s1).buf.length) i (ldS8 fr i s1) := by
  unfold ldRest
  rw [if_neg hA, if_neg hB]
  simp only [exec_bind, SRLI, branchFwd, jumpFwd, SEXT_W, ADDIW, FCVT_D_W, FMV_D_X, exec_put, len, exec_get,
    exec_pure, exec_patchHere, List.length_append, List.length_singleton]
  rw [exec_deoptIf', show s1.buf.length + 1 + 1 - 1 = s1.buf.length + 1 by omega,
    show s1.buf.length + 1 + 1 + 1 + 1 + 1 - 1 = s1.buf.length + 4 by omega,
    show s1.buf.length + 1 + 1 + 1 + 1 + 1 = s1.buf.length + 5 by omega]
  unfold ldS8 ldS5
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_singleton,
    show BGEU = 7 from rfl, show T0 = 5 from rfl, show S4 = 20 from rfl]

omit G in
theorem ldx_len' (rd b : Nat) (off : Int) (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) :
    (ldxCode rd b off).length ≤ 4 := by
  have := liCode_short T6 off h1 h2
  unfold ldxCode; split <;> simp <;> omega

omit G in
theorem deoptRes_buf_len_ge (f3 a b : Nat) (s : JS) :
    s.buf.length ≤ (deoptRes f3 a b s).buf.length := by
  unfold deoptRes; split <;> simp

set_option maxHeartbeats 32000000 in
theorem w_loadDouble {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {fr k : Nat}
    (hn : 46 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 fr)
    (h12 : y 12 = BitVec.ofNat 64 k) (hfr : fr < 32) (hk : k < s.stype.length)
    (hkl : e.i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 16 < 2 ^ 28) :
    ⊢ GSpec e Φ n &load_double#64 y f s (loadDouble fr (k : Int)) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  rw [exec_loadDouble fr k e.i s (by omega)]
  ihave ⟨Hf, HW⟩ := (gW_push 6 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 6) (y := z) (f := f) (s := s) (rd := T1) (k := k)
    (by omega) (by omega) hc h11 h12 (by decide) hkl (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rw [loadStack_exec, exec_LDX (show T1 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega)]
  have hlx := ldx_len' T1 S1 (((e.i.fc.nlocals : Int) + k) * 8) (by omega) (by omega)
  generalize hs1 : ({ s with buf := s.buf ++ ldxCode T1 S1 (((e.i.fc.nlocals : Int) + k) * 8) } : JS) = s1
  have hst : s1.stype = s.stype := by rw [← hs1]
  have hl1 : s1.buf.length ≤ s.buf.length + 4 := by rw [← hs1]; simp; omega
  rcarry hcl
  have hs3 : y1 19 = y 19 ∧ True := ⟨hclT 19 (by decide), trivial⟩
  ihave ⟨%ps, %ht, Hps, Hk, HWk⟩ := gW_ty (s := s1) k (by rw [hst]; exact hk) $$ HW
  have hj := e.hj
  rw [← r8] at hj ⊢
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc with Hk
  all_goals try (rw [r9]; done)
  sl_step Hc
  rw [hst] at ht ⊢
  sl_cases hA
  · rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 AT_INT from rfl, ← ty_eq_iff ht (by decide)] at hA
    ihave HW := HWk $$ Hps Hk
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hw2 : (z2 11).setWidth 32 = encI 0 T1 0 T1 0x1b := by rw [r11]; decide
    have hp2 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z2) (f := f) (s := s1) (by omega) (by omega) hc2
      (by omega)
    unfold GSpec gP at hp2
    iapply hp2 $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rw [r2]) rfl $$ HW
    iintro %y2 %⟨hcl2, -⟩ HW
    rw [exec_put, hw2]
    rcarry hcl2
    sl_steps Hc
    all_goals try bv_omega
    sl_regs z3 hz3
    rcarry hz3
    have hret : Clobbers y z3 callerSaved := by rret
    have hc3 : GC e z3 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hw3 : (z3 11).setWidth 32 = encR 0x69 0 T1 0 fr 0x53 := by rw [r11]; exact (ld_words hfr).2
    rw [show exec (ldRest fr (s.stype.getD k 0)) e.i s1 =
        exec (put ((z3 11).setWidth 32)) e.i { s1 with buf := s1.buf ++ [encI 0 T1 0 T1 0x1b] } by
      rw [hw3]; unfold ldRest; rw [if_pos hA]; simp [SEXT_W, ADDIW, FCVT_D_W, exec_bind]]
    ihave HW := gW_congr (sp' := y 2 - 48#64) (by bv_omega) rfl $$ HW
    sl_step Hc
    iapply gspec_tail hret r1 (by rfacts; bv_omega)
      (w_put (e := e) (Φ := Φ) (n := n) (f := f) (by omega) hn' hc3 (by simp; omega)) $$ [] [HW F0 F1 F2 F3 F4 F5] K
    · unfold gP; iframe Hc HR HΦ Hfi
    · iapply (gW_push 6 (by omega) hn').2
      rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
      iframe HW
      iapply slots6_close; iframe F0 F1 F2 F3 F4 F5
  · have hA' : s.stype.getD k 0 ≠ AT_INT := fun h => hA ((ty_eq_iff ht (by decide)).1 h)
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_cases hB
    · rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 AT_DOUBLE from rfl, ← ty_eq_iff ht (by decide)] at hB
      ihave HW := HWk $$ Hps Hk
      sl_steps Hc
      all_goals try bv_omega
      sl_regs z2 hz2
      rcarry hz2
      have hret : Clobbers y z2 callerSaved := by rret
      have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hw2 : (z2 11).setWidth 32 = encR 0x79 0 T1 0 fr 0x53 := by rw [r11]; exact (ld_words hfr).1
      rw [show exec (ldRest fr (s.stype.getD k 0)) e.i s1 = exec (put ((z2 11).setWidth 32)) e.i s1 by
        rw [hw2]; unfold ldRest; rw [if_neg hA', if_pos hB]; simp [FMV_D_X]]
      ihave HW := gW_congr (sp' := y 2 - 48#64) (by bv_omega) rfl $$ HW
      sl_step Hc
      iapply gspec_tail hret r1 (by rfacts; bv_omega)
        (w_put (e := e) (Φ := Φ) (n := n) (f := f) (by omega) hn' hc2 (by omega)) $$ [] [HW F0 F1 F2 F3 F4 F5] K
      · unfold gP; iframe Hc HR HΦ Hfi
      · iapply (gW_push 6 (by omega) hn').2
        rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
        iframe HW
        iapply slots6_close; iframe F0 F1 F2 F3 F4 F5
    · have hB' : s.stype.getD k 0 ≠ AT_DOUBLE := fun h => hB ((ty_eq_iff ht (by decide)).1 h)
      ihave HW := HWk $$ Hps Hk
      sl_steps Hc
      all_goals try bv_omega
      sl_step Hc
      sl_regs z2 hz2
      rcarry hz2
      rw [exec_ldRest_gen fr _ e.i s1 hA' hB']
      have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hp1 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z2) (f := f) (s := s1) (by omega) (by omega) hc2
        (by omega)
      unfold GSpec gP at hp1
      iapply hp1 $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rw [r2]) rfl $$ HW
      iintro %y1 %⟨hcl1, -⟩ HW
      rw [exec_put, show (z2 11).setWidth 32 = encI 48 T1 5 T0 0x13 by rw [r11]; decide]
      rcarry hcl1
      sl_steps Hc
      all_goals try bv_omega
      sl_step Hc
      sl_regs z3 hz3
      rcarry hz3
      have hc3 : GC e z3 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hp2 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z3) (f := f)
        (s := { s1 with buf := s1.buf ++ [encI 48 T1 5 T0 0x13] }) (by omega) (by omega) hc3
        (by simp only [List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hp2
      iapply hp2 $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rw [r2]) rfl $$ HW
      iintro %y2 %⟨hcl2, -⟩ HW
      rw [exec_put, show (z3 11).setWidth 32 = encB 0 S4 T0 BNE by rw [r11]; decide]
      rcarry hcl2
      ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
      have hj := e.hj
      rw [← r8] at hj ⊢
      sl_steps Hc
      all_goals try bv_omega
      sl_step Hc
      sl_regs z4 hz4
      rcarry hz4
      ihave HW := HWk $$ Hlen
      have r19' : z4 19 = BitVec.ofNat 64 (s1.buf.length + 2) := by
        rw [r19]; simp only [List.length_append, List.length_singleton]; exact sext_ofNat (by omega)
      clear r19
      have hc4 : GC e z4 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hp4 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z4) (f := f)
        (s := { s1 with buf := s1.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] }) (by omega) (by omega) hc4
        (by simp only [List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hp4
      iapply hp4 $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rw [r2]) rfl $$ HW
      iintro %q4 %⟨hcq4, -⟩ HW
      rw [exec_put, show (z4 11).setWidth 32 = encI 0 T1 0 T1 0x1b by rw [r11]; decide]
      rcarry hcq4
      sl_steps Hc
      all_goals try bv_omega
      sl_step Hc
      sl_regs z5 hz5
      rcarry hz5
      have hc5 : GC e z5 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hp5 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z5) (f := f)
        (s := { s1 with buf := s1.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++ [encI 0 T1 0 T1 0x1b] }) (by omega) (by omega) hc5
        (by simp only [List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hp5
      iapply hp5 $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rw [r2]) rfl $$ HW
      iintro %q5 %⟨hcq5, -⟩ HW
      rw [exec_put, show (z5 11).setWidth 32 = encR 0x69 0 T1 0 fr 0x53 by rw [r11]; exact (ld_words hfr).2]
      rcarry hcq5
      sl_steps Hc
      all_goals try bv_omega
      sl_step Hc
      sl_regs z6 hz6
      rcarry hz6
      have hc6 : GC e z6 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hp6 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z6) (f := f)
        (s := { s1 with buf := s1.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++ [encI 0 T1 0 T1 0x1b] ++ [encR 0x69 0 T1 0 fr 0x53] }) (by omega) (by omega) hc6
        (by simp only [List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hp6
      iapply hp6 $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rw [r2]) rfl $$ HW
      iintro %q6 %⟨hcq6, -⟩ HW
      rw [exec_put, show (z6 11).setWidth 32 = encJ 0 ZERO by rw [r11]; decide]
      rcarry hcq6
      ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
      have hj := e.hj
      rw [← r8] at hj ⊢
      sl_steps Hc
      all_goals try bv_omega
      sl_step Hc
      sl_regs z7 hz7
      rcarry hz7
      ihave HW := HWk $$ Hlen
      have hL5 : s1.buf.length + 5 < 2 ^ 31 := by omega
      have r18' : z7 18 = BitVec.ofNat 64 (s1.buf.length + 5) := by
        rw [r18]; simp only [List.length_append, List.length_singleton]; exact sext_ofNat hL5
      have r11' : z7 11 = BitVec.ofNat 64 (s1.buf.length + 1) := by rw [r11]; exact sext_pred (by omega)
      have r12' : z7 12 = BitVec.ofNat 64 (s1.buf.length + 5) := by
        rw [r12]; simp only [List.length_append, List.length_singleton]; exact sext_ofNat hL5
      clear r18 r11 r12 r19'
      have hc7 : GC e z7 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hp7 := w_patch (e := e) (Φ := Φ) (n := n - 6) (y := z7) (f := f) (s := ldS5 fr s1) (by omega) hc7
        r11' r12' (by simp only [ldS5, List.length_append, List.length_singleton]; omega) (by omega)
      unfold GSpec gP at hp7
      iapply hp7 $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (s' := ldS5 fr s1) (by rw [r2]) (by rfl) $$ HW
      iintro %q7 %⟨hcq7, -⟩ HW
      rcarry hcq7
      sl_steps Hc
      all_goals try bv_omega
      sl_step Hc
      sl_regs z8 hz8
      rcarry hz8
      have hc8 : GC e z8 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hp8 := w_deopt (e := e) (Φ := Φ) (n := n - 6) (y := z8) (f := f)
        (s := (exec (patchTo (s1.buf.length + 1) (s1.buf.length + 5)) e.i (ldS5 fr s1)).2) (by omega) (by omega) hc8
        (f3 := 7) (rs1 := 5) (rs2 := 20) (by rw [r11]) (by rw [r12]) (by rw [r13])
        (by decide) (by decide) (by decide) (by simp only [patchTo_len, ldS5, List.length_append, List.length_singleton]; omega)
      unfold GSpec gP at hp8
      iapply hp8 $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rw [r2]) rfl $$ HW
      iintro %q8 %⟨hcq8, -⟩ HW
      rw [exec_deoptIf']
      rcarry hcq8
      sl_steps Hc
      all_goals try bv_omega
      sl_step Hc
      sl_regs z9 hz9
      rcarry hz9
      have hd9 : (deoptRes 7 5 20 (exec (patchTo (s1.buf.length + 1) (s1.buf.length + 5)) e.i
          (ldS5 fr s1)).2).buf.length ≤ s1.buf.length + 6 := by
        have := deoptRes_buf_len 7 5 20 (exec (patchTo (s1.buf.length + 1) (s1.buf.length + 5)) e.i (ldS5 fr s1)).2
        rw [patchTo_len] at this
        simp only [ldS5, List.length_append, List.length_singleton] at this ⊢; omega
      have hd9' : s1.buf.length + 5 ≤ (deoptRes 7 5 20 (exec (patchTo (s1.buf.length + 1) (s1.buf.length + 5)) e.i
          (ldS5 fr s1)).2).buf.length := by
        have := deoptRes_buf_len_ge 7 5 20 (exec (patchTo (s1.buf.length + 1) (s1.buf.length + 5)) e.i (ldS5 fr s1)).2
        rw [patchTo_len] at this
        simp only [ldS5, List.length_append, List.length_singleton] at this ⊢; omega
      have hc9 : GC e z9 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hp9 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z9) (f := f)
        (s := deoptRes 7 5 20 (exec (patchTo (s1.buf.length + 1) (s1.buf.length + 5)) e.i (ldS5 fr s1)).2)
        (by omega) (by omega) hc9 (by omega)
      unfold GSpec gP at hp9
      iapply hp9 $$ [] [HW]
      · iframe Hc HR HΦ Hfi
      · iapply gW_congr (by rw [r2]) rfl $$ HW
      iintro %q9 %⟨hcq9, -⟩ HW
      rw [exec_put, show (z9 11).setWidth 32 = encR 0x79 0 T1 0 fr 0x53 by rw [r11]; exact (ld_words hfr).1]
      rcarry hcq9
      ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
      have hj := e.hj
      rw [← r8] at hj ⊢
      sl_steps Hc
      all_goals try bv_omega
      sl_regs z10 hz10
      rcarry hz10
      ihave HW := HWk $$ Hlen
      have hL8 : (ldS8 fr e.i s1).buf.length ≤ s1.buf.length + 7 := by
        simp only [ldS8, List.length_append, List.length_singleton]; omega
      have hL8' : s1.buf.length + 5 < (ldS8 fr e.i s1).buf.length := by
        simp only [ldS8, List.length_append, List.length_singleton]; omega
      have h11' : z10 11 = BitVec.ofNat 64 (s1.buf.length + 4) := by
        rw [r11]
        first
          | exact sext_pred (L := s1.buf.length + 4) (by omega)
          | (rw [r18']; exact sext_pred (L := s1.buf.length + 4) (by omega))
      have h12' : z10 12 = BitVec.ofNat 64 (ldS8 fr e.i s1).buf.length := by
        rw [r12]; exact sext_ofNat (show (ldS8 fr e.i s1).buf.length < 2 ^ 31 by omega)
      have hc10 : GC e z10 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have r19x : z10 19 = y 19 := by rw [r19, hs3.1]
      clear r19
      have hret : Clobbers y z10 callerSaved := by rret
      ihave HW := gW_congr (sp' := y 2 - 48#64) (by bv_omega) rfl $$ HW
      ihave HW := gW_congr (s' := ldS8 fr e.i s1) rfl (by rfl) $$ HW
      sl_step Hc
      iapply gspec_tail hret r1 (by rfacts; bv_omega)
        (w_patch (e := e) (Φ := Φ) (n := n) (f := f) hn' hc10 h11' h12' (by omega) (by omega))
        $$ [] [HW F0 F1 F2 F3 F4 F5] K
      · unfold gP; iframe Hc HR HΦ Hfi
      · iapply (gW_push 6 (by omega) hn').2
        rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
        iframe HW
        iapply slots6_close; iframe F0 F1 F2 F3 F4 F5

end SafeJIT.Jit
