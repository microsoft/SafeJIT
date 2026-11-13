import SafeJIT.Jit.GBr

/-! # Small emitters: `box_bool`, `box_int`, `call_helper`, `canon_nan` -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem boxBool_word {r : Nat} (hr : r < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 15#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 7#5) ||| 19947571#64))) =
      encR 0 S3 r 6 r 0x33 := by
  unfold encR S3
  rw [ofNat32_of_lt hr]
  have : BitVec.ofNat 64 r < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 r = A at *
  bv_decide

set_option maxHeartbeats 8000000 in
theorem w_boxBool {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {r : Nat}
    (hn : 24 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 r) (hr : r < 32)
    (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ GSpec e Φ n &box_bool#64 y f s (boxBool r) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  rinit y
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hw : (z 11).setWidth 32 = encR 0 S3 r 6 r 0x33 := by rw [h11]; exact boxBool_word hr
  have hret : Clobbers y z callerSaved := by rret
  rw [show boxBool r = put ((z 11).setWidth 32) by rw [hw]; rfl]
  have hc' : GC e z := ⟨r0, r3, by rw [hclT 2 (by decide)]; exact hc.sp, r10⟩
  iapply gspec_tail hret (hclT 1 (by decide)) (hclT 2 (by decide)) (w_put hn hn' hc' hl) $$ [] HW K
  unfold gP; iframe Hc HR HΦ Hfi

omit G in
theorem callHelper_word {h : Nat} (hh : h < 256) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
        (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 h) <<< 23#5) ||| 733827#64))) =
      encI ((h : Int) * 8) S6 3 T0 3 := by
  unfold encI S6 T0
  have e1 : BitVec.ofInt 12 ((h : Int) * 8) = (BitVec.ofNat 64 h).setWidth 12 <<< 3 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt, BitVec.toNat_shiftLeft]; omega
  rw [e1]
  have : BitVec.ofNat 64 h < 256#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 h = A at *
  bv_decide

set_option maxHeartbeats 16000000 in
theorem w_callHelper {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {h : Nat}
    (hn : 26 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 h) (hh : h < 256)
    (hl : s.buf.length + 2 < 2 ^ 28) :
    ⊢ GSpec e Φ n &call_helper#64 y f s (callHelper h) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  ihave ⟨Hf, HW⟩ := (gW_push 2 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hw : (z 11).setWidth 32 = encI ((h : Int) * 8) S6 3 T0 3 := by rw [h11]; exact callHelper_word hh
  have hp := w_put (e := e) (Φ := Φ) (n := n - 2) (y := z) (f := f) (s := s) (by omega) (by omega) hc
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
  have hret : Clobbers y z2 callerSaved := by rret
  have hw2 : (z2 11).setWidth 32 = encI 0 T0 0 RA 0x67 := by rw [r11]; decide
  rw [show exec (callHelper h) e.i s =
      exec (put ((z2 11).setWidth 32)) e.i { s with buf := s.buf ++ [encI ((h : Int) * 8) S6 3 T0 3] } by
    rw [hw2]; simp [callHelper, LD, JALR, exec_bind]]
  iapply gspec_tail hret r1 (by rfacts; bv_omega)
    (w_put (e := e) (Φ := Φ) (n := n) (f := f) (s := { s with buf := s.buf ++ [encI ((h : Int) * 8) S6 3 T0 3] })
      (by omega) hn' hc2 (by simp; omega)) $$ [] [HW F0 F1] K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply (gW_push 2 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl]
    isplitl [F0 F1]
    · iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
      iapply slots_succ.2; isplitl [F1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F1
      simp only [slots]; iempintro
    · iapply gW_congr (by bv_omega) rfl $$ HW

/-- The register field pattern `rd = rs1 = r` that `box_int` computes once in `s0`. -/
abbrev rr (r : Nat) : BitVec 64 :=
  BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 15#5) |||
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 7#5)))

omit G in
theorem boxInt_words {r : Nat} (hr : r < 32) :
    BitVec.setWidth 32 (rr r ||| 33558547#64) = encI 32 r 1 r 0x13 ∧
    BitVec.setWidth 32 (rr r ||| 33574931#64) = encI 32 r 5 r 0x13 ∧
    BitVec.setWidth 32 (rr r ||| 18898995#64) = encR 0 S2 r 6 r 0x33 := by
  unfold rr encI encR S2
  rw [ofNat32_of_lt hr, show BitVec.ofInt 12 32 = 32#12 from rfl]
  have : BitVec.ofNat 64 r < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 r = A at *
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

set_option maxHeartbeats 16000000 in
theorem w_boxInt {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {r : Nat}
    (hn : 28 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 r) (hr : r < 32)
    (hl : s.buf.length + 3 < 2 ^ 28) :
    ⊢ GSpec e Φ n &box_int#64 y f s (boxInt r) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  ihave ⟨Hf, HW⟩ := (gW_push 4 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  obtain ⟨hwa, hwb, hwc⟩ := boxInt_words hr
  have hw : (z 11).setWidth 32 = encI 32 r 1 r 0x13 := by rw [h11]; exact hwa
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
  have hw2 : (z2 11).setWidth 32 = encI 32 r 5 r 0x13 := by rw [r11]; exact hwb
  have hp2 := w_put (e := e) (Φ := Φ) (n := n - 4) (y := z2) (f := f)
    (s := { s with buf := s.buf ++ [encI 32 r 1 r 0x13] }) (by omega) (by omega) hc2 (by simp; omega)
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
  have hret : Clobbers y z3 callerSaved := by rret
  have hw3 : (z3 11).setWidth 32 = encR 0 S2 r 6 r 0x33 := by rw [r11]; exact hwc
  rw [show exec (boxInt r) e.i s =
      exec (put ((z3 11).setWidth 32)) e.i
        { s with buf := s.buf ++ [encI 32 r 1 r 0x13] ++ [encI 32 r 5 r 0x13] } by
    rw [hw3]; simp [boxInt, SLLI, SRLI, OR, exec_bind]]
  iapply gspec_tail hret r1 (by rfacts; bv_omega)
    (w_put (e := e) (Φ := Φ) (n := n) (f := f)
      (s := { s with buf := s.buf ++ [encI 32 r 1 r 0x13] ++ [encI 32 r 5 r 0x13] })
      (by omega) hn' hc3 (by simp; omega)) $$ [] [HW F0 F1 F2 F3] K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    isplitl [F0 F1 F2 F3]
    · iapply slots4_close (a := y 2); iframe F0
      isplitl [F1]; · iapply ptsN_mv (by bv_omega) $$ F1
      isplitl [F2]; · iapply ptsN_mv (by bv_omega) $$ F2
      iapply ptsN_mv (by bv_omega) $$ F3
    · iapply gW_congr (by bv_omega) rfl $$ HW

/-- Read `len` of the code buffer from the generator state. -/
theorem gW_len {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      (ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗ gW e n sp s) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT⟩, HF, HX, HM, HD, HB⟩
  ihave ⟨Hlen, HJk⟩ := jBuf_len e.j _ $$ HJ
  iframe Hlen
  iintro Hlen
  ihave HJ := HJk $$ Hlen
  iapply gW_close
  unfold gR jCore
  iframe Hs Hos HS He HA HJ HFl HGd HT HF HX HM HD HB

omit G in
theorem canonNan_words {r : Nat} (hr : r < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (18899043#64 ||| BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 15#5)))) =
      encB 0 S2 r BLTU := by
  unfold encB S2 BLTU
  rw [ofNat32_of_lt hr]
  have : BitVec.ofNat 64 r < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 r = A at *
  bv_decide

omit G in
theorem canonNan_word2 {r : Nat} (hr : r < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (134185015#64 ||| BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 7#5)))) =
      encU 0x7ff8 r := by
  unfold encU
  rw [ofNat32_of_lt hr, show BitVec.ofInt 20 0x7ff8 = 0x7ff8#20 from rfl]
  have : BitVec.ofNat 64 r < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 r = A at *
  bv_decide

omit G in
theorem canonNan_word3 {r : Nat} (hr : r < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 7#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r) <<< 15#5) ||| 37752851#64))) =
      encI 36 r 1 r 0x13 := by
  unfold encI
  rw [ofNat32_of_lt hr, show BitVec.ofInt 12 36 = 36#12 from rfl]
  have : BitVec.ofNat 64 r < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 r = A at *
  bv_decide

omit G in
theorem sext_pred {L : Nat} (h : L < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (L + 1) + 18446744073709551615#64)) =
      BitVec.ofNat 64 L := by
  have e1 : BitVec.ofNat 64 (L + 1) = BitVec.ofNat 64 L + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega
  have hA : BitVec.ofNat 64 L < 0x10000000#64 := by apply BitVec.lt_def.2; simp; omega
  rw [e1]
  generalize BitVec.ofNat 64 L = A at *
  bv_decide

omit G in
theorem exec_canonNan {r : Nat} {i : JIn} {s : JS} :
    exec (canonNan r) i s =
      exec (patchTo s.buf.length (s.buf.length + 3)) i
        { s with buf := s.buf ++ [encB 0 S2 r BLTU] ++ [encU 0x7ff8 r] ++ [encI 36 r 1 r 0x13] } := by
  simp [canonNan, branchFwd, LUI, SLLI, patchHere, len, exec_bind]

set_option maxHeartbeats 16000000 in
theorem w_canonNan {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {r : Nat}
    (hn : 30 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 r) (hr : r < 32)
    (hl : s.buf.length + 3 < 2 ^ 28) :
    ⊢ GSpec e Φ n &canon_nan#64 y f s (canonNan r) noRes := by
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
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hw : (z 11).setWidth 32 = encB 0 S2 r BLTU := by rw [h11]; exact canonNan_words hr
  have hp := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z) (f := f) (s := s) (by omega) (by omega) hc
    (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rw [exec_put, hw]
  rcarry hcl
  ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
  have hj := e.hj
  rw [← r9] at hj ⊢
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  ihave HW := HWk $$ Hlen
  have hL : s.buf.length + 1 < 2 ^ 31 := by omega
  have r18' : z2 18 = BitVec.ofNat 64 (s.buf.length + 1) := by
    rw [r18]; simp only [List.length_append, List.length_singleton]; exact sext_ofNat hL
  clear r18
  have hc2 : GC e z2 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hw2 : (z2 11).setWidth 32 = encU 0x7ff8 r := by rw [r11]; exact canonNan_word2 hr
  have hp2 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z2) (f := f)
    (s := { s with buf := s.buf ++ [encB 0 S2 r BLTU] }) (by omega) (by omega) hc2 (by simp; omega)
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
  have hw3 : (z3 11).setWidth 32 = encI 36 r 1 r 0x13 := by rw [r11]; exact canonNan_word3 hr
  have hp3 := w_put (e := e) (Φ := Φ) (n := n - 6) (y := z3) (f := f)
    (s := { s with buf := s.buf ++ [encB 0 S2 r BLTU] ++ [encU 0x7ff8 r] }) (by omega) (by omega) hc3
    (by simp; omega)
  unfold GSpec gP at hp3
  iapply hp3 $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]) rfl $$ HW
  iintro %y3 %⟨hcl3, -⟩ HW
  rw [exec_put, hw3]
  rcarry hcl3
  ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
  have hj := e.hj
  rw [← r9] at hj ⊢
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z4 hz4
  rcarry hz4
  ihave HW := HWk $$ Hlen
  have h11' : z4 11 = BitVec.ofNat 64 s.buf.length := by
    rw [r11]; exact sext_pred (by omega)
  have h12' : z4 12 = BitVec.ofNat 64 (s.buf.length + 3) := by
    rw [r12]; simp only [List.length_append, List.length_singleton]; exact sext_ofNat (by omega)
  have hc4 : GC e z4 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hret : Clobbers y z4 callerSaved := by rret
  rw [exec_canonNan]
  sl_step Hc
  iapply gspec_tail hret r1 (by rfacts; bv_omega)
    (w_patch (e := e) (Φ := Φ) (n := n) (f := f) hn' hc4 h11' h12' (by simp) (by omega))
    $$ [] [HW F0 F1 F2 F3 F4 F5] K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply (gW_push 6 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
    isplitl [F0 F1 F2 F3 F4 F5]
    · iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
      iapply slots_succ.2; isplitl [F1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F1
      iapply slots_succ.2; isplitl [F2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F2
      iapply slots_succ.2; isplitl [F3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F3
      iapply slots_succ.2; isplitl [F4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F4
      iapply slots_succ.2; isplitl [F5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F5
      simp only [slots]; iempintro
    · iapply gW_congr (by bv_omega) rfl $$ HW

end SafeJIT.Jit
