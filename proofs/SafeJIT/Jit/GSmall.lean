import SafeJIT.Jit.GBr

/-! # Small emitters: `box_bool`, `box_int`, `call_helper`, `canon_nan` -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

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

/-- The function pointer `j->fn`. -/
theorem gW_fn {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ptsN e.j (.own 1) rwPerm 8 e.fp ∗ (ptsN e.j (.own 1) rwPerm 8 e.fp -∗ gW e n sp s) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR
  icases HG with ⟨Hos, HS, He, HA, HC, HF, HX, HM, HD, HB, %hTL⟩
  iframe HX
  iintro HX
  iapply gW_close
  unfold gR
  iframe Hs Hos HS He HA HC HF HX HM HD HB
  ipureintro; exact hTL

/-! ## `spill_locals` and `fill_locals` -/

/-- The `loc_regs` table. -/
def gLrTbl (k : Nat) : BitVec 32 := BitVec.ofNat 32 (locReg k)

omit G in
theorem gLrTbl_img : (postText.drop 10576).take (tblB gLrTbl 5).length = tblB gLrTbl 5 := by
  decide +kernel

omit G in
theorem spillCode_succ : ∀ (a n : Nat),
    spillCode a (n + 1) = spillCode a n ++ [wSD (locReg (a + n)) S1 ((a + n) * 8)]
  | a, 0 => by simp [spillCode]
  | a, n + 1 => by
    rw [spillCode, spillCode_succ (a + 1) n, spillCode]
    simp only [show a + 1 + n = a + (n + 1) by omega, List.cons_append]
    congr 4; push_cast; omega

omit G in
theorem fillCode_succ : ∀ (a n : Nat),
    fillCode a (n + 1) = fillCode a n ++ [wLD (locReg (a + n)) S1 ((a + n) * 8)]
  | a, 0 => by simp [fillCode]
  | a, n + 1 => by
    rw [fillCode, fillCode_succ (a + 1) n, fillCode]
    simp only [show a + 1 + n = a + (n + 1) by omega, List.cons_append]
    congr 4; push_cast; omega

omit G in
theorem lr_sext : ∀ l, l < 5 → BitVec.signExtend 64 (gLrTbl l) = BitVec.ofNat 64 (locReg l) := by
  decide +kernel

/-- The registers the `spill_locals`/`fill_locals` loops may change. -/
def splS : List Nat := [1, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 20, 28, 29, 30, 31]

omit G in
theorem nlr_eq (e : GEnv) : nlr e.i = min e.fi.fc.nlocals 5 := by
  unfold nlr NLREG; rw [e.hfc]

omit G in
theorem sext32_ofNat {a : Nat} (ha : a < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a)) = BitVec.ofNat 64 a := by
  have hb : BitVec.ofNat 64 a < 0x80000000#64 := by bv_omega
  generalize BitVec.ofNat 64 a = V at hb; bv_decide

omit G in
theorem slt_ofNat {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (a < b) := by
  have e : ∀ u v : BitVec 64, u < 0x80000000#64 → v < 0x80000000#64 → u.slt v = decide (u < v) := by
    intro u v hu hv; by_cases h : u < v <;> simp only [h, decide_true, decide_false] <;> bv_decide
  rw [e _ _ (by bv_omega) (by bv_omega)]
  by_cases h : a < b
  · simp only [h, decide_true]; simp only [decide_eq_true_eq]; bv_omega
  · simp only [h, decide_false]; simp only [decide_eq_false_iff_not]; bv_omega

set_option maxHeartbeats 16000000 in
/-- An iteration of the loop at `spill_locals+0x50`, emitting `sd R(l), 8l(s1)`. -/
theorem spl1 {e : GEnv} {Φ : Byte → IP} {N : Nat} {f x : Nat → BitVec 64} {s : JS} {l : Nat}
    (hl : l < nlr e.i) (hN : 24 ≤ N) (hN' : N < 2 ^ 60)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (x21 : x 21 = e.j)
    (x8 : x 8 = BitVec.ofNat 64 l) (x20 : x 20 = &loc_regs#64 + BitVec.ofNat 64 (4 * l))
    (x18 : x 18 = 0xf80#64) (x9 : x 9 = 0x4b023#64) (x19 : x 19 = 5#64)
    (hlen : s.buf.length + 1 < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e N (x 2) s -∗
      (∀ x', ⌜Clobbers x x' splS ∧ x' 8 = BitVec.ofNat 64 (l + 1) ∧
          x' 20 = &loc_regs#64 + BitVec.ofNat 64 (4 * (l + 1))⌝ -∗
        gW e N (x 2) { s with buf := s.buf ++ [wSD (locReg l) S1 (l * 8)] } -∗
        WP (AExpr.run ⟨if l + 1 < nlr e.i then &spill_locals+0x50#64 else &spill_locals+0xa4#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&spill_locals+0x50#64, x, f⟩) {{ Φ }} := by
  have hl5 : l < 5 := by have := nlr_le e.i; unfold NLREG at this; omega
  have hnl := e.hnl
  have hnr := nlr_eq e
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave HI := gRo_img $$ Hfi
  ihave #Hnl := gRo_nl $$ Hfi
  ihave HT := roImg_bytes (pm := e.pm) 10576 _ gLrTbl_img (by decide) $$ HI
  have hpmr := e.hpm
  have hj := e.hj
  have hfp := e.hfp
  ihave ⟨#Ht, -⟩ := tbl_rd _ 5 l hl5 (&_etext#64 + BitVec.ofNat 64 10576)
    (&loc_regs#64 + BitVec.ofNat 64 (4 * l)) (by bv_omega) $$ HT
  rinit x
  sl_step Hc with Ht
  all_goals try (rfacts <;> bv_omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hw : (z 11).setWidth 32 = wSD (locReg l) S1 (l * 8) := by
    rw [r11]; unfold gLrTbl
    rcases l with _ | _ | _ | _ | _ | l <;> first | omega | decide +kernel
  have hz2 : z 2 = x 2 := hclT 2 (by decide)
  have hp := w_put (e := e) (Φ := Φ) (n := N) (y := z) (f := f) (s := s) hN hN'
    ⟨x0, x3, by rw [hz2]; exact hsp, r10⟩ hlen
  unfold GSpec gP at hp
  rw [hw, hz2] at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iexact HW
  iintro %y1 %⟨hcl, -⟩ HW
  clear hp
  rcarry hcl
  ihave ⟨Hfn, HW⟩ := gW_fn $$ HW
  sl_step Hc with Hfn
  all_goals try (rfacts <;> bv_omega)
  sl_steps Hc
  sl_step Hc with Hnl
  all_goals try (rfacts <;> bv_omega)
  ihave HW := HW $$ Hfn
  rw [sext_ofNat (by omega)]
  have y8 := x8
  have y19 := x19
  repeat' (first
    | (sl_cases hb; all_goals (try simp only [y8, y19, BitVec.ofNat_add_ofNat, sext32_ofNat (show l + 1 < 2 ^ 31 by omega),
          sext32_ofNat (show e.fi.fc.nlocals < 2 ^ 31 by omega), slt_ofNat (show l + 1 < 2 ^ 31 by omega) (show e.fi.fc.nlocals < 2 ^ 31 by omega),
          slt_ofNat (show l + 1 < 2 ^ 31 by omega) (show 5 < 2 ^ 31 by omega),
          slt_ofNat (show e.fi.fc.nlocals < 2 ^ 31 by omega) (show 5 < 2 ^ 31 by omega),
          slt_ofNat (show 5 < 2 ^ 31 by omega) (show e.fi.fc.nlocals < 2 ^ 31 by omega),
          decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hb))
    | (sl_pc_notin 1073795568 1073795652; sl_step Hc))
  all_goals
    sl_regs z2 hz2
    rcarry hz2
    first
    | rw [if_pos (show l + 1 < nlr e.i by rw [hnr]; omega)]
    | rw [if_neg (show ¬l + 1 < nlr e.i by rw [hnr]; omega)]
    iapply K $$ %z2 %⟨by unfold splS; rret, by rw [x8, BitVec.ofNat_add_ofNat, sext32_ofNat (by omega)],
      by rw [x20]; bv_omega⟩
    rw [exec_put]
    iexact HW


set_option maxHeartbeats 8000000 in
/-- The loop at `spill_locals+0x50` from local `l`. -/
theorem spl_loop {e : GEnv} {Φ : Byte → IP} {N : Nat} {f : Nat → BitVec 64} {s0 : JS}
    (hN : 24 ≤ N) (hN' : N < 2 ^ 60) (hlen : s0.buf.length + 5 < 2 ^ 28) :
    ∀ (m l : Nat) (x : Nat → BitVec 64), l + m = nlr e.i → 0 < m →
    x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → x 21 = e.j →
    x 8 = BitVec.ofNat 64 l → x 20 = &loc_regs#64 + BitVec.ofNat 64 (4 * l) →
    x 18 = 0xf80#64 → x 9 = 0x4b023#64 → x 19 = 5#64 →
    ⊢ gP e Φ -∗ gW e N (x 2) { s0 with buf := s0.buf ++ spillCode 0 l } -∗
      (∀ x', ⌜Clobbers x x' splS⌝ -∗ gW e N (x 2) { s0 with buf := s0.buf ++ spillCode 0 (nlr e.i) } -∗
        WP (AExpr.run ⟨&spill_locals+0xa4#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&spill_locals+0x50#64, x, f⟩) {{ Φ }} := by
  have h5 := nlr_le e.i
  unfold NLREG at h5
  intro m
  induction m with
  | zero => intro l x _ h; omega
  | succ m ih =>
  intro l x hl _ x0 x3 hsp x21 x8 x20 x18 x9 x19
  iintro #HP HW K
  iapply spl1 (l := l) (by omega) hN hN' x0 x3 hsp x21 x8 x20 x18 x9 x19
    (by simp; omega) $$ HP HW
  iintro %x' %⟨hc, h8, h20⟩ HW
  have hs' : { { s0 with buf := s0.buf ++ spillCode 0 l } with
      buf := s0.buf ++ spillCode 0 l ++ [wSD (locReg l) S1 (l * 8)] } =
      { s0 with buf := s0.buf ++ spillCode 0 (l + 1) } := by
    simp [spillCode_succ 0 l]
  rw [hs']
  have e2 : x' 2 = x 2 := hc 2 (by decide)
  by_cases hl1 : l + 1 < nlr e.i
  · rw [if_pos hl1]
    iapply ih (l + 1) x' (by omega) (by omega) (by rw [hc 0 (by decide)]; exact x0)
      (by rw [hc 3 (by decide)]; exact x3) (by rw [e2]; exact hsp) (by rw [hc 21 (by decide)]; exact x21) h8 h20
      (by rw [hc 18 (by decide)]; exact x18) (by rw [hc 9 (by decide)]; exact x9)
      (by rw [hc 19 (by decide)]; exact x19) $$ HP [HW]
    · rw [e2]; iexact HW
    iintro %x'' %hc' HW
    rw [e2]
    iapply K $$ %x'' %(fun r hr => (hc' r hr).trans (hc r hr)) HW
  · rw [if_neg hl1, show l + 1 = nlr e.i by omega]
    iapply K $$ %x' %hc HW

theorem slots8_close {a : Addr} {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64} :
    ptsN a (.own 1) rwPerm 8 w0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 w1 ∗ ptsN (a + 8 + 8) (.own 1) rwPerm 8 w2 ∗
      ptsN (a + 8 + 8 + 8) (.own 1) rwPerm 8 w3 ∗ ptsN (a + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w4 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w5 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w6 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w7 ⊢ slots a 8 := by
  iintro ⟨F0, F1, F2, F3, F4, F5, F6, F7⟩
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iexact F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iexact F3
  iapply slots_succ.2; isplitl [F4]; · iexists _; iexact F4
  iapply slots_succ.2; isplitl [F5]; · iexists _; iexact F5
  iapply slots_succ.2; isplitl [F6]; · iexists _; iexact F6
  iapply slots_succ.2; isplitl [F7]; · iexists _; iexact F7
  simp only [slots]; iempintro

set_option maxHeartbeats 16000000 in
theorem w_spillLocals {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS}
    (hn : 32 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (hl : s.buf.length + 5 < 2 ^ 28) :
    ⊢ GSpec e Φ n &spill_locals#64 y f s spillLocals noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  rw [exec_spillLocals]
  have hnl := e.hnl
  have hnr := nlr_eq e
  have h5 := nlr_le e.i
  unfold NLREG at h5
  have hpmr := e.hpm
  have hj := e.hj
  have hfp := e.hfp
  ihave #Hnl := gRo_nl $$ Hfi
  have hsp0 := hc.sp
  have hr0 := hc.r0
  have hr3 := hc.r3
  have hr10 := hc.r10
  ihave ⟨Hfn, HW⟩ := gW_fn $$ HW
  rinit y
  sl_step Hc with Hfn
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc with Hnl
  all_goals try (rfacts <;> bv_omega)
  ihave HW := HW $$ Hfn
  rw [sext_ofNat (by omega)]
  sl_step Hc
  sl_cases hb
  · -- no locals: return
    have h0 : nlr e.i = 0 := by
      rw [hnr]
      rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        slt_ofNat (by omega) (show e.fi.fc.nlocals < 2 ^ 31 by omega)] at hb
      simp at hb; omega
    sl_step Hc
    sl_regs z hz
    rcarry hz
    rw [h0]
    iapply K $$ %z %⟨by rret, trivial⟩
    simp only [spillCode, List.append_nil]
    iexact HW
  have hpos : 0 < nlr e.i := by
    rw [hnr]
    rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      slt_ofNat (by omega) (show e.fi.fc.nlocals < 2 ^ 31 by omega)] at hb
    simp at hb; omega
  ihave ⟨Hf, HW⟩ := (gW_push 8 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, F6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, F7⟩, -⟩ := slots_succ.1 $$ Hf
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z1 hz1
  rcarry hz1
  iapply spl_loop (e := e) (Φ := Φ) (N := n - 8) (f := f) (s0 := s) (by omega) (by omega) hl
    (nlr e.i) 0 z1 (by omega) hpos hr0 hr3 (by rw [r2]; bv_omega) r21 (by rw [r8]; rfl)
    (by rw [r20]; rfl) r18 r9 r19 $$ [] [HW]
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) (by simp [spillCode]) $$ HW
  iintro %x2 %hc2 HW
  rcarry hc2
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z3 hz3
  rcarry hz3
  iapply K $$ %z3 %⟨by rret, trivial⟩
  iapply (gW_push 8 (by omega) hn').2
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl]
  isplitl [F0 F1 F2 F3 F4 F5 F6 F7]
  · iapply slots8_close (a := y 2 - 64#64)
    iframe F0 F1 F2 F3 F4 F5 F6 F7
  · iapply gW_congr (by bv_omega) rfl $$ HW

/-- The registers the `fill_locals` loop may change. -/
def flS : List Nat := [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

set_option maxHeartbeats 16000000 in
/-- An iteration of the loop at `fill_locals+0x44`, emitting `ld R(l), 8l(s1)`. -/
theorem fl1 {e : GEnv} {Φ : Byte → IP} {N : Nat} {f x : Nat → BitVec 64} {s : JS} {l : Nat}
    (hl : l < nlr e.i) (hN : 24 ≤ N) (hN' : N < 2 ^ 60)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (x18 : x 18 = e.j)
    (x8 : x 8 = BitVec.ofNat 64 l) (x9 : x 9 = &loc_regs#64 + BitVec.ofNat 64 (4 * l))
    (x19 : x 19 = 0x4b003#64) (x20 : x 20 = 5#64)
    (hlen : s.buf.length + 1 < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e N (x 2) s -∗
      (∀ x', ⌜Clobbers x x' flS ∧ x' 8 = BitVec.ofNat 64 (l + 1) ∧
          x' 9 = &loc_regs#64 + BitVec.ofNat 64 (4 * (l + 1))⌝ -∗
        gW e N (x 2) { s with buf := s.buf ++ [wLD (locReg l) S1 (l * 8)] } -∗
        WP (AExpr.run ⟨if l + 1 < nlr e.i then &fill_locals+0x44#64 else &fill_locals+0x84#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fill_locals+0x44#64, x, f⟩) {{ Φ }} := by
  have hl5 : l < 5 := by have := nlr_le e.i; unfold NLREG at this; omega
  have hnl := e.hnl
  have hnr := nlr_eq e
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave HI := gRo_img $$ Hfi
  ihave #Hnl := gRo_nl $$ Hfi
  ihave HT := roImg_bytes (pm := e.pm) 10576 _ gLrTbl_img (by decide) $$ HI
  have hpmr := e.hpm
  have hj := e.hj
  have hfp := e.hfp
  ihave ⟨#Ht, -⟩ := tbl_rd _ 5 l hl5 (&_etext#64 + BitVec.ofNat 64 10576)
    (&loc_regs#64 + BitVec.ofNat 64 (4 * l)) (by bv_omega) $$ HT
  rinit x
  sl_step Hc with Ht
  all_goals try (rfacts <;> bv_omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hw : (z 11).setWidth 32 = wLD (locReg l) S1 (l * 8) := by
    rw [r11]; unfold gLrTbl
    rcases l with _ | _ | _ | _ | _ | l <;> first | omega | decide +kernel
  have hz2 : z 2 = x 2 := hclT 2 (by decide)
  have hp := w_put (e := e) (Φ := Φ) (n := N) (y := z) (f := f) (s := s) hN hN'
    ⟨x0, x3, by rw [hz2]; exact hsp, r10⟩ hlen
  unfold GSpec gP at hp
  rw [hw, hz2] at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iexact HW
  iintro %y1 %⟨hcl, -⟩ HW
  clear hp
  rcarry hcl
  ihave ⟨Hfn, HW⟩ := gW_fn $$ HW
  sl_step Hc with Hfn
  all_goals try (rfacts <;> bv_omega)
  sl_steps Hc
  sl_step Hc with Hnl
  all_goals try (rfacts <;> bv_omega)
  ihave HW := HW $$ Hfn
  rw [sext_ofNat (by omega)]
  have y8 := x8
  have y20 := x20
  repeat' (first
    | (sl_cases hb; all_goals (try simp only [y8, y20, BitVec.ofNat_add_ofNat, sext32_ofNat (show l + 1 < 2 ^ 31 by omega),
          sext32_ofNat (show e.fi.fc.nlocals < 2 ^ 31 by omega), slt_ofNat (show l + 1 < 2 ^ 31 by omega) (show e.fi.fc.nlocals < 2 ^ 31 by omega),
          slt_ofNat (show l + 1 < 2 ^ 31 by omega) (show 5 < 2 ^ 31 by omega),
          slt_ofNat (show e.fi.fc.nlocals < 2 ^ 31 by omega) (show 5 < 2 ^ 31 by omega),
          slt_ofNat (show 5 < 2 ^ 31 by omega) (show e.fi.fc.nlocals < 2 ^ 31 by omega),
          decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hb))
    | (sl_pc_notin 1073794772 1073794836; sl_step Hc))
  all_goals
    sl_regs z2 hz2
    rcarry hz2
    first
    | rw [if_pos (show l + 1 < nlr e.i by rw [hnr]; omega)]
    | rw [if_neg (show ¬l + 1 < nlr e.i by rw [hnr]; omega)]
    iapply K $$ %z2 %⟨by unfold flS; rret, by rw [x8, BitVec.ofNat_add_ofNat, sext32_ofNat (by omega)],
      by rw [x9]; bv_omega⟩
    rw [exec_put]
    iexact HW


set_option maxHeartbeats 8000000 in
/-- The loop at `fill_locals+0x44` from local `l`. -/
theorem fl_loop {e : GEnv} {Φ : Byte → IP} {N : Nat} {f : Nat → BitVec 64} {s0 : JS}
    (hN : 24 ≤ N) (hN' : N < 2 ^ 60) (hlen : s0.buf.length + 5 < 2 ^ 28) :
    ∀ (m l : Nat) (x : Nat → BitVec 64), l + m = nlr e.i → 0 < m →
    x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → x 18 = e.j →
    x 8 = BitVec.ofNat 64 l → x 9 = &loc_regs#64 + BitVec.ofNat 64 (4 * l) →
    x 19 = 0x4b003#64 → x 20 = 5#64 →
    ⊢ gP e Φ -∗ gW e N (x 2) { s0 with buf := s0.buf ++ fillCode 0 l } -∗
      (∀ x', ⌜Clobbers x x' flS⌝ -∗ gW e N (x 2) { s0 with buf := s0.buf ++ fillCode 0 (nlr e.i) } -∗
        WP (AExpr.run ⟨&fill_locals+0x84#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fill_locals+0x44#64, x, f⟩) {{ Φ }} := by
  have h5 := nlr_le e.i
  unfold NLREG at h5
  intro m
  induction m with
  | zero => intro l x _ h; omega
  | succ m ih =>
  intro l x hl _ x0 x3 hsp x18 x8 x9 x19 x20
  iintro #HP HW K
  iapply fl1 (l := l) (by omega) hN hN' x0 x3 hsp x18 x8 x9 x19 x20
    (by simp; omega) $$ HP HW
  iintro %x' %⟨hc, h8, h9⟩ HW
  have hs' : { { s0 with buf := s0.buf ++ fillCode 0 l } with
      buf := s0.buf ++ fillCode 0 l ++ [wLD (locReg l) S1 (l * 8)] } =
      { s0 with buf := s0.buf ++ fillCode 0 (l + 1) } := by
    simp [fillCode_succ 0 l]
  rw [hs']
  have e2 : x' 2 = x 2 := hc 2 (by decide)
  by_cases hl1 : l + 1 < nlr e.i
  · rw [if_pos hl1]
    iapply ih (l + 1) x' (by omega) (by omega) (by rw [hc 0 (by decide)]; exact x0)
      (by rw [hc 3 (by decide)]; exact x3) (by rw [e2]; exact hsp) (by rw [hc 18 (by decide)]; exact x18) h8 h9
      (by rw [hc 19 (by decide)]; exact x19) (by rw [hc 20 (by decide)]; exact x20) $$ HP [HW]
    · rw [e2]; iexact HW
    iintro %x'' %hc' HW
    rw [e2]
    iapply K $$ %x'' %(fun r hr => (hc' r hr).trans (hc r hr)) HW
  · rw [if_neg hl1, show l + 1 = nlr e.i by omega]
    iapply K $$ %x' %hc HW

set_option maxHeartbeats 16000000 in
theorem w_fillLocals {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS}
    (hn : 30 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (hl : s.buf.length + 5 < 2 ^ 28) :
    ⊢ GSpec e Φ n &fill_locals#64 y f s fillLocals noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  rw [exec_fillLocals]
  have hnl := e.hnl
  have hnr := nlr_eq e
  have h5 := nlr_le e.i
  unfold NLREG at h5
  have hpmr := e.hpm
  have hj := e.hj
  have hfp := e.hfp
  ihave #Hnl := gRo_nl $$ Hfi
  have hsp0 := hc.sp
  have hr0 := hc.r0
  have hr3 := hc.r3
  have hr10 := hc.r10
  ihave ⟨Hfn, HW⟩ := gW_fn $$ HW
  rinit y
  sl_step Hc with Hfn
  all_goals try (rfacts <;> bv_omega)
  sl_step Hc with Hnl
  all_goals try (rfacts <;> bv_omega)
  ihave HW := HW $$ Hfn
  rw [sext_ofNat (by omega)]
  sl_step Hc
  sl_cases hb
  · -- no locals: return
    have h0 : nlr e.i = 0 := by
      rw [hnr]
      rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        slt_ofNat (by omega) (show e.fi.fc.nlocals < 2 ^ 31 by omega)] at hb
      simp at hb; omega
    sl_step Hc
    sl_regs z hz
    rcarry hz
    rw [h0]
    iapply K $$ %z %⟨by rret, trivial⟩
    simp only [fillCode, List.append_nil]
    iexact HW
  have hpos : 0 < nlr e.i := by
    rw [hnr]
    rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      slt_ofNat (by omega) (show e.fi.fc.nlocals < 2 ^ 31 by omega)] at hb
    simp at hb; omega
  ihave ⟨Hf, HW⟩ := (gW_push 6 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ Hf
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z1 hz1
  rcarry hz1
  iapply fl_loop (e := e) (Φ := Φ) (N := n - 6) (f := f) (s0 := s) (by omega) (by omega) hl
    (nlr e.i) 0 z1 (by omega) hpos hr0 hr3 (by rw [r2]; bv_omega) r18 (by rw [r8]; rfl)
    (by rw [r9]; rfl) r19 r20 $$ [] [HW]
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) (by simp [fillCode]) $$ HW
  iintro %x2 %hc2 HW
  rcarry hc2
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z3 hz3
  rcarry hz3
  iapply K $$ %z3 %⟨by rret, trivial⟩
  iapply (gW_push 6 (by omega) hn').2
  rw [show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
  isplitl [F0 F1 F2 F3 F4 F5]
  · iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
    iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
    iapply slots_succ.2; isplitl [F2]; · iexists _; iexact F2
    iapply slots_succ.2; isplitl [F3]; · iexists _; iexact F3
    iapply slots_succ.2; isplitl [F4]; · iexists _; iexact F4
    iapply slots_succ.2; isplitl [F5]; · iexists _; iexact F5
    simp only [slots]; iempintro
  · iapply gW_congr (by bv_omega) rfl $$ HW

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
    (hn : 36 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 h) (hh : h < 256)
    (hl : s.buf.length + 7 < 2 ^ 28) :
    ⊢ GSpec e Φ n &call_helper#64 y f s (callHelper h) noRes := by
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
  have hr0 := hc.r0
  have hr3 := hc.r3
  have hr10 := hc.r10
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hcz : GC e z := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hs := w_spillLocals (e := e) (Φ := Φ) (n := n - 4) (y := z) (f := f) (s := s) (by omega) (by omega)
    hcz (by omega)
  unfold GSpec gP at hs
  iapply hs $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; bv_omega) rfl $$ HW
  iintro %y0 %⟨hcl0, -⟩ HW
  clear hs
  rw [exec_spillLocals]
  rcarry hcl0
  have hsl : (s.buf ++ spillCode 0 (nlr e.i)).length + 2 < 2 ^ 28 := by
    have := nlr_le e.i; unfold NLREG at this; simp; omega
  generalize hS : ({ s with buf := s.buf ++ spillCode 0 (nlr e.i) } : JS) = s1
  have hl1 : s1.buf.length + 2 < 2 ^ 28 := by rw [← hS]; exact hsl
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z1 hz1
  rcarry hz1
  have hw : (z1 11).setWidth 32 = encI ((h : Int) * 8) S6 3 T0 3 := by rw [r11]; exact callHelper_word hh
  have hc1 : GC e z1 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hp := w_put (e := e) (Φ := Φ) (n := n - 4) (y := z1) (f := f) (s := s1) (by omega) (by omega) hc1
    (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts <;> bv_omega) rfl $$ HW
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
      exec (put ((z2 11).setWidth 32)) e.i { s1 with buf := s1.buf ++ [encI ((h : Int) * 8) S6 3 T0 3] } by
    rw [hw2, ← hS]; simp [callHelper, LD, JALR, exec_bind, exec_spillLocals]]
  iapply gspec_tail hret r1 (by rfacts; bv_omega)
    (w_put (e := e) (Φ := Φ) (n := n) (f := f) (s := { s1 with buf := s1.buf ++ [encI ((h : Int) * 8) S6 3 T0 3] })
      (by omega) hn' hc2 (by simp; omega)) $$ [] [HW F0 F1 F2 F3] K
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply (gW_push 4 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    isplitl [F0 F1 F2 F3]
    · iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
      iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
      iapply slots_succ.2; isplitl [F2]; · iexists _; iexact F2
      iapply slots_succ.2; isplitl [F3]; · iexists _; iexact F3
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
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  ihave ⟨Hlen, HJk⟩ := jBuf_len e.j _ $$ HJ
  iframe Hlen
  iintro Hlen
  ihave HJ := HJk $$ Hlen
  iapply gW_close
  unfold gR jCore
  iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
  ipureintro; exact hTL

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
