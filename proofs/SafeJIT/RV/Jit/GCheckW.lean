import SafeJIT.RV.Jit.GCheck

/-! # `check_facts`: the entry and exit -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

omit G [GDeps] in
theorem exec_checkFacts (fv : BitVec 64) (i : JIn) (s : JS) :
    exec (checkFacts fv) i s = exec (checkN fv 0 (nfact i)) i s := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- `check_facts(j, fv)`. -/
theorem w_checkFacts {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {fv : BitVec 64}
    (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = fv) (hl : s.buf.length + 480 < 2 ^ 28) :
    ⊢ GSpec e Φ n &check_facts#64 y f s (checkFacts fv) noRes := by
  unfold GSpec
  rw [exec_checkFacts]
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave #Hnl := gRo_nl $$ Hfi
  have hfp := e.hfp
  have hnl := e.hnl
  have hfc := e.hfc
  have hj := e.hj
  have hsp0 := hc.sp
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR
  icases HG with ⟨Hos, HS, He, HA, HJC, HF, HX, HM, HD, HB, %hTL⟩
  rinit y
  have r10 := hc.r10
  sl_step Hc with HX
  all_goals try (rfacts; first | exact hj | exact e.hj | bv_omega)
  sl_step Hc with Hnl
  all_goals try (rfacts; bv_omega)
  rw [sext_ofNat (show e.fi.fc.nlocals < 2 ^ 31 by omega)]
  sl_step Hc
  ihave HW : gW e n (y 2) s $$ [Hs Hos HS He HA HJC HF HX HM HD HB]
  · unfold gW gR; iframe Hs Hos HS He HA HJC HF HX HM HD HB; ipureintro; exact hTL
  sl_cases h0
  · have h0' : e.fi.fc.nlocals = 0 := by
      rw [hc.r0, show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, slt_ofNat64 (by omega) (by omega)] at h0
      simp at h0; omega
    have hnf : nfact e.i = 0 := by simp only [nfact, NFACT, hfc, h0']; rfl
    rw [hnf, show exec (checkN fv 0 0) e.i s = ((), s) from rfl]
    sl_step Hc
    sl_regs z hz
    rcarry hz
    try rw [r1]
    iapply K $$ %z %⟨by rret, trivial⟩ HW
  have h0' : 0 < e.fi.fc.nlocals := by
    rw [hc.r0, show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, slt_ofNat64 (by omega) (by omega)] at h0
    simp at h0; omega
  ihave ⟨Hf, HW⟩ := (gW_push 14 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 14) = 112#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, F6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, F7⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w8, F8⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w9, F9⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w10, F10⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w11, F11⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w12, F12⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w13, F13⟩, -⟩ := slots_succ.1 $$ Hf
  sl_step Hc
  sl_regs q0 hq0
  rcarry hq0
  generalize hsp1 : y 2 + 18446744073709551504#64 = sp1 at r2
  ihave F1 := ptsN_mv (b := sp1 + 8#64) (by rw [← hsp1]; bv_omega) $$ F1
  ihave F2 := ptsN_mv (b := sp1 + 16#64) (by rw [← hsp1]; bv_omega) $$ F2
  ihave F3 := ptsN_mv (b := sp1 + 24#64) (by rw [← hsp1]; bv_omega) $$ F3
  ihave F4 := ptsN_mv (b := sp1 + 32#64) (by rw [← hsp1]; bv_omega) $$ F4
  ihave F5 := ptsN_mv (b := sp1 + 40#64) (by rw [← hsp1]; bv_omega) $$ F5
  ihave F6 := ptsN_mv (b := sp1 + 48#64) (by rw [← hsp1]; bv_omega) $$ F6
  ihave F7 := ptsN_mv (b := sp1 + 56#64) (by rw [← hsp1]; bv_omega) $$ F7
  ihave F8 := ptsN_mv (b := sp1 + 64#64) (by rw [← hsp1]; bv_omega) $$ F8
  ihave F9 := ptsN_mv (b := sp1 + 72#64) (by rw [← hsp1]; bv_omega) $$ F9
  ihave F10 := ptsN_mv (b := sp1 + 80#64) (by rw [← hsp1]; bv_omega) $$ F10
  ihave F11 := ptsN_mv (b := sp1 + 88#64) (by rw [← hsp1]; bv_omega) $$ F11
  ihave F12 := ptsN_mv (b := sp1 + 96#64) (by rw [← hsp1]; bv_omega) $$ F12
  ihave F13 := ptsN_mv (b := sp1 + 104#64) (by rw [← hsp1]; bv_omega) $$ F13
  sl_step Hc with F8
  all_goals try (rfacts; bv_omega)
  rw [hclT 20 (by decide)]
  sl_regs q1 hq1
  rcarry hq1
  sl_step Hc with F7
  all_goals try (rfacts; bv_omega)
  rw [hclT 21 (by decide)]
  sl_regs q2 hq2
  rcarry hq2
  sl_step Hc with F6
  all_goals try (rfacts; bv_omega)
  rw [hclT 22 (by decide)]
  sl_regs q3 hq3
  rcarry hq3
  sl_step Hc with F5
  all_goals try (rfacts; bv_omega)
  rw [hclT 23 (by decide)]
  sl_regs q4 hq4
  rcarry hq4
  sl_step Hc
  sl_regs q5 hq5
  rcarry hq5
  sl_step Hc
  sl_regs q6 hq6
  rcarry hq6
  sl_step Hc
  sl_regs q7 hq7
  rcarry hq7
  sl_step Hc
  sl_regs q8 hq8
  rcarry hq8
  sl_step Hc with F11
  all_goals try (rfacts; bv_omega)
  rw [hclT 9 (by decide)]
  sl_regs q9 hq9
  rcarry hq9
  sl_step Hc with F10
  all_goals try (rfacts; bv_omega)
  rw [hclT 18 (by decide)]
  sl_regs q10 hq10
  rcarry hq10
  sl_step Hc with F9
  all_goals try (rfacts; bv_omega)
  rw [hclT 19 (by decide)]
  sl_regs q11 hq11
  rcarry hq11
  sl_step Hc with F4
  all_goals try (rfacts; bv_omega)
  rw [hclT 24 (by decide)]
  sl_regs q12 hq12
  rcarry hq12
  sl_step Hc with F3
  all_goals try (rfacts; bv_omega)
  rw [hclT 25 (by decide)]
  sl_regs q13 hq13
  rcarry hq13
  sl_step Hc with F2
  all_goals try (rfacts; bv_omega)
  rw [hclT 26 (by decide)]
  sl_regs q14 hq14
  rcarry hq14
  sl_step Hc with F1
  all_goals try (rfacts; bv_omega)
  rw [hclT 27 (by decide)]
  sl_regs q15 hq15
  rcarry hq15
  sl_step Hc with F13
  all_goals try (rfacts; bv_omega)
  rw [hclT 1 (by decide)]
  sl_regs q16 hq16
  rcarry hq16
  sl_step Hc with F12
  all_goals try (rfacts; bv_omega)
  rw [hclT 8 (by decide)]
  sl_regs q17 hq17
  rcarry hq17
  sl_step Hc
  sl_regs q18 hq18
  rcarry hq18
  sl_step Hc
  sl_regs q19 hq19
  rcarry hq19
  sl_step Hc
  sl_regs q20 hq20
  rcarry hq20
  sl_step Hc
  sl_regs q21 hq21
  rcarry hq21
  sl_step Hc
  sl_regs q22 hq22
  rcarry hq22
  sl_step Hc
  sl_regs q23 hq23
  rcarry hq23
  sl_step Hc
  sl_regs q24 hq24
  rcarry hq24
  sl_step Hc
  sl_regs q25 hq25
  rcarry hq25
  sl_step Hc
  sl_regs q26 hq26
  rcarry hq26
  sl_step Hc
  sl_regs q27 hq27
  rcarry hq27
  sl_step Hc
  sl_regs q28 hq28
  rcarry hq28
  have hnf : nfact e.i ≤ 16 := by unfold nfact NFACT; omega
  have hL := cf_loop (e := e) (Φ := Φ) (f := f) (fv := fv) (N := n - 14) (sp := sp1) (by omega) (by omega)
    (by rw [← hsp1]; bv_omega) (nfact e.i) 0 q28 s (by omega) (by simp only [nfact, NFACT, hfc]; omega)
    ⟨r0, r2, r3, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26⟩ r12 (by rw [r27]; rfl) (by omega)
  unfold gP at hL
  iapply hL $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [← hsp1]; bv_omega) rfl $$ HW
  iintro %x1 %hcl HW
  clear hL
  have r2' : x1 2 = sp1 := (hcl 2 (by decide)).trans r2
  have r0' : x1 0 = 0 := (hcl 0 (by decide)).trans r0
  have r3' : x1 3 = gpAddr := (hcl 3 (by decide)).trans r3
  have hclT' : Clobbers y x1 [2, 15, 12, 20, 23, 22, 21, 9, 18, 27, 19, 24, 25, 26, 1, 8, 5, 6, 7, 10, 11, 13, 14,
      16, 17, 28, 29, 30, 31] := Clobbers.trans (Clobbers.mono hclT (by decide)) (Clobbers.mono hcl (by decide))
  clear hcl hclT r0 r2 r3 r9 r10 r12 r15 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27
  have hclT := hclT'
  have r0 := r0'
  have r2 := r2'
  have r3 := r3'
  clear hclT' r0' r2' r3'
  sl_step Hc with F13
  all_goals try (rfacts; bv_omega)
  sl_regs z0 hz0
  rcarry hz0
  sl_step Hc with F12
  all_goals try (rfacts; bv_omega)
  sl_regs z1 hz1
  rcarry hz1
  sl_step Hc with F11
  all_goals try (rfacts; bv_omega)
  sl_regs z2 hz2
  rcarry hz2
  sl_step Hc with F10
  all_goals try (rfacts; bv_omega)
  sl_regs z3 hz3
  rcarry hz3
  sl_step Hc with F9
  all_goals try (rfacts; bv_omega)
  sl_regs z4 hz4
  rcarry hz4
  sl_step Hc with F8
  all_goals try (rfacts; bv_omega)
  sl_regs z5 hz5
  rcarry hz5
  sl_step Hc with F7
  all_goals try (rfacts; bv_omega)
  sl_regs z6 hz6
  rcarry hz6
  sl_step Hc with F6
  all_goals try (rfacts; bv_omega)
  sl_regs z7 hz7
  rcarry hz7
  sl_step Hc with F5
  all_goals try (rfacts; bv_omega)
  sl_regs z8 hz8
  rcarry hz8
  sl_step Hc with F4
  all_goals try (rfacts; bv_omega)
  sl_regs z9 hz9
  rcarry hz9
  sl_step Hc with F3
  all_goals try (rfacts; bv_omega)
  sl_regs z10 hz10
  rcarry hz10
  sl_step Hc with F2
  all_goals try (rfacts; bv_omega)
  sl_regs z11 hz11
  rcarry hz11
  sl_step Hc with F1
  all_goals try (rfacts; bv_omega)
  sl_regs z12 hz12
  rcarry hz12
  sl_step Hc
  sl_regs z13 hz13
  rcarry hz13
  sl_step Hc
  replace r2 : z13 2 = y 2 := by rw [r2, ← hsp1]; bv_omega
  rw [r1]
  iapply K $$ %z13 %⟨by rret, trivial⟩
  iapply (gW_push 14 (by omega) hn').2
  rw [show BitVec.ofNat 64 (8 * 14) = 112#64 from rfl]
  isplitl [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13]
  · iapply slots_succ.2
    isplitl [F0]; · iexists _; iexact F0
    iapply slots_succ.2
    isplitl [F1]; · iexists _; iapply ptsN_mv (by rw [← hsp1]; bv_omega) $$ F1
    iapply slots_succ.2
    isplitl [F2]; · iexists _; iapply ptsN_mv (by rw [← hsp1]; bv_omega) $$ F2
    iapply slots_succ.2
    isplitl [F3]; · iexists _; iapply ptsN_mv (by rw [← hsp1]; bv_omega) $$ F3
    iapply slots_succ.2
    isplitl [F4]; · iexists _; iapply ptsN_mv (by rw [← hsp1]; bv_omega) $$ F4
    iapply slots_succ.2
    isplitl [F5]; · iexists _; iapply ptsN_mv (by rw [← hsp1]; bv_omega) $$ F5
    iapply slots_succ.2
    isplitl [F6]; · iexists _; iapply ptsN_mv (by rw [← hsp1]; bv_omega) $$ F6
    iapply slots_succ.2
    isplitl [F7]; · iexists _; iapply ptsN_mv (by rw [← hsp1]; bv_omega) $$ F7
    iapply slots_succ.2
    isplitl [F8]; · iexists _; iapply ptsN_mv (by rw [← hsp1]; bv_omega) $$ F8
    iapply slots_succ.2
    isplitl [F9]; · iexists _; iapply ptsN_mv (by rw [← hsp1]; bv_omega) $$ F9
    iapply slots_succ.2
    isplitl [F10]; · iexists _; iapply ptsN_mv (by rw [← hsp1]; bv_omega) $$ F10
    iapply slots_succ.2
    isplitl [F11]; · iexists _; iapply ptsN_mv (by rw [← hsp1]; bv_omega) $$ F11
    iapply slots_succ.2
    isplitl [F12]; · iexists _; iapply ptsN_mv (by rw [← hsp1]; bv_omega) $$ F12
    iapply slots_succ.2
    isplitl [F13]; · iexists _; iapply ptsN_mv (by rw [← hsp1]; bv_omega) $$ F13
    iapply slots_zero
  · iapply gW_congr (by rw [← hsp1]; bv_omega) rfl $$ HW

end SafeJIT.Jit
