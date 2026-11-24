import SafeJIT.X86.Jit.XG.SetLocalB

/-! `gen_set_local`: the `ssrc` loop, the `ltype` update and the epilogue (from `0x40ed38`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem vsl_fa1 (ps : BitVec 64) (D : Nat) :
    ps + BitVec.ofNat 64 (D + 1) + 18446744073709551615#64 = ps + BitVec.ofNat 64 D := by
  rw [show BitVec.ofNat 64 (D + 1) = BitVec.ofNat 64 D + 1#64 by
    apply BitVec.eq_of_toNat_eq; simp]
  bv_omega

variable [G : EngineGS]

set_option maxHeartbeats 16000000 in
/-- From `0x40ed6e` (after the `ssrc` loop): the `ltype` update and the epilogue. -/
theorem vsl_sl_fin {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s2 : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {l D : Nat}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40ed6e#64) (hR : vslSlR e sp l D (f .GPR))
    (hs8 : 8 * n ≤ sp.toNat) (hpm : pm.r = true)
    (hD : D + 1 ≤ e.fi.fc.maxStack) (hlo : l < e.fi.fc.nlocals) :
    ⊢ codeAt 0x40ec60#64 vslSlCode -∗ xgW e (n - 9) (sp - 72) s2 -∗ slots (sp - 72) 3 -∗
      ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp { s2 with ltype := s2.ltype.set l (s2.stype.getD D 0) })) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW Hs P3 P5 P12 P13 P14 P15 Hr Hk
  have hms := e.hms
  obtain ⟨r4, r13, r3, r12, r5, r14⟩ := hR
  generalize hG : f .GPR = G0 at *
  ihave ⟨%htl, HT, HW⟩ := xgW_types $$ HW
  unfold xjTypes
  ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
  have hDs : D < s2.stype.length := by rw [htl.1, e.hfc]; omega
  have hll : l < s2.ltype.length := by rw [htl.2.2.1, e.hfc]; omega
  -- mov 0x140(%r13),%rax
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [r13])
  all_goals try pside
  -- movzbl -1(%rax,%rbp,1),%edx
  ihave ⟨Pk, Ms⟩ := xg_mset8 (k := D) (by simp; omega) $$ Ms
  have hv : (s2.stype.map (BitVec.ofNat 8))[D]'(by simp; omega) = BitVec.ofNat 8 s2.stype[D] := by
    simp only [List.getElem_map]
  rw [hv, ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 D) _]
  xstep Hc with Pk (v := (BitVec.ofNat 8 s2.stype[D] : BitVec (8 * 1)))
  all_goals try (rw [r5, vsl_fa1])
  all_goals try pside
  ihave Pk := ptsN_of_bytes $$ Pk
  ihave Ms := Ms $$ Pk
  have a4 : (f .GPR)[4]! = sp - 72 := by xreg; exact r4
  have a13 : (f .GPR)[13]! = e.j := by xreg; exact r13
  have a12 : (f .GPR)[12]! = BitVec.ofNat 64 l := by xreg; exact r12
  have a2 : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 8 s2.stype[D]) := by xreg
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov 0x150(%r13),%rax
  rw [ptsN_eq_bytes 8 (e.j + 336#64) pl]
  xstep Hc with Ppl (v := pl)
  all_goals try (rw [a13])
  all_goals try pside
  have hgd : s2.stype.getD D 0 = s2.stype[D] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hDs]
  have hd8 : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 8 s2.stype[D])) =
      BitVec.ofNat 8 (s2.stype.getD D 0) := by
    rw [hgd]; apply BitVec.eq_of_toNat_eq; simp
  -- mov %dl,(%rax,%r12,1)
  ihave ⟨Pl, Ml⟩ := xg_mset8 (k := l) (by simp; omega) $$ Ml
  rw [ptsN_eq_bytes 1 (pl + BitVec.ofNat 64 l) _]
  xstep Hc with Pl writes (bytesOf 1 ((BitVec.ofNat 8 (s2.stype.getD D 0) : BitVec 8) : BitVec (8 * 1)))
  all_goals try (rw [a12])
  all_goals try (rw [a2, hd8])
  all_goals try pside
  ihave Pl := ptsN_of_bytes $$ Pl
  ihave Ml := Ml $$ Pl
  have b4 : (f .GPR)[4]! = sp - 72 := by xreg; exact a4
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  -- add $0x18,%rsp
  xstep Hc
  have c4 : (f .GPR)[4]! = sp - 48 := by xreg; rw [b4]; bv_omega
  clear hgpr
  generalize hG3 : f .GPR = G3 at *
  -- pop %rbx
  rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!]
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [c4])
  all_goals try mside
  have d4 : (f .GPR)[4]! = sp - 40 := by xreg; rw [c4]; bv_omega
  have d3 : (f .GPR)[3]! = Gr[3]! := by xreg
  clear hgpr
  generalize hG4 : f .GPR = G4 at *
  -- pop %rbp
  rw [ptsN_eq_bytes 8 (sp - 40) Gr[5]!]
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (rw [d4])
  all_goals try mside
  have e4 : (f .GPR)[4]! = sp - 32 := by xreg; rw [d4]; bv_omega
  have e3 : (f .GPR)[3]! = Gr[3]! := by xreg; exact d3
  have e5 : (f .GPR)[5]! = Gr[5]! := by xreg
  clear hgpr
  generalize hG5 : f .GPR = G5 at *
  -- pop %r12
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[12]!]
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (rw [e4])
  all_goals try mside
  have g4 : (f .GPR)[4]! = sp - 24 := by xreg; rw [e4]; bv_omega
  have g3 : (f .GPR)[3]! = Gr[3]! := by xreg; exact e3
  have g5 : (f .GPR)[5]! = Gr[5]! := by xreg; exact e5
  have g12 : (f .GPR)[12]! = Gr[12]! := by xreg
  clear hgpr
  generalize hG6 : f .GPR = G6 at *
  -- pop %r13
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[13]!]
  xstep Hc with P13 (v := Gr[13]!)
  all_goals try (rw [g4])
  all_goals try mside
  have h4 : (f .GPR)[4]! = sp - 16 := by xreg; rw [g4]; bv_omega
  have h3 : (f .GPR)[3]! = Gr[3]! := by xreg; exact g3
  have h5 : (f .GPR)[5]! = Gr[5]! := by xreg; exact g5
  have h12 : (f .GPR)[12]! = Gr[12]! := by xreg; exact g12
  have h13 : (f .GPR)[13]! = Gr[13]! := by xreg
  clear hgpr
  generalize hG7 : f .GPR = G7 at *
  -- pop %r14
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[14]!]
  xstep Hc with P14 (v := Gr[14]!)
  all_goals try (rw [h4])
  all_goals try mside
  have i4 : (f .GPR)[4]! = sp - 8 := by xreg; rw [h4]; bv_omega
  have i3 : (f .GPR)[3]! = Gr[3]! := by xreg; exact h3
  have i5 : (f .GPR)[5]! = Gr[5]! := by xreg; exact h5
  have i12 : (f .GPR)[12]! = Gr[12]! := by xreg; exact h12
  have i13 : (f .GPR)[13]! = Gr[13]! := by xreg; exact h13
  have i14 : (f .GPR)[14]! = Gr[14]! := by xreg
  clear hgpr
  generalize hG8 : f .GPR = G8 at *
  -- pop %r15
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[15]!]
  xstep Hc with P15 (v := Gr[15]!)
  all_goals try (rw [i4])
  all_goals try mside
  have t4 : (f .GPR)[4]! = sp := by xreg; rw [i4]; bv_omega
  have tk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · xreg; exact i3
    · xreg; exact i5
    · xreg; exact i12
    · xreg; exact i13
    · xreg; exact i14
    · xreg
  clear hgpr
  generalize hG9 : f .GPR = G9 at *
  -- ret
  xstep Hc with Hr (v := ra)
  all_goals try (rw [t4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, t4]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), tk i hi]
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P3 := slots_of_ptsN $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P5 := slots_of_ptsN $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P12 := slots_of_ptsN $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  ihave P13 := slots_of_ptsN $$ P13
  ihave P14 := ptsN_of_bytes $$ P14
  ihave P14 := slots_of_ptsN $$ P14
  ihave P15 := ptsN_of_bytes $$ P15
  ihave P15 := slots_of_ptsN $$ P15
  iapply Hk $$ %f %hret [-Hr] Hr
  isplitr
  · ipureintro; trivial
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppl := ptsN_of_bytes $$ Ppl
  have hMs : mblock ps s2.stype.length ((s2.stype.map (BitVec.ofNat 8)).set D (BitVec.ofNat 8 s2.stype[D])) =
      mblock ps s2.stype.length (s2.stype.map (BitVec.ofNat 8)) := by
    rw [← hv, List.set_getElem_self]
  ihave Ms := xg_cv hMs $$ Ms
  have hMl : mblock pl s2.ltype.length ((s2.ltype.map (BitVec.ofNat 8)).set l (BitVec.ofNat 8 (s2.stype.getD D 0))) =
      mblock pl (s2.ltype.set l (s2.stype.getD D 0)).length
        ((s2.ltype.set l (s2.stype.getD D 0)).map (BitVec.ofNat 8)) := by simp [List.map_set]
  ihave Ml := xg_cv hMl $$ Ml
  have hinv' : xjTyInv s2.stype s2.ssrc (s2.ltype.set l (s2.stype.getD D 0)) := by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hinv
    refine ⟨t1, t2, by simpa using t3, by simpa using t4, t5, ?_, by simpa using t7⟩
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact t6 x hx
    · rw [hgd]; exact t5 _ (List.getElem_mem _)
  iapply (xgW_pop (e := e) (sp := sp) (n := n) 9 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 9) = sp - 72 from rfl]
  isplitl [Hs P3 P5 P12 P13 P14 P15]
  · iapply (slots_split (a := sp - 72) (b := sp - 48) 3 6 (by bv_omega)).2
    iframe Hs
    iapply (slots_split (a := sp - 48) (b := sp - 40) 1 5 (by bv_omega)).2
    iframe P3
    iapply (slots_split (a := sp - 40) (b := sp - 32) 1 4 (by bv_omega)).2
    iframe P5
    iapply (slots_split (a := sp - 32) (b := sp - 24) 1 3 (by bv_omega)).2
    iframe P12
    iapply (slots_split (a := sp - 24) (b := sp - 16) 1 2 (by bv_omega)).2
    iframe P13
    iapply (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).2
    iframe P14 P15
  iapply HW
  · ipureintro; simp
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact hinv'
  iframe

set_option maxHeartbeats 16000000 in
/-- From `0x40ed38` (after the store): the `ssrc` loop, the `ltype` update and the epilogue. -/
theorem vsl_sl_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s2 : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {l D : Nat}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40ed38#64) (hR : vslSlR e sp l D (f .GPR))
    (hs8 : 8 * n ≤ sp.toNat) (hpm : pm.r = true)
    (hD : D + 1 ≤ e.fi.fc.maxStack) (hlo : l < e.fi.fc.nlocals) :
    ⊢ codeAt 0x40ec60#64 vslSlCode -∗ xgW e (n - 9) (sp - 72) s2 -∗ slots (sp - 72) 3 -∗
      ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (vslSlPost s2 l D))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW Hs P3 P5 P12 P13 P14 P15 Hr Hk
  have hms := e.hms
  have hnl := e.hnl
  generalize hG : f .GPR = G0 at *
  have e14 : gpr32 f 14 = BitVec.ofNat 32 D := by
    unfold gpr32; rw [hG, hR.2.2.2.2.2]; apply BitVec.eq_of_toNat_eq; simp
  -- test %r14d,%r14d; jle
  xstep Hc
  rw [e14] at hzf hsf
  xstep Hc
  have hRf : vslSlR e sp l D (f .GPR) := by
    have hq : f .GPR = G0 := by assumption
    rw [hq]; exact hR
  clear hR
  rcases Nat.eq_zero_or_pos D with rfl | hDp
  · rw [if_pos (by decide)] at hrip
    rw [show vslSlPost s2 l 0 = { s2 with ltype := s2.ltype.set l (s2.stype.getD 0 0) } by
      unfold vslSlPost; rw [vslUpd_zero]]
    iapply (vsl_sl_fin (D := 0) (s2 := s2) hn hcfg hrip hRf hs8 hpm hD hlo) $$ Hc HW Hs P3 P5 P12 P13 P14 P15 Hr Hk
  · rw [if_neg (by
      have : ¬ (BitVec.ofNat 32 D == 0) = true := by
        simp only [beq_iff_eq]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hm : (BitVec.ofNat 32 D).msb = false := by
        rw [BitVec.msb_eq_decide]; simp; omega
      rw [show (BitVec.ofNat 32 D == 0) = false from by simpa using this, hm]; decide)] at hrip
    clear hgpr
    generalize hG1 : f .GPR = G1 at *
    obtain ⟨r4, r13, r3, r12, r5, r14⟩ := hRf
    ihave ⟨%htl, HT, HW⟩ := xgW_types $$ HW
    unfold xjTypes
    ihave ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩ := HT
    have hDs : D ≤ s2.ssrc.length := by rw [htl.2.1, e.hfc]; omega
    rw [ptsN_eq_bytes 8 (e.j + 328#64) pq]
    xstep Hc with Ppq (v := pq)
    all_goals try (rw [r13])
    all_goals try pside
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have q : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = G1[i]! := by
      intro i i0 i1 i2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have q2 : (f .GPR)[2]! = pq + BitVec.ofNat 64 (4 * 0) := by xreg; simp
    have q0 : (f .GPR)[0]! = pq + BitVec.ofNat 64 (4 * 0 + 4) := by xreg
    have q1 : (f .GPR)[1]! = pq + BitVec.ofNat 64 (4 * D) := by
      xreg; rw [r5]; exact vsl_sl_rcx pq hDp (by omega)
    have q3 : (f .GPR)[3]! = BitVec.ofNat 64 l := by rw [q 3 (by decide) (by decide) (by decide)]; exact r3
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hinv
    have hMq : mblock pq (4 * s2.ssrc.length) (xjI32 (s2.ssrc.map (BitVec.ofInt 32))) =
        mblock pq (4 * s2.ssrc.length) (xjI32 ((vslUpd s2.ssrc l 0).map (BitVec.ofInt 32))) := by
      rw [vslUpd_zero]
    ihave Mq := xg_cv hMq $$ Mq
    iapply (vsl_sl_loop (q := pq) (ss := s2.ssrc) (l := l) (D := D) (by omega)
      (fun v hv => ⟨(t7 v hv).1, by have := (t7 v hv).2; omega⟩) hDs (by omega)
      (D - 1) 0 f (by omega) hcfg hrip q2 q0 q1 q3) $$ Hc Mq
    iintro %g' %⟨hcg, hrg, hfg⟩ Mq
    have b : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (g' .GPR)[i]! = G1[i]! := fun i i0 i1 i2 => by
      rw [hfg i i0 i2, q i i0 i1 i2]
    have hRg : vslSlR e sp l D (g' .GPR) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [b 4 (by decide) (by decide) (by decide)]; exact r4
      · rw [b 13 (by decide) (by decide) (by decide)]; exact r13
      · rw [b 3 (by decide) (by decide) (by decide)]; exact r3
      · rw [b 12 (by decide) (by decide) (by decide)]; exact r12
      · rw [b 5 (by decide) (by decide) (by decide)]; exact r5
      · rw [b 14 (by decide) (by decide) (by decide)]; exact r14
    rw [show vslSlPost s2 l D = { ({ s2 with ssrc := vslUpd s2.ssrc l D } : Jit.JS) with
      ltype := s2.ltype.set l (s2.stype.getD D 0) } from rfl]
    iapply (vsl_sl_fin (D := D) (s2 := { s2 with ssrc := vslUpd s2.ssrc l D }) hn hcg hrg hRg hs8 hpm hD hlo)
      $$ Hc [HW Pps Ppq Ppl Ms Mq Ml] Hs P3 P5 P12 P13 P14 P15 Hr Hk
    iapply HW
    · ipureintro; simp [vslUpd_length]
    iexists ps, pq, pl
    isplitr
    · ipureintro; exact vslUpd_inv ⟨t1, t2, t3, t4, t5, t6, t7⟩
    ihave Ppq := ptsN_of_bytes $$ Ppq
    rw [vslUpd_length]
    iframe

end SafeJIT.X86.Sep
