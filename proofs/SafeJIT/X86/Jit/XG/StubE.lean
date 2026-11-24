import SafeJIT.X86.Jit.XG.StubD

/-! `gen_stub` (`src/x86_64/jit.c`), part 5: from the guard loop's exit (`0x40d084`): the slot count
`min(depth[pc] - spb, NPOOL)`, the materialize loop and the rest. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem vsarith_le_flags (x y : BitVec 32) :
    (BitVec.ofBool (x - y == 0) = 1#1 ∨ BitVec.ofBool (x - y).msb ≠ BitVec.ofBool (x.ssubOverflow y)) ↔
      x.toInt ≤ y.toInt := by
  have : (BitVec.ofBool (x - y == 0) = 1#1 ∨ BitVec.ofBool (x - y).msb ≠ BitVec.ofBool (x.ssubOverflow y)) ↔
      x.sle y = true := by bv_decide
  rw [this, BitVec.sle_eq_decide]; simp
theorem vsarith_test_flags (x : BitVec 32) :
    (BitVec.ofBool (x == 0) = 1#1 ∨ BitVec.ofBool x.msb ≠ 0) ↔ x.toInt ≤ 0 := by
  have : (BitVec.ofBool (x == 0) = 1#1 ∨ BitVec.ofBool x.msb ≠ 0) ↔ x.sle 0#32 = true := by bv_decide
  rw [this, BitVec.sle_eq_decide]; simp
theorem vsarith_ofNat_toInt (m : Nat) (h : m < 2 ^ 31) : (BitVec.ofNat 32 m).toInt = m := by
  rw [BitVec.toInt_ofNat']; rw [Int.bmod_eq_of_le] <;> simp <;> omega
theorem vsarith_xst_sub (D : BitVec 16) (b : Nat) (hD : 0 ≤ D.toInt) (hb : b < 2 ^ 31) :
    (D.signExtend 32 - BitVec.ofNat 32 b).toInt = D.toInt - b := by
  have := BitVec.toInt_lt (x := D)
  rw [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by decide), vsarith_ofNat_toInt b hb]
  simp at this
  rw [Int.bmod_eq_of_le] <;> omega
theorem vsarith_toInt_eq (x : BitVec 32) (m : Nat) (h : m < 2 ^ 31) (hx : x.toInt = m) : x = BitVec.ofNat 32 m := by
  apply BitVec.eq_of_toInt_eq; rw [hx, vsarith_ofNat_toInt m h]

variable [G : EngineGS]

section
variable [SafeJIT.Holds materialize_spec.Stmt] [SafeJIT.Holds branch_fwd_spec.Stmt] [SafeJIT.Holds li_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- From `0x40d084` to the end of `gen_stub`. -/
theorem vsarith_xst_run {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s0 : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc o : Nat}
    (hn : 50 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d084#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 o) (h13 : (f .GPR)[13]! = BitVec.ofNat 64 pc)
    (ho : o + 4 ≤ s0.buf.length) (hpc : pc < e.fi.fc.len) (hd0 : 0 ≤ e.i.fc.depthAt pc)
    (hl : s0.buf.length + 224 < 2 ^ 29)
    (hk : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40d010#64 xstCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s0 -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[14]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        { s0 with buf := xstFin (s0.buf ++ vsarith_stubB e.i s0.spb s0.spk s0.spa s0.spb (vsarith_stC e.i s0 pc) ++
          Jit.liB 0 pc ++ Jit.liB 1 (e.i.fc.depthAt pc)) s0.deoptExit o })) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P1 P2 P3 P4 P5 Hr Hk
  have q3 := h3
  have q4 := h4
  have q5 := h5
  have q13 := h13
  have qk := hk
  clear h3 h4 h5 h13 hk
  generalize hG0 : f .GPR = G0 at *
  -- mov (%rbx),%rax
  ihave ⟨Hfn, Kfn⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try rw [q3]
  all_goals try pside
  rw [← ptsN_eq_bytes 8 e.j e.fp]
  ihave HW := Kfn $$ Hfn
  -- mov 0x190(%rbx),%esi
  ihave ⟨%hv, Hspb, Hspk, Hspa, Kv⟩ := vsarith_xst_vopen $$ HW
  rw [ptsN_eq_bytes 4 (e.j + 400#64)]
  xstep Hc with Hspb (v := BitVec.ofNat 32 s0.spb)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [q3])
  all_goals try rw [q3]
  all_goals try pside
  rw [← ptsN_eq_bytes 4 (e.j + 400#64)]
  ihave HW := Kv $$ Hspb Hspk Hspa
  -- mov $4,%r14d
  xstep Hc
  -- mov 0x40(%rax),%rax
  ihave #Hfr := gP_fn $$ HP
  unfold fnRo
  icases Hfr with ⟨%hwf, -, -, -, -, -, -, -, #Hdp, -, -, -, -, #Hdep, -, -⟩
  have hdl : e.fi.fc.depth.length = e.fi.fc.len := hwf.1.2.2.2.2.1
  rw [ptsN_eq_bytes 8 (e.fp + 64#64) e.fi.depthP]
  xstep Hc with Hdp (v := e.fi.depthP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have hpc2 : pc < e.fi.fc.depth.length := by omega
  ihave #Hd := xst_halfs_get (a := e.fi.depthP) (pm := rwPerm) e.fi.fc.depth pc hpc2 $$ Hdep
  have ha : e.fi.depthP + BitVec.ofNat 64 (2 * pc) = e.fi.depthP + BitVec.ofNat 64 pc <<< 1#2 := by
    rw [BitVec.shiftLeft_eq']; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [ha]
  -- movswl (%rax,%r13,2),%eax
  xstep Hc with Hd (v := e.fi.fc.depth[pc])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [q13])
  all_goals try rw [q13]
  all_goals try (have := (huser 0 (by simp [bytesOf])).canonical
                 rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
  all_goals try (exact hdat.loadW hfit)
  all_goals try (have := hdat.readable hfit rfl (n := 2) (off := 0) (by simp [bytesOf])
                 rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
  have a0 : gpr32 f 0 = e.fi.fc.depth[pc].signExtend 32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have a6 : gpr32 f 6 = BitVec.ofNat 32 s0.spb := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  -- sub %esi,%eax
  xstep Hc
  simp only [a0, a6] at hgpr hzf hsf hpf hcf hof
  clear a0 a6
  generalize hX : e.fi.fc.depth[pc].signExtend 32 - BitVec.ofNat 32 s0.spb = X at *
  have b0 : gpr32 f 0 = X := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have b14 : gpr32 f 14 = 4#32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  -- cmp %r14d,%eax
  xstep Hc
  simp only [b0, b14] at hzf hsf hpf hcf hof
  have c0 : gpr32 f 0 = X := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have c14 : gpr32 f 14 = 4#32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  -- cmovle %eax,%r14d
  xstep Hc
  simp only [c0, c14] at hgpr
  -- xor %r12d,%r12d
  xstep Hc
  have d0 : gpr32 f 0 = X := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  -- test %eax,%eax; jle 0x40d0e0
  xstep Hc
  xstep Hc
  simp only [d0] at hrip
  have hspb : s0.spb < 2 ^ 31 := hv.2.1
  have hd : e.i.fc.depthAt pc = e.fi.fc.depth[pc].toInt := by
    rw [e.hfc]; unfold FnCode.depthAt; rw [if_pos hpc]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpc2]
  have hd15 : e.i.fc.depthAt pc < 2 ^ 15 := by
    rw [hd]; have := BitVec.toInt_lt (x := e.fi.fc.depth[pc]); simp at this; omega
  have hXt : X.toInt = e.i.fc.depthAt pc - s0.spb := by
    rw [← hX, vsarith_xst_sub _ _ (by rw [← hd]; exact hd0) hspb, hd]
  have e4 : (f .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q4
  have e3 : (f .GPR)[3]! = e.j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q3
  have e5 : (f .GPR)[5]! = BitVec.ofNat 64 o := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q5
  have e13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q13
  have e15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact qk
  have e12 : (f .GPR)[12]! = BitVec.ofNat 64 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; try rfl
  have e6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 s0.spb := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hS0 : vsarith_xstS e.i s0 0 = s0 := by
    simp only [vsarith_xstS, vsarith_stubB, List.append_nil]
  have hW0 : xgW e (n - 5) (sp - 40) s0 ⊢ xgW e (n - 5) (sp - 40) (vsarith_xstS e.i s0 0) := by rw [hS0]
  ihave HW := hW0 $$ HW
  have hsl := vsarith_stubB_len e.i s0.spb s0.spk s0.spa (vsarith_stC e.i s0 pc) s0.spb
  have hc4 : vsarith_stC e.i s0 pc ≤ 4 := by unfold vsarith_stC Jit.NPOOL; omega
  have hsl' : (vsarith_stubB e.i s0.spb s0.spk s0.spa s0.spb (vsarith_stC e.i s0 pc)).length ≤ 96 :=
    Nat.le_trans hsl (Nat.mul_le_mul_left 24 hc4)
  have hfin : ({ vsarith_xstS e.i s0 (vsarith_stC e.i s0 pc) with
      buf := xstFin ((vsarith_xstS e.i s0 (vsarith_stC e.i s0 pc)).buf ++ Jit.liB 0 pc ++
        Jit.liB 1 (e.i.fc.depthAt pc)) (vsarith_xstS e.i s0 (vsarith_stC e.i s0 pc)).deoptExit o } : Jit.JS) =
      { s0 with buf := xstFin (s0.buf ++ vsarith_stubB e.i s0.spb s0.spk s0.spa s0.spb (vsarith_stC e.i s0 pc) ++
          Jit.liB 0 pc ++ Jit.liB 1 (e.i.fc.depthAt pc)) s0.deoptExit o } := rfl
  rw [← hfin]
  by_cases ht : X.toInt ≤ 0
  · rw [if_pos ((vsarith_test_flags X).2 ht)] at hrip
    have hc0 : vsarith_stC e.i s0 pc = 0 := by unfold vsarith_stC; omega
    rw [hc0]
    iapply (xst_mid (s1 := vsarith_xstS e.i s0 0) hn hcfg hrip e4 hsp hal hs8 e3 e5 e13
      (by simp only [vsarith_xstS, vsarith_stubB, List.append_nil]; omega) hpc
      (by simp only [vsarith_xstS, vsarith_stubB, List.append_nil]; omega) e15 hpm)
      $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk
  rw [if_neg (mt (vsarith_test_flags X).1 ht)] at hrip
  have hcp : 1 ≤ vsarith_stC e.i s0 pc := by unfold vsarith_stC Jit.NPOOL; omega
  have e14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 (vsarith_stC e.i s0 pc) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have h4t : (4#32 : BitVec 32).toInt = 4 := by decide
    by_cases h4' : X.toInt ≤ 4
    · rw [if_pos ((vsarith_le_flags X 4#32).2 (by omega)), vsarith_toInt_eq X (vsarith_stC e.i s0 pc)
        (by omega) (by unfold vsarith_stC Jit.NPOOL; omega)]
      apply BitVec.eq_of_toNat_eq; simp
    · rw [if_neg (mt (vsarith_le_flags X 4#32).1 (by omega)),
        show vsarith_stC e.i s0 pc = 4 by unfold vsarith_stC Jit.NPOOL; omega]
      rfl
  iapply (vsarith_xst_mloop (s0 := s0) (c := vsarith_stC e.i s0 pc) hn hal hs8 hc4
    (by unfold vsarith_stC at *; omega) hl (vsarith_stC e.i s0 pc - 1) 0 f (by omega) hcfg hrip e4 e3 e12 e6 e14)
    $$ Hc HP HW
  iintro %g %⟨cg, pg, g4, gk⟩ HW
  iapply (xst_mid (s1 := vsarith_xstS e.i s0 (vsarith_stC e.i s0 pc)) hn cg pg g4 hsp hal hs8
    (by rw [gk 3 (by decide) (by decide)]; exact e3) (by rw [gk 5 (by decide) (by decide)]; exact e5)
    (by rw [gk 13 (by decide) (by decide)]; exact e13)
    (by simp only [vsarith_xstS, List.length_append]; omega) hpc
    (by simp only [vsarith_xstS, List.length_append]; omega) (by rw [gk 15 (by decide) (by decide)]; exact e15) hpm)
    $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk

end

end SafeJIT.X86.Sep
