import SafeJITX86.Jit.XG.GenStepB
import SafeJITX86.BridgeSetccMem

/-! `gen_step`, part C: from the loop head (`0x41116b`): `head[pc] = len`, `gen_insn`, the
fall-through flag, `gen_stub` and the clearing of the operand bytes (part B). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `head`, updated in place. -/
theorem xgs_hd {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜XTL e.i s ∧ s.buf.length < 2 ^ 29 ∧ ∀ v ∈ s.head, -1 ≤ v ∧ v < 2 ^ 31⌝ ∗
      ptsN (e.j + 368#64) (.own 1) rwPerm 8 e.hdp ∗
      mblock e.hdp (4 * s.head.length) (xjI32 (s.head.map (BitVec.ofInt 32))) ∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      (∀ hd : List Int, ⌜hd.length = s.head.length ∧ (∀ v ∈ hd, -1 ≤ v ∧ v < 2 ^ 31) ∧
          ∀ v ∈ hd, v ≤ s.buf.length⌝ -∗
        ptsN (e.j + 368#64) (.own 1) rwPerm 8 e.hdp -∗
        mblock e.hdp (4 * hd.length) (xjI32 (hd.map (BitVec.ofInt 32))) -∗
        ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        xgW e n sp { s with head := hd }) := by
  unfold xgW xgR xjLoop xjSt xjBuf
  iintro ⟨%hk, Hs, Hos, ⟨%hfx, ⟨%b, %cap, %hb, H8, H16, H20, Hg⟩, HS⟩, Hfn,
    ⟨%nf, %fl, %hnf, H352, Hlf, H360, Hnf, H368, Hhd, H376⟩, Hfb, %ht⟩
  isplitr; · ipureintro; exact ⟨ht, hb.2, hnf.2⟩
  iframe H368 Hhd H16
  iintro %hd ⟨%h1, %h2, %h3⟩ H368 Hhd H16
  iframe Hs Hos HS Hfn Hfb
  obtain ⟨t1, t2, t3, t4, t5, ⟨p1, p2, p3, p4, p5⟩⟩ := ht
  isplitr; · ipureintro; exact hk
  isplitl [H8 H16 H20 Hg]
  · isplitr; · ipureintro; exact hfx
    iexists b, cap; iframe H8 H16 H20 Hg; ipureintro; exact hb
  isplitl [H352 Hlf H360 Hnf H368 Hhd H376]
  · iexists nf, fl; iframe H352 Hlf H360 Hnf H368 Hhd H376; ipureintro; exact ⟨hnf.1, h2⟩
  ipureintro; exact ⟨t1, t2, t3, t4, h1 ▸ t5, ⟨p1, p2, p3, p4, h3⟩⟩

/-- `falls`, any value. -/
theorem xgs_fl {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ∃ fl : BitVec 8, ptsN (e.j + 376#64) (.own 1) rwPerm 1 fl ∗
      (∀ fl' : BitVec 8, ptsN (e.j + 376#64) (.own 1) rwPerm 1 fl' -∗ xgW e n sp s) := by
  unfold xgW xgR xjLoop
  iintro ⟨%hk, Hs, Hos, HS, Hfn, ⟨%nf, %fl, %hnf, H352, Hlf, H360, Hnf, H368, Hhd, H376⟩, Hfb, %ht⟩
  iexists fl
  iframe H376
  iintro %fl' H376
  iframe Hs Hos HS Hfn Hfb
  isplitr; · ipureintro; exact hk
  isplitl [H352 Hlf H360 Hnf H368 Hhd H376]
  · iexists nf, fl'; iframe H352 Hlf H360 Hnf H368 Hhd H376; ipureintro; exact hnf
  ipureintro; exact ht

/-- `lf[pc]`, read only. -/
theorem xgs_lf {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} {pc : Nat} (h : pc < e.i.lf.length) :
    xgW e n sp s ⊢ ptsN (e.j + 352#64) (.own 1) rwPerm 8 e.lfp ∗
      ptsN (e.lfp + BitVec.ofNat 64 (8 * pc)) (.own 1) rwPerm 8 e.i.lf[pc] ∗
      (ptsN (e.j + 352#64) (.own 1) rwPerm 8 e.lfp -∗
        ptsN (e.lfp + BitVec.ofNat 64 (8 * pc)) (.own 1) rwPerm 8 e.i.lf[pc] -∗ xgW e n sp s) := by
  unfold xgW xgR xjLoop
  iintro ⟨%hk, Hs, Hos, HS, Hfn, ⟨%nf, %fl, %hnf, H352, Hlf, H360, Hnf, H368, Hhd, H376⟩, Hfb, %ht⟩
  unfold mblock
  icases Hlf with ⟨%hm, M1, M2, M3⟩
  have e := arr_elem (HG := ⟨default⟩) (dq := .own 1) (p := rwPerm) e.i.lf [] pc e.lfp h
  rw [List.append_nil] at e
  ihave ⟨Hx, Kx⟩ := e $$ M3
  iframe H352 Hx
  iintro H352 Hx
  ihave M3 := Kx $$ Hx
  iframe Hs Hos HS Hfn Hfb
  isplitr; · ipureintro; exact hk
  isplitl [H352 M1 M2 M3 H360 Hnf H368 Hhd H376]
  · iexists nf, fl; iframe H352 H360 Hnf H368 Hhd H376
    isplitr; · ipureintro; exact hnf
    iframe M1 M2 M3; ipureintro; exact hm
  ipureintro; exact ht


theorem xgs_opSize_le (op : Nat) : opSize op ≤ 3 := by
  simp only [opSize, opArgBytes]; split <;> (try split) <;> omega

section
variable [SafeJIT.Holds gen_insn_spec.Stmt] [SafeJIT.Holds gen_stub_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- From the loop head (`0x41116b`) to the return. -/
theorem xgs_post {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {t : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc : Nat} {R : Nat × Jit.JS}
    (hn : 74 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x41116b#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hpm : pm.r = true)
    (h3 : (f .GPR)[3]! = e.j) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 pc) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 pc)
    (h9 : (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc))
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc))
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)))
    (hWW : e.fi.fc.WalkWF) (hw : e.fi.fc.Walk pc) (hpc : pc < e.fi.fc.len)
    (hl : t.buf.length + 16384 < 2 ^ 29) (hF : t.fix.length < 2 ^ 26)
    (hR : R = (opSize (e.fi.fc.byte pc) + (Jit.jexec (Jit.genInsn pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc)) e.i
        { t with head := t.head.set pc t.buf.length }).1,
      let r := Jit.jexec (Jit.genInsn pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc)) e.i
        { t with head := t.head.set pc t.buf.length }
      let U := (Jit.jexec (Jit.genStub pc) e.i r.2).2
      { U with pcMap := Jit.xgsClr U.pcMap (pc + 1) (opSize (e.fi.fc.byte pc) + r.1 - 1) })) :
    ⊢ codeAt 0x4110b0#64 xgsCode -∗ gP e Φ -∗ slots (sp - 72) 3 -∗ xgW e (n - 9) (sp - 72) t -∗
      xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs HW Hfr
  obtain ⟨hop45, hpcop, hd0⟩ := hWW pc hw hpc
  have hlen := e.hlen
  ihave ⟨⟨%htl, %hbl, %hhv⟩, H368, Hm, H16, K⟩ := xgs_hd $$ HW
  generalize hG : f .GPR = G0 at *
  -- mov 0x10(%rbx),%edx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 t.buf.length)]
  xstep Hc with H16 (v := BitVec.ofNat 32 t.buf.length)
  all_goals try (rw [h3])
  all_goals try pside
  rw [← ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 t.buf.length)]
  have a2 : (f .GPR)[2]! = BitVec.ofNat 64 t.buf.length := by xreg; apply BitVec.eq_of_toNat_eq; simp; omega
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have a4 : (f .GPR)[4]! = sp - 72 := by xreg; exact h4
  have a5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact h5
  have a12 : (f .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact h12
  have a9 : (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by xreg; exact h9
  have a1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact h1
  have a13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact h13
  clear hgpr
  generalize hG1 : f .GPR = G1 at a1 a2 a3 a4 a5 a9 a12 a13
  -- mov 0x170(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 368#64) e.hdp]
  xstep Hc with H368 (v := e.hdp)
  all_goals try (rw [a3])
  all_goals try pside
  rw [← ptsN_eq_bytes 8 (e.j + 368#64) e.hdp]
  have c0 : (f .GPR)[0]! = e.hdp := by xreg
  have c2 : (f .GPR)[2]! = BitVec.ofNat 64 t.buf.length := by xreg; exact a2
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact a3
  have c4 : (f .GPR)[4]! = sp - 72 := by xreg; exact a4
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact a5
  have c12 : (f .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact a12
  have c9 : (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by xreg; exact a9
  have c1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact a1
  have c13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact a13
  clear hgpr
  generalize hG1b : f .GPR = G1b at c0 c1 c2 c3 c4 c5 c9 c12 c13
  -- mov %ebp,%esi; mov %rbx,%rdi; and $-5,%r14d
  xstep Hc
  xstep Hc
  xstep Hc
  have b0 : (f .GPR)[0]! = e.hdp := by xreg; exact c0
  have b2 : (f .GPR)[2]! = BitVec.ofNat 64 t.buf.length := by xreg; exact c2
  have b3 : (f .GPR)[3]! = e.j := by xreg; exact c3
  have b4 : (f .GPR)[4]! = sp - 72 := by xreg; exact c4
  have b5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact c5
  have b6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc := by
    xreg; try unfold gpr32
    try rw [hG1b]
    rw [c5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have b7 : (f .GPR)[7]! = e.j := by xreg; exact c3
  have b12 : (f .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact c12
  have b9 : (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by xreg; exact c9
  have b1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact c1
  have b13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact c13
  clear hgpr
  generalize hG2 : f .GPR = G2 at b0 b1 b2 b3 b4 b5 b6 b7 b9 b12 b13
  -- mov %edx,(%rax,%r12,4)
  have hhl : pc < (t.head.map (BitVec.ofInt 32)).length := by
    rw [List.length_map, htl.2.2.2.2.1, e.hfc]; exact hpc
  ihave ⟨Hx, Kx⟩ := xg_mset32 hhl $$ Hm
  have ha : e.hdp + BitVec.ofNat 64 (4 * pc) = G2[0]! + G2[12]! <<< 2#2 := by
    rw [b0, b12]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
  rw [ptsN_eq_bytes 4 _ (t.head.map (BitVec.ofInt 32))[pc]]
  have g2 : gpr32 f 2 = BitVec.ofNat 32 t.buf.length := by
    unfold gpr32; rw [hG2, b2]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hx writes (bytesOf 4 (BitVec.ofNat 32 t.buf.length))
  all_goals try (rw [← ha])
  all_goals try (rw [g2])
  all_goals try xgside4
  ihave Hx := ptsN_of_bytes $$ Hx
  ihave Hm := Kx $$ Hx
  generalize hT : { t with head := t.head.set pc t.buf.length } = T at hR
  ihave HW := K $$ %(t.head.set pc t.buf.length) [] H368 [Hm] H16
  · ipureintro
    refine ⟨by simp, fun v hv => ?_, fun v hv => ?_⟩
    · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · exact hhv v hv
      · omega
    · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · exact htl.2.2.2.2.2.2.2.2.2 v hv
      · exact le_refl _
  · iapply (xg_cv (Q := mblock e.hdp (4 * (t.head.set pc t.buf.length).length)
      (xjI32 ((t.head.set pc t.buf.length).map (BitVec.ofInt 32)))) ?_) $$ Hm
    rw [List.length_set, List.map_set]; congr 4
  rw [hT]
  have d0 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by rw [hgpr]; exact b1
  have d3 : (f .GPR)[3]! = e.j := by rw [hgpr]; exact b3
  have d4 : (f .GPR)[4]! = sp - 72 := by rw [hgpr]; exact b4
  have d5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by rw [hgpr]; exact b5
  have d6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc := by rw [hgpr]; exact b6
  have d7 : (f .GPR)[7]! = e.j := by rw [hgpr]; exact b7
  have d12 : (f .GPR)[12]! = BitVec.ofNat 64 pc := by rw [hgpr]; exact b12
  have d9 : (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by rw [hgpr]; exact b9
  have d13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by rw [hgpr]; exact b13
  clear hgpr
  generalize hG3 : f .GPR = G3 at d0 d3 d4 d5 d6 d7 d9 d12 d13
  -- mov %r9d,%edx
  xstep Hc
  have hk3 : ∀ i, i ≠ 2 → (f .GPR)[i]! = G3[i]! := fun i hi => by
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi)]
  have e2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by
    xreg; try unfold gpr32
    rw [hG3]; apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat d9; simp at this ⊢; omega
  clear hgpr
  generalize hG4 : f .GPR = G4 at hk3 e2
  -- call gen_insn
  rw [show n - 9 = n - 10 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x41118a#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [hk3 4 (by decide), d4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; rw [hk3 4 (by decide), d4]
  have hce : XGC e f &gen_insn#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; rw [hk3 7 (by decide), d7]⟩
  have hTb : T.buf = t.buf := by rw [← hT]
  have hTf : T.fix = t.fix := by rw [← hT]
  ihave HS := gen_insn_spec (e := e) (Φ := Φ) (E := E) (n := n - 10) (f := f) (s := T)
    (pc := pc) (op := e.fi.fc.byte pc) (d := e.fi.fc.depthAt pc) hce (by omega)
    (by xreg; rw [hk3 6 (by decide), d6]) (by xreg; exact e2) (by xreg; rw [hk3 1 (by decide), d0])
    hpc rfl rfl hd0 (by rw [hTb]; omega) (by rw [hTf]; exact hF)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, hres⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; rw [hk3 3 (by decide), d3]
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by rw [hk2 5 (by decide)]; xreg; rw [hk3 5 (by decide), d5]
  have g12 : (f2 .GPR)[12]! = BitVec.ofNat 64 pc := by rw [hk2 12 (by decide)]; xreg; rw [hk3 12 (by decide), d12]
  have g13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by
    rw [hk2 13 (by decide)]; xreg; rw [hk3 13 (by decide), d13]
  replace h42 : (f2 .GPR)[4]! = sp - 72 := by rw [h42]; bv_omega
  rw [show n - 10 + 1 = n - 9 by omega]
  clear hgpr hk2 hcfg hrip hce h4d hk3
  subst hra1
  generalize hr1 : Jit.jexec (Jit.genInsn pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc)) e.i T = r1 at *
  have hr1b : r1.1 ≤ 3 := by
    rw [← hr1]; rcases Jit.xgs_insn_res pc _ (e.fi.fc.depthAt pc) e.i T hop45 with h | ⟨_, h⟩
    · rw [h]; omega
    · rw [h]; exact xgs_opSize_le _
  replace hres : (f2 .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 r1.1 := hres
  generalize hG5 : f2 .GPR = G5 at g3 g5 g12 g13 h42 hres
  -- mov %ebp,%esi; mov %rbx,%rdi
  xstep Hc
  xstep Hc
  have m3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have m4 : (f2 .GPR)[4]! = sp - 72 := by xreg; exact h42
  have m5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact g5
  have m12 : (f2 .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact g12
  have m6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc := by
    xreg; try unfold gpr32
    rw [hG5, g5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have m7 : (f2 .GPR)[7]! = e.j := by xreg; exact g3
  have m13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact g13
  have m0 : (f2 .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 r1.1 := by xreg; exact hres
  clear hgpr
  generalize hG6 : f2 .GPR = G6 at m0 m3 m4 m5 m6 m7 m12 m13
  -- add %eax,%r13d
  xstep Hc
  have hos := xgs_opSize_le (e.fi.fc.byte pc)
  have k13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc) + r1.1) := by
    xreg; try unfold gpr32
    rw [hG6]
    apply BitVec.eq_of_toNat_eq
    have a := congrArg BitVec.toNat m13; have b := congrArg BitVec.toNat m0
    simp at a b ⊢; omega
  have k3 : (f2 .GPR)[3]! = e.j := by xreg; exact m3
  have k4 : (f2 .GPR)[4]! = sp - 72 := by xreg; exact m4
  have k5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact m5
  have k12 : (f2 .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact m12
  have k6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc := by xreg; exact m6
  have k7 : (f2 .GPR)[7]! = e.j := by xreg; exact m7
  clear hgpr
  generalize hG7 : f2 .GPR = G7 at k3 k4 k5 k6 k7 k12 k13
  -- cmp $0x21,%r14b; setne 0x178(%rbx)
  xstep Hc
  have hg7 : f2 .GPR = G7 := by rw [hgpr]
  clear hgpr
  ihave ⟨%fl, Hf, Kf⟩ := xgs_fl $$ HW
  rw [ptsN_eq_bytes 1 (e.j + 376#64) fl]
  xstep Hc with Hf writes (bytesOf 1
    (if BitVec.ofBool (BitVec.setWidth 8 G7[14]! - 33#8 == 0) = 0#1 then (1 : BitVec 8) else 0))
  all_goals try (rw [k3])
  all_goals try xgside4
  all_goals try (simpa using hdat.readable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  all_goals try (simpa using hdat.writable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  all_goals try (exact hdat.store (n := 1) (by simp [bytesOf]) (by decide) _)
  ihave Hf := ptsN_of_bytes $$ Hf
  ihave HW := Kf $$ Hf
  have hg8 : f2 .GPR = G7 := by first | rw [hgpr] | rw [hgpr, hg7]
  clear hgpr hg7
  subst hg8
  -- call gen_stub
  have hbl1 : r1.2.buf.length ≤ t.buf.length + 1024 := by
    rw [← hr1, ← hTb]; exact (Jit.xg_genInsn _ _ _).le _ _
  rw [show n - 9 = n - 10 + 1 by omega]
  ihave ⟨⟨%w1, P1⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4111a2#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra2)
  all_goals try (rw [k4])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4e : (f2 .GPR)[4]! = sp - 72 - 8 := by xreg; rw [k4]
  have hce2 : XGC e f2 &gen_stub#64 := ⟨hcfg, hrip, by rw [h4e]; bv_omega, by xreg; rw [k7]⟩
  ihave HS2 := gen_stub_spec (e := e) (Φ := Φ) (E := E) (n := n - 10) (f := f2) (s := r1.2)
    (pc := pc) hce2 (by omega) (by xreg; exact k6) hpc (by omega)
  iapply (xgspec_call (ra := ra2) h4e (by bv_omega)) $$ HS2 HP HW P1
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3'⟩, -⟩ HW
  rw [show n - 10 + 1 = n - 9 by omega]
  ihave ⟨%htlU, HW⟩ := xgW_tl $$ HW
  subst hra2 hR
  have hos1 : 1 ≤ opSize (e.fi.fc.byte pc) := by simp [opSize]
  have hpcN : pc + (opSize (e.fi.fc.byte pc) + r1.1) ≤ (Jit.jexec (Jit.genStub pc) e.i r1.2).2.pcMap.length := by
    rw [htlU.2.2.2.1, e.hfc]
    rcases Jit.xgs_insn_res pc _ (e.fi.fc.depthAt pc) e.i T hop45 with h | ⟨hlt, h⟩
    · rw [hr1] at h; rw [h]; omega
    · rw [hr1] at h; rw [h]; rw [e.hfc] at hlt ⊢
      have hw2 : e.fi.fc.Walk (pc + opSize (e.fi.fc.byte pc)) := .step hw hpc
      have := (hWW _ hw2 hlt).2.1
      omega
  iapply (xgs_clr (N := opSize (e.fi.fc.byte pc) + r1.1) (by omega) hcfg3 hrip3 (by rw [h43]; bv_omega) hsp hs8 hpm
    (by rw [hk3' 3 (by decide)]; xreg; rw [k3]) (by rw [hk3' 5 (by decide)]; xreg; rw [k5])
    (by rw [hk3' 13 (by decide)]; xreg; exact k13) (by omega) hpcN (by rw [htlU.2.2.2.1, e.hfc]; omega))
    $$ Hc Hs HW Hfr

end

end SafeJIT.X86.Sep
