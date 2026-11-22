import SafeJITX86.Jit.XG.GenStepM

/-! `gen_step`, part E: the start of a reachable step (`0x4113bd` → `0x41142f`): `guards := []`,
`pb`, the jump-target merge (`note_jump`, `forget_all`), `pc_map[pc] = len` and `check_facts`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## The model -/

/-- The state after the snapshot, from the state `s` at `0x41142f`. -/
def xgsT1 (e : XGEnv) (pc : Nat) (s : Jit.JS) : Jit.JS :=
  Jit.xgsSnap e.i (e.fi.fc.depthAt pc) (xgsMidF e pc { s with head := s.head.set pc (s.buf.length : Int) })

/-- `genStep`'s result, from the state `s` at `0x41142f`. -/
def xgsRes (e : XGEnv) (pc : Nat) (s : Jit.JS) : Nat × Jit.JS :=
  (opSize (e.fi.fc.byte pc) + (Jit.xgsB3 e.i pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc) (xgsT1 e pc s)).1,
    let U := (Jit.xgsB3 e.i pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc) (xgsT1 e pc s)).2
    { U with pcMap := (Jit.xgsClr U.pcMap (pc + 1)
        (opSize (e.fi.fc.byte pc) + (Jit.xgsB3 e.i pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc) (xgsT1 e pc s)).1 - 1)) })

/-- `check_facts` at a jump target. -/
def xgsCF (e : XGEnv) (pc : Nat) (s : Jit.JS) : Jit.JS :=
  if e.i.tgts.getD pc 0 ≠ 0 then (Jit.jexec (Jit.checkFacts (e.i.lf.getD pc 0)) e.i s).2 else s

/-- `genStep`'s result, from the state `s` at `0x411421` (before `pc_map[pc] = len`). -/
def xgsP (e : XGEnv) (pc : Nat) (s : Jit.JS) : Nat × Jit.JS :=
  xgsRes e pc (xgsCF e pc { s with pcMap := s.pcMap.set pc (s.buf.length : Int) })

/-- The state after `guards := []` and the `pb` update. -/
def xgs2 (e : XGEnv) (pc : Nat) (s : Jit.JS) : Jit.JS :=
  if e.i.fc.depthAt pc < (s.pb : Int) then { s with guards := [], pb := (e.i.fc.depthAt pc).toNat }
  else { s with guards := [] }

/-- The state at `0x411421`. -/
def xgs3 (e : XGEnv) (pc : Nat) (s : Jit.JS) : Jit.JS :=
  if e.i.tgts.getD pc 0 ≠ 0 then Jit.xjFaState e.i { xgs2 e pc s with pb := (e.i.fc.depthAt pc).toNat }
  else xgs2 e pc s

set_option maxHeartbeats 8000000 in
theorem xgs_R (e : XGEnv) (pc : Nat) (s : Jit.JS) (hd : ¬ e.i.fc.depthAt pc < 0) :
    ((Jit.jexec (Jit.genStep pc) e.i s).1.1, (Jit.jexec (Jit.genStep pc) e.i s).2) =
      xgsP e pc (xgs3 e pc { s with pcMap := s.pcMap.set pc (-1) }) := by
  obtain ⟨h1, h2⟩ := Jit.xgs_m_reach pc e.i s hd
  rw [h1, h2]
  unfold Jit.xjPostStub Jit.xjPostStubG
  rw [Jit.xgs_genBody]
  unfold xgsP xgsRes xgsT1 xgsMidF xgsCF Jit.xjPreBody Jit.xjPreInsn xgs3 xgs2
  rw [← e.hfc]

variable [G : EngineGS]

section
variable [SafeJIT.Holds gen_insn_spec.Stmt] [SafeJIT.Holds gen_stub_spec.Stmt]
  [SafeJIT.Holds flush_below_spec.Stmt] [SafeJIT.Holds virt_keep_spec.Stmt]
  [SafeJIT.Holds check_facts_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- `0x4115c0`: `check_facts(j, lf[pc])` at a jump target, then `xgs_mid`. -/
theorem xgs_cf {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc : Nat} {R : Nat × Jit.JS}
    (hn : 76 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4115c0#64) (h4 : (f .GPR)[4]! = sp - 88)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hpm : pm.r = true)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 pc)
    (h3 : (f .GPR)[3]! = e.j) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 pc) (h15 : (f .GPR)[15]! = e.fp)
    (h13 : (f .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc))
    (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc))
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)))
    (hw : e.fi.fc.Walk pc) (hpc : pc < e.fi.fc.len)
    (hl : s.buf.length + 18432 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26)
    (hR : R = xgsRes e pc (Jit.jexec (Jit.checkFacts (e.i.lf.getD pc 0)) e.i s).2) :
    ⊢ codeAt 0x411360#64 xgsCode -∗ gP e Φ -∗ xgsSl (sp - 88) (BitVec.ofNat 32 (e.fi.fc.byte pc)) -∗
      xgW e (n - 11) (sp - 88) s -∗
      xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs HW Hfr
  have hal1 : (sp - 88 - 8 : Addr).toNat % 16 = 8 := by bv_omega
  have h8c : 8 ≤ (sp - 88 : Addr).toNat := by bv_omega
  have h16 : sp - 88 + 16#64 = sp - 72 := by bv_omega
  have hlf : pc < e.i.lf.length := by rw [e.hlfl]; exact hpc
  unfold xgsSl
  icases Hs with ⟨S0, S8, S12, S16⟩
  ihave ⟨%w2, %w3, A, B, C⟩ := xgs_sl3 $$ S16
  rw [h16]
  ihave ⟨H352, Hx, Klf⟩ := xgs_lf hlf $$ HW
  generalize hG : f .GPR = G0 at *
  -- mov 0x160(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 352#64) e.lfp]
  xstep Hc with H352 (v := e.lfp)
  all_goals try (rw [h3])
  all_goals try pside
  -- mov %rbx,%rdi
  xstep Hc
  have a0 : (f .GPR)[0]! = e.lfp := by xreg
  have a2 : (f .GPR)[2]! = BitVec.ofNat 64 pc := by xreg; exact h2
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have a4 : (f .GPR)[4]! = sp - 88 := by xreg; exact h4
  have a5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact h5
  have a7 : (f .GPR)[7]! = e.j := by xreg; exact h3
  have a12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact h12
  have a13 : (f .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc) := by xreg; exact h13
  have a14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact h14
  have a15 : (f .GPR)[15]! = e.fp := by xreg; exact h15
  clear hgpr
  generalize hG1 : f .GPR = G1 at a0 a2 a3 a4 a5 a7 a12 a13 a14 a15
  -- mov %rdx,0x10(%rsp)
  have h72 : sp - 88 + 16#64 = sp - 72 := h16
  xstep Hc with A writes (bytesOf 8 (BitVec.ofNat 64 pc))
  all_goals try (rw [a4, h72])
  all_goals try (rw [a2])
  all_goals try mside
  have hg : f .GPR = G1 := by rw [hgpr]
  clear hgpr
  -- mov (%rax,%rdx,8),%rsi
  rw [ptsN_eq_bytes 8 (e.lfp + BitVec.ofNat 64 (8 * pc))]
  xstep Hc with Hx (v := e.i.lf[pc])
  all_goals try (rw [hg, a0, a2, xgs_shl3])
  all_goals try (rw [a0, a2, xgs_shl3])
  all_goals try pside
  rw [← ptsN_eq_bytes 8 (e.lfp + BitVec.ofNat 64 (8 * pc))]
  rw [← ptsN_eq_bytes 8 (e.j + 352#64) e.lfp]
  ihave HW := Klf $$ H352 Hx
  have b6 : (f .GPR)[6]! = e.i.lf.getD pc 0 := by xreg; simp [List.getD_eq_getElem?_getD, hlf]
  have b3 : (f .GPR)[3]! = e.j := by xreg; first | exact a3 | rw [hg, a3]
  have b4 : (f .GPR)[4]! = sp - 88 := by xreg; first | exact a4 | rw [hg, a4]
  have b5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; first | exact a5 | rw [hg, a5]
  have b7 : (f .GPR)[7]! = e.j := by xreg; first | exact a7 | rw [hg, a7]
  have b12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; first | exact a12 | rw [hg, a12]
  have b13 : (f .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc) := by xreg; first | exact a13 | rw [hg, a13]
  have b14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; first | exact a14 | rw [hg, a14]
  have b15 : (f .GPR)[15]! = e.fp := by xreg; first | exact a15 | rw [hg, a15]
  clear hgpr hg
  generalize hG2 : f .GPR = G2 at b3 b4 b5 b6 b7 b12 b13 b14 b15
  -- call check_facts
  rw [show n - 11 = n - 12 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 88 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4115d8#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [b4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 88 - 8 := by xreg; rw [b4]
  have hce : XGC e f &check_facts#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; rw [b7]⟩
  ihave HS := check_facts_spec (e := e) (Φ := Φ) (E := E) (n := n - 12) (f := f) (s := s)
    (fv := e.i.lf.getD pc 0) hce (by omega) (by xreg; exact b6) (by omega)
  iapply (xgspec_call (ra := ra1) h4d h8c) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; rw [b3]
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by rw [hk2 5 (by decide)]; xreg; rw [b5]
  have g12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by
    rw [hk2 12 (by decide)]; xreg; exact b12
  have g13 : (f2 .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc) := by
    rw [hk2 13 (by decide)]; xreg; exact b13
  have g14 : (f2 .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by
    rw [hk2 14 (by decide)]; xreg; exact b14
  have g15 : (f2 .GPR)[15]! = e.fp := by rw [hk2 15 (by decide)]; xreg; rw [b15]
  replace h42 : (f2 .GPR)[4]! = sp - 88 := by rw [h42]; exact BitVec.sub_add_cancel _ _
  rw [show n - 12 + 1 = n - 11 by omega]
  clear hk2 hcfg hrip hce h4d
  subst hra1
  have hbl : (Jit.jexec (Jit.checkFacts (e.i.lf.getD pc 0)) e.i s).2.buf.length ≤ s.buf.length + 2048 :=
    (Jit.xg_checkFacts _).le _ _
  have hfx : (Jit.jexec (Jit.checkFacts (e.i.lf.getD pc 0)) e.i s).2.fix.length < 2 ^ 26 := by
    rw [Jit.xgs_checkFacts_fix]; exact hF
  generalize (Jit.jexec (Jit.checkFacts (e.i.lf.getD pc 0)) e.i s).2 = s1 at hbl hfx hR ⊢
  generalize hG4 : f2 .GPR = G4 at g3 g5 g12 g13 g14 g15 h42
  -- mov 0x10(%rsp),%rdx
  xstep Hc with A (v := BitVec.ofNat 64 pc)
  all_goals try (rw [h42, h72])
  all_goals try pside
  have c2 : (f2 .GPR)[2]! = BitVec.ofNat 64 pc := by xreg
  have c3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have c4 : (f2 .GPR)[4]! = sp - 88 := by xreg; exact h42
  have c5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact g5
  have c12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact g12
  have c13 : (f2 .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc) := by xreg; exact g13
  have c14 : (f2 .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact g14
  have c15 : (f2 .GPR)[15]! = e.fp := by xreg; exact g15
  clear hgpr
  generalize hG5 : f2 .GPR = G5 at c2 c3 c4 c5 c12 c13 c14 c15
  -- jmp 0x41142f
  xstep Hc
  have hg : f2 .GPR = G5 := by rw [hgpr]
  rw [← h72]
  ihave S16 := xgs_sl3c $$ [A B C]
  · iframe A B C
  ihave Hs : xgsSl (sp - 88) (BitVec.ofNat 32 (e.fi.fc.byte pc)) $$ [S0 S8 S12 S16]
  · unfold xgsSl; iframe S0 S8 S12 S16
  iapply (xgs_mid (s := s1) (t := xgsT1 e pc s1) hn hcfg hrip (by rw [hg]; exact c4) hsp hs8 hal hpm
    (by rw [hg]; exact c2) (by rw [hg]; exact c3) (by rw [hg]; exact c5) (by rw [hg]; exact c15)
    (by rw [hg]; exact c13) (by rw [hg]; exact c14) (by rw [hg]; exact c12) hw hpc (by omega) (by omega)
    rfl (by rw [hR]; rfl)) $$ Hc HP Hs HW Hfr

set_option maxHeartbeats 32000000 in
/-- `0x411421`: `pc_map[pc] = len`, then `check_facts` at a jump target (`xgs_cf`) or `xgs_mid`. -/
theorem xgs_pl {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc : Nat} {R : Nat × Jit.JS}
    (hn : 76 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x411421#64) (h4 : (f .GPR)[4]! = sp - 88)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hpm : pm.r = true)
    (h0 : (f .GPR)[0]! = e.pmp + BitVec.ofNat 64 (4 * pc))
    (h6 : (f .GPR)[6]! = e.fi.tgtP + BitVec.ofNat 64 pc)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 pc)
    (h3 : (f .GPR)[3]! = e.j) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 pc) (h15 : (f .GPR)[15]! = e.fp)
    (h13 : (f .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc))
    (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc))
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)))
    (hw : e.fi.fc.Walk pc) (hpc : pc < e.fi.fc.len)
    (hl : s.buf.length + 18432 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26)
    (hR : R = xgsP e pc s) :
    ⊢ codeAt 0x411360#64 xgsCode -∗ gP e Φ -∗ xgsSl (sp - 88) (BitVec.ofNat 32 (e.fi.fc.byte pc)) -∗
      xgW e (n - 11) (sp - 88) s -∗
      xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs HW Hfr
  ihave #Hfn := gP_fn $$ HP
  ihave #Hro := xgins_fnro $$ Hfn
  ipure Hro
  obtain ⟨-, -, -, htl, -⟩ := Hro
  generalize hG : f .GPR = G0 at *
  -- mov 0x10(%rbx),%edi
  ihave ⟨%hb, H16, K16⟩ := xgs_len $$ HW
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with H16 (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h3])
  all_goals try pside
  rw [← ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  ihave HW := K16 $$ H16
  have a0 : (f .GPR)[0]! = e.pmp + BitVec.ofNat 64 (4 * pc) := by xreg; exact h0
  have a2 : (f .GPR)[2]! = BitVec.ofNat 64 pc := by xreg; exact h2
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have a4 : (f .GPR)[4]! = sp - 88 := by xreg; exact h4
  have a5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact h5
  have a6 : (f .GPR)[6]! = e.fi.tgtP + BitVec.ofNat 64 pc := by xreg; exact h6
  have a7 : (f .GPR)[7]!.setWidth 32 = BitVec.ofNat 32 s.buf.length := by
    xreg; apply BitVec.eq_of_toNat_eq; simp
  have a12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact h12
  have a13 : (f .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc) := by xreg; exact h13
  have a14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact h14
  have a15 : (f .GPR)[15]! = e.fp := by xreg; exact h15
  clear hgpr
  generalize hG1 : f .GPR = G1 at a0 a2 a3 a4 a5 a6 a7 a12 a13 a14 a15
  -- mov %edi,(%rax)
  ihave ⟨%htl2, H8, Hm, K⟩ := xgs_pm $$ HW
  have hpl : pc < s.pcMap.length := by rw [htl2.2.2.2.1, e.hfc]; exact hpc
  ihave ⟨Hx, Kx⟩ := xg_mset32 (k := pc) (by simp; omega) $$ Hm
  rw [ptsN_eq_bytes 4 (e.pmp + BitVec.ofNat 64 (4 * pc))]
  have g7 : gpr32 f 7 = BitVec.ofNat 32 s.buf.length := by unfold gpr32; rw [hG1, a7]
  xstep Hc with Hx writes (bytesOf 4 (BitVec.ofNat 32 s.buf.length))
  all_goals try (rw [a0])
  all_goals try (rw [g7])
  all_goals try xgside4
  have hg : f .GPR = G1 := by rw [hgpr]
  clear hgpr
  ihave Hx := ptsN_of_bytes $$ Hx
  ihave Hm := Kx $$ %(BitVec.ofNat 32 s.buf.length) Hx
  have hP : (s.pcMap.set pc (s.buf.length : Int)).length = s.pcMap.length := by simp
  ihave Hm := xg_cv (P := mblock e.pmp (4 * s.pcMap.length) (xjI32 ((s.pcMap.map (BitVec.ofInt 32)).set pc
      (BitVec.ofNat 32 s.buf.length))))
    (Q := mblock e.pmp (4 * (s.pcMap.set pc (s.buf.length : Int)).length)
      (xjI32 ((s.pcMap.set pc (s.buf.length : Int)).map (BitVec.ofInt 32))))
    (by rw [hP, List.map_set, BitVec.ofInt_natCast]) $$ Hm
  ihave HW := K $$ %(s.pcMap.set pc (s.buf.length : Int)) %hP H8 Hm
  -- cmpb $0x0,(%rsi); jne 0x4115c0
  ihave #Ht := xgins_tgt_1 (i := pc) (by omega) $$ Hfn
  xstep Hc with Ht (v := e.fi.tgts.getD pc 0)
  all_goals try (rw [hg, a6])
  all_goals try (rw [a6])
  all_goals try pside
  have hg2 : f .GPR = G1 := by first | rw [hgpr] | rw [hgpr, hg]
  clear hgpr hg
  xstep Hc
  have hg3 : f .GPR = G1 := by first | rw [hgpr] | rw [hgpr, hg2]
  clear hgpr hg2
  split at hrip
  · rename_i hje
    have ht : e.i.tgts.getD pc 0 ≠ 0 := by
      rw [e.htgts]; intro h; rw [h] at hje; exact absurd hje (by decide)
    iapply (xgs_cf (s := { s with pcMap := s.pcMap.set pc (s.buf.length : Int) }) hn hcfg hrip
      (by rw [hg3]; exact a4) hsp hs8 hal hpm
      (by rw [hg3]; exact a2) (by rw [hg3]; exact a3) (by rw [hg3]; exact a5) (by rw [hg3]; exact a15)
      (by rw [hg3]; exact a13) (by rw [hg3]; exact a14) (by rw [hg3]; exact a12) hw hpc hl hF
      (by rw [hR, xgsP, xgsCF, if_pos ht])) $$ Hc HP Hs HW Hfr
  · rename_i hje
    have ht : ¬ e.i.tgts.getD pc 0 ≠ 0 := by
      rw [e.htgts]; intro h; apply hje
      rw [show (e.fi.tgts.getD pc 0 == 0) = false by simpa using h]; rfl
    iapply (xgs_mid (s := { s with pcMap := s.pcMap.set pc (s.buf.length : Int) })
      (t := xgsT1 e pc { s with pcMap := s.pcMap.set pc (s.buf.length : Int) }) hn hcfg hrip
      (by rw [hg3]; exact a4) hsp hs8 hal hpm
      (by rw [hg3]; exact a2) (by rw [hg3]; exact a3) (by rw [hg3]; exact a5) (by rw [hg3]; exact a15)
      (by rw [hg3]; exact a13) (by rw [hg3]; exact a14) (by rw [hg3]; exact a12) hw hpc (by simp; omega)
      (by simpa using hF) rfl (by rw [hR, xgsP, xgsCF, if_neg ht]; rfl)) $$ Hc HP Hs HW Hfr

end

end SafeJIT.X86.Sep
