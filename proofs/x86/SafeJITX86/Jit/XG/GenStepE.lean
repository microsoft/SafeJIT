import SafeJITX86.Jit.XG.GenStepD

/-! `gen_step`, part E: `note_jump` at a jump target reached by a fall-through (`0x411298`) and
the start of a reachable step (`0x411107`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [SafeJIT.Holds gen_insn_spec.Stmt] [SafeJIT.Holds gen_stub_spec.Stmt]
  [SafeJIT.Holds check_facts_spec.Stmt] [SafeJIT.Holds forget_all_spec.Stmt]
  [SafeJIT.Holds note_jump_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- `0x411298`: `note_jump(j, pc)`, then `forget_all` (`0x411130`). -/
theorem xgs_nj {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc : Nat} {R : Nat × Jit.JS}
    (hn : 74 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x411298#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hpm : pm.r = true)
    (h7 : (f .GPR)[7]! = e.j)
    (h8 : (f .GPR)[8]! = BitVec.ofNat 64 (4 * pc)) (h15 : (f .GPR)[15]! = e.fp)
    (h3 : (f .GPR)[3]! = e.j) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 pc) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 pc)
    (h9 : (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc))
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc))
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)))
    (hWW : e.fi.fc.WalkWF) (hw : e.fi.fc.Walk pc) (hpc : pc < e.fi.fc.len)
    (hl : s.buf.length + 18432 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26)
    (hR : R = xgsR e pc (xgsMid e pc (Jit.xjFaState e.i s))) :
    ⊢ codeAt 0x4110b0#64 xgsCode -∗ gP e Φ -∗ slots (sp - 72) 3 -∗ xgW e (n - 9) (sp - 72) s -∗
      xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs HW Hfr
  ihave ⟨%w0, %x1, %y1, A0, A1, B1, S2⟩ := xgs_sp2 $$ Hs
  generalize hG : f .GPR = G0 at *
  -- mov %r12d,%esi
  xstep Hc
  have a1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact h1
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have a4 : (f .GPR)[4]! = sp - 72 := by xreg; exact h4
  have a5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact h5
  have a6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc := by
    xreg; try unfold gpr32
    rw [hG, h12]; apply BitVec.eq_of_toNat_eq; simp
  have a7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have a8 : (f .GPR)[8]! = BitVec.ofNat 64 (4 * pc) := by xreg; exact h8
  have a12 : (f .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact h12
  have a15 : (f .GPR)[15]! = e.fp := by xreg; exact h15
  have a9 : (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by xreg; exact h9
  have a13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact h13
  clear hgpr
  generalize hG1 : f .GPR = G1 at a1 a3 a4 a5 a6 a7 a8 a9 a12 a13 a15
  have g1 : gpr32 f 1 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by unfold gpr32; rw [hG1, a1]
  xstep Hc with B1 writes (bytesOf 4 (BitVec.ofInt 32 (e.fi.fc.depthAt pc)))
  all_goals try (rw [a4])
  all_goals try (rw [g1])
  all_goals try xgside4
  have hg : f .GPR = G1 := by rw [hgpr]
  clear hgpr
  have g9' : gpr32 f 9 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by unfold gpr32; rw [hg, a9]
  xstep Hc with A1 writes (bytesOf 4 (BitVec.ofNat 32 (e.fi.fc.byte pc)))
  all_goals try (rw [hg, a4])
  all_goals try (rw [a4])
  all_goals try (rw [g9'])
  all_goals try xgside4
  have hg2 : f .GPR = G1 := by first | rw [hgpr] | rw [hgpr, hg] | assumption
  try clear hgpr
  try clear hg
  xstep Hc with A0 writes (bytesOf 8 (BitVec.ofNat 64 (4 * pc)))
  all_goals try (rw [a4])
  all_goals try (rw [a8])
  all_goals try mside
  have hg3 : f .GPR = G1 := by first | rw [hgpr] | rw [hgpr, hg2] | assumption
  try clear hgpr
  try clear hg2
  -- call note_jump
  rw [show n - 9 = n - 10 + 1 by omega]
  ihave ⟨⟨%wc, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) wc]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4112ad#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [hg3, a4])
  all_goals try (rw [a4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; first | rw [a4] | rw [hg3, a4]
  have hce : XGC e f &note_jump#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; first | exact a7 | rw [hg3, a7]⟩
  ihave HS := note_jump_spec (e := e) (Φ := Φ) (E := E) (n := n - 10) (f := f) (s := s) (pc := pc) hce (by omega)
    (by xreg; first | exact a6 | rw [hg3, a6]) hpc
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have c3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; first | exact a3 | rw [hg3, a3]
  have c5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by rw [hk2 5 (by decide)]; xreg; first | exact a5 | rw [hg3, a5]
  have c12 : (f2 .GPR)[12]! = BitVec.ofNat 64 pc := by rw [hk2 12 (by decide)]; xreg; first | exact a12 | rw [hg3, a12]
  have c15 : (f2 .GPR)[15]! = e.fp := by rw [hk2 15 (by decide)]; xreg; first | exact a15 | rw [hg3, a15]
  have c13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by
    rw [hk2 13 (by decide)]; xreg; first | exact a13 | rw [hg3, a13]
  replace h42 : (f2 .GPR)[4]! = sp - 72 := by rw [h42]; bv_omega
  rw [show n - 10 + 1 = n - 9 by omega]
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  rw [show (Jit.jexec (Pure.pure () : Jit.JM Unit) e.i s).snd = s from rfl]
  generalize hG5 : f2 .GPR = G5 at c3 c5 c12 c13 c15 h42
  -- mov 0xc(%rsp),%ecx
  xstep Hc with B1 (v := BitVec.ofInt 32 (e.fi.fc.depthAt pc))
  all_goals try (rw [h42])
  all_goals try pside
  have l1 : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; simp
  have l3 : (f2 .GPR)[3]! = e.j := by xreg; exact c3
  have l4 : (f2 .GPR)[4]! = sp - 72 := by xreg; exact h42
  have l5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact c5
  have l12 : (f2 .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact c12
  have l13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact c13
  have l15 : (f2 .GPR)[15]! = e.fp := by xreg; exact c15
  clear hgpr
  generalize hG7 : f2 .GPR = G7 at l1 l3 l4 l5 l12 l13 l15
  -- mov 0x8(%rsp),%r9d
  xstep Hc with A1 (v := BitVec.ofNat 32 (e.fi.fc.byte pc))
  all_goals try (rw [l4])
  all_goals try pside
  have m9 : (f2 .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by xreg; simp
  have m1 : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact l1
  have m3 : (f2 .GPR)[3]! = e.j := by xreg; exact l3
  have m4 : (f2 .GPR)[4]! = sp - 72 := by xreg; exact l4
  have m5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact l5
  have m12 : (f2 .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact l12
  have m13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact l13
  have m15 : (f2 .GPR)[15]! = e.fp := by xreg; exact l15
  clear hgpr
  generalize hG8 : f2 .GPR = G8 at m1 m3 m4 m5 m9 m12 m13 m15
  -- mov (%rsp),%r8
  xstep Hc with A0 (v := BitVec.ofNat 64 (4 * pc))
  all_goals try (rw [m4])
  all_goals try pside
  have n8 : (f2 .GPR)[8]! = BitVec.ofNat 64 (4 * pc) := by xreg
  have n1 : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact m1
  have n3 : (f2 .GPR)[3]! = e.j := by xreg; exact m3
  have n4 : (f2 .GPR)[4]! = sp - 72 := by xreg; exact m4
  have n5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact m5
  have n9 : (f2 .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by xreg; exact m9
  have n12 : (f2 .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact m12
  have n13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact m13
  have n15 : (f2 .GPR)[15]! = e.fp := by xreg; exact m15
  clear hgpr
  generalize hG9 : f2 .GPR = G9 at n1 n3 n4 n5 n8 n9 n12 n13 n15
  -- jmp 0x411130
  xstep Hc
  have hg : f2 .GPR = G9 := by rw [hgpr]
  ihave Hs := xgs_spc2 $$ [A0 A1 B1 S2]
  · iframe A0 A1 B1 S2
  iapply (xgs_fa (s := s) hn hcfg hrip (by rw [hg, n4]) hsp hs8 hal hpm (by rw [hg, n8]) (by rw [hg, n15])
    (by rw [hg, n3]) (by rw [hg, n5]) (by rw [hg, n12]) (by rw [hg, n9]) (by rw [hg, n1]) (by rw [hg, n13])
    hWW hw hpc hl hF hR) $$ Hc HP Hs HW Hfr

/-- The state at `0x41115d` from the state `s` at `0x411107`. -/
def xgsPre (e : XGEnv) (pc : Nat) (s : Jit.JS) : Jit.JS :=
  if e.i.tgts.getD pc 0 ≠ 0 then Jit.xjFaState e.i { s with guards := [] } else { s with guards := [] }

set_option maxHeartbeats 32000000 in
/-- `0x411107`: a reachable step, after `pc_map[pc] = -1`. -/
theorem xgs_body {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc : Nat} {R : Nat × Jit.JS}
    (hn : 74 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x411107#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hpm : pm.r = true)
    (h0 : (f .GPR)[0]! = e.pmp + BitVec.ofNat 64 (4 * pc)) (h7 : (f .GPR)[7]! = e.j)
    (h8 : (f .GPR)[8]! = BitVec.ofNat 64 (4 * pc)) (h15 : (f .GPR)[15]! = e.fp)
    (h3 : (f .GPR)[3]! = e.j) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 pc)
    (h9 : (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc))
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc))
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)))
    (hWW : e.fi.fc.WalkWF) (hw : e.fi.fc.Walk pc) (hpc : pc < e.fi.fc.len)
    (hl : s.buf.length + 18432 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26)
    (hR : R = xgsR e pc (xgsMid e pc (xgsPre e pc s))) :
    ⊢ codeAt 0x4110b0#64 xgsCode -∗ gP e Φ -∗ slots (sp - 72) 3 -∗ xgW e (n - 9) (sp - 72) s -∗
      xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs HW Hfr
  ihave #Hfn := gP_fn $$ HP
  ihave #Hro := xgins_fnro $$ Hfn
  ipure Hro
  obtain ⟨-, -, -, htl, -⟩ := Hro
  generalize hG : f .GPR = G0 at *
  -- mov 0x48(%r15),%rdx
  have htp := xgins_fn_tgtP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at htp
  ihave #Htp := htp $$ Hfn
  xstep Hc with Htp (v := e.fi.tgtP)
  all_goals try (rw [h15])
  all_goals try pside
  -- mov %r12,%rbp; mov %r9d,%r14d
  xstep Hc
  xstep Hc
  have a0 : (f .GPR)[0]! = e.pmp + BitVec.ofNat 64 (4 * pc) := by xreg; exact h0
  have a1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact h1
  have a2 : (f .GPR)[2]! = e.fi.tgtP := by xreg
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have a4 : (f .GPR)[4]! = sp - 72 := by xreg; exact h4
  have a5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact h12
  have a7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have a8 : (f .GPR)[8]! = BitVec.ofNat 64 (4 * pc) := by xreg; exact h8
  have a12 : (f .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact h12
  have a15 : (f .GPR)[15]! = e.fp := by xreg; exact h15
  have a9 : (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by xreg; exact h9
  have a13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact h13
  clear hgpr
  generalize hG1 : f .GPR = G1 at a0 a1 a2 a3 a4 a5 a7 a8 a9 a12 a13 a15
  -- movl $0x0,0x138(%rdi)
  ihave ⟨H312, K312⟩ := xgs_ng $$ HW
  rw [ptsN_eq_bytes 4 (e.j + 312#64)]
  xstep Hc with H312 writes (bytesOf 4 (0#32))
  all_goals try (rw [a7])
  all_goals try xgside4
  ihave H312 := ptsN_of_bytes $$ H312
  ihave HW := K312 $$ H312
  have hg : f .GPR = G1 := by rw [hgpr]
  clear hgpr
  -- add %r12,%rdx
  xstep Hc
  have b0 : (f .GPR)[0]! = e.pmp + BitVec.ofNat 64 (4 * pc) := by xreg; exact a0
  have b1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact a1
  have b2 : (f .GPR)[2]! = e.fi.tgtP + BitVec.ofNat 64 pc := by xreg; rw [a2, a12]
  have b3 : (f .GPR)[3]! = e.j := by xreg; exact a3
  have b4 : (f .GPR)[4]! = sp - 72 := by xreg; exact a4
  have b5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact a5
  have b7 : (f .GPR)[7]! = e.j := by xreg; exact a7
  have b8 : (f .GPR)[8]! = BitVec.ofNat 64 (4 * pc) := by xreg; exact a8
  have b12 : (f .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact a12
  have b15 : (f .GPR)[15]! = e.fp := by xreg; exact a15
  have b9 : (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by xreg; exact a9
  have b13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact a13
  clear hgpr
  generalize hG2 : f .GPR = G2 at b0 b1 b2 b3 b4 b5 b7 b8 b9 b12 b13 b15
  -- cmpb $0x0,(%rdx); je 0x41115d
  ihave #Ht := xgins_tgt_1 (i := pc) (by omega) $$ Hfn
  xstep Hc with Ht (v := e.fi.tgts.getD pc 0)
  all_goals try (rw [b2])
  all_goals try pside
  have hg : f .GPR = G2 := by rw [hgpr]
  clear hgpr
  xstep Hc
  have hg2 : f .GPR = G2 := by first | rw [hgpr] | rw [hgpr, hg]
  clear hgpr hg
  split at hrip
  · rename_i hje
    have ht : ¬ e.i.tgts.getD pc 0 ≠ 0 := by
      rw [xgins_ob1, beq_iff_eq] at hje
      rw [e.htgts]; intro h; exact h hje
    iapply (xgs_mid (s := { s with guards := [] }) hn hcfg hrip (by rw [hg2]; exact b4) hsp hs8 hal hpm
      (by rw [hg2]; exact b0) (by rw [hg2]; exact b2) (by rw [hg2]; exact b3) (by rw [hg2]; exact b5)
      (by rw [hg2]; exact b12) (by rw [hg2]; exact b9) (by rw [hg2]; exact b1) (by rw [hg2]; exact b13)
      hWW hw hpc hl hF (by rw [hR, xgsPre, if_neg ht])) $$ Hc HP Hs HW Hfr
  rename_i hje
  have ht : e.i.tgts.getD pc 0 ≠ 0 := by
    rw [e.htgts]; intro h; apply hje
    have h' : (e.fi.tgts.getD pc 0 == 0) = true := by simpa using h
    rw [h']; rfl
  have hR' : R = xgsR e pc (xgsMid e pc (Jit.xjFaState e.i { s with guards := [] })) := by
    rw [hR, xgsPre, if_pos ht]
  -- cmpb $0x0,0x178(%rdi); jne 0x411298
  ihave ⟨%fl, Hf, Kf⟩ := xgs_fl $$ HW
  rw [ptsN_eq_bytes 1 (e.j + 376#64) fl]
  xstep Hc with Hf (v := fl)
  all_goals try (rw [hg2, b7])
  all_goals try (rw [b7])
  all_goals try pside
  rw [← ptsN_eq_bytes 1 (e.j + 376#64) fl]
  ihave HW := Kf $$ %fl Hf
  have hg3 : f .GPR = G2 := by first | rw [hgpr] | rw [hgpr, hg2]
  clear hgpr hg2
  xstep Hc
  have hg4 : f .GPR = G2 := by first | rw [hgpr] | rw [hgpr, hg3]
  clear hgpr hg3
  split at hrip
  · iapply (xgs_nj (s := { s with guards := [] }) hn hcfg hrip (by rw [hg4]; exact b4) hsp hs8 hal hpm
      (by rw [hg4]; exact b7) (by rw [hg4]; exact b8) (by rw [hg4]; exact b15)
      (by rw [hg4]; exact b3) (by rw [hg4]; exact b5)
      (by rw [hg4]; exact b12) (by rw [hg4]; exact b9) (by rw [hg4]; exact b1) (by rw [hg4]; exact b13)
      hWW hw hpc hl hF hR') $$ Hc HP Hs HW Hfr
  · iapply (xgs_fa (s := { s with guards := [] }) hn hcfg hrip (by rw [hg4]; exact b4) hsp hs8 hal hpm
      (by rw [hg4]; exact b8) (by rw [hg4]; exact b15)
      (by rw [hg4]; exact b3) (by rw [hg4]; exact b5)
      (by rw [hg4]; exact b12) (by rw [hg4]; exact b9) (by rw [hg4]; exact b1) (by rw [hg4]; exact b13)
      hWW hw hpc hl hF hR') $$ Hc HP Hs HW Hfr

end

end SafeJIT.X86.Sep
