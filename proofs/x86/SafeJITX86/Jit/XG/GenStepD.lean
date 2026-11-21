import SafeJITX86.Jit.XG.GenStepC

/-! `gen_step`, part D: the paths from `0x411107` (a reachable `pc`) to the loop head
`0x41116b` (part C): `nguards = 0`, `note_jump`/`forget_all` at a jump target, `pc_map[pc] = len`
and `check_facts` at a target. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem xgs_b84 (w : BitVec (8 * 8)) :
    bytesOf 8 w = bytesOf 4 (w.extractLsb' 0 32) ++ bytesOf 4 (w.extractLsb' 32 32) := by
  simp only [bytesOf, List.cons_append, List.nil_append, List.cons.injEq]
  revert w; simp only [Nat.reduceMul]; intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> bv_decide

/-- A slot as two 4-byte halves. -/
theorem xgs_sl4 {a : Addr} : slots a 1 ⊢ ∃ x y : BitVec 32,
    bytesAt a rwPerm (bytesOf 4 x) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y) := by
  iintro H
  ihave ⟨⟨%w, H⟩, -⟩ := slots_succ.1 $$ H
  rw [ptsN_eq_bytes, xgs_b84]
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
  simp only [bytesOf_length]
  iexists w.extractLsb' 0 32, w.extractLsb' 32 32
  iframe H1
  iexact H2

theorem xgs_sl4c {a : Addr} {x y : BitVec 32} :
    bytesAt a rwPerm (bytesOf 4 x) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y) ⊢ slots a 1 := by
  have e : a + 4#64 = a + BitVec.ofNat 64 (bytesOf 4 x).length := by simp
  rw [e]
  iintro ⟨H1, H2⟩
  ihave H := (bytesQ_append (bytesOf 4 x) (bytesOf 4 y) a).2 $$ [H1 H2]
  · iframe H1; iexact H2
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 8) (bs := bytesOf 4 x ++ bytesOf 4 y) (by simp)
  rw [← hw]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

theorem xgs_sl8 {a : Addr} {x : BitVec 64} : bytesAt a rwPerm (bytesOf 8 x) ⊢ slots a 1 := by
  iintro H
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

/-- The three spill slots, as two halves of the first two and the third. -/
theorem xgs_sp {a : Addr} : slots a 3 ⊢ ∃ x0 y0 x1 y1 : BitVec 32,
    bytesAt a rwPerm (bytesOf 4 x0) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y0) ∗
    bytesAt (a + 8#64) rwPerm (bytesOf 4 x1) ∗ bytesAt (a + 12#64) rwPerm (bytesOf 4 y1) ∗
    slots (a + 16#64) 1 := by
  iintro H
  ihave ⟨H0, H⟩ := (slots_split (b := a + 8#64) 1 2 (by simp)).1 $$ H
  ihave ⟨H1, H2⟩ := (slots_split (b := a + 16#64) 1 1 (by bv_omega)).1 $$ H
  ihave ⟨%x0, %y0, A0, B0⟩ := xgs_sl4 $$ H0
  ihave ⟨%x1, %y1, A1, B1⟩ := xgs_sl4 $$ H1
  rw [show a + 8#64 + 4#64 = a + 12#64 by bv_omega]
  iexists x0, y0, x1, y1
  iframe A0 B0 A1 B1 H2

theorem xgs_spc {a : Addr} {x0 y0 x1 y1 : BitVec 32} :
    bytesAt a rwPerm (bytesOf 4 x0) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 y0) ∗
    bytesAt (a + 8#64) rwPerm (bytesOf 4 x1) ∗ bytesAt (a + 12#64) rwPerm (bytesOf 4 y1) ∗
    slots (a + 16#64) 1 ⊢ slots a 3 := by
  iintro ⟨A0, B0, A1, B1, H2⟩
  ihave H0 := xgs_sl4c $$ [A0 B0]
  · iframe A0 B0
  rw [show a + 12#64 = a + 8#64 + 4#64 by bv_omega]
  ihave H1 := xgs_sl4c $$ [A1 B1]
  · iframe A1 B1
  iapply (slots_split (b := a + 8#64) 1 2 (by simp)).2
  iframe H0
  iapply (slots_split (b := a + 16#64) 1 1 (by bv_omega)).2
  iframe H1 H2

omit G in
theorem xgs_shl3 (pc : Nat) : BitVec.ofNat 64 pc <<< 3#2 = BitVec.ofNat 64 (8 * pc) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.shiftLeft_eq', Nat.shiftLeft_eq]
  omega

/-- The result of the steps from the loop head with state `t` (see `xgs_post`). -/
def xgsR (e : XGEnv) (pc : Nat) (t : Jit.JS) : Nat × Jit.JS :=
  (opSize (e.fi.fc.byte pc) + (Jit.jexec (Jit.genInsn pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc)) e.i
        { t with head := t.head.set pc t.buf.length }).1,
      let r := Jit.jexec (Jit.genInsn pc (e.fi.fc.byte pc) (e.fi.fc.depthAt pc)) e.i
        { t with head := t.head.set pc t.buf.length }
      let U := (Jit.jexec (Jit.genStub pc) e.i r.2).2
      { U with pcMap := Jit.xgsClr U.pcMap (pc + 1) (opSize (e.fi.fc.byte pc) + r.1 - 1) })

section
variable [SafeJIT.Holds gen_insn_spec.Stmt] [SafeJIT.Holds gen_stub_spec.Stmt]
  [SafeJIT.Holds check_facts_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- `0x411218`: `check_facts(j, lf[pc])` at a jump target, then the loop head. -/
theorem xgs_cf {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {t : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {pc : Nat} {R : Nat × Jit.JS}
    (hn : 74 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x411218#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hpm : pm.r = true)
    (h3 : (f .GPR)[3]! = e.j) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 pc) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 pc)
    (h9 : (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc))
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc))
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)))
    (hWW : e.fi.fc.WalkWF) (hw : e.fi.fc.Walk pc) (hpc : pc < e.fi.fc.len)
    (hl : t.buf.length + 18432 < 2 ^ 29) (hF : t.fix.length < 2 ^ 26)
    (hR : R = xgsR e pc (Jit.jexec (Jit.checkFacts (e.i.lf.getD pc 0)) e.i t).2) :
    ⊢ codeAt 0x4110b0#64 xgsCode -∗ gP e Φ -∗ slots (sp - 72) 3 -∗ xgW e (n - 9) (sp - 72) t -∗
      xgsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs HW Hfr
  have hlf : pc < e.i.lf.length := by rw [e.hlfl]; exact hpc
  ihave ⟨H352, Hlf, Klf⟩ := xgs_lf hlf $$ HW
  ihave ⟨%x0, %y0, %x1, %y1, A0, B0, A1, B1, S2⟩ := xgs_sp $$ Hs
  generalize hG : f .GPR = G0 at *
  -- mov 0x160(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 352#64) e.lfp]
  xstep Hc with H352 (v := e.lfp)
  all_goals try (rw [h3])
  all_goals try pside
  rw [← ptsN_eq_bytes 8 (e.j + 352#64) e.lfp]
  -- mov %rbx,%rdi
  xstep Hc
  have a0 : (f .GPR)[0]! = e.lfp := by xreg
  have a1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact h1
  have a3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have a4 : (f .GPR)[4]! = sp - 72 := by xreg; exact h4
  have a5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact h5
  have a7 : (f .GPR)[7]! = e.j := by xreg; exact h3
  have a12 : (f .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact h12
  have a9 : (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by xreg; exact h9
  have a13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact h13
  clear hgpr
  generalize hG1 : f .GPR = G1 at a0 a1 a3 a4 a5 a7 a9 a12 a13
  -- mov %ecx,0x8(%rsp); mov %r9d,(%rsp)
  have g1 : gpr32 f 1 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by unfold gpr32; rw [hG1, a1]
  xstep Hc with A1 writes (bytesOf 4 (BitVec.ofInt 32 (e.fi.fc.depthAt pc)))
  all_goals try (rw [a4])
  all_goals try (rw [g1])
  all_goals try xgside4
  have b9 : gpr32 f 9 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by unfold gpr32; rw [hgpr]; exact a9
  xstep Hc with A0 writes (bytesOf 4 (BitVec.ofNat 32 (e.fi.fc.byte pc)))
  all_goals try (rw [a4])
  all_goals try (rw [b9])
  all_goals try xgside4
  -- mov (%rax,%r12,8),%rsi
  rw [ptsN_eq_bytes 8 (e.lfp + BitVec.ofNat 64 (8 * pc)) e.i.lf[pc]]
  xstep Hc with Hlf (v := e.i.lf[pc])
  all_goals try (rw [a0, a12, xgs_shl3])
  all_goals try pside
  rw [← ptsN_eq_bytes 8 (e.lfp + BitVec.ofNat 64 (8 * pc)) e.i.lf[pc]]
  ihave HW := Klf $$ H352 Hlf
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact a3
  have c4 : (f .GPR)[4]! = sp - 72 := by xreg; exact a4
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact a5
  have c6 : (f .GPR)[6]! = e.i.lf.getD pc 0 := by xreg; simp [List.getD, hlf]
  have c7 : (f .GPR)[7]! = e.j := by xreg; exact a7
  have c12 : (f .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact a12
  have c13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact a13
  clear hgpr
  generalize hG2 : f .GPR = G2 at c3 c4 c5 c6 c7 c12 c13
  -- call check_facts
  rw [show n - 9 = n - 10 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x411233#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [c4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; rw [c4]
  have hce : XGC e f &check_facts#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; rw [c7]⟩
  ihave HS := check_facts_spec (e := e) (Φ := Φ) (E := E) (n := n - 10) (f := f) (s := t)
    (fv := e.i.lf.getD pc 0) hce (by omega) (by xreg; exact c6) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact c3
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by rw [hk2 5 (by decide)]; xreg; exact c5
  have g12 : (f2 .GPR)[12]! = BitVec.ofNat 64 pc := by rw [hk2 12 (by decide)]; xreg; exact c12
  have g13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by
    rw [hk2 13 (by decide)]; xreg; exact c13
  replace h42 : (f2 .GPR)[4]! = sp - 72 := by rw [h42]; bv_omega
  rw [show n - 10 + 1 = n - 9 by omega]
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  generalize hG5 : f2 .GPR = G5 at g3 g5 g12 g13 h42
  -- mov 0x8(%rsp),%ecx; mov (%rsp),%r9d
  xstep Hc with A1 (v := BitVec.ofInt 32 (e.fi.fc.depthAt pc))
  all_goals try (rw [h42])
  all_goals try pside
  have l1 : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; simp
  have l3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have l4 : (f2 .GPR)[4]! = sp - 72 := by xreg; exact h42
  have l5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact g5
  have l12 : (f2 .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact g12
  have l13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact g13
  clear hgpr
  generalize hG6 : f2 .GPR = G6 at l1 l3 l4 l5 l12 l13
  xstep Hc with A0 (v := BitVec.ofNat 32 (e.fi.fc.byte pc))
  all_goals try (rw [l4])
  all_goals try pside
  have m9 : (f2 .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by xreg; simp
  have m1 : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact l1
  have m3 : (f2 .GPR)[3]! = e.j := by xreg; exact l3
  have m4 : (f2 .GPR)[4]! = sp - 72 := by xreg; exact l4
  have m5 : (f2 .GPR)[5]! = BitVec.ofNat 64 pc := by xreg; exact l5
  have m12 : (f2 .GPR)[12]! = BitVec.ofNat 64 pc := by xreg; exact l12
  have m13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (opSize (e.fi.fc.byte pc)) := by xreg; exact l13
  clear hgpr
  generalize hG7 : f2 .GPR = G7 at m1 m3 m4 m5 m9 m12 m13
  -- jmp 0x41116b
  xstep Hc
  have hg : f2 .GPR = G7 := by rw [hgpr]
  clear hgpr
  ihave Hs := xgs_spc $$ [A0 B0 A1 B1 S2]
  · iframe A0 B0 A1 B1 S2
  have hl2 := (Jit.xg_checkFacts (e.i.lf.getD pc 0)).le e.i t
  iapply (xgs_post (t := (Jit.jexec (Jit.checkFacts (e.i.lf.getD pc 0)) e.i t).2) hn hcfg hrip
    (by rw [hg]; exact m4) hsp hs8 hal hpm (by rw [hg]; exact m3) (by rw [hg]; exact m5)
    (by rw [hg]; exact m12) (by rw [hg]; exact m9) (by rw [hg]; exact m1) (by rw [hg]; exact m13)
    hWW hw hpc (by omega) (by rw [Jit.xgs_checkFacts_fix]; exact hF) hR) $$ Hc HP Hs HW Hfr

end

end SafeJIT.X86.Sep
