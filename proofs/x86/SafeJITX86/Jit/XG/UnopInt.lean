import SafeJITX86.Jit.XG.UnopIntBr

/-! `gen_unop_int` (`src/x86_64/jit.c`): proof of `gen_unop_int_spec`: calls to `load_stack` and
`guard_int`, a dispatch on `op` (`NOT`, `BNOT`, `NEG`, `INC`/`DEC`, others; see `UnopIntBr`), then
`box_int` (or `box_bool`) and a tail call to `store_stack`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds guard_int_spec.Stmt]
  [SafeJIT.Holds store_stack_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
  [SafeJIT.Holds box_int_spec.Stmt] [SafeJIT.Holds box_bool_spec.Stmt] [SafeJIT.Holds deopt_if_spec.Stmt]
  [SafeJIT.Holds emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `INC`/`DEC` (`0x41007a`, `r12d` = 31 if `b`, else 32): `emit` of `add`/`sub $1,%eax` (`put8 1` in
`xui_s`), `deopt_if(j, CC_O)`, then `xui_box`. -/
theorem xui_incdec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int} (b : Bool)
    (hJ : xuiJ e Gr sp k 0x41007a#64 f)
    (h12 : (f .GPR)[12]!.setWidth 32 = if b then 31#32 else 32#32)
    (hn : 44 ≤ n) (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 512 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ffb0#64 xuiCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_INT) e.i (Jit.jexec (Jit.boxInt Jit.RAX) e.i
          (Jit.jexec (Jit.deoptIf (some 0)) e.i
            (xubP (Jit.jexec (Jit.emit 0 0 0x83 (if b then 0 else 5) false 0 0) e.i s).2 0x01#8)).2).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h42, g3, g5, gk⟩ := hJ
  iintro #Hc #HP HW P1 P2 P3 Hr Hk
  generalize hG : f .GPR = G0 at *
  rw [show n - 3 = n - 5 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 5 + 2 - 2 = n - 6 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega]
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 32) v2, show sp - 32 = sp - 24 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [h42] at hgpr
  -- xor %eax,%eax; cmp $0x1f,%r12d; mov %rbx,%rdi
  xstep Hc
  have e12 : gpr32 f 12 = if b then 31#32 else 32#32 := by unfold gpr32; xreg; exact h12
  xstep Hc
  xstep Hc
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 40) v1, show sp - 40 = sp - 24 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  have e0 : gprAt f 0 = 0#64 := by unfold gprAt; xreg
  -- setne %al; mov $0x83,%ecx; xor %edx,%edx; lea (%rax,%rax,4),%r8d; xor %r9d,%r9d; xor %esi,%esi
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  -- call emit
  rw [ptsN_eq_bytes 8 (sp - 48) v0, show sp - 48 = sp - 24 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x41009f#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0x83) (reg := if b then 0 else 5) (rm := 0) (mem := false) (disp := 0)
    hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rw [e0, e12]; cases b <;> decide) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by split <;> decide)
    (by decide) (by decide) (by decide) (by omega))
  ihave HM := M
  rw [show sp - 24 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega,
    show sp - 24 - 8 - 8 = sp - 40 by bv_omega, show sp - 24 - 8 = sp - 32 by bv_omega]
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] Q0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f2 %⟨hcfg2, hrip2, h42', hk2⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  replace h42' : (f2 .GPR)[4]! = sp - 40 := by rw [h42']; bv_omega
  have q3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact g3
  have q5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 5 (by decide)]; xreg; exact g5
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 0 := by
      simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3' h5' h12'
  clear hgpr hk2 hcfg hrip hce h4d M gk g3 g5 h42
  subst hra2
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0x83 (if b then 0 else 5) false 0 0) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 10 := by
    have := xg_emit_len 0 0 0x83 (if b then 0 else 5) false 0 0 e.i s; rw [← hs1]; exact this
  clear hs1
  rw [show n - 6 + 1 = n - 5 by omega]
  iapply (xui_s (f := f2) (Gr := Gr.set! 12 (f2 .GPR)[12]!) (k := k) hcfg2 hrip2 h42' q3 q5
    (fun i hi h3' h5' => by
      by_cases h12' : i = 12
      · subst h12'; exact (vector_set!_getElem!_self _ _ _ (by decide)).symm
      · rw [vector_set!_getElem!_ne _ _ _ _ (by omega)]; exact qk i hi h3' h5' h12')
    (by omega) hs8 (by omega)) $$ Hc HP HW Q1 Q2
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, h33, h53, hk3⟩, h73, h63⟩ HW
  generalize hs2 : xubP s1 0x01#8 = s2 at *
  have hl2 : s2.buf.length ≤ s1.buf.length + 1 := by rw [← hs2]; simp
  clear hs2
  generalize hG3 : f3 .GPR = G3 at *
  -- call deopt_if
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w1, R1⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w1]
  obtain ⟨ra5, hra5⟩ : ∃ v : BitVec 64, v = 0x4100c7#64 := ⟨_, rfl⟩
  xstep Hc with R1 writes (bytesOf 8 ra5)
  all_goals try (first | (xreg; rw [h43]; done) | rw [h43])
  all_goals try (subst hra5; mside)
  rw [bytesOf_qword ra5]
  have h4d : (f3 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h43]
  have hce : XGC e f3 &deopt_if#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h73⟩
  ihave HS := deopt_if_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f3) (s := s2)
    (cc := some 0) hce (by omega) (by xreg; rw [h63]; rfl) (by intro c hc; cases hc; omega) (by omega)
  iapply (xgspec_call (ra := ra5) h4d (by bv_omega)) $$ HS HP HW R1
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, -⟩ HW
  have u3 : (f5 .GPR)[3]! = e.j := by rw [hk5 3 (by decide)]; xreg; exact h33
  have u5 : (f5 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk5 5 (by decide)]; xreg; exact h53
  have uk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f5 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hk5 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [hk3 i hi h3' h5', vector_set!_getElem!_ne _ _ _ _ (by omega)]
  replace h45 : (f5 .GPR)[4]! = sp - 24 := by rw [h45]; bv_omega
  subst hra5
  rw [show n - 4 + 1 = n - 3 by omega]
  iapply (xui_box (f := f5) (Gr := Gr) (k := k) ⟨hcfg5, hrip5, h45, u3, u5, uk⟩
    hn hsp hal hs8 hk0 hk
    (by have := ((Jit.qgr_deoptIf (some 0)).h e.i s2).1; omega) hpm) $$ Hc HP HW P1 P2 P3 Hr Hk
