import SafeJIT.X86.Jit.XG.UnopDblLoop
import SafeJIT.X86.Jit.XG.Q5Len
import SafeJIT.X86.Jit.Intf.XGenOps

/-! `gen_unop_double` (`src/x86_64/jit.c`): the two exits. `xud_ret` restores and returns
(`TONUM` of a number), `xud_tail` calls `canon_nan` and tail-calls `store_stack`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The four callee-saved registers `gen_unop_double` saves (`rbx` lowest). -/
abbrev xudFr (Gr : Vector (BitVec 64) 16) (sp : Addr) : IP := iprop(
  ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! ∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! ∗
  ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! ∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]!)

/-- The continuation of `gen_unop_double`. -/
abbrev xudRK (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (n : Nat) (sp ra : Addr) (dq : DFrac) (pm : Perm)
    (Gr : Vector (BitVec 64) 16) (sF : Jit.JS) : IP :=
  retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp sF))

set_option maxHeartbeats 32000000 in
/-- From `0x40ffef`: `add $8,%rsp`, restore and return. -/
theorem xud_ret {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {sF : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w : BitVec 64}
    (hn : 5 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40ffef#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hpm : pm.r = true) :
    ⊢ codeAt 0x40ffc0#64 xudCode -∗ xgW e (n - 5) (sp - 40) sF -∗ ptsN (sp - 40) (.own 1) rwPerm 8 w -∗
      xudFr Gr sp -∗ bytesQ sp dq pm (qword ra) -∗ xudRK e Φ E n sp ra dq pm Gr sF -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW Pd ⟨P3, P5, P12, P13⟩ Hr Hk
  generalize hG : f .GPR = G0 at *
  -- add $8,%rsp
  xstep Hc
  have h4' : (f .GPR)[4]! = sp - 32 := by xreg; rw [h4]; bv_omega
  have h14' : (f .GPR)[14]! = Gr[14]! := by xreg; exact h14
  have h15' : (f .GPR)[15]! = Gr[15]! := by xreg; exact h15
  clear h4 h14 h15
  generalize hG1 : f .GPR = G1 at *
  have a1 : sp - 32 + 8 = sp - 24 := by bv_omega
  have a2 : sp - 24 + 8 = sp - 16 := by bv_omega
  have a3 : sp - 16 + 8 = sp - 8 := by bv_omega
  have a4 : sp - 8 + 8 = sp := by bv_omega
  have a1' : sp - 32 + 8#64 = sp - 24 := a1
  have a2' : sp - 24 + 8#64 = sp - 16 := a2
  have a3' : sp - 16 + 8#64 = sp - 8 := a3
  have a4' : sp - 8 + 8#64 = sp := a4
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[3]!]
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [h4'])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[5]!]
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (first | simp only [h4', a1, a1'] | (xreg; simp only [h4', a1, a1']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[12]!]
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (first | simp only [h4', a1, a1', a2, a2'] | (xreg; simp only [h4', a1, a1', a2, a2']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[13]!]
  xstep Hc with P13 (v := Gr[13]!)
  all_goals try (first | simp only [h4', a1, a1', a2, a2', a3, a3'] |
    (xreg; simp only [h4', a1, a1', a2, a2', a3, a3']))
  all_goals try mside
  have h4e : (f .GPR)[4]! = sp := by xreg; simp only [h4', a1, a1', a2, a2', a3, a3', a4, a4']
  have hke : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · exact h14'
    · exact h15'
  generalize hG4 : f .GPR = G4 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h4e])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4e]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), hke i hi]
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  iapply Hk $$ %f %hret [HW Pd P3 P5 P12 P13] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 5 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  iframe HW
  iapply slots_succ.2
  isplitl [Pd]
  · iexists _; iexact Pd
  rw [show sp - 40 + 8 = sp - 32 by bv_omega]
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  rw [a1]
  iapply slots_succ.2
  isplitl [P5]
  · iexists _; iexact P5
  rw [a2]
  iapply slots_succ.2
  isplitl [P12]
  · iexists _; iexact P12
  rw [a3]
  iapply slots_succ.2
  isplitl [P13]
  · iexists _; iexact P13
  iapply slots_zero

variable [SafeJIT.Holds canon_nan_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- From `0x410117`: `canon_nan(j, RAX)`, restore, and the tail call
`store_stack(j, RAX, k, AT_DOUBLE)`. -/
theorem xud_tail {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int} {w : BitVec 64}
    (hn : 52 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410117#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 256 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ffc0#64 xudCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w -∗ xudFr Gr sp -∗ bytesQ sp dq pm (qword ra) -∗
      xudRK e Φ E n sp ra dq pm Gr
        (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_DOUBLE) e.i (Jit.jexec (Jit.canonNan Jit.RAX) e.i s).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Pd ⟨P3, P5, P12, P13⟩ Hr Hk
  generalize hG : f .GPR = G0 at *
  -- mov %rbx,%rdi; xor %esi,%esi
  xstep Hc
  xstep Hc
  -- call canon_nan
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x410121#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h4]
  have hce : XGC e f &canon_nan#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  have f3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have f12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact h12
  have f14 : (f .GPR)[14]! = Gr[14]! := by xreg; exact h14
  have f15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact h15
  ihave HS := canon_nan_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s) (r := Jit.RAX)
    hce (by omega) (by xreg; rfl) (by decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact f3
  have g12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 12 (by decide)]; exact f12
  have g14 : (f2 .GPR)[14]! = Gr[14]! := by rw [hk2 14 (by decide)]; exact f14
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; exact f15
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d f3 f12 f14 f15
  subst hra1
  have hl1 : (Jit.jexec (Jit.canonNan Jit.RAX) e.i s).2.buf.length + 128 < 2 ^ 29 := by
    have := ((Jit.qgr_canonNan Jit.RAX).h e.i s).1; omega
  generalize hs1 : (Jit.jexec (Jit.canonNan Jit.RAX) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [show n - 6 + 1 = n - 5 by omega]
  -- add $8,%rsp; mov %r12d,%edx; mov %rbx,%rdi; mov $2,%ecx
  xstep Hc
  have e12 : gpr32 f2 12 = BitVec.ofInt 32 k := by unfold gpr32; xreg; exact g12
  xstep Hc
  rw [e12] at hgpr
  xstep Hc
  xstep Hc
  have r4 : (f2 .GPR)[4]! = sp - 32 := by xreg; rw [h42]; bv_omega
  have r2 : (f2 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k := by
    xreg; generalize BitVec.ofInt 32 k = x; bv_omega
  have r7 : (f2 .GPR)[7]! = e.j := by xreg; exact g3
  have r1 : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 Jit.AT_DOUBLE := by xreg; rfl
  have r14 : (f2 .GPR)[14]! = Gr[14]! := by xreg; exact g14
  have r15 : (f2 .GPR)[15]! = Gr[15]! := by xreg; exact g15
  clear hgpr e12 h42 g3 g12 g14 g15
  generalize hG3 : f2 .GPR = G3 at *
  have a1 : sp - 32 + 8 = sp - 24 := by bv_omega
  have a2 : sp - 24 + 8 = sp - 16 := by bv_omega
  have a3 : sp - 16 + 8 = sp - 8 := by bv_omega
  have a4 : sp - 8 + 8 = sp := by bv_omega
  have a1' : sp - 32 + 8#64 = sp - 24 := a1
  have a2' : sp - 24 + 8#64 = sp - 16 := a2
  have a3' : sp - 16 + 8#64 = sp - 8 := a3
  have a4' : sp - 8 + 8#64 = sp := a4
  -- pop %rbx; xor %esi,%esi; pop %rbp; pop %r12; pop %r13
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[3]!]
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [r4])
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[5]!]
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (first | simp only [r4, a1, a1'] | (xreg; simp only [r4, a1, a1']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[12]!]
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (first | simp only [r4, a1, a1', a2, a2'] | (xreg; simp only [r4, a1, a1', a2, a2']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[13]!]
  xstep Hc with P13 (v := Gr[13]!)
  all_goals try (first | simp only [r4, a1, a1', a2, a2', a3, a3'] |
    (xreg; simp only [r4, a1, a1', a2, a2', a3, a3']))
  all_goals try mside
  -- jmp store_stack
  xstep Hc
  have hsp4 : (f2 .GPR)[4]! = Gr[4]! := by
    xreg; rw [hsp]; simp only [r4, a1, a1', a2, a2', a3, a3', a4, a4']
  have hcs : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · exact r14
    · exact r15
  have hcs' : XGC e f2 &store_stack#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact r7⟩
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s1) 5 (by omega) (by omega)
    $$ [HW Pd P3 P5 P12 P13]
  · rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [Pd]
    · iexists _; iexact Pd
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    rw [a1]
    iapply slots_succ.2
    isplitl [P5]
    · iexists _; iexact P5
    rw [a2]
    iapply slots_succ.2
    isplitl [P12]
    · iexists _; iexact P12
    rw [a3]
    iapply slots_succ.2
    isplitl [P13]
    · iexists _; iexact P13
    iapply slots_zero
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s1) (G0 := Gr)
    (m := Jit.storeStack Jit.RAX k Jit.AT_DOUBLE) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_DOUBLE) e.i s1).2))
    hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := store_stack_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f2) (s := s1) (rs := Jit.RAX)
    (k := k) (t := Jit.AT_DOUBLE)
    hcs' (by omega) (by xreg; rfl) (by xreg; exact r2) (by xreg; exact r1) (by decide) hk0 hk (by decide)
    (by omega)
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

end SafeJIT.X86.Sep
