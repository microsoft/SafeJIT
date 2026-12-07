import SafeJIT.X86.Jit.XG.GuardIntLoop
import SafeJIT.X86.Jit.XG.VsArithCommon

/-! `guard_int` (`src/x86_64/jit.c`): proof of `guard_int_spec`. Unless the slot is known to be
an integer: `tag_of`, an `emit` and the inlined `put32` loop (`GuardIntLoop`), `deopt_if` and
`refine`; then the final `emit` (`movsxd`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ArchSem LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt]

/-- The six callee-saved registers `guard_int` saves (`rbx` lowest). -/
abbrev xgiFr (Gr : Vector (BitVec 64) 16) (sp : Addr) : IP := iprop(
  ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! ∗ ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! ∗
  ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! ∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! ∗
  ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! ∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]!)

/-- The return continuation of `guard_int`, ending with `movsxd r, r` on `s`. -/
abbrev xgiRK (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (n : Nat) (sp ra : Addr) (dq : DFrac) (pm : Perm)
    (Gr : Vector (BitVec 64) 16) (r : Nat) (s : Jit.JS) : IP :=
  retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
    (Jit.jexec (Jit.emit 0 1 0x63 r false r 0) e.i s).2))

set_option maxHeartbeats 32000000 in
/-- From `0x40d323`: the final `emit` (`movsxd r, r`), restore and return. -/
theorem xgi_fin {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {r : Nat} {w : BitVec 64}
    (hn : 44 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d323#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 r) (hr : r < 16) (hl : s.buf.length + 16 < 2 ^ 29)
    (hpm : pm.r = true) :
    ⊢ codeAt 0x40d300#64 xgiCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w -∗ xgiFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗ xgiRK e Φ E n sp ra dq pm Gr r s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Pd ⟨P3, P5, P12, P13, P14, P15⟩ Hr Hk
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 - 2 = n - 10 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%a1, S1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a2, S2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 56 - 8 - 8 by bv_omega,
    show sp - 56 - 8 - 8 + 8 = sp - 56 - 8 by bv_omega]
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) a2]
  xstep Hc with S2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (simp only [h4])
  all_goals try mside
  -- mov %ebp,%r8d; mov %rbx,%rdi; xor %r9d,%r9d
  have e5 : gpr32 f 5 = BitVec.ofNat 32 r := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [h5]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  -- push %rbp
  rw [ptsN_eq_bytes 8 (sp - 56 - 8 - 8) a1]
  xstep Hc with S1 writes (bytesOf 8 (BitVec.ofNat 64 r))
  all_goals try (simp only [h4, h5])
  all_goals try mside
  -- mov $0x63,%ecx; mov $1,%edx; xor %esi,%esi; call emit
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 56 - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d340#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (simp only [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 56 - 8 - 8 - 8 := by xreg; rw [h4]
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 10) (s := s) (va := BitVec.ofNat 64 r) (vd := 0#64)
    (pfx := 0) (w := 1) (opc := 0x63) (reg := r) (rm := r) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg; apply BitVec.eq_of_toNat_eq; simp) (by xreg <;> rfl)
    (by apply BitVec.eq_of_toNat_eq; simp <;> omega) (by decide)
    (by decide) (by decide) (by decide) hr hr (by decide) (by decide) hl)
  ihave HM := M
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [S1 S2] Q0
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 56 - 8 - 8 - 8 + 8#64 = sp - 56 - 8 - 8 by bv_omega,
      show sp - 56 - 8 - 8 - 8 + 16#64 = sp - 56 - 8 by bv_omega]
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    iframe S1 S2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨S1, S2⟩ HW
  try rw [h4d]
  rw [show sp - 56 - 8 - 8 - 8 + 8#64 = sp - 72 by bv_omega,
    show sp - 56 - 8 - 8 - 8 + 16#64 = sp - 64 by bv_omega, show sp - 56 - 8 - 8 = sp - 72 by bv_omega,
    show n - 10 + 1 = n - 9 by omega]
  replace h42 : (f2 .GPR)[4]! = sp - 72 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d M
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x63 r false r 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- add $0x18,%rsp
  xstep Hc
  have hq0 : (f2 .GPR)[4]! = sp - 48 := by xreg; rw [h42]; bv_omega
  have e1 := hgpr
  generalize hG3 : f2 .GPR = G3 at *
  -- pops
  have a1 : sp - 48 + 8 = sp - 40 := by bv_omega
  have a2 : sp - 40 + 8 = sp - 32 := by bv_omega
  have a3 : sp - 32 + 8 = sp - 24 := by bv_omega
  have a4 : sp - 24 + 8 = sp - 16 := by bv_omega
  have a5 : sp - 16 + 8 = sp - 8 := by bv_omega
  have a6 : sp - 8 + 8 = sp := by bv_omega
  have a1' : sp - 48 + 8#64 = sp - 40 := a1
  have a2' : sp - 40 + 8#64 = sp - 32 := a2
  have a3' : sp - 32 + 8#64 = sp - 24 := a3
  have a4' : sp - 24 + 8#64 = sp - 16 := a4
  have a5' : sp - 16 + 8#64 = sp - 8 := a5
  have a6' : sp - 8 + 8#64 = sp := a6
  rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!]
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [hq0])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 40) Gr[5]!]
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (first | simp only [hq0, a1, a1'] | (xreg; simp only [hq0, a1, a1']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[12]!]
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2'] | (xreg; simp only [hq0, a1, a1', a2, a2']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[13]!]
  xstep Hc with P13 (v := Gr[13]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2', a3, a3'] | (xreg; simp only [hq0, a1, a1', a2, a2', a3, a3']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[14]!]
  xstep Hc with P14 (v := Gr[14]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4'] | (xreg; simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[15]!]
  xstep Hc with P15 (v := Gr[15]!)
  all_goals try (first | simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4', a5, a5'] | (xreg; simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4', a5, a5']))
  all_goals try mside
  have h4e : (f2 .GPR)[4]! = sp := by xreg; simp only [hq0, a1, a1', a2, a2', a3, a3', a4, a4', a5, a5', a6, a6']
  have hke : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  generalize hG4 : f2 .GPR = G4 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h4e])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f2 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4e]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), hke i hi]
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  ihave P14 := ptsN_of_bytes $$ P14
  ihave P15 := ptsN_of_bytes $$ P15
  iapply Hk $$ %f2 %hret [HW S1 S2 Pd P3 P5 P12 P13 P14 P15] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 9 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 9) = sp - 72 from rfl]
  rw [hs1]
  iframe HW
  iapply slots_succ.2
  isplitl [S1]
  · iexists _; iexact S1
  rw [show sp - 72 + 8 = sp - 64 by bv_omega]
  iapply slots_succ.2
  isplitl [S2]
  · iexists _; iexact S2
  rw [show sp - 64 + 8 = sp - 56 by bv_omega]
  iapply slots_succ.2
  isplitl [Pd]
  · iexists _; iexact Pd
  rw [show sp - 56 + 8 = sp - 48 by bv_omega]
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
  rw [a4]
  iapply slots_succ.2
  isplitl [P14]
  · iexists _; iexact P14
  rw [a5]
  iapply slots_succ.2
  isplitl [P15]
  · iexists _; iexact P15
  iapply slots_zero

variable [SafeJIT.Holds deopt_if_spec.Stmt] [SafeJIT.Holds refine_spec.Stmt]
variable [SafeJIT.Holds xrealloc_spec.Stmt]

theorem xgi_refine_buf (k : Int) (t : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.refine k t) i s).2.buf = s.buf := by
  simp only [Jit.refine, Jit.jexec_bind, vsarith_jexec_modify, Jit.jexec_get]; split <;> rfl

set_option maxHeartbeats 32000000 in
/-- After the loop (`0x40d3ab`): `deopt_if(j, CC_NE)`, `refine(j, k, AT_INT)`, then `xgi_fin`. -/
theorem xgi_after {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {r : Nat} {k : Int} {w : BitVec 64}
    (hn : 44 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d3ab#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 r) (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k)
    (hr : r < 16) (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 160 < 2 ^ 29)
    (hpm : pm.r = true) :
    ⊢ codeAt 0x40d300#64 xgiCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w -∗ xgiFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      xgiRK e Φ E n sp ra dq pm Gr r
        (Jit.jexec (Jit.refine k 1) e.i (Jit.jexec (Jit.deoptIf (some 5)) e.i s).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Pd Fr Hr Hk
  generalize hG : f .GPR = G0 at *
  -- mov %rbx,%rdi; mov $5,%esi; call deopt_if
  xstep Hc
  xstep Hc
  rw [show n - 7 = n - 8 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d3b8#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 56 - 8 := by xreg; rw [h4]
  have hce : XGC e f &deopt_if#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  ihave HS := deopt_if_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f) (s := s)
    (cc := some 5) hce (by omega) (by xreg; rfl) (by intro c hc; cases hc; omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h3
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 r := by rw [hk2 5 (by decide)]; xreg; exact h5
  have g12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 12 (by decide)]; xreg; exact h12
  replace h42 : (f2 .GPR)[4]! = sp - 56 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  have hl1 : (Jit.jexec (Jit.deoptIf (some 5)) e.i s).2.buf.length + 32 < 2 ^ 29 := by
    have := vsarith_deopt_len 5 e.i s; omega
  generalize hs1 : (Jit.jexec (Jit.deoptIf (some 5)) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [show n - 8 + 1 = n - 7 by omega]
  -- mov $1,%edx; mov %r12d,%esi; mov %rbx,%rdi; call refine
  xstep Hc
  have e12 : gpr32 f2 12 = BitVec.ofInt 32 k := by unfold gpr32; xreg; exact g12
  xstep Hc
  rw [e12] at hgpr
  xstep Hc
  rw [show n - 7 = n - 8 + 1 by omega]
  ihave ⟨⟨%w1, Q1⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d3c8#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 56 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &refine#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  ihave HS := refine_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f2) (s := s1) (k := k) (t := 1)
    hce (by omega) (by xreg; generalize BitVec.ofInt 32 k = x; bv_omega) (by xreg; rfl) hk0 hk (by decide)
  iapply (xgspec_call (ra := ra2) h4d (by bv_omega)) $$ HS HP HW Q1
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  have q3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; xreg; exact g3
  have q5 : (f3 .GPR)[5]! = BitVec.ofNat 64 r := by rw [hk3 5 (by decide)]; xreg; exact g5
  replace h43 : (f3 .GPR)[4]! = sp - 56 := by rw [h43]; (try rw [h4d]); bv_omega
  clear hgpr hk3 hcfg hrip hce h4d
  subst hra2
  rw [show n - 8 + 1 = n - 7 by omega]
  -- jmp 0x40d323
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  iapply (xgi_fin (s := (Jit.jexec (Jit.refine k 1) e.i s1).2) hn hcfg hrip (by rw [hgpr]; exact h43) hsp hal hs8
    (by rw [hgpr]; exact q3) (by rw [hgpr]; exact q5) hr (by rw [xgi_refine_buf]; omega) hpm) $$ Hc HP HW Pd Fr Hr Hk

variable [SafeJIT.Holds tag_of_spec.Stmt]

theorem xgi_tag_len (r : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.tagOf r) i s).2.buf.length ≤ s.buf.length + 21 := by
  rw [Jit.jexec_tagOf]
  have := xg_emitB_len 0 1 0x89 r false Jit.T0 0
  have := xg_emitB_len 0 1 0xc1 Jit.SH_SHR false Jit.T0 0
  simp only [Jit.tagOfB, List.length_append, List.length_cons, List.length_nil]; omega

/-- The state after `tagOf r; cmp t0d, 0xfff9` (the slow path before `deopt_if`). -/
def xgiS (i : Jit.JIn) (r : Nat) (s : Jit.JS) : Jit.JS :=
  let s2 := (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) i (Jit.jexec (Jit.tagOf r) i s).2).2
  { s2 with buf := s2.buf ++ xgiBs 0 }

set_option maxHeartbeats 32000000 in
/-- The slow path from `0x40d350`: `tag_of`, `emit` (`cmp`), the `put32` loop, then `xgi_after`. -/
theorem xgi_slow {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {r : Nat} {k : Int} {w : BitVec 64}
    (hn : 44 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d350#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h7 : (f .GPR)[7]! = e.j) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 r)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r) (h0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofInt 32 k)
    (hr : r < 16) (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 256 < 2 ^ 29)
    (hpm : pm.r = true) :
    ⊢ codeAt 0x40d300#64 xgiCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w -∗ xgiFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      xgiRK e Φ E n sp ra dq pm Gr r
        (Jit.jexec (Jit.refine k 1) e.i (Jit.jexec (Jit.deoptIf (some 5)) e.i (xgiS e.i r s)).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Pd Fr Hr Hk
  generalize hG : f .GPR = G0 at *
  -- mov %rax,%r12; xor %r13d,%r13d; mov $0xfff9,%r15d; call tag_of
  xstep Hc
  xstep Hc
  xstep Hc
  rw [show n - 7 = n - 8 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d361#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 56 - 8 := by xreg; rw [h4]
  have hce : XGC e f &tag_of#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have f3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have f5 : (f .GPR)[5]! = BitVec.ofNat 64 r := by xreg; exact h5
  have f12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact h0
  have f13 : (f .GPR)[13]! = 0#64 := by xreg <;> rfl
  have f15 : (f .GPR)[15]! = 0xfff9#64 := by xreg <;> rfl
  ihave HS := tag_of_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f) (s := s) (r := r)
    hce (by omega) (by xreg; exact h6) hr (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact f3
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 r := by rw [hk2 5 (by decide)]; exact f5
  have g12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 12 (by decide)]; exact f12
  have g13 : (f2 .GPR)[13]! = 0#64 := by rw [hk2 13 (by decide)]; exact f13
  have g15 : (f2 .GPR)[15]! = 0xfff9#64 := by rw [hk2 15 (by decide)]; exact f15
  replace h42 : (f2 .GPR)[4]! = sp - 56 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d f3 f5 f12 f13 f15
  subst hra1
  have hl1 : (Jit.jexec (Jit.tagOf r) e.i s).2.buf.length + 235 < 2 ^ 29 := by
    have := xgi_tag_len r e.i s; omega
  generalize hs1 : (Jit.jexec (Jit.tagOf r) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [show n - 8 + 1 = n - 7 by omega]
  -- push $0; xor %edx,%edx; xor %r9d,%r9d; push $0xb; mov $7,%r8d; mov $0x81,%ecx; xor %esi,%esi;
  -- mov %rbx,%rdi; call emit
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 - 2 = n - 10 + 1 by omega]
  ihave ⟨⟨%w1, Q1⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%b1, T1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%b2, T2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 56 - 8 - 8 by bv_omega,
    show sp - 56 - 8 - 8 + 8 = sp - 56 - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) b2]
  xstep Hc with T2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (simp only [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 56 - 8 - 8) b1]
  xstep Hc with T1 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (simp only [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 56 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d37f#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (simp only [h42])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 56 - 8 - 8 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have q5 : (f2 .GPR)[5]! = BitVec.ofNat 64 r := by xreg; exact g5
  have q12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact g12
  have q13 : (f2 .GPR)[13]! = 0#64 := by xreg; exact g13
  have q15 : (f2 .GPR)[15]! = 0xfff9#64 := by xreg; exact g15
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 10) (s := s1) (va := 11#64) (vd := 0#64)
    (pfx := 0) (w := 0) (opc := 0x81) (reg := 7) (rm := 11) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [T1 T2] Q1
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 56 - 8 - 8 - 8 + 8#64 = sp - 56 - 8 - 8 by bv_omega,
      show sp - 56 - 8 - 8 - 8 + 16#64 = sp - 56 - 8 by bv_omega]
    ihave T1 := ptsN_of_bytes $$ T1
    ihave T2 := ptsN_of_bytes $$ T2
    iframe T1 T2
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨T1, T2⟩ HW
  try rw [h4d]
  rw [show sp - 56 - 8 - 8 - 8 + 8#64 = sp - 72 by bv_omega,
    show sp - 56 - 8 - 8 - 8 + 16#64 = sp - 64 by bv_omega, show sp - 56 - 8 - 8 = sp - 72 by bv_omega,
    show n - 10 + 1 = n - 9 by omega]
  have u3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; exact q3
  have u5 : (f3 .GPR)[5]! = BitVec.ofNat 64 r := by rw [hk3 5 (by decide)]; exact q5
  have u12 : (f3 .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk3 12 (by decide)]; exact q12
  have u13 : (f3 .GPR)[13]! = 0#64 := by rw [hk3 13 (by decide)]; exact q13
  have u15 : (f3 .GPR)[15]! = 0xfff9#64 := by rw [hk3 15 (by decide)]; exact q15
  replace h43 : (f3 .GPR)[4]! = sp - 72 := by rw [h43]; (try rw [h4d]); bv_omega
  clear hgpr hk3 hcfg hrip hce h4d M q3 q5 q12 q13 q15 g3 g5 g12 g13 g15 h42
  subst hra2
  have hl2 : (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) e.i s1).2.buf.length + 225 < 2 ^ 29 := by
    have := xg_emit_len 0 0 0x81 7 false 11 0 e.i s1; omega
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  -- pop %rax; pop %rdx
  rw [ptsN_eq_bytes 8 (sp - 72) 11#64]
  xstep Hc with T1 (v := 11#64)
  all_goals try (rw [h43])
  all_goals try mside
  have a1 : sp - 72 + 8 = sp - 64 := by bv_omega
  have a1' : sp - 72 + 8#64 = sp - 64 := a1
  rw [ptsN_eq_bytes 8 (sp - 64) 0#64]
  xstep Hc with T2 (v := 0#64)
  all_goals try (first | simp only [h43, a1, a1'] | (xreg; simp only [h43, a1, a1']))
  all_goals try mside
  ihave T1 := ptsN_of_bytes $$ T1
  ihave T2 := ptsN_of_bytes $$ T2
  have hL : xgiL (sp - 56) e.j (BitVec.ofNat 64 r) (f3 .GPR)[12]! 0 f3 := by
    refine ⟨hcfg, by rw [hrip]; rfl, ?_, by xreg; exact u3, by xreg; exact u5, rfl,
      by xreg; exact u13, by xreg; exact u15⟩
    xreg; simp only [h43, a1, a1']; bv_omega
  have v12 : (f3 .GPR)[12]! = G3[12]! := by xreg
  rw [v12] at hL
  ihave HW := (xgW_pop (e := e) (n := n - 7) (sp := sp - 56) (s := s2) 2 (by omega) (by bv_omega)) $$ [T1 T2 HW]
  · rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega, show n - 7 - 2 = n - 9 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [T1]
    · iexists _; iexact T1
    rw [a1]
    iapply slots_succ.2
    isplitl [T2]
    · iexists _; iexact T2
    rw [show sp - 64 + 8 = sp - 56 by bv_omega]
    iapply slots_zero
  iapply (xgi_loop (e := e) (Φ := Φ) (E := E) (m := n - 7) (by omega) 4 0 s2 f3 rfl hL (by omega)) $$ Hc HP HW
  iintro %f4 %hL4 HW
  obtain ⟨hcfg4, hrip4, h44, h34, h54, h124, -, -⟩ := hL4
  have hS : xgiS e.i r s = { s2 with buf := s2.buf ++ xgiBs 0 } := by
    unfold xgiS; rw [hs1, hs2]
  rw [hS]
  iapply (xgi_after hn hcfg4 (by rw [hrip4]; rfl) h44 hsp hal hs8 h34 h54 (by rw [h124]; exact u12)
    hr hk0 hk (by simp [xgiBs]; omega) hpm) $$ Hc HP HW Pd Fr Hr Hk

theorem xgi_put32 (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.put32 (BitVec.ofInt 32 0xFFF9)) i s = ((), { s with buf := s.buf ++ xgiBs 0 }) := by
  simp only [Jit.put32, Jit.jexec_bind, Jit.jexec_put8, List.append_assoc]
  rfl

theorem xgi_jexec (r k : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.guardInt r k) i s = if s.stype.getD k 0 = 1 then
      Jit.jexec (Jit.emit 0 1 0x63 r false r 0) i s else
      Jit.jexec (Jit.emit 0 1 0x63 r false r 0) i
        (Jit.jexec (Jit.refine k 1) i (Jit.jexec (Jit.deoptIf (some 5)) i (xgiS i r s)).2).2 := by
  simp only [Jit.guardInt, Jit.stypeAt, Jit.jexec_bind, Jit.jexec_get, Jit.jexec_pure, Int.toNat_natCast]
  by_cases h : s.stype.getD k 0 = 1
  · rw [if_pos h, if_neg (by simpa [Jit.AT_INT] using h)]; rfl
  · rw [if_neg h, if_pos (by simpa [Jit.AT_INT] using h)]
    simp only [Jit.MOVSXD, Jit.ALUI, Jit.ALU_CMP, Jit.T0, Jit.TAG_INT, Jit.jexec_bind, xgi_put32, xgiS,
      Jit.AT_INT, Jit.CC_NE]
    try delta Jit.TAG_INT
    rw [if_neg (show ¬(-128 ≤ (65529 : Int) ∧ (65529 : Int) < 128) by decide)]
    simp only [Jit.jexec_bind, xgi_put32]
    rfl

set_option maxHeartbeats 32000000 in
spec_holds guard_int_spec := by
  obtain ⟨k, rfl⟩ : ∃ k' : Nat, k = k' := ⟨k.toNat, by omega⟩
  unfold XGSpec XGSpecR
  rw [xgi_jexec]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40d300#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xgiCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  rw [hsp] at hn8
  have hkm : (k : Int) < e.fi.fc.maxStack := hk
  have hms := e.hms
  ihave ⟨Hf, HW⟩ := xgW_push 7 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 7) = sp - 56 from rfl]
  ihave ⟨⟨%a1, S1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a2, S2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a3, S3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a4, S4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a5, S5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a6, S6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a7, S7⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 56 + 8 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 - 8 - 8 - 8 + 8 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 - 8 - 8 + 8 = sp - 8 - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 - 8 + 8 = sp - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 + 8 = sp - 8 - 8 by bv_omega,
    show sp - 8 - 8 + 8 = sp - 8 by bv_omega]
  -- push %r15
  rw [ptsN_eq_bytes 8 (sp - 8) a7]
  xstep Hc with S7 writes (bytesOf 8 Gr[15]!)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- movslq %edx,%rax
  have e2 : gpr32 f 2 = BitVec.ofNat 32 k := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h2]; simp
  xstep Hc
  have hk32 : BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := cs_sext_ofNat (by omega)
  rw [e2, hk32] at hgpr
  -- push %r14; push %r13; push %r12; push %rbp
  rw [ptsN_eq_bytes 8 (sp - 8 - 8) a6]
  xstep Hc with S6 writes (bytesOf 8 Gr[14]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8) a5]
  xstep Hc with S5 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8) a4]
  xstep Hc with S4 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8 - 8) a3]
  xstep Hc with S3 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- mov %esi,%ebp
  have e6 : gpr32 f 6 = BitVec.ofNat 32 r := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  -- push %rbx; mov %rdi,%rbx; sub $8,%rsp
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8 - 8 - 8) a2]
  xstep Hc with S2 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  xstep Hc
  xstep Hc
  have c4 : (f .GPR)[4]! = sp - 56 := by xreg; rw [hsp]; bv_omega
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have c7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 r := by
    xreg; apply BitVec.eq_of_toNat_eq; simp; omega
  have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r := by xreg; exact h6
  have c0 : (f .GPR)[0]! = BitVec.ofNat 64 k := by xreg
  clear e2 e6 hk32
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%ps, %ht8, Pps, Pk, Cl⟩ := xg_stype_rd (k := k) (by omega) $$ HW
  -- mov 0x140(%rdi),%rdx
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (first | rw [c7] | (xreg; rw [c7]))
  all_goals try pside
  -- cmpb $1,(%rdx,%rax,1)
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 k) _]
  xstep Hc with Pk (v := ((BitVec.ofNat 8 (s.stype.getD k 0) : BitVec 8) : BitVec (8 * 1)))
  all_goals try (xreg; rw [c0]; done)
  all_goals try (xreg; rw [c0, BitVec.add_comm]; done)
  all_goals try (xreg; done)
  all_goals try (xreg; rw [BitVec.add_comm]; done)
  all_goals try (rw [c0])
  all_goals try pside
  -- jne
  xstep Hc
  have d4 : (f .GPR)[4]! = sp - 56 := by xreg; exact c4
  have d3 : (f .GPR)[3]! = e.j := by xreg; exact c3
  have d7 : (f .GPR)[7]! = e.j := by xreg; exact c7
  have d5 : (f .GPR)[5]! = BitVec.ofNat 64 r := by xreg; exact c5
  have d6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r := by xreg; exact c6
  have d0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofInt 32 (k : Int) := by
    xreg; rw [c0]; apply BitVec.eq_of_toNat_eq; simp
  ihave HW := Cl $$ Pps Pk
  ihave P2 := ptsN_of_bytes $$ S2
  ihave P3 := ptsN_of_bytes $$ S3
  ihave P4 := ptsN_of_bytes $$ S4
  ihave P5 := ptsN_of_bytes $$ S5
  ihave P6 := ptsN_of_bytes $$ S6
  ihave P7 := ptsN_of_bytes $$ S7
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega,
    show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  have hs8 : 8 * n ≤ sp.toNat := hn8
  by_cases ht : s.stype.getD k 0 = 1
  · rw [if_pos ht]
    rw [ht] at hrip
    simp at hrip
    iapply (xgi_fin (s := s) hn hcfg hrip d4 hsp hal hs8 d3 d5 hr (by omega) hpm) $$ Hc HP HW S1 [P2 P3 P4 P5 P6 P7] Hr Hk
    isplitl [P2]
    · iexact P2
    isplitl [P3]
    · iexact P3
    isplitl [P4]
    · iexact P4
    isplitl [P5]
    · iexact P5
    isplitl [P6]
    · iexact P6
    iexact P7
  · rw [if_neg ht]
    have hne : (BitVec.ofNat 8 (s.stype.getD k 0) - 1#8 == 0) = false := by
      rw [beq_eq_false_iff_ne]; bv_omega
    rw [hne] at hrip
    simp at hrip
    iapply (xgi_slow (k := (k : Int)) (s := s) hn hcfg hrip d4 hsp hal hs8 d3 d7 d5 d6 d0 hr hk0 hk hl hpm)
      $$ Hc HP HW S1 [P2 P3 P4 P5 P6 P7] Hr Hk
    isplitl [P2]
    · iexact P2
    isplitl [P3]
    · iexact P3
    isplitl [P4]
    · iexact P4
    isplitl [P5]
    · iexact P5
    isplitl [P6]
    · iexact P6
    iexact P7

end SafeJIT.X86.Sep
