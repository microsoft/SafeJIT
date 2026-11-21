import SafeJITX86.Jit.XG.GuardIntLoop

/-! `guard_int` (`src/x86_64/jit.c`): proof of `guard_int_spec`. Unless the slot is known to be
an integer: `tag_of`, an `emit` and the inlined `put32` loop (`GuardIntLoop`), `deopt_if` and
`refine`; then the final `emit` (`movsxd`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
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
/-- From `0x40de83`: the final `emit` (`movsxd r, r`), restore and return. -/
theorem xgi_fin {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {r : Nat} {w : BitVec 64}
    (hn : 44 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40de83#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 r) (hr : r < 16) (hl : s.buf.length + 16 < 2 ^ 29)
    (hpm : pm.r = true) :
    ⊢ codeAt 0x40de60#64 xgiCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40dea0#64 := ⟨_, rfl⟩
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

end SafeJIT.X86.Sep
