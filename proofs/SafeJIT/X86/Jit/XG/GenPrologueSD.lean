/-
`gen_prologue`, `0x40ddef`–`0x40de3d`: `emit(j, 0, 0, 0xff, 4, false, RSI, 0)`, `deopt_exit = len`,
`spill_locals(j)`, `emit(j, 0, 0, 0x89, 0, true, RBP, 16)`.
-/
import SafeJIT.X86.Jit.XG.GenPrologueSC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds spill_locals_spec.Stmt]
variable {E : CoPset} {Φ : Byte → IP}

set_option hygiene false in
/-- Side goals of a 4-byte access. -/
macro (name := gpsdMside4) "mside4" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.load4 hfit
  | exact hdat.store (n := 4) (by simp) (by decide) _)

set_option maxHeartbeats 8000000 in
theorem xpr_segD {e : XGEnv} {N : Nat} {f : Regs} {S : Addr} {s : Jit.JS} {Gr : Vector (BitVec 64) 16}
    (hp : xgpPost Gr S (fun r => r = 0x40ddef#64) f) (hS : S.toNat % 16 = 0)
    (hj : Gr[3]! = e.j) (hN : 43 ≤ N) (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ gP e Φ -∗ xgW e N S s -∗
      (∀ f', ⌜xgpPost Gr S (fun r => r = 0x40de3d#64) f'⌝ -∗
        xgW e N S (Jit.jexec (Jit.emit 0 0 0x89 0 true 5 16) e.i (Jit.jexec Jit.spillLocals e.i
          { (Jit.jexec (Jit.emit 0 0 0xff 4 false 6 0) e.i s).2 with
            deoptExit := (Jit.jexec (Jit.emit 0 0 0xff 4 false 6 0) e.i s).2.buf.length }).2).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hk⟩ := hp
  have h3 : (f .GPR)[3]! = e.j := (hk 3 (by decide)).trans hj
  unfold xgpK at hk
  generalize hG : f .GPR = G0 at *
  iintro #HP HW K
  ihave #Hc := (gP_text.trans xpr_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show N - 2 = N - 3 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show S - BitVec.ofNat 64 (8 * 2) = S - 16 by rfl, show S - 16 - 8 = S - 24 by bv_omega,
    show S - 16 + 8 = S - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (S - 8) w2]
  xstep Hc with P2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 16) w1]
  xstep Hc with P1 writes (bytesOf 8 (6 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try (rw [show S - 8 - 8 = S - 16 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 24) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40de0d#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (rw [show S - 8 - 8 - 8 = S - 24 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = S - 16 - 8 := by xreg; rw [h4]; bv_omega
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← hk i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  rw [show S - 8 = S - 16 + 8 by bv_omega, show S - 24 = S - 16 - 8 by bv_omega]
  iapply (xpr_emitC (Φ := Φ) (E := E) (M := N - 3) (s := s) (T := S - 16) (ra := ra1)
    (pfx := 0) (w := 0) (opc := 0xff) (reg := 4) (rm := 6) (mem := false) (disp := 0)
    hcfg hrip h4d (by bv_omega) (by bv_omega) (by xreg; exact h3) (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by xreg; rfl) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega))
    $$ HP HW P1 P2 P0
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ P1 P2 HW
  subst hra1
  clear hgpr hcfg hrip
  have hfk1 : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = Gr[i]! := fun i hi => (hk1 i hi).trans (hfk i hi)
  have h31 : (f1 .GPR)[3]! = e.j := (hfk1 3 (by decide)).trans hj
  clear hk1 hfk hk h3 h4
  generalize hG1 : f1 .GPR = G1 at *
  have hl1 := xg_emit_len 0 0 0xff 4 false 6 0 e.i s
  generalize hs0 : (Jit.jexec (Jit.emit 0 0 0xff 4 false 6 0) e.i s).2 = s0 at *
  ihave ⟨Hlen, ⟨%wde, Hde⟩, Hcl⟩ := xpr_de $$ HW
  rw [ptsN_eq_bytes 4 (e.j + 16#64)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s0.buf.length)
  all_goals try (rw [h31])
  all_goals try mside4
  xstep Hc
  have e0 : gpr32 f 0 = BitVec.ofNat 32 s0.buf.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  rw [ptsN_eq_bytes 4 (e.j + 48#64)]
  xstep Hc with Hde writes (bytesOf 4 (BitVec.ofNat 32 s0.buf.length))
  all_goals try (rw [h31])
  all_goals try (rw [e0])
  all_goals try mside4
  ihave Hde := ptsN_of_bytes $$ Hde
  ihave HW := Hcl $$ Hlen Hde
  generalize hs1 : { s0 with deoptExit := s0.buf.length } = s1 at *
  have hl1' : s1.buf.length = s0.buf.length := by rw [← hs1]
  -- call spill_locals
  ihave ⟨⟨%wc, Pc⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (S - 16 - 8) wc]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40de1b#64 := ⟨_, rfl⟩
  xstep Hc with Pc writes (bytesOf 8 ra3)
  all_goals try (rw [h41])
  all_goals try (rw [show S - 16 - 8 + 8 - 8 = S - 16 - 8 by bv_omega])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4c : (f .GPR)[4]! = S - 16 - 8 := by xreg; rw [h41]; bv_omega
  have h3c : (f .GPR)[3]! = e.j := by xreg; exact h31
  have hfc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← hfk1 i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hce : XGC e f &spill_locals#64 := ⟨hcfg, hrip, by rw [h4c]; bv_omega, by xreg; exact h31⟩
  ihave HS := spill_locals_spec (e := e) (Φ := Φ) (E := E) (n := N - 3) (f := f) (s := s1) hce (by omega)
    (by omega)
  iapply (xgspec_call (ra := ra3) h4c (by bv_omega)) $$ HS HP HW Pc
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  subst hra3
  clear hgpr hcfg hrip
  have hfk3 : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := fun i hi => (hk3 i hi).trans (hfc i hi)
  have h33 : (f3 .GPR)[3]! = e.j := (hfk3 3 (by decide)).trans hj
  have h43' : (f3 .GPR)[4]! = S - 16 := by rw [h43]; bv_omega
  clear hk3 hfc h3c h4c hfk1 h41
  have hl2 := vsl_spillLocals_len e.i s1
  generalize hs2 : (Jit.jexec Jit.spillLocals e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show N - 3 + 1 - 2 = N - 5 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P4⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show S - 16 - BitVec.ofNat 64 (8 * 2) = S - 32 by bv_omega, show S - 32 - 8 = S - 40 by bv_omega,
    show S - 32 + 8 = S - 24 by bv_omega]
  rw [ptsN_eq_bytes 8 (S - 24) w2]
  xstep Hc with P4 writes (bytesOf 8 (0x10 : BitVec 64))
  all_goals try (rw [h43', show S - 16 - 8 = S - 24 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 32) w1]
  xstep Hc with P3 writes (bytesOf 8 (5 : BitVec 64))
  all_goals try (rw [h43', show S - 16 - 8 - 8 = S - 32 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 40) w0]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40de39#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra2)
  all_goals try (rw [h43', show S - 16 - 8 - 8 - 8 = S - 40 by bv_omega])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = S - 32 - 8 := by xreg; rw [h43']; bv_omega
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← hfk3 i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  rw [show S - 24 = S - 32 + 8 by bv_omega, show S - 40 = S - 32 - 8 by bv_omega]
  iapply (xpr_emitC (Φ := Φ) (E := E) (M := N - 5) (s := s2) (T := S - 32) (ra := ra2)
    (pfx := 0) (w := 0) (opc := 0x89) (reg := 0) (rm := 5) (mem := true) (disp := 16)
    hcfg hrip h4d (by bv_omega) (by bv_omega) (by xreg; exact h33) (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by xreg; rfl) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega))
    $$ HP HW P3 P4 P0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ P3 P4 HW
  subst hra2
  clear hgpr hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  have hn2 : 8 * 2 ≤ (S - 16).toNat := by bv_omega
  ihave HW := (xgW_pop (e := e) (n := N - 2) (sp := S - 16)
    (s := (Jit.jexec (Jit.emit 0 0 0x89 0 true 5 16) e.i s2).2) 2 (by omega) hn2) $$ [P3 P4 HW]
  · rw [show S - 16 - BitVec.ofNat 64 (8 * 2) = S - 32 by bv_omega, show N - 2 - 2 = N - 5 + 1 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    iapply slots_succ.2
    isplitl [P4]
    · iexists _; iexact P4
    rw [show (slots (S - 32 + 8 + 8) 0) = iprop(emp) from rfl]; iempintro
  have hn3 : 8 * 2 ≤ S.toNat := by omega
  ihave HW := (xgW_pop (e := e) (n := N) (sp := S)
    (s := (Jit.jexec (Jit.emit 0 0 0x89 0 true 5 16) e.i s2).2) 2 (by omega) hn3) $$ [P1 P2 HW]
  · rw [show S - BitVec.ofNat 64 (8 * 2) = S - 16 by rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    rw [show (slots (S - 16 + 8 + 8) 0) = iprop(emp) from rfl]; iempintro
  iapply K $$ %_ %⟨hcfg, by rw [hrip], by xreg; rw [h42]; bv_omega, fun i hi => by
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
      rw [hk2 i hi, hfk i hi]⟩ HW

end SafeJIT.X86.Sep
