/-
`gen_prologue`, `0x40de3d`–`0x40ded6`: `emit(j, 0, 0, 0x89, 1, true, RBP, 20)`, `LI(j, 0, 1)`,
`epilogue = len`, `emit(j, 0, 1, 0x83, 0, false, RSP, 0)` and the byte `8`.
-/
import SafeJIT.X86.Jit.XG.GenPrologueSD

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds xrealloc_spec.Stmt] [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds li_spec.Stmt]
variable {E : CoPset} {Φ : Byte → IP}

set_option hygiene false in
/-- Side goals of a 4-byte access. -/
macro "mside4e" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  | exact writes_store _
  | exact hdat.load4 hfit
  | exact hdat.store (n := 4) (by simp) (by decide) _)

set_option maxHeartbeats 8000000 in
theorem xpr_segE {e : XGEnv} {N : Nat} {f : Regs} {S : Addr} {s : Jit.JS} {Gr : Vector (BitVec 64) 16}
    (hp : xgpPost Gr S (fun r => r = 0x40de3d#64) f) (hS : S.toNat % 16 = 0)
    (hj : Gr[3]! = e.j) (hN : 43 ≤ N) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ gP e Φ -∗ xgW e N S s -∗
      (∀ f', ⌜xgpPost (Gr.set! 13 0x419d64#64) S (fun r => r = 0x40ded6#64) f'⌝ -∗
        xgW e N S
          { (Jit.jexec (Jit.emit 0 1 0x83 0 false 4 0) e.i
              { (Jit.jexec (Jit.LI 0 1) e.i (Jit.jexec (Jit.emit 0 0 0x89 1 true 5 20) e.i s).2).2 with
                epilogue := (Jit.jexec (Jit.LI 0 1) e.i (Jit.jexec (Jit.emit 0 0 0x89 1 true 5 20) e.i s).2).2.buf.length }).2 with
            buf := (Jit.jexec (Jit.emit 0 1 0x83 0 false 4 0) e.i
              { (Jit.jexec (Jit.LI 0 1) e.i (Jit.jexec (Jit.emit 0 0 0x89 1 true 5 20) e.i s).2).2 with
                epilogue := (Jit.jexec (Jit.LI 0 1) e.i (Jit.jexec (Jit.emit 0 0 0x89 1 true 5 20) e.i s).2).2.buf.length }).2.buf
              ++ [8#8] } -∗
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
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 8) w2]
  xstep Hc with P2 writes (bytesOf 8 (0x14 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 16) w1]
  xstep Hc with P1 writes (bytesOf 8 (5 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try (rw [show S - 8 - 8 = S - 16 by bv_omega])
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 24) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40de5e#64 := ⟨_, rfl⟩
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
    (pfx := 0) (w := 0) (opc := 0x89) (reg := 1) (rm := 5) (mem := true) (disp := 20)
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
  have hl1 := xg_emit_len 0 0 0x89 1 true 5 20 e.i s
  generalize hs0 : (Jit.jexec (Jit.emit 0 0 0x89 1 true 5 20) e.i s).2 = s0 at *
  -- `LI(j, 0, 1)`
  ihave ⟨⟨%w3, P3⟩, HW⟩ := xgW_call $$ HW
  xstep Hc
  xstep Hc
  xstep Hc
  rw [show S - 16 - 8 + 8 = S - 16 by bv_omega] at h41
  rw [ptsN_eq_bytes 8 (S - 16 - 8) w3]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40de6d#64 := ⟨_, rfl⟩
  xstep Hc with P3 writes (bytesOf 8 ra3)
  all_goals try (rw [h41])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4e : (f .GPR)[4]! = S - 16 - 8 := by xreg; rw [h41]
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← hfk1 i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply (xpr_liC (Φ := Φ) (E := E) (M := N - 3) (s := s0) (T := S - 16) (ra := ra3) (d := 0) (v := 1)
    hcfg hrip h4e (by bv_omega) (by bv_omega) (by xreg; exact h31) (by omega) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by omega)) $$ HP HW P3
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ HW
  subst hra3
  clear hgpr hcfg hrip
  have hfk4 : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = Gr[i]! := fun i hi => (hk4 i hi).trans (hfk i hi)
  have h34 : (f4 .GPR)[3]! = e.j := (hfk4 3 (by decide)).trans hj
  rw [show S - 16 - 8 + 8 = S - 16 by bv_omega] at h44
  clear hk4 hfk hfk1 h31 h41 h4e h4d
  generalize hG4 : f4 .GPR = G4 at *
  have hl2 := xpr_li_len 0 1 e.i s0
  generalize hs2 : (Jit.jexec (Jit.LI 0 1) e.i s0).2 = s2 at *
  -- `epilogue = len`
  ihave ⟨Hlen, ⟨%wep, Hep⟩, Hcl⟩ := xpr_ep $$ HW
  rw [ptsN_eq_bytes 4 (e.j + 16#64)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s2.buf.length)
  all_goals try (rw [h34])
  all_goals try mside4e
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e0 : gpr32 f 0 = BitVec.ofNat 32 s2.buf.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  rw [ptsN_eq_bytes 4 (e.j + 52#64)]
  xstep Hc with Hep writes (bytesOf 4 (BitVec.ofNat 32 s2.buf.length))
  all_goals try (rw [h34])
  all_goals try (rw [e0])
  all_goals try mside4e
  ihave Hep := ptsN_of_bytes $$ Hep
  ihave HW := Hcl $$ Hlen Hep
  generalize hs1 : { s2 with epilogue := s2.buf.length } = s1 at *
  have hl1' : s1.buf.length = s2.buf.length := by rw [← hs1]
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show N - 3 + 1 - 2 = N - 5 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P4⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show S - 16 - BitVec.ofNat 64 (8 * 2) = S - 32 by bv_omega, show S - 32 - 8 = S - 40 by bv_omega,
    show S - 32 + 8 = S - 24 by bv_omega]
  rw [ptsN_eq_bytes 8 (S - 24) w2]
  xstep Hc with P4 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h44, show S - 16 - 8 = S - 24 by bv_omega])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (S - 32) w1]
  xstep Hc with P3 writes (bytesOf 8 (4 : BitVec 64))
  all_goals try (rw [h44, show S - 16 - 8 - 8 = S - 32 by bv_omega])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (S - 40) w0]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40de91#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra2)
  all_goals try (rw [h44, show S - 16 - 8 - 8 - 8 = S - 40 by bv_omega])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = S - 32 - 8 := by xreg; rw [h44]; bv_omega
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← hfk4 i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  rw [show S - 24 = S - 32 + 8 by bv_omega, show S - 40 = S - 32 - 8 by bv_omega]
  iapply (xpr_emitC (Φ := Φ) (E := E) (M := N - 5) (s := s1) (T := S - 32) (ra := ra2)
    (pfx := 0) (w := 1) (opc := 0x83) (reg := 0) (rm := 4) (mem := false) (disp := 0)
    hcfg hrip h4d (by bv_omega) (by bv_omega) (by xreg; exact h34) (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by xreg; rfl) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega))
    $$ HP HW P3 P4 P0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ P3 P4 HW
  subst hra2
  clear hgpr hcfg hrip
  have hl3 := xg_emit_len 0 1 0x83 0 false 4 0 e.i s1
  generalize hs3 : (Jit.jexec (Jit.emit 0 1 0x83 0 false 4 0) e.i s1).2 = s3 at *
  have hn2 : 8 * 2 ≤ (S - 16).toNat := by bv_omega
  ihave HW := (xgW_pop (e := e) (n := N - 2) (sp := S - 16) (s := s3) 2 (by omega) hn2) $$ [P3 P4 HW]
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
  ihave HW := (xgW_pop (e := e) (n := N) (sp := S) (s := s3) 2 (by omega) hn3) $$ [P1 P2 HW]
  · rw [show S - BitVec.ofNat 64 (8 * 2) = S - 16 by rfl, show N - 2 = N - 3 + 1 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [P1]
    · iexists _; iexact P1
    iapply slots_succ.2
    isplitl [P2]
    · iexists _; iexact P2
    rw [show (slots (S - 16 + 8 + 8) 0) = iprop(emp) from rfl]; iempintro
  ihave ⟨Hs, Hos, HB, Hcl⟩ := xgW_buf 19 (by omega) $$ HW
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  rw [show S - BitVec.ofNat 64 (8 * 19) = S - 152 by rfl]
  iapply (xpr_sS2 (Φ := Φ) (E := E) (os := e.os) (pm := e.pm) (Gr := Gr) hcfg2 hrip2
    (by rw [h42]; bv_omega) hj (fun i hi => (hk2 i hi).trans (hfk i hi)) (by omega)) $$ Hc HR HΦ Hs Hos HB
  iintro %f5 %hp Hs Hos HB
  iapply K $$ %f5 %hp
  iapply Hcl $$ %_ %(by simp) Hs Hos HB

end SafeJIT.X86.Sep
