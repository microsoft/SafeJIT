/-
`gen_prologue`, `0x40dd60`–`0x40ddb1`: `emit(j, 0, 1, 0x83, 5, false, RSP, 0)` and the byte `8`.
-/
import SafeJIT.X86.Jit.XG.GenPrologueMid
import SafeJIT.X86.Jit.XG.GenPrologueB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] [SafeJIT.Holds emit_os_spec.Stmt]
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
theorem xpr_segA {e : XGEnv} {N : Nat} {f : Regs} {S : Addr} {s : Jit.JS} {Gr : Vector (BitVec 64) 16}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dd60#64) (h4 : (f .GPR)[4]! = S) (hS : S.toNat % 16 = 0)
    (hk : xgpK Gr f) (hj : Gr[3]! = e.j) (hN : 43 ≤ N) (hl : s.buf.length + 32 < 2 ^ 29) :
    ⊢ gP e Φ -∗ xgW e N S s -∗
      (∀ f', ⌜xprS1P Gr S (fun r => r = 0x40ddb1#64) e.j f'⌝ -∗
        xgW e N S { (Jit.jexec (Jit.emit 0 1 0x83 5 false 4 0) e.i s).2 with
          buf := (Jit.jexec (Jit.emit 0 1 0x83 5 false 4 0) e.i s).2.buf ++ [8#8] } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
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
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 16) w1]
  xstep Hc with P1 writes (bytesOf 8 (4 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try (rw [show S - 8 - 8 = S - 16 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 24) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40dd81#64 := ⟨_, rfl⟩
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
    (pfx := 0) (w := 1) (opc := 0x83) (reg := 5) (rm := 4) (mem := false) (disp := 0)
    hcfg hrip h4d (by bv_omega) (by bv_omega) (by xreg; exact h3) (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega))
    $$ HP HW P1 P2 P0
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ P1 P2 HW
  subst hra1
  clear hgpr hcfg hrip
  generalize hG1 : f1 .GPR = G1 at *
  rw [ptsN_eq_bytes 8 (S - 16) (4 : BitVec 64)]
  xstep Hc with P1 (v := (4 : BitVec 64))
  all_goals try (rw [h41, show S - 16 - 8 + 8 = S - 16 by bv_omega])
  all_goals try mside
  ihave P1 := ptsN_of_bytes $$ P1
  have hn2 : 8 * 2 ≤ S.toNat := by omega
  ihave HW := (xgW_pop (e := e) (n := N) (sp := S) (s := (Jit.jexec (Jit.emit 0 1 0x83 5 false 4 0) e.i s).2)
    2 (by omega) hn2) $$ [P1 P2 HW]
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
  have hl2 := xg_emit_len 0 1 0x83 5 false 4 0 e.i s
  iapply (xpr_sS1 (Φ := Φ) (E := E) (os := e.os) (pm := e.pm) (Gr := Gr) hcfg hrip
    (by xreg; rw [h41]; bv_omega) hj
    (fun i hi => by
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      have hi0 : i ≠ 0 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
      rw [hk1 i hi, hfk i hi]) (by omega)) $$ Hc HR HΦ Hs Hos HB
  iintro %f2 %hp Hs Hos HB
  iapply K $$ %f2 %hp
  iapply Hcl $$ %_ %(by simp) Hs Hos HB

end SafeJIT.X86.Sep
