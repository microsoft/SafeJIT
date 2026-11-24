/-
`gen_prologue`, `0x40dde7`–`0x40ddef`: the `fill_locals(j)` call.
-/
import SafeJIT.X86.Jit.XG.GenPrologueSB
import SafeJIT.X86.Jit.Intf.XGenLeaf

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem vsl_spillB_len : ∀ (l n : Nat), (Jit.spillB l n).length ≤ 10 * n
  | _, 0 => by simp [Jit.spillB]
  | l, n + 1 => by
    have h1 := xg_emitB_len 0 1 0x89 (Jit.locReg l) true Jit.R_SLOTS (l * 8)
    have h2 := vsl_spillB_len (l + 1) n
    simp only [Jit.spillB, Jit.stB, List.length_append]; omega

theorem vsl_fillB_len : ∀ (l n : Nat), (Jit.fillB l n).length ≤ 10 * n
  | _, 0 => by simp [Jit.fillB]
  | l, n + 1 => by
    have h1 := xg_emitB_len 0 1 0x8b (Jit.locReg l) true Jit.R_SLOTS (l * 8)
    have h2 := vsl_fillB_len (l + 1) n
    simp only [Jit.fillB, Jit.ldB, List.length_append]; omega

theorem vsl_spillLocals_len (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec Jit.spillLocals i s).2.buf.length ≤ s.buf.length + 40 := by
  rw [Jit.jexec_spillLocals]
  have := vsl_spillB_len 0 (Jit.xjNl i)
  have : Jit.xjNl i ≤ 4 := Nat.min_le_right ..
  simp only [List.length_append]; omega

theorem vsl_fillLocals_len (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec Jit.fillLocals i s).2.buf.length ≤ s.buf.length + 40 := by
  rw [Jit.jexec_fillLocals]
  have := vsl_fillB_len 0 (Jit.xjNl i)
  have : Jit.xjNl i ≤ 4 := Nat.min_le_right ..
  simp only [List.length_append]; omega

variable [G : EngineGS]
variable [SafeJIT.Holds fill_locals_spec.Stmt]
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
theorem vsl_pr_fill {e : XGEnv} {N : Nat} {f : Regs} {S : Addr} {s : Jit.JS} {Gr : Vector (BitVec 64) 16}
    (hp : xgpPost Gr S (fun r => r = 0x40dde7#64) f) (hS : S.toNat % 16 = 0)
    (hj : Gr[3]! = e.j) (hN : 43 ≤ N) (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ gP e Φ -∗ xgW e N S s -∗
      (∀ f', ⌜xgpPost Gr S (fun r => r = 0x40ddef#64) f'⌝ -∗
        xgW e N S (Jit.jexec Jit.fillLocals e.i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hk⟩ := hp
  have h3 : (f .GPR)[3]! = e.j := (hk 3 (by decide)).trans hj
  unfold xgpK at hk
  generalize hG : f .GPR = G0 at *
  iintro #HP HW K
  ihave #Hc := (gP_text.trans xpr_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [show N = N - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  xstep Hc
  rw [ptsN_eq_bytes 8 (S - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ddef#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = S - 8 := by xreg; rw [h4]
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← hk i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hce : XGC e f &fill_locals#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  ihave HS := fill_locals_spec (e := e) (Φ := Φ) (E := E) (n := N - 1) (f := f) (s := s) hce (by omega) hl
  iapply (xgspec_call (ra := ra1) h4d (by omega)) $$ HS HP HW P0
  iintro %f1 %⟨⟨hcfg1, hrip1, h41, hk1⟩, -⟩ HW
  subst hra1
  rw [show N - 1 + 1 = N by omega]
  iapply K $$ %_ %⟨hcfg1, hrip1, by rw [h41]; bv_omega, fun i hi => (hk1 i hi).trans (hfk i hi)⟩ HW

end SafeJIT.X86.Sep
