import SafeJITX86.Jit.XG.GetPropA
import SafeJITX86.Jit.XG.PropPatch
import SafeJITX86.Jit.XG.PropModel

/-! `gen_get_prop` (`src/x86_64/jit.c`), part C: the `jumpFwd` and the patch loop over the miss
branches. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xp_rel (g L : Nat) (h : g + 4 ≤ L) (hL : L < 2 ^ 31) :
    BitVec.ofNat 32 L - BitVec.ofNat 32 (g + 4) = Jit.relTo g L := by
  unfold Jit.relTo
  rw [show ((L : Int) - ((g : Int) + 4)) = ((L - (g + 4) : Nat) : Int) by omega, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- `0x40ecc9`–`0x40ecde`: `done = branch_fwd(-1)` (to `r12`), `test %r14d,%r14d; js`. -/
theorem xgp_j {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} (hm : 25 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ecc9#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j) (h14 : G0[14]! = 3#64)
    (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40eb40#64 xgpCode -∗ gP e Φ -∗ xgW e m c s -∗
      xicKP e Φ E m c (G0.set! 12 (BitVec.ofNat 64 (Jit.jexec (Jit.branchFwd none) e.i s).1)) c 0x40ecde#64
        (Jit.jexec (Jit.branchFwd none) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  -- mov $-1,%esi; mov %rbx,%rdi; call branch_fwd
  xstep Hc
  xstep Hc
  rw [show m = m - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ecd6#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 8 := by xreg; rw [h4]
  have hce : XGC e f &branch_fwd#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3'⟩
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  ihave HS := branch_fwd_g (e := e) (Φ := Φ) (E := E) (n := m - 1) (f := f) (s := s) (cc := none)
    hce (by omega) (by xreg; rfl) (by intro c hc; cases hc) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, hr4⟩ HW
  clear hk
  have hk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi => (hk4 i hi).trans (hkc i hi)
  clear hgpr hcfg hrip hce hkc hk4 h4d
  subst hra1
  have hpos := Jit.xbf_pos none e.i s
  obtain ⟨r1, hr1⟩ : ∃ r, (Jit.jexec (Jit.branchFwd none) e.i s).1 = r := ⟨_, rfl⟩
  have hlb := Jit.xgrow_branchFwd none e.i s
  generalize hs1 : (Jit.jexec (Jit.branchFwd none) e.i s).2 = s1 at *
  rw [hr1] at hr4 hpos ⊢
  replace h44 : (f4 .GPR)[4]! = c := by rw [h44]; bv_omega
  rw [show m - 1 + 1 = m by omega]
  have g14 : (f4 .GPR)[14]! = 3#64 := by rw [hk 14 (by decide), h14]
  have g0 : gpr32 f4 0 = BitVec.ofNat 32 r1 := by unfold gpr32; exact hr4
  generalize hG4 : f4 .GPR = G4 at *
  -- mov %eax,%r12d
  xstep Hc
  rw [g0] at hgpr
  -- test %r14d,%r14d; js
  have e14 : gpr32 f4 14 = 3#32 := by unfold gpr32; xreg; rw [g14]; rfl
  xstep Hc
  rw [e14] at hsf
  xstep Hc
  iapply K $$ %f4 %⟨hcfg, ?_, by xreg; exact h44, ?_⟩ HW
  · rw [hrip, if_neg (by decide)]
  · intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals first | exact hk _ (by decide) | skip
    apply BitVec.eq_of_toNat_eq; simp; omega

end SafeJIT.X86.Sep
