import SafeJITX86.Jit.XG.CompilePassL

/-! # `compile_pass`: the code generation (`0x41138a` → `0x4113b9`)

`forget_all`, `gen_prologue`, the main loop over the linear decoding (`gen_step`, following
the trajectory `xjTraj`) and `apply_fixups`: from `initState` to `compile`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open SafeJIT.X86.Jit (xjTraj xjLoopEnd xjStart cp_traj_succ cp_traj_walk cp_traj_bnd cp_traj_end cp_step_res)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The registers `compile_pass` keeps across the calls of its main part. -/
def XcpK (G0 G1 : Vector (BitVec 64) 16) : Prop :=
  G1[4]! = G0[4]! ∧ G1[5]! = G0[5]! ∧ G1[12]! = G0[12]! ∧ G1[13]! = G0[13]! ∧ G1[14]! = G0[14]! ∧
    G1[15]! = G0[15]!

theorem XcpK.trans {G0 G1 G2 : Vector (BitVec 64) 16} (a : XcpK G0 G1) (b : XcpK G1 G2) : XcpK G0 G2 :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
    b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.trans a.2.2.2.2.2⟩

theorem XcpK.ret {G0 G1 : Vector (BitVec 64) 16} {sp ra : Addr} {f' : Regs} (h : XRet G0 sp ra f')
    (h4 : (f' .GPR)[4]! = G1[4]!) (hk : ∀ i ∈ calleeSaved, G0[i]! = G1[i]!) : XcpK G1 (f' .GPR) :=
  ⟨h4, (h.2.2.2 5 (by decide)).trans (hk 5 (by decide)), (h.2.2.2 12 (by decide)).trans (hk 12 (by decide)),
    (h.2.2.2 13 (by decide)).trans (hk 13 (by decide)), (h.2.2.2 14 (by decide)).trans (hk 14 (by decide)),
    (h.2.2.2 15 (by decide)).trans (hk 15 (by decide))⟩

theorem xcp_step_pos (i : Jit.JIn) (m : Nat) (hw : i.fc.WalkWF) (h : (xjTraj i m).1 < i.fc.len) :
    (xjTraj i m).1 < (xjTraj i (m + 1)).1 := by
  rw [cp_traj_succ i m h]
  obtain ⟨hW, -⟩ := cp_traj_walk i hw m
  obtain ⟨hop, -, hd⟩ := hw _ hW h
  rcases cp_step_res i _ (xjTraj i m).2 hop hd with h1 | ⟨-, h1⟩ <;> rw [h1] <;> simp only [opSize] <;> omega

theorem xcp_fnlen {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.len) := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, Hp, -⟩
  iexact Hp

variable [SafeJIT.Holds gen_step_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The main loop at `0x4113a0`, from step `m` of the trajectory (`rbx` its pc). -/
theorem xcp_loop {E : CoPset} {Φ : Byte → IP} {e : XGEnv} {N : Nat} {S : Addr} (hN : 80 ≤ N)
    (hal : S.toNat % 16 = 0) (hw : e.fi.fc.WalkWF) :
    ∀ fuel m (f : Regs), e.fi.fc.len - (xjTraj e.i m).1 ≤ fuel → (xjTraj e.i m).1 < e.fi.fc.len →
      Cfg f → f .RIP = 0x4113a0#64 → (f .GPR)[4]! = S → (f .GPR)[12]! = e.j → (f .GPR)[5]! = e.fp →
      (f .GPR)[3]! = BitVec.ofNat 64 (xjTraj e.i m).1 →
    ⊢ codeAt 0x4112c0#64 xcpCode -∗ gP e Φ -∗ xgW e N S (xjTraj e.i m).2 -∗
      (∀ g, ⌜Cfg g ∧ g .RIP = 0x4113b1#64 ∧ XcpK (f .GPR) (g .GPR)⌝ -∗ xgW e N S (xjLoopEnd e.i) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro fuel
  induction fuel with
  | zero => intro m f h1 h2; omega
  | succ fuel ih =>
  intro m f hfu hlt hcfg hrip h4 h12 h5 h3
  iintro #Hc #HP HW K
  have hfc := e.hfc
  have hl' : e.i.fc.len = e.fi.fc.len := by rw [hfc]
  have hwi : e.i.fc.WalkWF := hfc ▸ hw
  obtain ⟨hW, -⟩ := cp_traj_walk e.i hwi m
  have hlen := e.hlen
  obtain ⟨hb1, hb2⟩ := cp_traj_bnd e.i (by rw [hfc]; exact hlen) m
  generalize hpc : (xjTraj e.i m).1 = pc at *
  generalize hs : (xjTraj e.i m).2 = s at *
  generalize hG : f .GPR = Gr at *
  -- mov %ebx,%esi; mov %r12,%rdi; call gen_step
  have e3 : gpr32 f 3 = BitVec.ofNat 32 pc := by
    unfold gpr32; rw [hG, h3]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [e3] at hgpr
  xstep Hc
  ihave ⟨%hsp, HW⟩ := xgW_sp $$ HW
  rw [show N = N - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (S - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4113aa#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = S - 8 := by xreg; rw [h4]
  have hce : XGC e f &gen_step#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h12⟩
  ihave HS := gen_step_spec (e := e) (Φ := Φ) (E := E) (n := N - 1) (f := f) (s := s) (pc := pc) hce (by omega)
    (by xreg; apply BitVec.eq_of_toNat_eq; simp)
    (by rw [← hfc]; exact hpc ▸ hW) hlt (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by omega)) $$ HS HP HW P0
  iintro %f2 %⟨hx, hr⟩ HW
  obtain ⟨hcfg2, hrip2, h42, hk2⟩ := hx
  rw [show N - 1 + 1 = N by omega]
  have hS : S - 8 + 8 = S := by bv_omega
  rw [hS] at h42
  have hk : XcpK Gr (f2 .GPR) := ⟨by rw [h42, h4], by rw [hk2 5 (by decide)]; xreg,
    by rw [hk2 12 (by decide)]; xreg, by rw [hk2 13 (by decide)]; xreg,
    by rw [hk2 14 (by decide)]; xreg, by rw [hk2 15 (by decide)]; xreg⟩
  -- the step's result
  have hsucc := cp_traj_succ e.i m (by rw [hpc, hfc]; exact hlt)
  rw [hpc, hs] at hsucc
  have hW1 := cp_traj_walk e.i hwi (m + 1)
  rw [hsucc] at hW1
  have hpos := xcp_step_pos e.i m hwi (by rw [hpc, hfc]; exact hlt)
  rw [hsucc, hpc] at hpos
  simp only at hW1 hpos
  generalize hk1 : (Jit.jexec (Jit.genStep pc) e.i s).1.1 = k at *
  have e3 : (f2 .GPR)[3]! = BitVec.ofNat 64 pc := by
    rw [hk2 3 (by decide)]; xreg; exact h3
  clear hgpr hcfg hrip hce h4d
  subst hra1
  generalize hG2 : f2 .GPR = G2 at *
  -- add %eax,%ebx; cmp %ebx,0x28(%rbp); jg
  have hadd : (gpr32 f2 3 + gpr32 f2 0).setWidth 64 = BitVec.ofNat 64 (pc + k) := by
    unfold gpr32; rw [hG2, e3]; exact xcp_add32 pc k (by omega) _ (by rw [← hG2]; exact hr)
  xstep Hc
  rw [hadd] at hgpr
  have e3' : gpr32 f 3 = BitVec.ofNat 32 (pc + k) := by
    unfold gpr32; xreg; apply BitVec.eq_of_toNat_eq; simp
  ihave #Hfn := gP_fn $$ HP
  ihave #Hl := xcp_fnlen $$ Hfn
  have hb5 : (f .GPR)[5]! + 40#64 = e.fp + 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hk.2.1, h5]
  have hb5' : G2[5]! + 40#64 = e.fp + 40#64 := by rw [hk.2.1, h5]
  rw [ptsN_eq_bytes 4 (e.fp + 40#64)]
  xstep Hc with Hl (v := BitVec.ofNat 32 e.fi.fc.len)
  all_goals try (rw [hb5])
  all_goals try (rw [hb5'])
  all_goals try pside
  xstep Hc
  rw [e3'] at hrip
  have hk3 : XcpK Gr (f .GPR) := hk.trans ⟨by xreg, by xreg, by xreg, by xreg, by xreg, by xreg⟩
  split at hrip
  · rename_i hc
    have hlt' : pc + k < e.fi.fc.len := (xcp_jg _ _ (by omega) (by omega)).1 hc
    iapply (ih (m + 1) f (by rw [hsucc]; simp only; omega) (by rw [hsucc]; exact hlt') hcfg hrip
      (by rw [hk3.1, h4]) (by rw [hk3.2.2.1, h12]) (by rw [hk3.2.1, h5])
      (by rw [hsucc]; xreg)) $$ Hc HP [HW]
    · rw [hsucc]; iexact HW
    iintro %g %⟨hcg, hrg, hkg⟩ HW
    iapply K $$ %g %⟨hcg, hrg, hk3.trans hkg⟩ HW
  · rename_i hc
    have hge : e.fi.fc.len ≤ pc + k := by
      have := mt (xcp_jg e.fi.fc.len (pc + k) (by omega) (by omega)).2 hc; omega
    have hend := cp_traj_end e.i (m + 1) (by rw [hsucc, hfc]; exact hge)
    rw [hsucc] at hend
    simp only at hend
    rw [hend]
    iapply K $$ %f %⟨hcfg, hrip, hk3⟩ HW

end SafeJIT.X86.Sep
