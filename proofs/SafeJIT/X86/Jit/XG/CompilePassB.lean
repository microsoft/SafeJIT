import SafeJIT.X86.Jit.XG.CompilePassL
import SafeJIT.X86.Jit.XPcMap
import SafeJIT.X86.Jit.XSize

/-! # `compile_pass`: the code generation (`0x4117a0` → `0x4117d1`)

`forget_all`, `gen_prologue`, the main loop over the linear decoding (`gen_step`, following
the trajectory `xjTraj`) and `apply_fixups`: from `initState` to `compile`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep.XCp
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

/-- The `pc_map` entries after the main loop are `int`s (`-1` or code offsets). -/
theorem xcp_pcv (i : Jit.JIn) (hL : i.fc.len ≤ 65535) :
    ∀ v ∈ (Jit.xjLoopEnd i).pcMap, -2 ^ 31 ≤ v ∧ v < 2 ^ 31 := by
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
  have hlen : (Jit.xjLoopEnd i).pcMap.length = i.fc.len := by
    rw [Jit.xjLoopEnd_eq]; exact (Jit.xjtraj_pcMapOK i i.fc.len).1
  obtain ⟨v, hv', h1, h2⟩ := Jit.xjLoopEnd_pcMap i (t := t) (by omega)
  rw [List.getElem?_eq_getElem ht] at hv'
  cases hv'
  have hc := Jit.xjc_compile_size_lt i hL
  by_cases h0 : 0 ≤ (Jit.xjLoopEnd i).pcMap[t]
  · obtain ⟨m, -, -, he⟩ := h2 h0
    have := Jit.xj_traj_buf_le i m; omega
  · omega

variable [SafeJIT.Holds gen_step_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The main loop at `0x4117b8`, from step `m` of the trajectory (`rbx` its pc). -/
theorem xcp_loop {E : CoPset} {Φ : Byte → IP} {e : XGEnv} {N : Nat} {S : Addr} (hN : 80 ≤ N)
    (hal : S.toNat % 16 = 0) (hw : e.fi.fc.WalkWF) :
    ∀ fuel m (f : Regs), e.fi.fc.len - (xjTraj e.i m).1 ≤ fuel → (xjTraj e.i m).1 < e.fi.fc.len →
      Cfg f → f .RIP = 0x4117b8#64 → (f .GPR)[4]! = S → (f .GPR)[12]! = e.j → (f .GPR)[5]! = e.fp →
      (f .GPR)[3]! = BitVec.ofNat 64 (xjTraj e.i m).1 →
    ⊢ codeAt 0x411660#64 xcpCode -∗ gP e Φ -∗ xgW e N S (xjTraj e.i m).2 -∗
      (∀ g, ⌜Cfg g ∧ g .RIP = 0x4117c9#64 ∧ XcpK (f .GPR) (g .GPR)⌝ -∗ xgW e N S (xjLoopEnd e.i) -∗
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4117c2#64 := ⟨_, rfl⟩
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

end SafeJIT.X86.Sep.XCp

namespace SafeJIT.X86.Sep.XCp
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open SafeJIT.X86.Jit (xjTraj xjLoopEnd xjStart xjFaState)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xcp_fnbnd {fp : Addr} {fi : FnInfo} : fnRo fp fi ⊢ ⌜1 ≤ fi.fc.len ∧ fi.fc.len ≤ 65535⌝ := by
  unfold fnRo
  iintro ⟨%h, -⟩
  ipureintro
  obtain ⟨⟨h0, h1, -⟩, -⟩ := h
  refine ⟨?_, h1⟩
  rcases Nat.lt_or_ge fi.fc.len 1 with c | c
  · simp [FnCode.depthAt, show fi.fc.len = 0 by omega] at h0
  · exact c

theorem xcp_jle (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 65535) :
    ¬(BitVec.ofBool (BitVec.ofNat 32 n == 0) = 1#1 ∨ BitVec.ofBool (BitVec.ofNat 32 n).msb ≠ 0) := by
  have hm : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  have hz : (BitVec.ofNat 32 n == (0 : BitVec 32)) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro c
    have := congrArg BitVec.toNat c; simp at this; omega
  rw [hm, hz]; decide

variable [SafeJIT.Holds gen_step_spec.Stmt] [SafeJIT.Holds forget_all_spec.Stmt]
  [SafeJIT.Holds gen_prologue_spec.Stmt] [SafeJIT.Holds apply_fixups_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The code generation of `compile_pass`, `0x4117a0` → `0x4117d1`: `initState` to `compile`. -/
theorem xcp_mid {E : CoPset} {Φ : Byte → IP} {e : XGEnv} {N : Nat} {S : Addr} (hN : 80 ≤ N)
    (hal : S.toNat % 16 = 0) (hw : e.fi.fc.WalkWF) (f : Regs) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4117a0#64) (h4 : (f .GPR)[4]! = S) (h12 : (f .GPR)[12]! = e.j)
    (h5 : (f .GPR)[5]! = e.fp) (h7 : (f .GPR)[7]! = e.j) (h3 : (f .GPR)[3]! = 0#64) :
    ⊢ codeAt 0x411660#64 xcpCode -∗ gP e Φ -∗ xgW e N S (Jit.initState e.i) -∗
      (∀ g, ⌜Cfg g ∧ g .RIP = 0x4117d1#64 ∧ XcpK (f .GPR) (g .GPR)⌝ -∗ xgW e N S (Jit.compile e.i) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  ihave #Hfn := gP_fn $$ HP
  ihave %hb := xcp_fnbnd $$ Hfn
  ihave ⟨%hsp, HW⟩ := xgW_sp $$ HW
  generalize hG : f .GPR = Gr at *
  -- call forget_all
  rw [show N = N - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (S - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4117a5#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = S - 8 := by xreg; rw [h4]
  have hce : XGC e f &forget_all#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  ihave HS := forget_all_spec (e := e) (Φ := Φ) (E := E) (n := N - 1) (f := f)
    (s := Jit.initState e.i) hce (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  rw [show N - 1 + 1 = N by omega, Jit.jexec_forgetAll]
  have hk : XcpK Gr (f2 .GPR) := ⟨by rw [h42, h4]; bv_omega, by rw [hk2 5 (by decide)]; xreg,
    by rw [hk2 12 (by decide)]; xreg, by rw [hk2 13 (by decide)]; xreg,
    by rw [hk2 14 (by decide)]; xreg, by rw [hk2 15 (by decide)]; xreg⟩
  have g3 : (f2 .GPR)[3]! = Gr[3]! := by rw [hk2 3 (by decide)]; xreg
  clear hgpr hcfg hrip hce h4d hk2 h42
  subst hra1
  generalize hG2 : f2 .GPR = G2 at *
  -- mov %r12,%rdi; call gen_prologue
  xstep Hc
  rw [show N = N - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (S - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4117ad#64 := ⟨_, rfl⟩
  have hk4 : G2[4]! = S := by rw [hk.1, h4]
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [hk4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = S - 8 := by xreg; rw [hk4]
  have hce : XGC e f &gen_prologue#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by
    xreg; rw [hk.2.2.1, h12]⟩
  ihave HS := gen_prologue_spec (e := e) (Φ := Φ) (E := E) (n := N - 1) (f := f)
    (s := xjFaState e.i (Jit.initState e.i)) hce (by omega)
    (by simp [xjFaState, Jit.initState])
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  rw [show N - 1 + 1 = N by omega,
    show (Jit.jexec Jit.genPrologue e.i (xjFaState e.i (Jit.initState e.i))).2 = (xjTraj e.i 0).2 from rfl]
  have hk' : XcpK Gr (f3 .GPR) := hk.trans ⟨by rw [h43, hk4]; bv_omega, by rw [hk3 5 (by decide)]; xreg,
    by rw [hk3 12 (by decide)]; xreg, by rw [hk3 13 (by decide)]; xreg,
    by rw [hk3 14 (by decide)]; xreg, by rw [hk3 15 (by decide)]; xreg⟩
  have g3' : (f3 .GPR)[3]! = Gr[3]! := by rw [hk3 3 (by decide)]; xreg; exact g3
  clear hgpr hcfg hrip hce h4d hk3 h43 hk hk4 g3
  subst hra1
  generalize hG3 : f3 .GPR = G3 at *
  -- mov 0x28(%rbp),%eax; test %eax,%eax; jle
  ihave #Hl := xcp_fnlen $$ Hfn
  have hb5 : G3[5]! + 40#64 = e.fp + 40#64 := by rw [hk'.2.1, h5]
  rw [ptsN_eq_bytes 4 (e.fp + 40#64)]
  xstep Hc with Hl (v := BitVec.ofNat 32 e.fi.fc.len)
  all_goals try (rw [hb5])
  all_goals try pside
  have e0 : gpr32 f 0 = BitVec.ofNat 32 e.fi.fc.len := by
    unfold gpr32; xreg; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  rw [e0, if_neg (xcp_jle _ hb.1 hb.2)] at hrip
  xstep Hc
  have h3' : (f .GPR)[3]! = BitVec.ofNat 64 (xjTraj e.i 0).1 := by xreg; rw [g3', h3]; rfl
  have hfc := e.hfc
  have hlt : (xjTraj e.i 0).1 < e.fi.fc.len := by show 0 < _; omega
  iapply (xcp_loop (E := E) (Φ := Φ) hN hal hw (e.fi.fc.len) 0 f (by omega) hlt hcfg hrip
    (by xreg; rw [hk'.1, h4]) (by xreg; rw [hk'.2.2.1, h12]) (by xreg; rw [hk'.2.1, h5]) h3') $$ Hc HP HW
  iintro %g %⟨hcg, hrg, hkg⟩ HW
  have hk2 : XcpK Gr (g .GPR) := hk'.trans (XcpK.trans ⟨by xreg, by xreg, by xreg, by xreg, by xreg, by xreg⟩ hkg)
  clear hgpr hcfg hrip hkg
  generalize hG4 : g .GPR = G4 at *
  -- mov %r12,%rdi; call apply_fixups
  xstep Hc
  rw [show N = N - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (S - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4117d1#64 := ⟨_, rfl⟩
  have hk4 : G4[4]! = S := by rw [hk2.1, h4]
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [hk4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = S - 8 := by xreg; rw [hk4]
  have hce : XGC e f &apply_fixups#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by
    xreg; rw [hk2.2.2.1, h12]⟩
  ihave HS := apply_fixups_spec (e := e) (Φ := Φ) (E := E) (n := N - 1) (f := f)
    (s := xjLoopEnd e.i) hce (by omega) (xcp_pcv e.i (e.hfc ▸ hb.2))
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, -⟩ HW
  rw [show N - 1 + 1 = N by omega, ← Jit.xj_compile_eq]
  subst hra1
  iapply K $$ %f5 %⟨hcfg5, hrip5, hk2.trans ⟨by rw [h45, hk4]; bv_omega, by rw [hk5 5 (by decide)]; xreg,
    by rw [hk5 12 (by decide)]; xreg, by rw [hk5 13 (by decide)]; xreg,
    by rw [hk5 14 (by decide)]; xreg, by rw [hk5 15 (by decide)]; xreg⟩⟩ HW

end SafeJIT.X86.Sep.XCp
