import SafeJITX86.Jit.XOpJmp
import SafeJITX86.Jit.XStepCode
import SafeJITX86.Jit.XEnter
import SafeJITX86.Jit.XFacts

set_option linter.unusedSectionVars false

/-! # x86 JIT dispatch: the per-step continuations

The compiler state after the instruction of step `m` (`xjStepS`), where its deopt stub starts
(`xjQ`), and the continuations of the per-opcode obligations (`xjKD`, `xjKF`, `xjKJ`) at a step
of the main loop, as in RV64's `SafeJIT.Jit.Dispatch`. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xjLiB_rax (v : Nat) (hv : v < 2 ^ 31) :
    xjLiB RAX (v : Int) = 0xb8 :: le32 (BitVec.ofNat 32 v) := by
  unfold xjLiB
  rw [if_pos ⟨by omega, by omega⟩]
  simp [RAX, BitVec.ofInt_natCast]

theorem xjLiB_rcx (v : Nat) (hv : v < 2 ^ 31) :
    xjLiB RCX (v : Int) = 0xb9 :: le32 (BitVec.ofNat 32 v) := by
  unfold xjLiB
  rw [if_pos ⟨by omega, by omega⟩]
  simp [RCX, BitVec.ofInt_natCast]

/-- The compiler state after the code of the instruction of step `m` (from the start of its body,
after the checks of the loop facts). -/
def xjStepS (i : JIn) (m : Nat) : JS :=
  (jexec (genInsn (xjTraj i m).1 (i.fc.byte (xjTraj i m).1) (i.fc.depthAt (xjTraj i m).1)) i
    (xjPreBody (xjTraj i m).1 i (xjTraj i m).2)).2

/-- Where the deopt stub of step `m` starts (if the instruction has guards). -/
def xjQ (i : JIn) (m : Nat) : Nat :=
  if (xjStepS i m).guards = [] then 0 else (xjStepS i m).buf.length + 5

/-- Without guards, the code facts do not depend on the stub. -/
theorem XCF.q_nil {i : JIn} {q q' : Nat} {s S : JS} (h : XCF i q s S) (hg : S.guards = []) :
    XCF i q' s S := by
  refine ⟨h.1, fun k h1 h2 => ?_⟩
  obtain ⟨a, b, -, d⟩ := h.2 k h1 h2
  exact ⟨a, b, fun _ g hm => by rw [hg] at hm; simp at hm, d⟩

theorem xj_depth_le {m : FnCode} (hwf : m.CodeWF) {pc : Nat} (hd : 0 ≤ m.depthAt pc) :
    m.depthAt pc ≤ 30001 := by
  have h := (hwf.2.2.2.2.2 pc hd).2.2.2.1
  have := hwf.2.2.2.1
  omega

/-- **The code of step `m`**, in terms of `xjStepS` and `xjQ`: the instruction's code from the
start of its body. -/
theorem xj_step_codeS {i : JIn} (hok : (compile i).failed = false) (hwf : i.fc.CodeWF)
    (hlen : (compile i).buf.length < 2 ^ 31) (m : Nat)
    (hpc : (xjTraj i m).1 < i.fc.len) (hd : 0 ≤ i.fc.depthAt (xjTraj i m).1) :
    XStB (xjPreBody (xjTraj i m).1 i (xjTraj i m).2) ∧
    XExt (xjPreBody (xjTraj i m).1 i (xjTraj i m).2) (xjStepS i m) ∧
    XCF i (xjQ i m) (xjPreBody (xjTraj i m).1 i (xjTraj i m).2) (xjStepS i m) ∧
    xjQ i m < 2 ^ 31 ∧
    ((xjStepS i m).guards = [] → (xjStepS i m).buf.length = (xjTraj i (m + 1)).2.buf.length) ∧
    ((xjStepS i m).guards ≠ [] →
      (xjTraj i (m + 1)).2.buf.length = (xjStepS i m).buf.length + 20 ∧
      JSeg (compile i).buf (xjStepS i m).buf.length
        (xjStubB (xjTraj i m).1 (i.fc.depthAt (xjTraj i m).1) (xjStepS i m).buf.length
          ((xjStepS i m).buf.length + 20) (xjStart i).deoptExit)) := by
  obtain ⟨-, -, h1, h2, -, h3, -, -, h6, h7⟩ := xj_step_code hok m hpc (by omega)
  have hle := xj_traj_buf_le i (m + 1)
  have hp31 : (xjTraj i m).1 < 2 ^ 31 := by have := hwf.2.1; omega
  obtain ⟨d, hdn⟩ : ∃ d : Nat, i.fc.depthAt (xjTraj i m).1 = (d : Int) :=
    ⟨(i.fc.depthAt (xjTraj i m).1).toNat, by omega⟩
  have hd31 : d < 2 ^ 31 := by have := xj_depth_le hwf hd; omega
  have hl5 : xjStubN (xjTraj i m).1 (i.fc.depthAt (xjTraj i m).1) (xjStepS i m).buf.length =
      (xjStepS i m).buf.length + 20 := by
    simp only [xjStubN, hdn, xjLiB_rax _ hp31, xjLiB_rcx _ hd31, List.length_cons, le32,
      List.length_nil]
  unfold xjStepS at hl5
  unfold xjQ xjStepS
  refine ⟨h1, h2, ?_, ?_, h6, fun hg => ?_⟩
  · split
    · exact XCF.q_nil h3 (by assumption)
    · exact h3
  · split
    · omega
    · rename_i hg
      have := (h7 hg).1; omega
  · obtain ⟨hN, hs⟩ := h7 hg
    refine ⟨by rw [hN, hl5], ?_⟩
    rw [hN, hl5] at hs; exact hs

/-- The state after the checks of the loop facts: its guards go to the instruction's stub. -/
theorem xj_chk_guards (i : JIn) (m : Nat)
    (h : XExt (xjPreBody (xjTraj i m).1 i (xjTraj i m).2) (xjStepS i m)) :
    (xjPreChk (xjTraj i m).1 i (xjTraj i m).2).guards ≠ [] → (xjStepS i m).guards ≠ [] := by
  obtain ⟨-, -, ⟨gs, eg, -⟩, -⟩ := h
  intro hg; rw [eg, xjPreBody_eq]; intro h; exact hg (List.append_eq_nil_iff.1 h).1

/-- **The code of the checks of the loop facts of step `m`** (from its entry `sE` to `sC`). -/
theorem xj_chk_codeS {i : JIn} (hok : (compile i).failed = false) (hwf : i.fc.CodeWF)
    (hlen : (compile i).buf.length < 2 ^ 31) (m : Nat)
    (hpc : (xjTraj i m).1 < i.fc.len) (hd : 0 ≤ i.fc.depthAt (xjTraj i m).1) :
    XStB (xjPreInsn (xjTraj i m).1 i (xjTraj i m).2) ∧
    XCF i (xjQ i m) (xjPreInsn (xjTraj i m).1 i (xjTraj i m).2) (xjPreChk (xjTraj i m).1 i (xjTraj i m).2) ∧
    (xjPreInsn (xjTraj i m).1 i (xjTraj i m).2).buf.length = (xjTraj i m).2.buf.length ∧
    ((xjPreChk (xjTraj i m).1 i (xjTraj i m).2).guards ≠ [] → (xjStepS i m).guards ≠ []) := by
  obtain ⟨h0, -, -, h2, h3, -, h4, -⟩ := xj_step_code hok m hpc (by omega)
  have hg := xj_chk_guards i m h2
  refine ⟨h0, ?_, h4, hg⟩
  unfold xjQ; split
  · rename_i hn
    exact XCF.q_nil h3 (Classical.byContradiction fun hc => hg hc hn)
  · exact h3

/-- The states at the start of an instruction's body are well-formed. -/
theorem xj_stw_body {i : JIn} (hok : (compile i).failed = false) (m : Nat)
    (hpc : (xjTraj i m).1 < i.fc.len) (hd : 0 ≤ i.fc.depthAt (xjTraj i m).1) :
    XStW (xjPreBody (xjTraj i m).1 i (xjTraj i m).2) := by
  obtain ⟨-, -, hB, -⟩ := xj_step_code hok m hpc (by omega)
  obtain ⟨hC, -⟩ := xj_step_pre i m
  obtain ⟨⟨-, -, -, -, -, -, ⟨-, hp, -⟩, -⟩, -⟩ := hC
  refine ⟨⟨hB.1, ?_⟩, hB.2.1, hB.2.2⟩
  rw [xjPreBody_eq]; exact (List.pairwise_map.2 (List.pairwise_map.1 hp |>.imp fun h => by omega))

theorem xjtraj_epi (i : JIn) (m : Nat) : (xjTraj i m).2.epilogue = (xjStart i).epilogue := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xjTraj]; split
    · exact (xj_genStep_pfx _ i _ (xjtraj_ok i m)).2.2.2.2.1.trans ih
    · exact ih

theorem xj_body_epi (i : JIn) (m : Nat) :
    (xjPreBody (xjTraj i m).1 i (xjTraj i m).2).epilogue = (xjStart i).epilogue := by
  obtain ⟨hC, -⟩ := xj_step_pre i m
  obtain ⟨⟨-, -, -, -, he, -⟩, -⟩ := hC
  rw [xjPreBody_eq]; dsimp only; rw [he]
  exact (xjPreInsn_facts _ i _).2.2.2.2.2.2.trans (xjtraj_epi i m)

/-- The types at the start of an instruction's body: the stack's are those at its entry, the
locals' those after the checks. -/
theorem xjPreBody_tys (pc : Nat) (i : JIn) (s : JS) :
    (xjPreBody pc i s).stype = (xjPreInsn pc i s).stype ∧ (xjPreBody pc i s).ssrc = (xjPreInsn pc i s).ssrc ∧
    (xjPreBody pc i s).ltype = (xjPreChk pc i s).ltype ∧ (xjPreBody pc i s).buf = (xjPreChk pc i s).buf := by
  rw [xjPreBody_eq]; dsimp only
  refine ⟨?_, ?_, rfl, rfl⟩ <;> unfold xjPreChk <;> split
  all_goals first | rfl | exact (xcheckFacts_tys _ _ _).1 | exact (xcheckFacts_tys _ _ _).2

/-- The type state of the next step is that after `genInsn` (the stub does not change it). -/
theorem xj_traj_succ_ty {i : JIn} (hok : (compile i).failed = false) (m : Nat)
    (hpc : (xjTraj i m).1 < i.fc.len) (hd : ¬i.fc.depthAt (xjTraj i m).1 < 0) :
    (xjTraj i (m + 1)).2.stype = (xjStepS i m).stype ∧ (xjTraj i (m + 1)).2.ssrc = (xjStepS i m).ssrc ∧
      (xjTraj i (m + 1)).2.ltype = (xjStepS i m).ltype := by
  obtain ⟨-, -, h1, h2, -⟩ := xj_step_code hok m hpc hd
  have hS1 : XStB (xjStepS i m) := h2.stB h1
  obtain ⟨⟨P, hP⟩, -⟩ := xjexec_clearPcMap i ((xjTraj i m).1 + 1)
    (opSize (i.fc.byte (xjTraj i m).1) + (xjPostStub (xjTraj i m).1 i (xjTraj i m).2).1 - 1)
    (xjPostStub (xjTraj i m).1 i (xjTraj i m).2).2
  simp only [xjTraj, if_pos hpc, xjexec_genStep, if_neg hd]
  rw [hP]
  show (jexec (genStub _) i (xjStepS i m)).2.stype = _ ∧ (jexec (genStub _) i (xjStepS i m)).2.ssrc = _ ∧
    (jexec (genStub _) i (xjStepS i m)).2.ltype = _
  by_cases hg : (xjStepS i m).guards = []
  · rw [xjexec_genStub_nil _ _ _ hg]; exact ⟨rfl, rfl, rfl⟩
  · rw [xjexec_genStub _ _ _ hg hS1.2.1]; exact ⟨rfl, rfl, rfl⟩

theorem xj_jseg_pos {C : List Byte} {n n' : Nat} {bs : List Byte} (h : JSeg C n bs) (e : n = n') :
    JSeg C n' bs := e ▸ h

theorem xj_regs_set2 {ε : XJEnv} {f f' : Regs} {a b : Nat} {u w : BitVec 64} (hr : XRegsOk ε f)
    (hc : Cfg f') (hg : f' .GPR = ((f .GPR).set! a u).set! b w)
    (ha : a ≠ 3 ∧ a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 12 ∧ a ≠ 13 ∧ a ≠ 14 ∧ a ≠ 15)
    (hb : b ≠ 3 ∧ b ≠ 4 ∧ b ≠ 5 ∧ b ≠ 12 ∧ b ≠ 13 ∧ b ≠ 14 ∧ b ≠ 15) : XRegsOk ε f' := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := hr
  obtain ⟨a3, a4, a5, a12, a13, a14, a15⟩ := ha
  obtain ⟨b3, b4, b5, b12, b13, b14, b15⟩ := hb
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [hg, vector_set!_getElem!_ne _ _ _ _ (by simp only [RSP, R_SLOTS, RBX, R_FRAME, RBP, R_GLOBALS, R12,
      R_HELPERS, R13, R_INTBOX, R14, R_FALSE, R15]; omega),
      vector_set!_getElem!_ne _ _ _ _ (by simp only [RSP, R_SLOTS, RBX, R_FRAME, RBP, R_GLOBALS, R12,
      R_HELPERS, R13, R_INTBOX, R14, R_FALSE, R15]; omega)] <;> assumption

section
variable [G : EngineGS] [HG : HeapGS]

theorem xj_ctx_facts {ε : XJEnv} {Φ : Byte → IP} :
    xjCtx ε Φ ⊢ ⌜(compile ε.i).failed = false ∧ ε.i.fc.CodeWF ∧ ε.i.fc.TgtWF ε.i.tgts ∧
      (compile ε.i).buf.length < 2 ^ 31 ∧ ε.i.fc = ε.fi.fc⌝ := by
  unfold xjCtx
  iintro ⟨%h, -, #Hp, -⟩
  ihave %hfn := objAt_fn $$ Hp
  obtain ⟨hin, -⟩ := h
  ipureintro
  refine ⟨hin.2.2.2.2.2.2.1, by rw [hin.1]; exact hfn.1, ?_, hin.2.2.2.2.2.2.2, hin.1⟩
  rw [hin.1, hin.2.2.1]; exact hfn.2.2.2.2.2.2.2

variable [SafeJIT.Holds xwp_exit.Stmt]

/-- **The deopt stub** at `L + 5`: `mov eax, pc; mov ecx, |st|; jmp deopt_exit`. -/
theorem xj_wp_stub {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {pc L : Nat}
    (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B (L + 5))
    (hseg : JSeg (compile ε.i).buf L (xjStubB pc (st.length : Int) L (L + 20) (xjStart ε.i).deoptExit))
    (hpc : pc < ε.fi.fc.len) (hp31 : pc < 2 ^ 31) (hs31 : st.length < 2 ^ 31)
    (hd : ε.fi.fc.depthAt pc = st.length) (hls : ls.length = ε.fi.fc.nlocals) :
    ⊢ xjCtx ε Φ -∗ xjRes ε Φ ls st -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  iintro #Hx HR
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, -, -⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  have hde := (xj_seg_deopt ε.i hin.2.2.2.2.2.2.1).le
  rw [xjStubB, xjLiB_rax _ hp31, xjLiB_rcx _ hs31] at hseg
  have hle := hseg.le
  simp only [List.length_append, List.length_cons, le32, List.length_nil] at hle hde
  rw [show L + 20 - 4 = L + 5 + 5 + 5 + 1 by omega] at hseg
  have hj0 : JSeg (compile ε.i).buf (L + 5) (0xb8 :: le32 (BitVec.ofNat 32 pc)) :=
    xj_jseg_pos hseg.left.left.right (by simp [le32])
  have hj1 : JSeg (compile ε.i).buf (L + 5 + 5) (0xb9 :: le32 (BitVec.ofNat 32 st.length)) :=
    xj_jseg_pos hseg.left.right (by simp [le32])
  have hj2 : JSeg (compile ε.i).buf (L + 5 + 5 + 5)
      ([0xe9] ++ le32 (relTo (L + 5 + 5 + 5 + 1) (xjStart ε.i).deoptExit)) :=
    xj_jseg_pos hseg.right (by simp [le32])
  have hcfg := hr.1
  simp only [le32] at hj0 hj1
  xjstep Hc hj0
  xjstep Hc hj1
  have hr2 := xj_regs_set2 hr hcfg hgpr (by decide) (by decide)
  iapply (xo_wp_jmp hfit hj2 hcfg hrip (by omega) (by omega)) $$ Hc
  iintro !> %g %⟨hcfg3, hgpr3, hrip3⟩
  iapply (xwp_exit (xb_regs_same hr2 hcfg3 hgpr3) hrip3 hpc hd hls ?_ ?_) $$ Hx HR
  all_goals rw [hgpr3, hgpr]; xjget
  all_goals exact BitVec.setWidth_setWidth_of_le _ (by decide)

variable {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)}

/-- The deopt stub of step `m`. -/
theorem xj_KD_step (m : Nat) (hpc : (xjTraj ε.i m).1 < ε.i.fc.len)
    (hd : ε.i.fc.depthAt (xjTraj ε.i m).1 = st.length) (hls : ls.length = ε.i.fc.nlocals) :
    ⊢ xjCtx ε Φ -∗ xjKD ε Φ (xjQ ε.i m) (xjStepS ε.i m) ls st := by
  iintro #Hx
  ihave %hp := xj_ctx_facts $$ Hx
  obtain ⟨hok, hwf, -, hlen, hfc⟩ := hp
  obtain ⟨-, -, -, -, -, hG⟩ := xj_step_codeS hok hwf hlen m hpc (by omega)
  unfold xjKD
  iintro %hg %f %⟨hr, hf⟩ R
  obtain ⟨-, hseg⟩ := hG hg
  have hq : xjQ ε.i m = (xjStepS ε.i m).buf.length + 5 := by unfold xjQ; rw [if_neg hg]
  rw [hd] at hseg
  have hp31 : (xjTraj ε.i m).1 < 2 ^ 31 := by have := hwf.2.1; omega
  have hs31 : st.length < 2 ^ 31 := by have := xj_depth_le hwf (pc := (xjTraj ε.i m).1) (by omega); omega
  rw [hfc] at hpc hd hls
  iapply (xj_wp_stub hr (hf.trans (by rw [hq])) hseg hpc hp31 hs31 hd hls) $$ Hx R

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)}

/-- Falling through to the next step `m + 1`. -/
theorem xj_KF_step (m : Nat) (hpc : (xjTraj ε.i m).1 < ε.i.fc.len)
    (hd0 : 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1)
    (n : Nat) (hn : ε.i.fc.depthAt (xjTraj ε.i (m + 1)).1 = n) :
    ⊢ xjCtx ε Φ -∗ XSS ε Φ (m + 1) -∗ xjKF ε Φ (xjStepS ε.i m) n := by
  iintro #Hx #HS
  ihave %hp := xj_ctx_facts $$ Hx
  obtain ⟨hok, hwf, -, hlen, -⟩ := hp
  obtain ⟨-, -, -, -, hN0, hG⟩ := xj_step_codeS hok hwf hlen m hpc hd0
  obtain ⟨t1, t2, t3⟩ := xj_traj_succ_ty hok m hpc (by omega)
  have hpc' : (xjTraj ε.i (m + 1)).1 < ε.i.fc.len := xj_depthAt_nonneg (by omega)
  unfold xjKF
  iintro %f %ls %st %⟨hr, hf, hls, hst⟩ #Ht R HV
  ihave #Ht' : xtyOk (xjPreInsn (xjTraj ε.i (m + 1)).1 ε.i (xjTraj ε.i (m + 1)).2) ls st $$ []
  · by_cases htg : ε.i.tgts.getD (xjTraj ε.i (m + 1)).1 0 ≠ 0
    · iapply (xj_tyOk_tgt htg)
    · have e : (xjPreInsn (xjTraj ε.i (m + 1)).1 ε.i (xjTraj ε.i (m + 1)).2).stype = (xjStepS ε.i m).stype ∧
          (xjPreInsn (xjTraj ε.i (m + 1)).1 ε.i (xjTraj ε.i (m + 1)).2).ssrc = (xjStepS ε.i m).ssrc ∧
          (xjPreInsn (xjTraj ε.i (m + 1)).1 ε.i (xjTraj ε.i (m + 1)).2).ltype = (xjStepS ε.i m).ltype := by
        simp only [xjPreInsn, if_neg htg]; exact ⟨t1, t2, t3⟩
      iapply (xo_ty_congr e.1 e.2.1 e.2.2) $$ Ht
  unfold XSS
  by_cases hg : (xjStepS ε.i m).guards = []
  · rw [hN0 hg] at hf
    iapply HS $$ %f %ls %st %⟨hpc', by omega, hr, hf, hls⟩ Ht' R HV
  · obtain ⟨hN, hseg⟩ := hG hg
    have h0 : JSeg (compile ε.i).buf (xjStepS ε.i m).buf.length
        ([0xe9] ++ le32 (relTo ((xjStepS ε.i m).buf.length + 1) ((xjStepS ε.i m).buf.length + 20))) :=
      hseg.left.left.left
    have hle := xj_traj_buf_le ε.i (m + 1)
    ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
    iapply (xo_wp_jmp hx.2.1 h0 hr.1 hf (by omega) (by omega)) $$ Hc
    iintro !> %g %⟨hcfg, hgpr, hrip⟩
    iapply HS $$ %g %ls %st %⟨hpc', by omega, xb_regs_same hr hcfg hgpr, by rw [hrip, hN], hls⟩ Ht' R
    inext; iexact HV

/-- **The specification of the body of step `m`** (after the checks of the loop facts; where a
jump to the loop head of the step's pc lands). -/
def XSH (ε : XJEnv) (Φ : Byte → IP) (m : Nat) : IP := iprop(
  □ ∀ (f : Regs) (ls st : List (BitVec 64)),
    ⌜(xjTraj ε.i m).1 < ε.i.fc.len ∧ ε.i.fc.depthAt (xjTraj ε.i m).1 = st.length ∧ XRegsOk ε f ∧
      f .RIP = jpc ε.B (xjPreBody (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2).buf.length ∧
      ls.length = ε.i.fc.nlocals⌝ -∗
    xtyOk (xjPreBody (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2) ls st -∗ xjRes ε Φ ls st -∗
    ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }})
instance {ε Φ m} : Persistent (XSH (G := G) (HG := HG) ε Φ m) := by unfold XSH; infer_instance

theorem xo_ty_ltV {s s' : JS} {ls st : List (BitVec 64)} (h1 : s'.stype = s.stype)
    (h2 : s'.ssrc = s.ssrc) :
    xtyOk (G := G) (HG := HG) s ls st ⊢ xltV s'.ltype ls -∗ xtyOk s' ls st := by
  unfold xtyOk xltV; rw [h1, h2]
  iintro ⟨%a, #b, -⟩ #c
  isplit
  · ipureintro; exact a
  isplit
  · iexact b
  · iexact c

theorem xtyV_unk {v : BitVec 64} : ⊢ xtyV (G := G) (HG := HG) AT_UNKNOWN v := by
  unfold xtyV; rw [if_neg (by decide)]
  isplit
  · iempintro
  · ipureintro; intro h; exact absurd h (by decide)

/-- The local types after the checks of the facts `fa`, which `lt` implies. -/
theorem xj_ltV_chk {lt lt0 lt' : List Nat} {ls : List (BitVec 64)} {n : Nat} {fa : BitVec 64}
    (h : ∀ j, lt'.getD j 0 = lt0.getD j 0 ∨ (j < n ∧ lt'.getD j 0 = factOf fa j))
    (himp : impliesF lt n fa = true) :
    xltV (G := G) (HG := HG) lt0 ls ⊢ xltV lt ls -∗ xltV lt' ls := by
  unfold xltV
  iintro #H0 #H1 !> %j %v %hv
  rcases h j with e | ⟨hj, e⟩
  · rw [e]; iapply H0 $$ %j %v %hv
  · have := List.all_eq_true.1 himp j (List.mem_range.2 hj)
    simp only [decide_eq_true_eq] at this
    rcases this with e2 | e2
    · rw [e, e2]; iapply xtyV_unk
    · rw [e, e2]; iapply H1 $$ %j %v %hv

/-- **The code of step `m`**: the checks of the loop facts (at a jump target), then its body. -/
theorem XSS_of_XSH (m : Nat) : ⊢ xjCtx ε Φ -∗ XSH ε Φ m -∗ XSS ε Φ m := by
  iintro #Hx #HH
  ihave %hp := xj_ctx_facts $$ Hx
  obtain ⟨hok, hwf, -, hlen, -⟩ := hp
  unfold XSS
  iintro !> %f %ls %st %⟨hpc, hd, hr, hf, hls⟩ #Ht R HV
  obtain ⟨hE, hcf, hl, hg⟩ := xj_chk_codeS hok hwf hlen m hpc (by omega)
  have hq := (xj_step_codeS hok hwf hlen m hpc (by omega)).2.2.2.1
  obtain ⟨t1, t2, t3, t4⟩ := xjPreBody_tys (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2
  unfold XSH
  by_cases htg : ε.i.tgts.getD (xjTraj ε.i m).1 0 ≠ 0
  · have eC : (jexec (checkFacts (ε.i.lf.getD (xjTraj ε.i m).1 0)) ε.i
        (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2)).2 = xjPreChk (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2 := by
      unfold xjPreChk; rw [if_pos htg]
    have W := xwp_checkFacts (E := ε.msk) (Φ := Φ) (st := st) (ε.i.lf.getD (xjTraj ε.i m).1 0) hls hr
      (hf.trans (by rw [hl])) hE (eC ▸ hcf) hq
    rw [eC] at W
    have hD := xj_KD_step (Φ := Φ) m hpc hd hls
    ihave Hl := xtyOk_ltV $$ Ht
    iapply W $$ Hx Hl R
    isplit
    · iintro %hg1 %g %hgr R
      ihave D := hD $$ Hx
      unfold xjKD
      iapply D $$ %(hg hg1) %g %hgr R
    · iintro %g %⟨hgr, hgf⟩ #Hl2 R
      ihave Ht2 := xo_ty_ltV t1 t2 $$ Ht
      rw [← t3]
      ihave Ht3 := Ht2 $$ Hl2
      iapply HH $$ %g %ls %st %⟨hpc, hd, hgr, by rw [hgf, t4], hls⟩ Ht3 R HV
  · have eC : xjPreChk (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2 = xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2 := by
      unfold xjPreChk; rw [if_neg htg]
    rw [eC] at t3 t4
    ihave Ht2 := xo_ty_congr t1 t2 t3 $$ Ht
    iapply HH $$ %f %ls %st %⟨hpc, hd, hr, by rw [hf, t4, hl], hls⟩ Ht2 R HV

theorem xj_hd_some {hd : List Int} {t : Nat} (h : 0 ≤ hd.getD t (-1)) : hd[t]? = some (hd.getD t (-1)) := by
  rw [List.getD_eq_getElem?_getD] at h ⊢
  cases e : hd[t]? with
  | none => rw [e] at h; simp at h
  | some v => rfl

/-- A jump to a jump target `t` (marked by `tgts`) from a state with the loop heads `hd`: to the
body of a step at `t` (its loop head, with the local types implying its facts), or to the code of a
step at `t` (its entry, with no type facts). -/
theorem xj_KJ_of {t : Nat} {hd : List Int} (ht : ε.i.tgts.getD t 0 ≠ 0) (hh : XHdOk ε.i hd) :
    ⊢ xjCtx ε Φ -∗ □ ▷ (∀ m, XSH ε Φ m) -∗ ▷ xjKJ ε Φ t hd := by
  iintro #Hx #IH !>
  unfold xjKJ
  iintro %s %f %ls %st %⟨hs, hr, hf, hls, hd, hpm⟩ #Hl R HV
  have htl : t < ε.i.fc.len := xj_depthAt_nonneg (by omega)
  by_cases hH : xjHead ε.i s t
  · rw [xjDest, if_pos hH] at hf
    obtain ⟨h0, himp⟩ := hH
    rw [hs] at h0 hf
    obtain ⟨m, hmt, hpc, hd0, hv⟩ := hh t _ (xj_hd_some h0) h0
    rw [hv] at hf
    rw [← hmt] at ht himp hd
    obtain ⟨t1, t2, t3, t4⟩ := xjPreBody_tys (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2
    have eC : xjPreChk (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2 = (jexec (checkFacts (ε.i.lf.getD (xjTraj ε.i m).1 0)) ε.i
        (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2)).2 := by
      unfold xjPreChk; rw [if_pos ht]
    rw [eC] at t3
    ihave Ht := xj_tyOk_tgt (G := G) (HG := HG) (s := (xjTraj ε.i m).2) (ls := ls) (st := st) ht
    ihave Ht2 := xo_ty_ltV t1 t2 $$ Ht
    ihave Hl0 := xtyOk_ltV $$ Ht
    have hL := xj_ltV_chk (G := G) (HG := HG) (ls := ls)
      (xcheckFacts_ltype _ ε.i (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2)) himp
    rw [← t3] at hL
    ihave Hl1 := hL $$ Hl0 Hl
    ihave Ht3 := Ht2 $$ Hl1
    ispecialize IH $$ %m
    unfold XSH
    iapply IH $$ %f %ls %st %⟨hpc, hd, hr, by rw [hf]; simp, hls⟩ Ht3 R HV
  · rw [xjDest, if_neg hH] at hf
    obtain ⟨v, hv, -, hm⟩ := xjLoopEnd_pcMap ε.i htl
    have hgv : (xjLoopEnd ε.i).pcMap.getD t (-1) = v := by rw [List.getD_eq_getElem?_getD, hv]; rfl
    obtain ⟨m, hmt, -, hvl⟩ := hm (hgv ▸ hpm hH)
    have hl : xjLab ε.i t = (xjTraj ε.i m).2.buf.length := by
      show ((xjLoopEnd ε.i).pcMap.getD t (-1)).toNat = _; rw [hgv, hvl]; simp
    rw [hl] at hf
    rw [← hmt] at ht
    ispecialize IH $$ %m
    ihave HS := XSS_of_XSH m $$ Hx IH
    unfold XSS
    ihave Ht := xj_tyOk_tgt (G := G) (HG := HG) (s := (xjTraj ε.i m).2) (ls := ls) (st := st) ht
    iapply HS $$ %f %ls %st %⟨by rw [hmt]; exact htl, by rw [hmt]; exact hd, hr, hf, hls⟩ Ht R HV

end

end SafeJIT.X86.Jit
