import SafeJIT.X86.Jit.XOpJmp
import SafeJIT.X86.Jit.XStepSt
import SafeJIT.X86.Jit.XBinOps
import SafeJIT.X86.Jit.XEnter
import SafeJIT.X86.Jit.XFacts

set_option linter.unusedSectionVars false

/-! # x86 JIT dispatch: the per-step continuations

The compiler state after the instruction of step `m` (`xjStepS`), where its deopt stub starts
(`xjQ`), and the continuations of the per-opcode obligations (`xjKD`, `xjKF`, `xjKJ`) at a step
of the main loop, as in RV64's `SafeJIT.Jit.Dispatch`. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ArchSem LeanX86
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

theorem xj_jseg_pos {C : List Byte} {n n' : Nat} {bs : List Byte} (h : JSeg C n bs) (e : n = n') :
    JSeg C n' bs := e ▸ h

theorem xj_regs_set2 [EngineGS] [HeapGS] {ε : XJEnv} {f f' : Regs} {ls : List (BitVec 64)} {a b : Nat} {u w : BitVec 64}
    (hr : XRegsOk ε f ls) (hc : Cfg f') (hg : f' .GPR = ((f .GPR).set! a u).set! b w)
    (ha : a ≤ 2) (hb : b ≤ 2) : XRegsOk ε f' ls :=
  xo_regs_agree hr hc (fun r h => by
    rw [hg, vector_set!_getElem!_ne _ _ _ _ (by omega), vector_set!_getElem!_ne _ _ _ _ (by omega)])

theorem xcwf_ms {m : FnCode} (h : m.CodeWF) {pc n : Nat} (hd : m.depthAt pc = n) : n ≤ m.maxStack := by
  have := (h.2.2.2.2.2 pc (by omega)).2.2.2.1
  rw [hd, Int.toNat_natCast] at this; exact this

theorem XExt.guards_ne {s s' : JS} (h : XExt s s') (hg : s.guards ≠ []) : s'.guards ≠ [] := by
  obtain ⟨-, -, ⟨gs, eg, -⟩, -⟩ := h
  rw [eg]; intro h; exact hg (List.append_eq_nil_iff.1 h).1

namespace XSt
variable (i : JIn) (p : Nat × JS)

theorem pb_s0_sP : (s0 i p).pb ≤ (sP i p).pb := by
  rw [sP_eq]; dsimp only; unfold pb1; split <;> omega

theorem s0_tgt (ht : i.tgts.getD p.1 0 ≠ 0) :
    s0 i p = { (jexec (checkFacts (i.lf.getD p.1 0)) i (sE i p)).2 with
      head := (jexec (checkFacts (i.lf.getD p.1 0)) i (sE i p)).2.head.set p.1
        (jexec (checkFacts (i.lf.getD p.1 0)) i (sE i p)).2.buf.length } := by
  show xjPreBody _ _ _ = _; rw [xjPreBody_eq]; unfold xjPreChk; rw [if_pos ht]

theorem s0_ntgt (ht : ¬ i.tgts.getD p.1 0 ≠ 0) :
    s0 i p = { sE i p with head := (sE i p).head.set p.1 (sE i p).buf.length } := by
  show xjPreBody _ _ _ = _; rw [xjPreBody_eq]; unfold xjPreChk; rw [if_neg ht]

theorem pb_s0_tgt (ht : i.tgts.getD p.1 0 ≠ 0) : (s0 i p).pb = (i.fc.depthAt p.1).toNat := by
  rw [(s0_pk i p).1, xjPreInsn_pb, if_pos ht]

end XSt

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

/-- **The tail of the deopt stub** at `T`: `mov eax, pc; mov ecx, |st|; jmp deopt_exit`. -/
theorem xj_wp_stubT {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {pc T : Nat}
    (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B T)
    (hj0 : JSeg (compile ε.i).buf T (xjLiB RAX pc))
    (hj1 : JSeg (compile ε.i).buf (T + 5) (xjLiB RCX (st.length : Int)))
    (hj2 : JSeg (compile ε.i).buf (T + 5 + 5) ([0xe9] ++ le32 (relTo (T + 5 + 5 + 1) (xjStart ε.i).deoptExit)))
    (hpc : pc < ε.fi.fc.len) (hp31 : pc < 2 ^ 31) (hs31 : st.length < 2 ^ 31)
    (hd : ε.fi.fc.depthAt pc = st.length) (hls : ls.length = ε.fi.fc.nlocals) :
    ⊢ xjCtx ε Φ -∗ xjRes ε Φ ls st -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  iintro #Hx HR
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, -, -⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  have hde := (xj_seg_deopt ε.i hin.2.2.2.2.2.2.1).le
  rw [xjLiB_rax _ hp31] at hj0
  rw [xjLiB_rcx _ hs31] at hj1
  have hle := hj2.le
  simp only [List.length_append, List.length_cons, le32, List.length_nil] at hle hde
  have hcfg := hr.1.1
  simp only [le32] at hj0 hj1
  xjstep Hc hj0
  xjstep Hc hj1
  have hr2 := xj_regs_set2 hr hcfg hgpr (by decide) (by decide)
  iapply (xo_wp_jmp hfit hj2 hcfg hrip (by omega) (by omega)) $$ Hc
  iintro !> %g %⟨hcfg3, hgpr3, hrip3⟩
  iapply (xwp_exit (xo_regs_same hr2 hcfg3 hgpr3) hrip3 hpc hd hls ?_ ?_) $$ Hx HR
  all_goals rw [hgpr3, hgpr]; xjget
  all_goals exact BitVec.setWidth_setWidth_of_le _ (by decide)

variable {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)}

/-- The deopt stub of step `m`: it materializes the slots pending at the op's start. -/
theorem xj_KDP_step (m : Nat) (hpc : (xjTraj ε.i m).1 < ε.i.fc.len)
    (hd : ε.i.fc.depthAt (xjTraj ε.i m).1 = st.length) (hls : ls.length = ε.i.fc.nlocals) :
    ⊢ xjCtx ε Φ -∗ xjKDP ε Φ ((XSt.S3 ε.i (xjTraj ε.i m)).buf.length + 5) (XSt.S1 ε.i (xjTraj ε.i m))
      (XSt.sP ε.i (xjTraj ε.i m)) ls st := by
  iintro #Hx
  ihave %hp := xj_ctx_facts $$ Hx
  obtain ⟨hok, hwf, -, hlen, hfc⟩ := hp
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNl, hEe⟩ := hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩ := xj_step_code hok m hpc (by omega)
  obtain ⟨-, f2, -⟩ := XSt.S3_fields ε.i (xjTraj ε.i m)
  have hp31 : (xjTraj ε.i m).1 < 2 ^ 31 := by have := hwf.2.1; omega
  have hs31 : st.length < 2 ^ 31 := by
    have := xj_depth_le hwf (pc := (xjTraj ε.i m).1) (by omega); omega
  have hms := xcwf_ms hwf hd
  unfold xjKDP
  iintro %hg %f %⟨hr, hf⟩ R
  obtain ⟨hN, hseg⟩ := hG (by rw [f2]; exact hg)
  rw [XSt.stub_eq _ _ (xj_ln_traj _ _)] at hN hseg
  rw [hd] at hN hseg
  rw [xjStubB] at hseg
  have hle := xj_traj_buf_le ε.i (m + 1)
  have eN : (xjTraj ε.i (m + 1)).2.buf.length - 4 = (XSt.S3 ε.i (xjTraj ε.i m)).buf.length + 5 +
      (xjFlushB ε.i.fc.nlocals (XSt.sP ε.i (xjTraj ε.i m)).pkind (XSt.sP ε.i (xjTraj ε.i m)).parg
        (XSt.sP ε.i (xjTraj ε.i m)).pb
        (min ((st.length : Int) - (XSt.sP ε.i (xjTraj ε.i m)).pb).toNat NPOOL)).length
        + 5 + 5 + 1 := by
    rw [hN]; simp only [xjStubN, xjLiB_rax _ hp31, xjLiB_rcx _ hs31, List.length_cons, le32,
      List.length_nil]; omega
  rw [eN] at hseg
  have hF : JSeg (compile ε.i).buf ((XSt.S3 ε.i (xjTraj ε.i m)).buf.length + 5)
      (xjFlushB ε.i.fc.nlocals (XSt.sP ε.i (xjTraj ε.i m)).pkind (XSt.sP ε.i (xjTraj ε.i m)).parg
        (XSt.sP ε.i (xjTraj ε.i m)).pb
        (min ((st.length : Int) - (XSt.sP ε.i (xjTraj ε.i m)).pb).toNat NPOOL)) :=
    xj_jseg_pos hseg.left.left.left.right (by simp [le32])
  have hj0 : JSeg (compile ε.i).buf ((XSt.S3 ε.i (xjTraj ε.i m)).buf.length + 5 +
      (xjFlushB ε.i.fc.nlocals (XSt.sP ε.i (xjTraj ε.i m)).pkind (XSt.sP ε.i (xjTraj ε.i m)).parg
        (XSt.sP ε.i (xjTraj ε.i m)).pb
        (min ((st.length : Int) - (XSt.sP ε.i (xjTraj ε.i m)).pb).toNat NPOOL)).length)
      (xjLiB RAX (xjTraj ε.i m).1) := xj_jseg_pos hseg.left.left.right (by simp [le32]; omega)
  have hj1 : JSeg (compile ε.i).buf ((XSt.S3 ε.i (xjTraj ε.i m)).buf.length + 5 +
      (xjFlushB ε.i.fc.nlocals (XSt.sP ε.i (xjTraj ε.i m)).pkind (XSt.sP ε.i (xjTraj ε.i m)).parg
        (XSt.sP ε.i (xjTraj ε.i m)).pb
        (min ((st.length : Int) - (XSt.sP ε.i (xjTraj ε.i m)).pb).toNat NPOOL)).length + 5)
      (xjLiB RCX (st.length : Int)) := xj_jseg_pos hseg.left.right (by simp [le32, xjLiB_rax _ hp31]; omega)
  have hj2 : JSeg (compile ε.i).buf ((XSt.S3 ε.i (xjTraj ε.i m)).buf.length + 5 +
      (xjFlushB ε.i.fc.nlocals (XSt.sP ε.i (xjTraj ε.i m)).pkind (XSt.sP ε.i (xjTraj ε.i m)).parg
        (XSt.sP ε.i (xjTraj ε.i m)).pb
        (min ((st.length : Int) - (XSt.sP ε.i (xjTraj ε.i m)).pb).toNat NPOOL)).length + 5 + 5)
      ([0xe9] ++ le32 (relTo ((XSt.S3 ε.i (xjTraj ε.i m)).buf.length + 5 +
      (xjFlushB ε.i.fc.nlocals (XSt.sP ε.i (xjTraj ε.i m)).pkind (XSt.sP ε.i (xjTraj ε.i m)).parg
        (XSt.sP ε.i (xjTraj ε.i m)).pb
        (min ((st.length : Int) - (XSt.sP ε.i (xjTraj ε.i m)).pb).toNat NPOOL)).length + 5 + 5 + 1)
        (xjStart ε.i).deoptExit)) :=
    xj_jseg_pos hseg.right (by simp [le32, xjLiB_rax _ hp31, xjLiB_rcx _ hs31]; omega)
  ihave ⟨%hN8, R⟩ := xo_resP_hN hEe $$ R
  have hfc' := hfc
  rw [hfc'] at hls hms
  have hlt : ls.length + st.length ≤ ε.N := by omega
  iapply (xv_wp_flushBelow (ls := ls) (st := st) (m := (st.length : Int)) (le_refl _) hr (by rw [hfc]; exact hls)
    hN8 hlt hF hfit hf) $$ Hc R
  iintro %g %⟨hcg, hrg, hgg⟩ R
  ihave R := xb_resP_res (show st.length ≤ (if ((XSt.sP ε.i (xjTraj ε.i m)).pb : Int) <
    (st.length : Int) then (st.length : Int).toNat
    else (XSt.sP ε.i (xjTraj ε.i m)).pb) by split <;> omega) $$ R
  have hr' : XRegsOk ε g ls := xo_regs_agree hr hcg (fun r h => hgg r (by
    simp only [T1, R10]; omega))
  rw [hfc] at hpc hd
  iapply (xj_wp_stubT hr' hrg hj0 hj1 hj2 hpc hp31 hs31 hd hls) $$ Hx R

/-- The code after the merge-point flush falls through to step `m + 1`. -/
theorem xj_KS3_step (m : Nat) (hpc : (xjTraj ε.i m).1 < ε.i.fc.len)
    (hd0 : 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1)
    (n : Nat) (hn : ε.i.fc.depthAt (xjTraj ε.i (m + 1)).1 = n) :
    ⊢ xjCtx ε Φ -∗ XSS ε Φ (m + 1) -∗ ∀ (f : Regs) (ls st : List (BitVec 64)),
      ⌜XRegsOk ε f ls ∧ f .RIP = jpc ε.B (XSt.S3 ε.i (xjTraj ε.i m)).buf.length ∧
        ls.length = ε.i.fc.nlocals ∧ st.length = n⌝ -∗
      xtyOk (XSt.S1 ε.i (xjTraj ε.i m)) ls st -∗
      xjResP ε Φ (XSt.S1 ε.i (xjTraj ε.i m)).pkind (XSt.S1 ε.i (xjTraj ε.i m)).parg
        (XSt.S3 ε.i (xjTraj ε.i m)).pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  iintro #Hx #HS %f %ls %st %⟨hr, hf, hls, hst⟩ #Ht R HV
  ihave %hp := xj_ctx_facts $$ Hx
  obtain ⟨hok, hwf, -, hlen, -⟩ := hp
  have hd' : ¬ ε.i.fc.depthAt (xjTraj ε.i m).1 < 0 := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hs3, -, -, hN0, hG⟩ := xj_step_code hok m hpc hd'
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, -⟩ := xjtraj_succ_st' ε.i m hpc hd' hs3.2.1
  have hpc' : (xjTraj ε.i (m + 1)).1 < ε.i.fc.len := xj_depthAt_nonneg (by omega)
  ihave #Ht' : xtyOk (xjPreInsn (xjTraj ε.i (m + 1)).1 ε.i (xjTraj ε.i (m + 1)).2) ls st $$ []
  · by_cases htg : ε.i.tgts.getD (xjTraj ε.i (m + 1)).1 0 ≠ 0
    · iapply (xj_tyOk_tgt htg)
    · obtain ⟨e1, e2, e3⟩ := xjPreInsn_ty _ ε.i _ htg
      iapply (xo_ty_congr (by rw [e1, t5]) (by rw [e2, t6]) (by rw [e3, t7])) $$ Ht
  have hR : (XSt.S3 ε.i (xjTraj ε.i m)).pb = (xjPreInsn (xjTraj ε.i (m + 1)).1 ε.i (xjTraj ε.i (m + 1)).2).pb ∨
      (st.length ≤ (XSt.S3 ε.i (xjTraj ε.i m)).pb ∧
        st.length ≤ (xjPreInsn (xjTraj ε.i (m + 1)).1 ε.i (xjTraj ε.i (m + 1)).2).pb) := by
    rw [xjPreInsn_pb, t4]
    by_cases htg : ε.i.tgts.getD (xjTraj ε.i (m + 1)).1 0 ≠ 0
    · right; rw [if_pos htg]
      have hc : XSt.cnd ε.i (xjTraj ε.i m) := ⟨t1 ▸ hpc', t1 ▸ htg⟩
      have hn' := hn; rw [t1] at hn'
      rw [XSt.S3_pb ε.i _, if_pos hc]
      refine ⟨?_, by omega⟩
      split <;> omega
    · rw [if_neg htg]; split
      · right; omega
      · left; rfl
  obtain ⟨p1, p2, -⟩ := xjPreInsn_pk (xjTraj ε.i (m + 1)).1 ε.i (xjTraj ε.i (m + 1)).2
  ihave R : xjResP ε Φ (xjPreInsn (xjTraj ε.i (m + 1)).1 ε.i (xjTraj ε.i (m + 1)).2).pkind
      (xjPreInsn (xjTraj ε.i (m + 1)).1 ε.i (xjTraj ε.i (m + 1)).2).parg
      (xjPreInsn (xjTraj ε.i (m + 1)).1 ε.i (xjTraj ε.i (m + 1)).2).pb f ls st $$ [R]
  · rw [p1, p2, t2, t3]
    rcases hR with e | ⟨h1, h2⟩
    · rw [← e]; iexact R
    · iapply (xb_resP_of_le h2); iapply (xb_resP_res h1); iexact R
  unfold XSS
  have hle := xj_traj_buf_le ε.i (m + 1)
  by_cases hg : (XSt.S3 ε.i (xjTraj ε.i m)).guards = []
  · rw [hN0 hg] at hf
    iapply HS $$ %f %ls %st %⟨hpc', by omega, hr, hf, hls⟩ Ht' R HV
  · obtain ⟨hN, hseg⟩ := hG hg
    rw [xjStubB] at hseg
    have h0 : JSeg (compile ε.i).buf (XSt.S3 ε.i (xjTraj ε.i m)).buf.length
        ([0xe9] ++ le32 (relTo ((XSt.S3 ε.i (xjTraj ε.i m)).buf.length + 1)
          (xjTraj ε.i (m + 1)).2.buf.length)) :=
      hseg.left.left.left.left
    ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
    have hN5 : (XSt.S3 ε.i (xjTraj ε.i m)).buf.length + 5 ≤ (xjTraj ε.i (m + 1)).2.buf.length := by
      rw [hN]; simp only [xjStubN]; omega
    iapply (xo_wp_jmp hx.2.1 h0 hr.1.1 hf (by omega) (by omega)) $$ Hc
    iintro !> %g %⟨hcfg, hgpr, hrip⟩
    ihave R := xv_resP_agree (g := g) (fun k _ _ _ => by rw [hgpr]) $$ R
    iapply HS $$ %g %ls %st %⟨hpc', by omega, xo_regs_same hr hcfg hgpr, hrip, hls⟩ Ht' R
    inext; iexact HV

/-- The code after the op falls through to step `m + 1`. -/
theorem xj_KS_step (m : Nat) (hpc : (xjTraj ε.i m).1 < ε.i.fc.len)
    (hd0 : 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1)
    (n : Nat) (hn : ε.i.fc.depthAt (xjTraj ε.i (m + 1)).1 = n) :
    ⊢ xjCtx ε Φ -∗ XSS ε Φ (m + 1) -∗ ∀ (f : Regs) (ls st : List (BitVec 64)),
      ⌜XRegsOk ε f ls ∧ f .RIP = jpc ε.B (XSt.S1 ε.i (xjTraj ε.i m)).buf.length ∧
        ls.length = ε.i.fc.nlocals ∧ st.length = n⌝ -∗
      xtyOk (XSt.S1 ε.i (xjTraj ε.i m)) ls st -∗
      xjResP ε Φ (XSt.S1 ε.i (xjTraj ε.i m)).pkind (XSt.S1 ε.i (xjTraj ε.i m)).parg
        (XSt.S2 ε.i (xjTraj ε.i m)).pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  iintro #Hx #HS %f %ls %st %⟨hr, hf, hls, hst⟩ #Ht R HV
  ihave %hp := xj_ctx_facts $$ Hx
  obtain ⟨hok, hwf, -, hlen, hfc⟩ := hp
  have hd' : ¬ ε.i.fc.depthAt (xjTraj ε.i m).1 < 0 := by omega
  obtain ⟨-, -, -, -, -, -, -, -, h7, -, hs3, -⟩ := xj_step_code hok m hpc hd'
  have t1 := (xjtraj_succ_st' ε.i m hpc hd' hs3.2.1).1
  obtain ⟨-, -, -, -, -, -, -, -, f9⟩ := XSt.S3_fields ε.i (xjTraj ε.i m)
  have hS3pb := XSt.S3_pb ε.i (xjTraj ε.i m)
  have hK := xj_KS3_step (Φ := Φ) m hpc hd0 n hn
  by_cases hc : XSt.cnd ε.i (xjTraj ε.i m)
  · have hF := h7 hc
    unfold XSt.fw3 at hF
    have e1 : (XSt.S3 ε.i (xjTraj ε.i m)).buf.length =
        (XSt.S1 ε.i (xjTraj ε.i m)).buf.length + (XSt.fw3 ε.i (xjTraj ε.i m)).length := by
      rw [f9, if_pos hc, List.length_append]
    unfold XSt.fw3 at e1
    rw [e1, hS3pb, if_pos hc] at hK
    rw [t1] at hn
    ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
    obtain ⟨hin, hfit, hNl, hEe⟩ := hx
    ihave ⟨%hN8, R⟩ := xo_resP_hN hEe $$ R
    have hms := xcwf_ms hwf hn
    rw [hfc] at hms
    have hlt : ls.length + st.length ≤ ε.N := by rw [hfc] at hls; omega
    have hm : ε.i.fc.depthAt (XSt.nx ε.i (xjTraj ε.i m)) ≤ st.length := by omega
    iapply (xv_wp_flushBelow (ls := ls) (st := st) (m := ε.i.fc.depthAt (XSt.nx ε.i (xjTraj ε.i m))) hm hr hls
      hN8 hlt hF hfit hf) $$ Hc R
    iintro %g %⟨hcg, hrg, hgg⟩ R
    have hr' : XRegsOk ε g ls := xo_regs_agree hr hcg (fun r h => hgg r (by simp only [T1, R10]; omega))
    iapply hK $$ Hx HS %g %ls %st %⟨hr', hrg, hls, hst⟩ Ht R HV
  · rw [f9, if_neg hc, hS3pb, if_neg hc] at hK
    iapply hK $$ Hx HS %f %ls %st %⟨hr, hf, hls, hst⟩ Ht R HV

/-- Falling through to the next step `m + 1` from a non-virtual op (or one that keeps the pending
base). -/
theorem xj_KF_step (m : Nat) (hpc : (xjTraj ε.i m).1 < ε.i.fc.len)
    (hd0 : 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1)
    (n : Nat) (hn : ε.i.fc.depthAt (xjTraj ε.i (m + 1)).1 = n)
    (hv : (XSt.S1 ε.i (xjTraj ε.i m)).virt = true → n ≤ (XSt.S1 ε.i (xjTraj ε.i m)).pb) :
    ⊢ xjCtx ε Φ -∗ XSS ε Φ (m + 1) -∗ xjKF ε Φ (XSt.S1 ε.i (xjTraj ε.i m)) n := by
  iintro #Hx #HS
  ihave %hp := xj_ctx_facts $$ Hx
  obtain ⟨-, hwf, -⟩ := hp
  have hK := xj_KS_step (Φ := Φ) m hpc hd0 n hn
  unfold xjKF
  iintro %f %ls %st %⟨hr, hf, hls, hst⟩ #Ht R HV
  have hP : st.length ≤ (XSt.S2 ε.i (xjTraj ε.i m)).pb := by
    rw [XSt.S2_pb]
    cases e : (XSt.S1 ε.i (xjTraj ε.i m)).virt
    · have := xj_depth_le hwf (pc := (xjTraj ε.i (m + 1)).1) (by omega)
      simp only [if_true]; unfold INT_MAX; omega
    · simp only [Bool.true_eq_false, if_false]; have := hv e; omega
  ihave R := xb_resP_of_le (pk := (XSt.S1 ε.i (xjTraj ε.i m)).pkind)
    (pa := (XSt.S1 ε.i (xjTraj ε.i m)).parg) (f := f) hP $$ R
  iapply hK $$ Hx HS %f %ls %st %⟨hr, hf, hls, hst⟩ Ht R HV

/-- Falling through to the next step `m + 1` from a virtual op. -/
theorem xj_KFP_step (m : Nat) (hpc : (xjTraj ε.i m).1 < ε.i.fc.len)
    (hd0 : 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1)
    (n : Nat) (hn : ε.i.fc.depthAt (xjTraj ε.i (m + 1)).1 = n)
    (hv : (XSt.S1 ε.i (xjTraj ε.i m)).virt = true) :
    ⊢ xjCtx ε Φ -∗ XSS ε Φ (m + 1) -∗ xjKFP ε Φ (XSt.S1 ε.i (xjTraj ε.i m)) n := by
  iintro #Hx #HS
  have hK := xj_KS_step (Φ := Φ) m hpc hd0 n hn
  have e : (XSt.S2 ε.i (xjTraj ε.i m)).pb = (XSt.S1 ε.i (xjTraj ε.i m)).pb := by
    rw [XSt.S2_pb, hv]; rfl
  rw [e] at hK
  unfold xjKFP
  iintro %f %ls %st %⟨hr, hf, hls, hst⟩ #Ht R HV
  iapply hK $$ Hx HS %f %ls %st %⟨hr, hf, hls, hst⟩ Ht R HV

/-- **The specification of the body of step `m`** (after the checks of the loop facts; where a
jump to the loop head of the step's pc lands). -/
def XSH (ε : XJEnv) (Φ : Byte → IP) (m : Nat) : IP := iprop(
  □ ∀ (f : Regs) (ls st : List (BitVec 64)),
    ⌜(xjTraj ε.i m).1 < ε.i.fc.len ∧ ε.i.fc.depthAt (xjTraj ε.i m).1 = st.length ∧ XRegsOk ε f ls ∧
      f .RIP = jpc ε.B (XSt.s0 ε.i (xjTraj ε.i m)).buf.length ∧
      ls.length = ε.i.fc.nlocals⌝ -∗
    xtyOk (XSt.s0 ε.i (xjTraj ε.i m)) ls st -∗
    xjResP ε Φ (XSt.s0 ε.i (xjTraj ε.i m)).pkind (XSt.s0 ε.i (xjTraj ε.i m)).parg
      (XSt.s0 ε.i (xjTraj ε.i m)).pb f ls st -∗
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
  · first | iempintro | (ipureintro; trivial)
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
  have hd' : ¬ ε.i.fc.depthAt (xjTraj ε.i m).1 < 0 := by omega
  obtain ⟨hE, hEC, -, hcf, -, -, hPS, -, -, hS13, -, hl, -, hN0, hG⟩ := xj_step_code hok m hpc hd'
  have hle := xj_traj_buf_le ε.i (m + 1)
  have hgC : (XSt.sC ε.i (xjTraj ε.i m)).guards ≠ [] → (XSt.S3 ε.i (xjTraj ε.i m)).guards ≠ [] := by
    intro h
    obtain ⟨-, f2, -⟩ := XSt.S3_fields ε.i (xjTraj ε.i m)
    rw [f2]
    refine hPS.guards_ne ((XSt.ext_s0_sP ε.i (xjTraj ε.i m)).guards_ne ?_)
    show (xjPreBody _ _ _).guards ≠ []; rw [xjPreBody_eq]; exact h
  obtain ⟨q, hq, hcf', hqe⟩ : ∃ q, q < 2 ^ 31 ∧
      XCF ε.i q (XSt.sE ε.i (xjTraj ε.i m)) (XSt.sC ε.i (xjTraj ε.i m)) ∧
      ((XSt.S3 ε.i (xjTraj ε.i m)).guards ≠ [] → q = (XSt.S3 ε.i (xjTraj ε.i m)).buf.length + 5) := by
    by_cases hg : (XSt.S3 ε.i (xjTraj ε.i m)).guards = []
    · exact ⟨0, by omega, XCF.q_nil hcf (Classical.byContradiction fun hc => hgC hc hg),
        fun h => absurd hg h⟩
    · have := (hG hg).1; rw [xjStubN] at this
      exact ⟨_, by omega, hcf, fun _ => rfl⟩
  obtain ⟨t1, t2, t3, t4⟩ := xjPreBody_tys (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2
  obtain ⟨k1, k2, k3⟩ := XSt.s0_pk ε.i (xjTraj ε.i m)
  unfold XSH
  by_cases htg : ε.i.tgts.getD (xjTraj ε.i m).1 0 ≠ 0
  · have eC : (jexec (checkFacts (ε.i.lf.getD (xjTraj ε.i m).1 0)) ε.i
        (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2)).2 = xjPreChk (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2 := by
      unfold xjPreChk; rw [if_pos htg]
    have hpE : (XSt.sE ε.i (xjTraj ε.i m)).pb = st.length := by
      show (xjPreInsn _ _ _).pb = _; rw [xjPreInsn_pb, if_pos htg]; omega
    have W := xwp_checkFacts (E := ε.msk) (Φ := Φ) (st := st) (ε.i.lf.getD (xjTraj ε.i m).1 0) hls hr
      (hf.trans (by rw [hl])) hE (eC ▸ hcf') hq
    rw [eC] at W
    ihave Hl := xtyOk_ltV $$ Ht
    ihave R := xb_resP_res (show st.length ≤ (XSt.sE ε.i (xjTraj ε.i m)).pb by omega) $$ R
    iapply W $$ Hx Hl R
    isplit
    · iintro %hg1 %g %hgr R
      ihave D := xj_KDP_step (Φ := Φ) m hpc hd hls $$ Hx
      ihave D := xb_kdp_kd (show st.length ≤ (XSt.sP ε.i (xjTraj ε.i m)).pb by
        have := XSt.pb_s0_sP ε.i (xjTraj ε.i m); omega) $$ D
      unfold xjKD
      have hg3 := hgC hg1
      have hg2 : (XSt.S1 ε.i (xjTraj ε.i m)).guards ≠ [] := by
        obtain ⟨-, f2, -⟩ := XSt.S3_fields ε.i (xjTraj ε.i m); rw [← f2]; exact hg3
      have hq' := hqe hg3
      rw [hq'] at hgr
      iapply D $$ %hg2 %g %hgr R
    · iintro %g %⟨hgr, hgf⟩ #Hl2 R
      ihave Ht2 := xo_ty_ltV t1 t2 $$ Ht
      rw [← t3]
      ihave Ht3 := Ht2 $$ Hl2
      ihave R := xb_resP_of_le (pk := (XSt.s0 ε.i (xjTraj ε.i m)).pkind)
        (pa := (XSt.s0 ε.i (xjTraj ε.i m)).parg) (f := g)
        (show st.length ≤ (XSt.s0 ε.i (xjTraj ε.i m)).pb by omega) $$ R
      iapply HH $$ %g %ls %st %⟨hpc, hd, hgr, by rw [hgf, t4], hls⟩ Ht3 R HV
  · have eC : xjPreChk (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2 = xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2 := by
      unfold xjPreChk; rw [if_neg htg]
    rw [eC] at t3 t4
    ihave Ht2 := xo_ty_congr t1 t2 t3 $$ Ht
    rw [k1, k2, k3]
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
    have hp0 := XSt.pb_s0_tgt ε.i (xjTraj ε.i m) ht
    ihave R := xb_resP_of_le (pk := (XSt.s0 ε.i (xjTraj ε.i m)).pkind)
      (pa := (XSt.s0 ε.i (xjTraj ε.i m)).parg) (f := f)
      (show st.length ≤ (XSt.s0 ε.i (xjTraj ε.i m)).pb by omega) $$ R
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
    ihave R := xb_resP_of_le (pk := (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2).pkind)
      (pa := (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2).parg) (f := f)
      (show st.length ≤ (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2).pb by
        rw [xjPreInsn_pb, if_pos ht, hmt]; omega) $$ R
    iapply HS $$ %f %ls %st %⟨by rw [hmt]; exact htl, by rw [hmt]; exact hd, hr, hf, hls⟩ Ht R HV

end

end SafeJIT.X86.Jit
