import SafeJIT.Jit.Intf.Dispatch
import SafeJIT.Jit.Intf.Call
import SafeJIT.Jit.Intf.ArrSet
import SafeJIT.Jit.Intf.ObjRt
import SafeJIT.Jit.Intf.PropRt

set_option linter.unusedSectionVars false

/-!
# The dispatch: the code of every step of the main loop
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem clearPcMap_ty (i : JIn) (a n : Nat) (s : JS) :
    let s' := (exec (clearPcMap a n) i s).2
    s'.stype = s.stype ∧ s'.ssrc = s.ssrc ∧ s'.ltype = s.ltype := by
  induction n generalizing a s with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    simp only [clearPcMap, exec_bind, exec_setPcMap]
    exact ih (a + 1) _

/-- The type state of the next step is that after `genInsn` (the stub does not change it). -/
theorem traj_succ_ty {i : JIn} (hok : (compile i).failed = false) (m : Nat)
    (hpc : (traj i m).1 < i.fc.len) (hpc32 : (traj i m).1 < 2 ^ 31)
    (hd : ¬i.fc.depthAt (traj i m).1 < 0) :
    let S1 := (exec (genInsn (traj i m).1 (i.fc.byte (traj i m).1) (i.fc.depthAt (traj i m).1)) i
      (preInsn (traj i m).1 i (traj i m).2)).2
    (traj i (m + 1)).2.stype = S1.stype ∧ (traj i (m + 1)).2.ssrc = S1.ssrc ∧
      (traj i (m + 1)).2.ltype = S1.ltype := by
  intro S1
  have hsw := (step_code hok m hpc hpc32 hd).2.1.sw
  have hdb := depthAt_lt i.fc (traj i m).1
  simp only [traj, if_pos hpc, genStep_exec, if_neg hd]
  obtain ⟨c1, c2, c3⟩ := clearPcMap_ty i (traj i m).1.succ
    (SafeJIT.Sep.opSize (i.fc.byte (traj i m).1) + (postStub (traj i m).1 i (traj i m).2).1 - 1)
    (postStub (traj i m).1 i (traj i m).2).2
  rw [Nat.succ_eq_add_one] at c1 c2 c3
  rw [c1, c2, c3]
  show (exec (genStub _) i S1).2.stype = _ ∧ (exec (genStub _) i S1).2.ssrc = _ ∧
    (exec (genStub _) i S1).2.ltype = _
  by_cases hg : S1.guards = []
  · rw [genStub_nil _ _ _ hg]; exact ⟨rfl, rfl, rfl⟩
  · have e := (genStub_exec (traj i m).1 i S1 hg hsw.2 (by omega) (by omega) (by omega)).1
    exact ⟨(congrArg JS.stype e).trans rfl, (congrArg JS.ssrc e).trans rfl, (congrArg JS.ltype e).trans rfl⟩

/-- The compiler state after the code of the instruction of step `m`. -/
def stepS (i : JIn) (m : Nat) : JS :=
  (exec (genInsn (traj i m).1 (i.fc.byte (traj i m).1) (i.fc.depthAt (traj i m).1)) i
    (preInsn (traj i m).1 i (traj i m).2)).2

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_BinDA.Stmt]
variable [Holds SafeJIT.Jit.wp_BinDC.Stmt]
variable [Holds SafeJIT.Jit.wp_BinDF.Stmt]
variable [Holds SafeJIT.Jit.wp_BinGF.Stmt]
variable [Holds SafeJIT.Jit.wp_BinGN.Stmt]
variable [Holds SafeJIT.Jit.wp_BinIA.Stmt]
variable [Holds SafeJIT.Jit.wp_BinIC.Stmt]
variable [Holds SafeJIT.Jit.wp_BinIF.Stmt]
variable [Holds SafeJIT.Jit.wp_CALL.Stmt]
variable [Holds SafeJIT.Jit.wp_CJ.Stmt]
variable [Holds SafeJIT.Jit.wp_CONST.Stmt]
variable [Holds SafeJIT.Jit.wp_DUP.Stmt]
variable [Holds SafeJIT.Jit.wp_DUP2.Stmt]
variable [Holds SafeJIT.Jit.wp_GE.Stmt]
variable [Holds SafeJIT.Jit.wp_GET_GLOBAL.Stmt]
variable [Holds SafeJIT.Jit.wp_GET_LOCAL.Stmt]
variable [Holds SafeJIT.Jit.wp_GL.Stmt]
variable [Holds SafeJIT.Jit.wp_GP.Stmt]
variable [Holds SafeJIT.Jit.wp_JMP.Stmt]
variable [Holds SafeJIT.Jit.wp_NA.Stmt]
variable [Holds SafeJIT.Jit.wp_NO.Stmt]
variable [Holds SafeJIT.Jit.wp_NOFB.Stmt]
variable [Holds SafeJIT.Jit.wp_RETURN.Stmt]
variable [Holds SafeJIT.Jit.wp_SE.Stmt]
variable [Holds SafeJIT.Jit.wp_SET_GLOBAL.Stmt]
variable [Holds SafeJIT.Jit.wp_SET_LOCAL.Stmt]
variable [Holds SafeJIT.Jit.wp_SP.Stmt]
variable [Holds SafeJIT.Jit.wp_Un.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stub.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)}

theorem jCtx_facts {ε : JEnv} {Φ : Byte → IP} :
    jCtx ε Φ ⊢ ⌜(compile ε.i).failed = false ∧ ε.i.fc.CodeWF ∧ ε.i.fc.TgtWF ε.i.tgts⌝ := by
  iintro #Hj
  ihave %hp := jCtx_pure $$ Hj
  obtain ⟨hok, hfc, hwf, htg, htg'⟩ := hp
  ipureintro; rw [hfc, htg']; exact ⟨hok, hwf, htg⟩

omit G HG in
theorem CodeWF.pc32 {m : FnCode} (h : m.CodeWF) {pc : Nat} (hpc : pc < m.len) : pc < 2 ^ 31 := by
  have := h.2.1; omega

/-- The deopt stub of step `m`. -/
theorem KD_step (m : Nat) (hpc : (traj ε.i m).1 < ε.i.fc.len)
    (hd : ε.i.fc.depthAt (traj ε.i m).1 = st.length) (hls : ls.length = ε.i.fc.nlocals)
    (hR : ε.Reach ⟨(traj ε.i m).1, ls, st⟩) :
    ⊢ jCtx ε Φ -∗ KD ε Φ ((stepS ε.i m).buf.length + 1) (stepS ε.i m) ls st := by
  iintro #Hj
  ihave %hp := jCtx_facts $$ Hj
  obtain ⟨hok, hwf, -⟩ := hp
  have hd' : ¬ ε.i.fc.depthAt (traj ε.i m).1 < 0 := by omega
  obtain ⟨-, -, -, -, -, hG⟩ := step_code hok m hpc (CodeWF.pc32 hwf hpc) hd'
  unfold KD
  iintro %hg %x %f %⟨hr, hf⟩ R
  obtain ⟨hN, -, -, ho1, ho2, hseg⟩ := hG hg
  have hC := (Seg.cons.1 hseg).2
  rw [show (traj ε.i (m + 1)).2.buf.length - 1 = (stepS ε.i m).buf.length + 1 +
    (liCode T0 (traj ε.i m).1).length + (liCode T1 (ε.i.fc.depthAt (traj ε.i m).1)).length by
      unfold stepS; omega] at ho1 ho2 hC
  unfold stepS
  iapply (wp_stub hr hf hpc hd hls hC ho1 ho2 hR) $$ Hj R

/-- Falling through to the next step `m + 1`. -/
theorem KF_step (m : Nat) (hpc : (traj ε.i m).1 < ε.i.fc.len) (hd0 : 0 ≤ ε.i.fc.depthAt (traj ε.i m).1)
    (n : Nat) (hn : ε.i.fc.depthAt (traj ε.i (m + 1)).1 = n) {R : List (BitVec 64) → List (BitVec 64) → Prop}
    (hRR : ∀ ls' st', R ls' st' → ε.Reach ⟨(traj ε.i (m + 1)).1, ls', st'⟩) :
    ⊢ jCtx ε Φ -∗ SS ε Φ (m + 1) -∗ KF ε Φ (stepS ε.i m) n R := by
  iintro #Hj #HS
  ihave %hp := jCtx_facts $$ Hj
  obtain ⟨hok, hwf, -⟩ := hp
  have hd' : ¬ ε.i.fc.depthAt (traj ε.i m).1 < 0 := by omega
  obtain ⟨-, -, -, -, hN0, hG⟩ := step_code hok m hpc (CodeWF.pc32 hwf hpc) hd'
  obtain ⟨t1, t2, t3⟩ := traj_succ_ty hok m hpc (CodeWF.pc32 hwf hpc) hd'
  have hpc' : (traj ε.i (m + 1)).1 < ε.i.fc.len := depthAt_nonneg (by omega)
  unfold KF
  iintro %x %f %ls %st %⟨hr, hf, hls, hst, hR⟩ #Ht R HV
  ihave #Ht' : tyOk (preInsn (traj ε.i (m + 1)).1 ε.i (traj ε.i (m + 1)).2) ls st $$ []
  · by_cases htg : ε.i.tgts.getD (traj ε.i (m + 1)).1 0 ≠ 0
    · iapply (tyOk_pre_tgt htg)
    · have e : (preInsn (traj ε.i (m + 1)).1 ε.i (traj ε.i (m + 1)).2).stype = (stepS ε.i m).stype ∧
          (preInsn (traj ε.i (m + 1)).1 ε.i (traj ε.i (m + 1)).2).ssrc = (stepS ε.i m).ssrc ∧
          (preInsn (traj ε.i (m + 1)).1 ε.i (traj ε.i (m + 1)).2).ltype = (stepS ε.i m).ltype := by
        simp only [preInsn, if_neg htg]; exact ⟨t1, t2, t3⟩
      iapply (tyOk_congr e.1 e.2.1 e.2.2) $$ Ht
  unfold SS
  by_cases hg : (stepS ε.i m).guards = []
  · rw [show (stepS ε.i m).buf.length = (traj ε.i (m + 1)).2.buf.length from hN0 hg]
    iapply HS $$ %x %f %ls %st %⟨hpc', by omega, hr, hf, hls, hRR _ _ hR⟩ Ht' R HV
  · obtain ⟨hN, hl0, hl1, -, -, hseg⟩ := hG hg
    have h0 := (Seg.cons.1 hseg).1
    ihave #Hc := jCtx_code $$ Hj
    unfold stepS
    iapply (wp_encJ h0 (by rw [patchOk_encJ]; simp only [poff, decide_eq_true_eq]; omega)) $$ Hc
    iintro !>
    iapply HS $$ %x %f %ls %st %⟨hpc', by omega, hr, hf, hls, hRR _ _ hR⟩ Ht' R
    inext; iexact HV

/-- A jump target (marked by `tgts`) is the code of some step, with no type facts. -/
theorem KJ_of {t : Nat} (ht : ε.i.tgts.getD t 0 ≠ 0) {R : List (BitVec 64) → List (BitVec 64) → Prop}
    (hRR : ∀ ls st, R ls st → ε.Reach ⟨t, ls, st⟩) :
    ⊢ □ ▷ (∀ m, SS ε Φ m) -∗ ▷ KJ ε Φ t R := by
  iintro #IH !>
  unfold KJ
  iintro %x %f %ls %st %⟨hr, hf, hls, hd, hpm, hR⟩ R HV
  have htl : t < ε.i.fc.len := depthAt_nonneg (by omega)
  obtain ⟨v, hv, -, hm⟩ := loopEnd_pcMap ε.i htl
  have hgv : (loopEnd ε.i).pcMap.getD t (-1) = v := by rw [List.getD_eq_getElem?_getD, hv]; rfl
  obtain ⟨m, hmt, -, hvl⟩ := hm (hgv ▸ hpm)
  have hl : lab ε.i t = (traj ε.i m).2.buf.length := by
    show ((loopEnd ε.i).pcMap.getD t (-1)).toNat = _; rw [hgv, hvl]; simp
  rw [hl]
  rw [← hmt] at ht
  ispecialize IH $$ %m
  unfold SS
  ihave Ht := tyOk_pre_tgt (s := (traj ε.i m).2) (ls := ls) (st := st) ht
  iapply IH $$ %x %f %ls %st %⟨by rw [hmt]; exact htl, by rw [hmt]; exact hd, hr, hf, hls, by rw [hmt]; exact hRR _ _ hR⟩ Ht R HV

/-- What remains to be shown for step `m`. -/
def SGoal (ε : JEnv) (Φ : Byte → IP) (m : Nat) (x f : Nat → BitVec 64) (ls st : List (BitVec 64)) : IP := iprop(
  jCtx ε Φ -∗ □ ▷ (∀ m', SS ε Φ m') -∗
  □ (∀ (n : Nat) (R : List (BitVec 64) → List (BitVec 64) → Prop),
    ⌜ε.i.fc.depthAt (traj ε.i (m + 1)).1 = (n : Int)⌝ -∗
    ⌜∀ ls' st', R ls' st' → ε.Reach ⟨(traj ε.i (m + 1)).1, ls', st'⟩⌝ -∗
    ∀ HG1 : HeapGS, jCtx (HG := HG1) ε Φ -∗ KF (HG := HG1) ε Φ (stepS ε.i m) n R) -∗
  tyOk (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2) ls st -∗ jRes ε Φ ls st -∗ ▷ VC -∗
  WP (AExpr.run ⟨ipc ε.B (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2).buf.length, x, f⟩) {{ Φ }})

omit G HG in
theorem SPre.setup {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st) {c : Nat}
    (hop : ε.i.fc.byte (traj ε.i m).1 = c) :
    StW (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2) ∧
    CF ε.i ((exec (genInsn (traj ε.i m).1 c st.length) ε.i (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2)).2.buf.length + 1)
      (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2)
      (exec (genInsn (traj ε.i m).1 c st.length) ε.i (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2)).2 ∧
    stepS ε.i m = (exec (genInsn (traj ε.i m).1 c st.length) ε.i (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2)).2 ∧
    (traj ε.i (m + 1)).1 = (traj ε.i m).1 + opSize c +
      (exec (genInsn (traj ε.i m).1 c st.length) ε.i (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2)).1 ∧
    ε.i.fc.InstWF (traj ε.i m).1 st.length := by
  have hd' : ¬ ε.i.fc.depthAt (traj ε.i m).1 < 0 := by have := P.d; omega
  obtain ⟨hs, -, hc, -, -, -⟩ := step_code P.ok m P.pc (CodeWF.pc32 P.wf P.pc) hd'
  have hn := (traj_succ_eq ε.i m P.pc hd').2.2.2
  have hw := P.wf.2.2.2.2.2 (traj ε.i m).1 (by have := P.d; omega)
  simp only [postStub] at hn
  rw [P.d, hop] at hc hn
  rw [P.d, Int.toNat_natCast] at hw
  refine ⟨hs, hc, by unfold stepS; rw [P.d, hop], hn, hw⟩

omit G HG in
/-- The frames related by `R` to that of step `m` are reachable if the bytecode steps to them. -/
theorem SPre.reach {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    {R : List (BitVec 64) → List (BitVec 64) → Prop} {t : Nat}
    (h : ∀ ls' st', R ls' st' → Bc.Steps ε.i.fc ε.i.consts ⟨(traj ε.i m).1, ls, st⟩ ⟨t, ls', st'⟩) :
    ∀ ls' st', R ls' st' → ε.Reach ⟨t, ls', st'⟩ :=
  fun _ _ hr => P.rc.trans (h _ _ hr)

omit G HG in
theorem SPre.next {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    {R : List (BitVec 64) → List (BitVec 64) → Prop} {pc' : Nat} (he : (traj ε.i (m + 1)).1 = pc')
    (h : ∀ ls' st', R ls' st' → Bc.Steps ε.i.fc ε.i.consts ⟨(traj ε.i m).1, ls, st⟩ ⟨pc', ls', st'⟩) :
    ∀ ls' st', R ls' st' → ε.Reach ⟨(traj ε.i (m + 1)).1, ls', st'⟩ := by
  rw [he]; exact P.reach h

theorem SG_CONST {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.CONST) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, -, -, hms, -, hu, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.CONST, Op.ADD])] at en
  opsimp [hop] at hms hu hnx en
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(RConst ls st (ε.i.consts.getD (ε.i.fc.u16 ((traj ε.i m).1 + 1)) 0)) %(by rw [en]; exact hnx)
    %(P.next (pc' := (traj ε.i m).1 + 3) (by omega) (by rintro _ _ ⟨rfl, w, hw, rfl⟩; exact .single (.const hop hw))) %HG Hj
  iapply (wp_CONST P.r P.f P.ls hu (by omega) hs hc) $$ Hj K Ht R HV

omit G HG in
theorem split_last {α} (l : List α) (n : Nat) (h : n ≤ l.length) :
    ∃ a b, l = a ++ b ∧ b.length = n :=
  ⟨l.take (l.length - n), l.drop (l.length - n), by simp, by simp; omega⟩

omit G HG in
theorem split1 {α} {l : List α} (h : 1 ≤ l.length) : ∃ a v, l = a ++ [v] := by
  obtain ⟨a, b, rfl, hb⟩ := split_last l 1 h
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hb
  exact ⟨a, v, rfl⟩

omit G HG in
theorem split2 {α} {l : List α} (h : 2 ≤ l.length) : ∃ r a b, l = r ++ [a, b] := by
  obtain ⟨r, t, rfl, ht⟩ := split_last l 2 h
  match t, ht with
  | [a, b], _ => exact ⟨r, a, b, rfl⟩

omit G HG in
theorem split3 {α} {l : List α} (h : 3 ≤ l.length) : ∃ r a b c, l = r ++ [a, b, c] := by
  obtain ⟨r, t, rfl, ht⟩ := split_last l 3 h
  match t, ht with
  | [a, b, c], _ => exact ⟨r, a, b, c, rfl⟩

theorem SG_POP {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.POP) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.POP, Op.ADD])] at en
  opsimp [hop] at hp hms hnx en
  obtain ⟨st, v, rfl⟩ := split1 hp
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %st.length %(RPush ls st []) %(by rw [en, hnx]; try simp)
    %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by rintro _ _ ⟨rfl, rfl⟩; rw [List.append_nil]; exact .single (.pop hop))) %HG Hj
  iapply (wp_POP P.r P.f P.ls) $$ Hj K Ht R HV

theorem SG_DUP {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.DUP) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.DUP, Op.ADD])] at en
  opsimp [hop] at hp hms hnx en
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(RPush ls st (st.drop (st.length - 1))) %(by rw [en, hnx]; try omega)
    %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by obtain ⟨s0, v, rfl⟩ := split1 hp; rintro _ _ ⟨rfl, rfl⟩; simpa using Bc.Steps.single (Bc.Step.dup (fc := ε.i.fc) (cs := ε.i.consts) (st := s0) (v := v) hop))) %HG Hj
  iapply (wp_DUP (n := st.length - 1) P.r P.f P.ls (by omega) (by omega) hs hc) $$ Hj K Ht R HV

theorem SG_DUP2 {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.DUP2) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.DUP2, Op.ADD])] at en
  opsimp [hop] at hp hms hnx en
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 2) %(RPush ls st (st.drop (st.length - 2))) %(by rw [en, hnx]; try omega)
    %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by obtain ⟨s0, u, v, rfl⟩ := split2 hp; rintro _ _ ⟨rfl, rfl⟩; simpa using Bc.Steps.single (Bc.Step.dup2 (fc := ε.i.fc) (cs := ε.i.consts) (st := s0) (u := u) (v := v) hop))) %HG Hj
  iapply (wp_DUP2 (n := st.length - 2) P.r P.f P.ls (by omega) (by omega) hs hc) $$ Hj K Ht R HV

theorem SG_GET_LOCAL {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.GET_LOCAL) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, hu, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.GET_LOCAL, Op.ADD])] at en
  opsimp [hop] at hp hms hu hnx en
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(RPush ls st [ls.getD (ε.i.fc.u16 ((traj ε.i m).1 + 1)) 0]) %(by rw [en, hnx]; try omega)
    %(P.next (pc' := (traj ε.i m).1 + 3) (by omega) (by rintro _ _ ⟨rfl, rfl⟩; exact .single (.getLocal hop (by rw [P.ls]; exact hu)))) %HG Hj
  iapply (wp_GET_LOCAL P.r P.f P.ls (by rw [P.ls]; exact hu) (by omega) hs hc) $$ Hj K Ht R HV

theorem SG_SET_LOCAL {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.SET_LOCAL) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, hms, -, -, hu, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.SET_LOCAL, Op.ADD])] at en
  opsimp [hop] at hp hm0 hms hu hnx en
  obtain ⟨st, v, rfl⟩ := split1 hp
  simp only [List.length_append, List.length_singleton] at hm0
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %st.length %(RPush (ls.set (ε.i.fc.u16 ((traj ε.i m).1 + 1)) v) st []) %(by rw [en, hnx]; try simp)
    %(P.next (pc' := (traj ε.i m).1 + 3) (by omega) (by rintro _ _ ⟨rfl, rfl⟩; rw [List.append_nil]; exact .single (.setLocal hop (by rw [P.ls]; exact hu)))) %HG Hj
  iapply (wp_SET_LOCAL P.r P.f P.ls (by rw [P.ls]; exact hu) (by omega) hs hc) $$ Hj K Ht R HV

theorem SG_GET_GLOBAL {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.GET_GLOBAL) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, -, hu, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.GET_GLOBAL, Op.ADD])] at en
  opsimp [hop] at hp hms hu hnx en
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(RAny ls st) %(by rw [en, hnx]; try omega)
    %(P.next (pc' := (traj ε.i m).1 + 3) (by omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.getGlobal r hop))) %HG Hj
  iapply (wp_GET_GLOBAL P.r P.f P.ls hu (by omega) hs hc) $$ Hj K Ht R HV

theorem SG_SET_GLOBAL {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.SET_GLOBAL) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, hms, -, -, -, hu, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.SET_GLOBAL, Op.ADD])] at en
  opsimp [hop] at hp hm0 hms hu hnx en
  obtain ⟨st, v, rfl⟩ := split1 hp
  simp only [List.length_append, List.length_singleton] at hm0
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %st.length %(RPush ls st []) %(by rw [en, hnx]; try simp)
    %(P.next (pc' := (traj ε.i m).1 + 3) (by omega) (by rintro _ _ ⟨rfl, rfl⟩; rw [List.append_nil]; exact .single (.setGlobal hop))) %HG Hj
  iapply (wp_SET_GLOBAL P.r P.f P.ls hu (by omega) hs hc) $$ Hj K Ht R HV

omit G HG in
theorem effect_un {m : FnCode} {pc : Nat} (h1 : 27 ≤ m.byte pc) (h2 : m.byte pc ≤ 32) :
    m.effect pc = (1, 1) := by
  unfold FnCode.effect
  simp only [Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL,
    Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY,
    Op.GET_ELEM, Op.SET_ELEM]
  repeat rw [if_neg (by omega)]

omit G HG in
theorem effect_bin {m : FnCode} {pc : Nat} (h1 : 8 ≤ m.byte pc) (h2 : m.byte pc ≤ 26) :
    m.effect pc = (2, 1) := by
  unfold FnCode.effect
  simp only [Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL,
    Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY,
    Op.GET_ELEM, Op.SET_ELEM]
  repeat rw [if_neg (by omega)]
  rw [if_pos (by omega)]

omit G HG in
theorem opSize_1 {c : Nat} (h1 : 8 ≤ c) (h2 : c ≤ 32) : opSize c = 1 := by
  unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]

theorem SG_NOFB {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st) {c : Nat}
    (hop : ε.i.fc.byte (traj ε.i m).1 = c) (h : collectsFeedback c ∧ fbAt ε.i (traj ε.i m).1 = 0) :
    ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, -, -⟩ := P.setup hop
  have hD := KD_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave D := hD $$ Hj
  iapply (wp_NOFB h P.r P.f hs hc) $$ Hj D R

theorem SG_Un {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st) {c : Nat}
    (hop : ε.i.fc.byte (traj ε.i m).1 = c) (h1 : 27 ≤ c) (h2 : c ≤ 32) (hfb : fbAt ε.i (traj ε.i m).1 ≠ 0) :
    ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.ADD, Op.SNE]; omega)] at en
  have he := effect_un (m := ε.i.fc) (pc := (traj ε.i m).1) (by omega) (by omega)
  simp only [he, hop, opSize_1 (by omega : 8 ≤ c) h2] at hp hnx en
  have hnx := hnx ⟨by simp [Op.JMP]; omega, by simp [Op.RETURN]; omega⟩
  obtain ⟨st, a, rfl⟩ := split1 hp
  simp only [List.length_append, List.length_singleton] at hm0 hnx
  have hD := KD_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %(st.length + 1) %(RRes ls st (Bc.UnRes c a)) %(by rw [en, hnx]; try omega)
    %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by
      rintro _ _ ⟨rfl, r, hr, rfl⟩
      exact .single (.unop r (by rw [hop]; exact h1) (by rw [hop]; exact h2) (by rw [hop]; exact hr)))) %HG Hj
  iapply (wp_Un h1 h2 hfb hop P.r P.f P.ls hm0 hs hc) $$ Hj D K Ht R HV

theorem SG_GL {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.GET_LENGTH) (hfb : fbAt ε.i (traj ε.i m).1 ≠ 0) :
    ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.ADD, Op.SNE, Op.GET_LENGTH])] at en
  opsimp [hop] at hp hnx en
  obtain ⟨st, a, rfl⟩ := split1 hp
  simp only [List.length_append, List.length_singleton] at hm0 hnx
  have hD := KD_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %(st.length + 1) %(RAny ls st) %(by rw [en, hnx]; try omega)
    %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.getLength r hop))) %HG Hj
  iapply (wp_GL hfb P.r P.f P.ls hm0 hs hc) $$ Hj D K Ht R HV

theorem SG_GE {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.GET_ELEM) (hfb : fbAt ε.i (traj ε.i m).1 ≠ 0) :
    ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.ADD, Op.SNE, Op.GET_ELEM])] at en
  opsimp [hop] at hp hnx en
  obtain ⟨st, a, b, rfl⟩ := split2 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hm0 hnx
  have hD := KD_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %(st.length + 1) %(RAny ls st) %(by rw [en, hnx]; try omega)
    %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.getElem r hop))) %HG Hj
  iapply (wp_GE hfb P.r P.f P.ls (by omega) hs hc) $$ Hj D K Ht R HV

theorem SG_SE {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.SET_ELEM) (hfb : fbAt ε.i (traj ε.i m).1 ≠ 0) :
    ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.ADD, Op.SNE, Op.SET_ELEM])] at en
  opsimp [hop] at hp hnx en
  obtain ⟨st, a, b, v, rfl⟩ := split3 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hm0 hnx
  have hD := KD_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %(st.length + 1) %(RPush ls st [v]) %(by rw [en, hnx]; try omega)
    %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by rintro _ _ ⟨rfl, rfl⟩; exact .single (.setElem hop))) %HG Hj
  iapply (wp_SE hfb P.r P.f P.ls (by omega) hs hc) $$ Hj D K Ht R HV

theorem SG_NA {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.NEW_ARRAY) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.ADD, Op.SNE, Op.NEW_ARRAY])] at en
  opsimp [hop] at hp hms hnx en
  obtain ⟨st, es, rfl, hes⟩ := split_last st _ hp
  simp only [List.length_append, hes] at hm0 hms hnx
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(RAny ls st) %(by rw [en, hnx]; try omega)
    %(P.next (pc' := (traj ε.i m).1 + 3) (by omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.newArray r hop (by omega)))) %HG Hj
  iapply (wp_NA hes.symm P.r P.f P.ls (by omega) (by omega) hs hc) $$ Hj K Ht R HV

theorem SG_NO {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = 42) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, -, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [exec_OBJ (show 42 ≤ 42 by decide) (show 42 ≤ 44 by decide)] at en
  opsimp [hop] at hms hnx en
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(RAny ls st) %(by rw [en, hnx]; try omega)
    %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.newObject r hop))) %HG Hj
  iapply (wp_NO hop P.r P.f P.ls (by omega) hs hc) $$ Hj K Ht R HV

theorem SG_GP {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = 43) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  have hd : 0 ≤ ε.i.fc.depthAt (traj ε.i m).1 := by rw [P.d]; omega
  obtain ⟨-, hp, hnx, hms, -⟩ := gp_wf hop hw
  rw [exec_OBJ (show 42 ≤ 43 by decide) (show 43 ≤ 44 by decide)] at en
  obtain ⟨st, v, rfl⟩ := split1 hp
  simp only [List.length_append, List.length_singleton] at hms hnx
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(RAny ls st) %(by rw [en]; simpa [opSize, opArgBytes] using hnx)
    %(P.next (pc' := (traj ε.i m).1 + 3) (by simp only [opSize, opArgBytes] at en; simp at en; omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.getProp r hop))) %HG Hj
  iapply (wp_GP hop hd P.r P.f P.ls hms hs hc) $$ Hj K Ht R HV

theorem SG_SP {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = 44) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  have hd : 0 ≤ ε.i.fc.depthAt (traj ε.i m).1 := by rw [P.d]; omega
  have hms : st.length ≤ ε.i.fc.maxStack := hw.2.2.2.1
  obtain ⟨-, hp, hnx, -⟩ := sp_wf hop hw
  rw [exec_OBJ (show 42 ≤ 44 by decide) (show 44 ≤ 44 by decide)] at en
  obtain ⟨st, o, w, rfl⟩ := split2 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hms hnx
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(RAny ls st) %(by rw [en]; simpa [opSize, opArgBytes] using hnx)
    %(P.next (pc' := (traj ε.i m).1 + 3) (by simp only [opSize, opArgBytes] at en; simp at en; omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.setProp r hop))) %HG Hj
  iapply (wp_SP hop hd P.r P.f P.ls hms hs hc) $$ Hj K Ht R HV

theorem SG_CALL {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.CALL) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (by simp [isBinop, Op.ADD, Op.SNE, Op.CALL])] at en
  opsimp [hop] at hp hms hnx en
  obtain ⟨st, b, rfl, hb⟩ := split_last st _ hp
  obtain ⟨c, args, rfl⟩ : ∃ c args, b = c :: args := by
    cases b with
    | nil => simp at hb
    | cons c args => exact ⟨c, args, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hb
  simp only [List.length_append, List.length_cons, hb] at hm0 hms hnx
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(RAny ls st) %(by rw [en, hnx]; try omega)
    %(P.next (pc' := (traj ε.i m).1 + 2) (by omega) (by rintro _ _ ⟨rfl, r, rfl⟩; exact .single (.call r hop (by omega))))
  iapply (wp_CALL hb.symm P.r P.f P.ls (by omega) hs hc) $$ Hj K Ht R HV

theorem SG_JMP {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.JMP) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, -, -, -, -, -, -, -, hj, -, -⟩ := hw
  opsimp [hop] at hj
  have ht := P.tg _ (by rw [P.d]; omega) (Or.inl hop)
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave J := KJ_of ht (R := RPush ls st [])
    (P.reach (by rintro _ _ ⟨rfl, rfl⟩; rw [List.append_nil]; exact .single (.jmp hop))) $$ IH
  iapply (wp_JMP P.r P.f P.ls (by rw [hj]; try simp) hc) $$ Hj J R HV

theorem SG_CJ {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st) {c : Nat}
    (hop : ε.i.fc.byte (traj ε.i m).1 = c) (hc' : c = Op.JMP_IF_FALSE ∨ c = Op.JMP_IF_TRUE)
    (hfb : fbAt ε.i (traj ε.i m).1 ≠ 0) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, hj, hnx, -⟩ := hw
  rw [genInsn_ret0 (by rcases hc' with rfl | rfl <;> simp [isBinop, Op.ADD, Op.SNE, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE])] at en
  have ht := P.tg _ (by rw [P.d]; omega) (Or.inr (hop ▸ hc'))
  have hc0 := hc'
  rcases hc' with h | h <;> opsimp [hop, h] at hp hj hnx en <;>
  · obtain ⟨st, v, rfl⟩ := split1 hp
    simp only [List.length_append, List.length_singleton] at hm0 hnx hj
    have hD := KD_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
    unfold SGoal; rw [eS]
    iintro #Hj #IH #HK #Ht R HV
    ihave D := hD $$ Hj
    ihave K := HK $$ %st.length %(RCJ ls st v (!decide (c = Op.JMP_IF_TRUE))) %(by rw [en, hnx]; try omega)
      %(P.next (pc' := (traj ε.i m).1 + 3) (by omega)
        (by rintro _ _ ⟨rfl, rfl, ht⟩; exact .single (Bc.cj_fall hop hc0 ht))) %HG Hj
    ihave J := KJ_of ht (R := RCJ ls st v (decide (c = Op.JMP_IF_TRUE)))
      (P.reach (by rintro _ _ ⟨rfl, rfl, ht⟩; exact .single (Bc.cj_jump hop hc0 ht))) $$ IH
    iapply (wp_CJ hc0 hfb P.r P.f P.ls (by rw [hj]; try omega) (by omega) hs hc) $$ Hj D K J Ht R HV

omit G HG in
theorem preInsn_epilogue (i : JIn) (m : Nat) :
    (preInsn (traj i m).1 i (traj i m).2).epilogue = epiOff i := by
  have h := (traj_exits i m).2
  rw [startState_eq] at h
  simp only [preInsn]; split <;> simpa [faState] using h

theorem SG_RETURN {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st)
    (hop : ε.i.fc.byte (traj ε.i m).1 = Op.RETURN) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, -, -⟩ := hw
  opsimp [hop] at hp
  obtain ⟨st, v, rfl⟩ := split1 hp
  simp only [List.length_append, List.length_singleton] at hm0
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  iclear HV
  iapply (wp_RETURN P.r P.f P.ls (by omega) hs (preInsn_epilogue _ _) hc ⟨_, P.rc, hop, by simp⟩) $$ Hj R

theorem SG_BinN {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st) {c : Nat}
    (hop : ε.i.fc.byte (traj ε.i m).1 = c) (h1 : 8 ≤ c) (h2 : c ≤ 26) (hfb : fbAt ε.i (traj ε.i m).1 ≠ 0)
    (hn : ¬ binFused ε.i (traj ε.i m).1 c) : ⊢ SGoal ε Φ m x f ls st := by
  have hb : isBinop c := by simp [isBinop, Op.ADD, Op.SNE]; omega
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [genInsn_ret0 (fun h => hn h.2.2)] at en
  have he := effect_bin (m := ε.i.fc) (pc := (traj ε.i m).1) (by omega) (by omega)
  simp only [he, hop, opSize_1 (by omega : 8 ≤ c) (by omega)] at hp hnx en
  have hnx := hnx ⟨by simp [Op.JMP]; omega, by simp [Op.RETURN]; omega⟩
  obtain ⟨st, a, b, rfl⟩ := split2 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hm0 hnx
  have hD := KD_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %(st.length + 1) %(RRes ls st (Bc.BinRes c a b)) %(by rw [en, hnx]; try omega)
    %(P.next (pc' := (traj ε.i m).1 + 1) (by omega) (by
      rintro _ _ ⟨rfl, r, hr, rfl⟩
      exact .single (.binop r (by rw [hop]; exact h1) (by rw [hop]; exact h2) (by rw [hop]; exact hr)))) %HG Hj
  by_cases hI : strategy ε.i (traj ε.i m).1 = S_INT
  · cases hcp : isCompare c
    · have hlt : c < 19 := by simp [isCompare, Op.LT, Sep.Op.SNE] at hcp; omega
      ihave K := KF_res (Q := Bc.BinRes c a b) (fun r hr => ⟨fun (h : 19 ≤ c) => absurd h (by omega), hr⟩) $$ K
      iapply (wp_BinIA hb hfb hI hcp P.r P.f P.ls (by omega) hs hc) $$ Hj D K Ht R HV
    · have hge : 19 ≤ c := by simp [isCompare, Op.LT, Sep.Op.SNE] at hcp; omega
      ihave K := KF_res (P := Bc.IsBool) (Q := Bc.BinRes c a b)
        (fun r hr => ⟨fun _ => hr, fun _ _ w hw => absurd (Bc.bitOp_range hw).2 (by omega)⟩) $$ K
      iapply (wp_BinIC hb hfb hI hcp hn P.r P.f P.ls (by omega) hs hc) $$ Hj D K Ht R HV
  by_cases hD2 : strategy ε.i (traj ε.i m).1 = S_DOUBLE
  · by_cases hA : isDArith c
    · have hlt : c < 19 := by
        simp only [isDArith, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV] at hA; omega
      have hlt' : c < 13 := by
        simp only [isDArith, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV] at hA; omega
      ihave K := KF_any (P := Bc.BinRes c a b) (fun r => ⟨fun (h : 19 ≤ c) => absurd h (by omega),
        fun _ _ w hw => absurd (Bc.bitOp_range hw).1 (by omega)⟩) $$ K
      iapply (wp_BinDA hb hfb hD2 hA P.r P.f P.ls (by omega) hs hc) $$ Hj D K Ht R HV
    · have hdb : ¬ (13 ≤ c ∧ c ≤ 17) := by
        rintro ⟨h13, h17⟩
        have hd : doubleOk c = false := by
          simp only [doubleOk, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ,
            Op.NE, Op.SEQ, Sep.Op.SNE, Sep.Op.NEG, Op.INC, Sep.Op.DEC, Op.TONUM, decide_eq_false_iff_not]
          omega
        have hn : ¬ (c = Sep.Op.GET_ELEM ∨ c = Sep.Op.SET_ELEM ∨ c = Sep.Op.GET_LENGTH) := by
          simp only [Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH]; omega
        have hn' : ¬ (c = Sep.Op.JMP_IF_FALSE ∨ c = Sep.Op.JMP_IF_TRUE ∨ c = Op.NOT) := by
          simp only [Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Op.NOT]; omega
        simp only [strategy, hop, hd, if_neg hn, if_neg hn'] at hD2
        repeat' split at hD2
        all_goals simp_all [S_DOUBLE, S_INT, S_GENERIC, S_NO_FEEDBACK]
      ihave K := KF_res (P := Bc.IsBool) (Q := Bc.BinRes c a b)
        (fun r hr => ⟨fun _ => hr, fun _ _ w hw => absurd (Bc.bitOp_range hw) hdb⟩) $$ K
      iapply (wp_BinDC hb hfb hD2 hA hn P.r P.f P.ls (by omega) hs hc) $$ Hj D K Ht R HV
  iclear D
  iapply (wp_BinGN hb hfb hn hI hD2 P.r P.f P.ls (by omega) hs hc) $$ Hj K Ht R HV

theorem SG_BinF {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st) {c : Nat}
    (hop : ε.i.fc.byte (traj ε.i m).1 = c) (h1 : 8 ≤ c) (h2 : c ≤ 26) (hfb : fbAt ε.i (traj ε.i m).1 ≠ 0)
    (hu : binFused ε.i (traj ε.i m).1 c) : ⊢ SGoal ε Φ m x f ls st := by
  have hb : isBinop c := by simp [isBinop, Op.ADD, Op.SNE]; omega
  obtain ⟨hs, hc, eS, en, hw⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [exec_BinF hb hfb hu] at en
  have he := effect_bin (m := ε.i.fc) (pc := (traj ε.i m).1) (by omega) (by omega)
  simp only [he, hop, opSize_1 (by omega : 8 ≤ c) (by omega)] at hp hnx en
  have hnx := hnx ⟨by simp [Op.JMP]; omega, by simp [Op.RETURN]; omega⟩
  obtain ⟨-, hl1, hj1, -⟩ := id hu
  have hw1 := P.wf.2.2.2.2.2 ((traj ε.i m).1 + 1) (by rw [hnx]; omega)
  rw [hnx] at hw1
  obtain ⟨-, -, -, -, -, -, -, -, -, hj, hnx1, -⟩ := hw1
  have ht := P.tg ((traj ε.i m).1 + 1) (by rw [hnx]; omega) (Or.inr hj1)
  obtain ⟨st, a, b, rfl⟩ := split2 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hm0 hnx hj hnx1
  have hk : ε.i.fc.depthAt (traj ε.i (m + 1)).1 = (st.length : Int) ∧
      ε.i.fc.depthAt (ε.i.fc.u16 ((traj ε.i m).1 + 2)) = (st.length : Int) := by
    have e1 : ((↑(st.length + 2 - 2 + 1) : Int).toNat - 1) = st.length := by omega
    rcases hj1 with h | h <;> opsimp [h] at hj hnx1 en <;> rw [e1] at hj hnx1 <;>
      exact ⟨by rw [en]; exact hnx1, hj⟩
  have hpn : (traj ε.i (m + 1)).1 = (traj ε.i m).1 + 4 := by
    rcases hj1 with h | h <;> opsimp [h] at en <;> omega
  have hb1 : 19 ≤ ε.i.fc.byte (traj ε.i m).1 := by
    rw [hop]; have := hu.1; simp [isCompare, Op.LT] at this; omega
  have hb2 : ε.i.fc.byte (traj ε.i m).1 ≤ Op.SNE := by rw [hop]; exact h2
  have hD := KD_step (Φ := Φ) m P.pc P.d P.ls P.rc; rw [eS] at hD
  unfold SGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %st.length %(RPush ls st []) %hk.1
    %(P.next hpn (by rintro _ _ ⟨rfl, rfl⟩; rw [List.append_nil]; exact Bc.fused_fall hb1 hb2 hj1)) %HG Hj
  ihave J := KJ_of ht (R := RPush ls st [])
    (P.reach (by rintro _ _ ⟨rfl, rfl⟩; rw [List.append_nil]; exact Bc.fused_jump hb1 hb2 hj1)) $$ IH
  by_cases hI : strategy ε.i (traj ε.i m).1 = S_INT
  · iapply (wp_BinIF hb hfb hu hI P.r P.f P.ls (by omega) hk.2 hs hc) $$ Hj D K J Ht R HV
  by_cases hD2 : strategy ε.i (traj ε.i m).1 = S_DOUBLE
  · iapply (wp_BinDF hb hfb hu hD2 P.r P.f P.ls (by omega) hk.2 hs hc) $$ Hj D K J Ht R HV
  iclear D
  iapply (wp_BinGF hb hfb hu hI hD2 P.r P.f P.ls (by omega) hk.2 hs hc) $$ Hj K J Ht R HV

/-- The dispatch over the opcode. -/
theorem SG_all {m : Nat} {x f : Nat → BitVec 64} (P : SPre ε m x f ls st) : ⊢ SGoal ε Φ m x f ls st := by
  obtain ⟨c, hop⟩ : ∃ c, ε.i.fc.byte (traj ε.i m).1 = c := ⟨_, rfl⟩
  have hlt : c < 45 := by
    have := (P.wf.2.2.2.2.2 (traj ε.i m).1 (by rw [P.d]; omega)).1
    rw [hop] at this; exact this
  by_cases hP : 42 ≤ c
  · obtain rfl | rfl | rfl : c = 42 ∨ c = 43 ∨ c = 44 := by omega
    · exact SG_NO P hop
    · exact SG_GP P hop
    · exact SG_SP P hop
  have hlt : c < 42 := by omega
  by_cases hB : 8 ≤ c ∧ c ≤ 26
  · by_cases h0 : fbAt ε.i (traj ε.i m).1 = 0
    · exact SG_NOFB P hop ⟨by simp [collectsFeedback, isBinop, Op.ADD, Op.SNE]; omega, h0⟩
    by_cases hu : binFused ε.i (traj ε.i m).1 c
    · exact SG_BinF P hop hB.1 hB.2 h0 hu
    · exact SG_BinN P hop hB.1 hB.2 h0 hu
  by_cases hU : 27 ≤ c ∧ c ≤ 32
  · by_cases h0 : fbAt ε.i (traj ε.i m).1 = 0
    · exact SG_NOFB P hop ⟨by simp [collectsFeedback, Op.NEG, Op.DEC]; omega, h0⟩
    · exact SG_Un P hop hU.1 hU.2 h0
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 33 ∨ c = 34 ∨ c = 35 ∨
    c = 36 ∨ c = 37 ∨ c = 38 ∨ c = 39 ∨ c = 40 ∨ c = 41 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact SG_CONST P hop
  · exact SG_POP P hop
  · exact SG_DUP P hop
  · exact SG_DUP2 P hop
  · exact SG_GET_LOCAL P hop
  · exact SG_SET_LOCAL P hop
  · exact SG_GET_GLOBAL P hop
  · exact SG_SET_GLOBAL P hop
  · exact SG_JMP P hop
  all_goals first
    | exact SG_CALL P hop
    | exact SG_RETURN P hop
    | exact SG_NA P hop
    | skip
  all_goals by_cases h0 : fbAt ε.i (traj ε.i m).1 = 0
  all_goals first
    | exact SG_NOFB P hop ⟨by decide, h0⟩
    | exact SG_CJ P hop (by decide) h0
    | exact SG_GE P hop h0
    | exact SG_SE P hop h0
    | exact SG_GL P hop h0

theorem HK_of {m : Nat} (hpc : (traj ε.i m).1 < ε.i.fc.len) (hd0 : 0 ≤ ε.i.fc.depthAt (traj ε.i m).1) :
    ⊢ □ (∀ HG1 : HeapGS, jCtx (HG := HG1) ε Φ -∗ SS (HG := HG1) ε Φ (m + 1)) -∗
      □ (∀ (n : Nat) (R : List (BitVec 64) → List (BitVec 64) → Prop),
        ⌜ε.i.fc.depthAt (traj ε.i (m + 1)).1 = (n : Int)⌝ -∗
        ⌜∀ ls' st', R ls' st' → ε.Reach ⟨(traj ε.i (m + 1)).1, ls', st'⟩⌝ -∗
        ∀ HG1 : HeapGS, jCtx (HG := HG1) ε Φ -∗ KF (HG := HG1) ε Φ (stepS ε.i m) n R) := by
  iintro #HS !> %n %R %hn %hRR %HG1 #Hj1
  ihave #HS1 := HS $$ %HG1 Hj1
  iapply (KF_step (HG := HG1) m hpc hd0 n hn hRR) $$ Hj1 HS1

/-- One step of the main loop, given the next in any heap epoch. -/
theorem SS_step (m : Nat) : ⊢ jCtx ε Φ -∗ □ ▷ (∀ m', SS ε Φ m') -∗
    □ (∀ HG1 : HeapGS, jCtx (HG := HG1) ε Φ -∗ SS (HG := HG1) ε Φ (m + 1)) -∗ SS ε Φ m := by
  iintro #Hj #IH #HS
  ihave %⟨hok, hwf, htg⟩ := jCtx_facts $$ Hj
  by_cases hp : (traj ε.i m).1 < ε.i.fc.len ∧ 0 ≤ ε.i.fc.depthAt (traj ε.i m).1
  rotate_left
  · unfold SS
    iintro !> %x %f %ls %st %⟨hpc, hd, -⟩
    exact absurd ⟨hpc, by omega⟩ hp
  ihave #HK := HK_of (Φ := Φ) hp.1 hp.2 $$ HS
  unfold SS
  iintro !> %x %f %ls %st %⟨hpc, hd, hr, hf, hls, hrc⟩ #Ht R HV
  have P : SPre ε m x f ls st := ⟨hpc, hd, hr, hf, hrc, hls, hok, hwf, htg⟩
  have hd' : ¬ ε.i.fc.depthAt (traj ε.i m).1 < 0 := by omega
  have hbl := (step_code hok m hpc (CodeWF.pc32 hwf hpc) hd').2.2.2.1
  rw [← hbl]
  have hG := SG_all (Φ := Φ) P
  unfold SGoal SS at hG
  iapply hG $$ Hj IH HK Ht R HV

omit HG in
theorem SS_ind (k : Nat) : ∀ m, ε.i.fc.len - (traj ε.i m).1 ≤ k → ∀ HG0 : HeapGS,
    ⊢ jCtx (HG := HG0) ε Φ -∗ □ ▷ (∀ (HG1 : HeapGS) m', jCtx (HG := HG1) ε Φ -∗ SS (HG := HG1) ε Φ m') -∗
      SS (HG := HG0) ε Φ m := by
  induction k with
  | zero =>
    intro m hk HG0
    iintro #Hj #IH
    unfold SS
    iintro !> %x %f %ls %st %⟨hpc, -⟩
    exact absurd hpc (by omega)
  | succ k ih =>
    intro m hk HG0
    by_cases hp : (traj ε.i m).1 < ε.i.fc.len ∧ 0 ≤ ε.i.fc.depthAt (traj ε.i m).1
    · have hn := (traj_succ_eq ε.i m hp.1 (by omega)).2.2.2
      have : 1 ≤ opSize (ε.i.fc.byte (traj ε.i m).1) := by unfold opSize; omega
      iintro #Hj #IH
      ihave #HS : □ (∀ HG1 : HeapGS, jCtx (HG := HG1) ε Φ -∗ SS (HG := HG1) ε Φ (m + 1)) $$ []
      · iintro !> %HG1 #Hj1
        iapply (ih (m + 1) (by omega) HG1) $$ Hj1 IH
      ihave #IH0 : ▷ (∀ m', SS (HG := HG0) ε Φ m') $$ []
      · inext; iintro %m'; iapply IH $$ %HG0 %m' Hj
      iapply (SS_step (HG := HG0) m) $$ Hj IH0 HS
    · iintro #Hj #IH
      unfold SS
      iintro !> %x %f %ls %st %⟨hpc, hd, -⟩
      exact absurd ⟨hpc, by omega⟩ hp

omit HG in
/-- **Every step of the main loop meets its specification**, in every heap epoch. -/
theorem SS_allG : ⊢ ∀ (HG1 : HeapGS) m, jCtx (HG := HG1) ε Φ -∗ SS (HG := HG1) ε Φ m := by
  iloeb as IH
  iintro %HG1 %m #Hj
  iapply (SS_ind _ m (Nat.le_refl _) HG1) $$ Hj IH

spec_holds SS_all := by
  iintro #Hj %m
  iapply (SS_allG (ε := ε) (Φ := Φ)) $$ %HG %m Hj

end
end SafeJIT.Jit
