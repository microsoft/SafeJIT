import SafeJITX86.Jit.XPcMap
import SafeJITX86.Jit.XBinSeq

/-!
# The code of a step of the x86 main loop

As on RV64 (`SafeJIT.Jit.Cd`, `step_code`): the code of a reachable step is the code of
`genInsn` (with its guards patched to the deopt stub, `XCF`) followed, if there are guards, by
the stub (`jmp over; stub: mov eax, pc; mov ecx, depth; jmp deopt_exit; over:`).
-/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- `patchTo a v`'s update of the code. -/
def xjSet4 (l : List (BitVec 8)) (a : Nat) (v : BitVec 32) : List (BitVec 8) :=
  (((l.set a (v.extractLsb' 0 8)).set (a + 1) (v.extractLsb' 8 8)).set (a + 2)
    (v.extractLsb' 16 8)).set (a + 3) (v.extractLsb' 24 8)

theorem xjexec_patchTo (a t : Nat) (i : JIn) (s : JS) :
    jexec (patchTo a t) i s = ((), { s with buf := xjSet4 s.buf a (relTo a t) }) := rfl

@[simp] theorem xjSet4_length (l : List (BitVec 8)) (a : Nat) (v : BitVec 32) :
    (xjSet4 l a v).length = l.length := by simp [xjSet4]

theorem xjSet4_getD (l : List (BitVec 8)) (a k : Nat) (v : BitVec 32) (ha : a + 4 ≤ l.length) :
    (xjSet4 l a v).getD k 0 = if xjIn32 a k then (le32 v).getD (k - a) 0 else l.getD k 0 :=
  xb_set4_getD l a k v ha

theorem xjSet4_mid (A C : List (BitVec 8)) (e : BitVec 8) (v : BitVec 32) :
    xjSet4 (A ++ (e :: [0, 0, 0, 0] ++ C)) (A.length + 1) v = A ++ (e :: le32 v ++ C) := by
  simp only [xjSet4, Nat.add_assoc, Nat.reduceAdd, xb_set_app]; simp [le32]

theorem xjSet4_app (b c : List (BitVec 8)) (a : Nat) (v : BitVec 32) (ha : a + 4 ≤ b.length) :
    xjSet4 (b ++ c) a v = xjSet4 b a v ++ c := by
  simp only [xjSet4]
  rw [List.set_append_left _ _ (by omega), List.set_append_left _ _ (by simp; omega),
    List.set_append_left _ _ (by simp; omega), List.set_append_left _ _ (by simp; omega)]

/-- The code after `patchAll gs` (to `M`). -/
def xjPatchAllB (b : List (BitVec 8)) (M : Nat) : List Nat → List (BitVec 8)
  | [] => b
  | g :: gs => xjPatchAllB (xjSet4 b g (relTo g M)) M gs

@[simp] theorem xjPatchAllB_length (b : List (BitVec 8)) (M : Nat) (gs : List Nat) :
    (xjPatchAllB b M gs).length = b.length := by
  induction gs generalizing b with
  | nil => rfl
  | cons g gs ih => simp [xjPatchAllB, ih]

theorem xjexec_patchAll (gs : List Nat) (i : JIn) (s : JS) :
    jexec (patchAll gs) i s = ((), { s with buf := xjPatchAllB s.buf s.buf.length gs }) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [patchAll, patchHere, jexec_bind, jexec_bind, xjexec_len]
    dsimp only
    rw [xjexec_patchTo]; dsimp only
    rw [ih]; simp [xjPatchAllB]

theorem xjPatchAllB_app (b c : List (BitVec 8)) (M : Nat) (gs : List Nat)
    (hb : ∀ g ∈ gs, g + 4 ≤ b.length) : xjPatchAllB (b ++ c) M gs = xjPatchAllB b M gs ++ c := by
  induction gs generalizing b with
  | nil => rfl
  | cons g gs ih =>
    simp only [xjPatchAllB]
    rw [xjSet4_app _ _ _ _ (hb g (by simp)), ih _ (fun g' hg => by simpa using hb g' (by simp [hg]))]

theorem xjPatchAllB_getD (b : List (BitVec 8)) (M : Nat) (gs : List Nat)
    (hw : gs.Pairwise (· + 4 ≤ ·)) (hb : ∀ g ∈ gs, g + 4 ≤ b.length) (k : Nat) :
    ((∀ g ∈ gs, ¬ xjIn32 g k) → (xjPatchAllB b M gs).getD k 0 = b.getD k 0) ∧
    (∀ g ∈ gs, xjIn32 g k → (xjPatchAllB b M gs).getD k 0 = (le32 (relTo g M)).getD (k - g) 0) := by
  induction gs generalizing b with
  | nil => exact ⟨fun _ => rfl, fun g h => by simp at h⟩
  | cons g gs ih =>
    rw [List.pairwise_cons] at hw
    have hb' : ∀ g' ∈ gs, g' + 4 ≤ (xjSet4 b g (relTo g M)).length :=
      fun g' hg => by simpa using hb g' (by simp [hg])
    have hg4 := hb g (by simp)
    obtain ⟨i1, i2⟩ := ih _ hw.2 hb'
    refine ⟨fun hn => ?_, fun g' hg' hk => ?_⟩
    · simp only [xjPatchAllB]
      rw [i1 (fun g' hg => hn g' (by simp [hg])), xjSet4_getD _ _ _ _ hg4,
        if_neg (hn g (by simp))]
    · simp only [xjPatchAllB]
      rcases List.mem_cons.1 hg' with rfl | hg'
      · rw [i1 (fun g'' hg h => by have := hw.1 g'' hg; omega), xjSet4_getD _ _ _ _ hg4, if_pos hk]
      · exact i2 g' hg' hk

/-- The deopt stub of the instruction at `pc` (of depth `d`), at `L`, ending at `N`. -/
def xjStubB (pc : Nat) (d : Int) (L N de : Nat) : List (BitVec 8) :=
  0xe9 :: le32 (relTo (L + 1) N) ++ xjLiB RAX pc ++ xjLiB RCX d ++ 0xe9 :: le32 (relTo (N - 4) de)

/-- The length of the stub's code. -/
abbrev xjStubN (pc : Nat) (d : Int) (L : Nat) : Nat :=
  L + 5 + (xjLiB RAX pc).length + (xjLiB RCX d).length + 5

/-- The state `s` with the code `b` (opaque, to keep the terms small). -/
def xjSB (s : JS) (b : List (BitVec 8)) : JS := { s with buf := b }

@[simp] theorem xjSB_buf (s : JS) (b) : (xjSB s b).buf = b := rfl
@[simp] theorem xjSB_guards (s : JS) (b) : (xjSB s b).guards = s.guards := rfl
@[simp] theorem xjSB_deoptExit (s : JS) (b) : (xjSB s b).deoptExit = s.deoptExit := rfl

private theorem xjsb_jumpFwd (i : JIn) (S : JS) (b) :
    jexec jumpFwd i (xjSB S b) = (b.length + 1, xjSB S (b ++ [0xe9, 0, 0, 0, 0])) := jexec_jumpFwd i _
private theorem xjsb_patchAll (gs : List Nat) (i : JIn) (S : JS) (b) :
    jexec (patchAll gs) i (xjSB S b) = ((), xjSB S (xjPatchAllB b b.length gs)) := xjexec_patchAll gs i _
private theorem xjsb_LI (d : Nat) (v : Int) (i : JIn) (S : JS) (b) :
    jexec (LI d v) i (xjSB S b) = ((), xjSB S (b ++ xjLiB d v)) := xjexec_LI d v i _
private theorem xjsb_patchTo (a t : Nat) (i : JIn) (S : JS) (b) :
    jexec (patchTo a t) i (xjSB S b) = ((), xjSB S (xjSet4 b a (relTo a t))) := rfl
private theorem xjsb_len (i : JIn) (S : JS) (b) :
    jexec len i (xjSB S b) = (b.length, xjSB S b) := rfl

private theorem xjexec_genStub' (pc : Nat) (i : JIn) (S : JS) (b : List (BitVec 8)) (hg : S.guards ≠ [])
    (hb : ∀ g ∈ S.guards, g + 4 ≤ b.length) :
    (jexec (genStub pc) i (xjSB S b)).2 = xjSB S (xjPatchAllB b (b.length + 5) S.guards ++
      xjStubB pc (i.fc.depthAt pc) b.length (xjStubN pc (i.fc.depthAt pc) b.length) S.deoptExit) := by
  have hg' : S.guards.length ≠ 0 := by simpa using hg
  rw [genStub, jexec_bind, jexec_get]; dsimp only
  rw [xjSB_guards, if_pos hg', jexec_bind, xjsb_jumpFwd]; dsimp only
  rw [jexec_bind, jexec_get]; dsimp only
  rw [xjSB_guards, xj_seqv (xjsb_patchAll _ _ _ _), xj_seqv (xjsb_LI _ _ _ _ _), jexec_bind, jexec_read]
  dsimp only
  rw [xj_seqv (xjsb_LI _ _ _ _ _), jexec_bind, jexec_get]; dsimp only
  rw [xjSB_deoptExit]
  unfold jumpBack
  rw [jexec_bind, jexec_bind jumpFwd, xjsb_jumpFwd]; dsimp only
  rw [xjsb_patchTo]; dsimp only
  unfold patchHere
  rw [jexec_bind len, xjsb_len]; dsimp only
  rw [xjsb_patchTo]
  dsimp only
  congr 1
  rw [xjPatchAllB_app _ _ _ _ hb]
  simp only [List.length_append, xjPatchAllB_length, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.zero_add]
  simp only [xjStubB, xjStubN]
  have hPl := xjPatchAllB_length b (b.length + 5) S.guards
  generalize xjPatchAllB b (b.length + 5) S.guards = P at hPl ⊢
  generalize xjLiB RAX pc = l0
  generalize xjLiB RCX (i.fc.depthAt pc) = l1
  rw [show P ++ [233, 0, 0, 0, 0] ++ l0 ++ l1 ++ [233, 0, 0, 0, 0] =
      (P ++ [233, 0, 0, 0, 0] ++ l0 ++ l1) ++ (233 :: [0, 0, 0, 0] ++ []) by simp,
    show b.length + 5 + l0.length + l1.length + 1 = (P ++ [233, 0, 0, 0, 0] ++ l0 ++ l1).length + 1 by
      simp; omega, xjSet4_mid]
  rw [show (P ++ ([233, 0, 0, 0, 0] : List (BitVec 8)) ++ l0 ++ l1).length + 1 = b.length + 5 + l0.length + l1.length + 1 by
    simp; omega]
  rw [show b.length + 5 + l0.length + l1.length + 5 - 4 = b.length + 5 + l0.length + l1.length + 1 by omega]
  generalize relTo (b.length + 5 + l0.length + l1.length + 1) S.deoptExit = v1
  rw [show P ++ [233, 0, 0, 0, 0] ++ l0 ++ l1 ++ (233 :: le32 v1 ++ []) =
      P ++ (233 :: [0, 0, 0, 0] ++ (l0 ++ l1 ++ 233 :: le32 v1)) by simp,
    show b.length + 1 = P.length + 1 by omega, xjSet4_mid]
  have hN : (P ++ (([233, 0, 0, 0, 0] : List (BitVec 8)) ++ (l0 ++ l1 ++ 233 :: le32 v1))).length =
      b.length + 5 + l0.length + l1.length + 5 := by
    simp [le32]; omega
  rw [hN]
  simp only [List.append_assoc, List.cons_append]

theorem xjexec_genStub (pc : Nat) (i : JIn) (S : JS) (hg : S.guards ≠ [])
    (hb : ∀ g ∈ S.guards, g + 4 ≤ S.buf.length) :
    (jexec (genStub pc) i S).2 = xjSB S (xjPatchAllB S.buf (S.buf.length + 5) S.guards ++
      xjStubB pc (i.fc.depthAt pc) S.buf.length (xjStubN pc (i.fc.depthAt pc) S.buf.length) S.deoptExit) :=
  xjexec_genStub' pc i S S.buf hg hb

theorem xjexec_genStub_nil (pc : Nat) (i : JIn) (S : JS) (hg : S.guards = []) :
    (jexec (genStub pc) i S).2 = S := by
  rw [genStub, jexec_bind, jexec_get]; dsimp only
  rw [if_neg (by simp [hg])]; rfl

theorem xjtraj_deopt (i : JIn) (m : Nat) : (xjTraj i m).2.deoptExit = (xjStart i).deoptExit := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xjTraj]; split
    · exact (xj_genStep_pfx _ i _ (xjtraj_ok i m)).2.2.2.1.trans ih
    · exact ih

/-- The step of the main loop at a reachable instruction. -/
theorem xjtraj_succ_eq (i : JIn) (m : Nat) (hpc : (xjTraj i m).1 < i.fc.len)
    (hd : ¬i.fc.depthAt (xjTraj i m).1 < 0) :
    (xjTraj i (m + 1)).2.buf = (xjPostStub (xjTraj i m).1 i (xjTraj i m).2).2.buf ∧
    (xjTraj i (m + 1)).2.fix = (xjPostStub (xjTraj i m).1 i (xjTraj i m).2).2.fix ∧
    (xjTraj i (m + 1)).2.failed = (xjPostStub (xjTraj i m).1 i (xjTraj i m).2).2.failed ∧
    (xjTraj i (m + 1)).1 = (xjTraj i m).1 + opSize (i.fc.byte (xjTraj i m).1) +
      (xjPostStub (xjTraj i m).1 i (xjTraj i m).2).1 := by
  obtain ⟨⟨P, hP⟩, -⟩ := xjexec_clearPcMap i ((xjTraj i m).1 + 1)
    (opSize (i.fc.byte (xjTraj i m).1) + (xjPostStub (xjTraj i m).1 i (xjTraj i m).2).1 - 1)
    (xjPostStub (xjTraj i m).1 i (xjTraj i m).2).2
  simp only [xjTraj, if_pos hpc, xjexec_genStep, if_neg hd]
  rw [hP]
  exact ⟨rfl, rfl, rfl, (Nat.add_assoc _ _ _).symm⟩

/-- The snapshot of `s` for the states that extend it within a step. -/
def xjSnapE (s : JS) : XSnap :=
  ⟨s.buf, [], s.pcMap.length, s.deoptExit, s.epilogue, s.fix, s.failed, s.guards⟩

theorem XPre.xext {s s' : JS} (h : XPre (xjSnapE s) s') : XExt s s' := by
  obtain ⟨⟨hb, -, -, -, -, hf, hc, hfl⟩, hg, hgd, hgw⟩ := h
  obtain ⟨bs, ebs⟩ := hb
  obtain ⟨fs, efs⟩ := hf
  obtain ⟨gs, egs⟩ := hg
  simp only [xjSnapE] at ebs efs egs hc hgd hfl
  refine ⟨⟨bs, ebs.symm⟩, ⟨fs, efs.symm, fun f hm => ?_⟩, ⟨gs, egs.symm, fun g hm => ?_⟩, fun h => ?_⟩
  · refine ⟨hc.2.2 f (by rw [← efs, List.drop_left]; exact hm), hc.1 f (by rw [← efs]; simp [hm])⟩
  · exact ⟨hgd g (by rw [← egs, List.drop_left]; exact hm), hgw.1 g (by rw [← egs]; simp [hm])⟩
  · cases e : s.failed
    · rfl
    · have := hfl e; rw [h] at this; cases this

theorem xj_pre_snapE {s : JS} (hw : XFixOK s) (hg : s.guards = []) : XPre (xjSnapE s) s :=
  ⟨⟨List.prefix_refl _, List.nil_prefix, rfl, rfl, rfl, List.prefix_refl _,
    ⟨hw.1, hw.2.1, by simp [xjSnapE]⟩, id⟩, by simp [xjSnapE, hg], by simp [hg],
    by simp [hg, XGuardW]⟩

/-- **The code of a step** at a reachable instruction: the code of `genInsn` (by `XCF`, with its
guards patched to the stub at `S1.buf.length + 5`) and, if there are guards, the jump over the
deopt stub and the stub. `N` is where the next step's code starts. -/
theorem xj_step_code {i : JIn} (hok : (compile i).failed = false) (m : Nat)
    (hpc : (xjTraj i m).1 < i.fc.len) (hd : ¬i.fc.depthAt (xjTraj i m).1 < 0) :
    let pc := (xjTraj i m).1
    let s0 := xjPreInsn pc i (xjTraj i m).2
    let S1 := (jexec (genInsn pc (i.fc.byte pc) (i.fc.depthAt pc)) i s0).2
    let N := (xjTraj i (m + 1)).2.buf.length
    XStB s0 ∧ XExt s0 S1 ∧ XCF i (S1.buf.length + 5) s0 S1 ∧
    s0.buf.length = (xjTraj i m).2.buf.length ∧ S1.deoptExit = (xjStart i).deoptExit ∧
    (S1.guards = [] → S1.buf.length = N) ∧
    (S1.guards ≠ [] → N = xjStubN pc (i.fc.depthAt pc) S1.buf.length ∧
      JSeg (compile i).buf S1.buf.length
        (xjStubB pc (i.fc.depthAt pc) S1.buf.length N (xjStart i).deoptExit)) := by
  intro pc s0 S1 N
  obtain ⟨hf0, hb0, -, hg0, -, hde0, -⟩ := xjPreInsn_facts pc i (xjTraj i m).2
  have hw := xjtraj_ok i m
  have hw0 : XFixOK s0 := by unfold XFixOK; rw [hf0, hb0]; exact hw
  have hP1 : XPre (xjSnapE s0) S1 :=
    xj_triple_jexec (xgenInsn_spec pc _ _ _ (by simp [xjSnapE])) i s0 (xj_pre_snapE hw0 hg0)
  have he : XExt s0 S1 := hP1.xext
  have hs0 : XStB s0 := ⟨hw0.1, by simp [s0, hg0]⟩
  have hS1 : XStB S1 := he.stB hs0
  have hde : S1.deoptExit = (xjStart i).deoptExit :=
    hP1.1.2.2.2.1.trans (hde0.trans (xjtraj_deopt i m))
  obtain ⟨tb, tf, tfl, -⟩ := xjtraj_succ_eq i m hpc hd
  have hfl := xj_traj_failed i hok (m + 1)
  have hcl := xj_traj_buf_le i (m + 1)
  have hfin := xj_final_code i hok (m + 1)
  by_cases hg : S1.guards = []
  · have e2 : (xjPostStub pc i (xjTraj i m).2).2 = S1 := xjexec_genStub_nil pc i S1 hg
    rw [e2] at tb tf tfl
    refine ⟨hs0, he, ⟨by rw [← tfl]; exact hfl, fun k hk1 hk2 => ?_⟩, by rw [hb0], hde,
      fun _ => by simp only [N, tb], fun h => absurd hg h⟩
    have hk3 : k < (xjTraj i (m + 1)).2.buf.length := by rw [tb]; exact hk2
    obtain ⟨c1, c2⟩ := hfin k hk3
    rw [tf] at c1 c2; rw [tb] at c2
    exact ⟨Nat.lt_of_lt_of_le hk3 hcl, c1, fun _ g h => by rw [hg] at h; simp at h,
      fun h _ => c2 h⟩
  · have e2 := xjexec_genStub pc i S1 hg hS1.2
    change (xjPostStub pc i (xjTraj i m).2).2 = _ at e2
    rw [e2] at tb tf tfl
    simp only [xjSB_buf] at tb
    change (xjTraj i (m + 1)).2.fix = S1.fix at tf
    change (xjTraj i (m + 1)).2.failed = S1.failed at tfl
    rw [hde] at tb
    have hgw := hP1.2.2.2
    have p1 := fun k => (xjPatchAllB_getD S1.buf (S1.buf.length + 5) S1.guards hgw.2 hS1.2 k).1
    have p2 := fun k => (xjPatchAllB_getD S1.buf (S1.buf.length + 5) S1.guards hgw.2 hS1.2 k).2
    have hlen : (xjStubB pc (i.fc.depthAt pc) S1.buf.length (xjStubN pc (i.fc.depthAt pc) S1.buf.length)
        (xjStart i).deoptExit).length = xjStubN pc (i.fc.depthAt pc) S1.buf.length - S1.buf.length := by
      simp [xjStubB, xjStubN, le32]; omega
    have hN : N = xjStubN pc (i.fc.depthAt pc) S1.buf.length := by
      simp only [N, tb, List.length_append, xjPatchAllB_length, hlen]
      simp only [xjStubN]; omega
    refine ⟨hs0, he, ⟨by rw [← tfl]; exact hfl, fun k hk1 hk2 => ?_⟩, by rw [hb0], hde,
      fun h => absurd h hg, fun _ => ⟨hN, ?_⟩⟩
    · have hk3 : k < (xjTraj i (m + 1)).2.buf.length := by
        have : S1.buf.length ≤ N := by rw [hN]; simp only [xjStubN]; omega
        exact Nat.lt_of_lt_of_le hk2 this
      obtain ⟨c1, c2⟩ := hfin k hk3
      rw [tf] at c1 c2
      have hgk : (xjTraj i (m + 1)).2.buf.getD k 0 =
          (xjPatchAllB S1.buf (S1.buf.length + 5) S1.guards).getD k 0 := by
        rw [tb, xb_getD_app_l (by simpa using hk2)]
      refine ⟨Nat.lt_of_lt_of_le hk3 hcl, c1, fun hn g hm hin => ?_, fun hn hn' => ?_⟩
      · rw [c2 hn, hgk, (p2 k) g hm hin]
      · rw [c2 hn, hgk, (p1 k) (fun g hm => hn' g hm)]
    · rw [hN]
      have hNc : N ≤ (compile i).buf.length := hcl
      rw [hN] at hNc
      refine xb_jseg_of_getD (by rw [hlen]; simp only [xjStubN] at hNc ⊢; omega) fun k hk => ?_
      have hk3 : S1.buf.length + k < (xjTraj i (m + 1)).2.buf.length := by
        rw [tb]; simp only [List.length_append, xjPatchAllB_length]; omega
      have c2 := (hfin _ hk3).2 (fun a t hm hin => by
        rw [tf] at hm; have := hS1.1 _ hm; simp at this; omega)
      rw [c2, tb, xb_getD_app_r (by simp)]
      simp

end SafeJIT.X86.Jit
