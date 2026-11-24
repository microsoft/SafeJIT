import SafeJIT.X86.Jit.XHeads
import SafeJIT.X86.Jit.XBinSeq
import SafeJIT.X86.Jit.XFlushB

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

/-- The deopt stub of the instruction at `pc` (of depth `d`), at `L`, ending at `N`, with the
materialization `sb` of the pending slots. -/
def xjStubB (pc : Nat) (d : Int) (L N de : Nat) (sb : List (BitVec 8)) : List (BitVec 8) :=
  0xe9 :: le32 (relTo (L + 1) N) ++ sb ++ xjLiB RAX pc ++ xjLiB RCX d ++ 0xe9 :: le32 (relTo (N - 4) de)

/-- The length of the stub's code. -/
abbrev xjStubN (pc : Nat) (d : Int) (L : Nat) (sb : List (BitVec 8)) : Nat :=
  L + 5 + sb.length + (xjLiB RAX pc).length + (xjLiB RCX d).length + 5

/-- The stub's materialization of the pending slots (from the snapshot of `S`). -/
abbrev xjStubSB (i : JIn) (pc : Nat) (S : JS) : List (BitVec 8) :=
  xjStubMB i.fc.nlocals S.spb S.spk S.spa S.spb (min (i.fc.depthAt pc - S.spb).toNat NPOOL)

/-- The state `s` with the code `b` (opaque, to keep the terms small). -/
def xjSB (s : JS) (b : List (BitVec 8)) : JS := { s with buf := b }

@[simp] theorem xjSB_buf (s : JS) (b) : (xjSB s b).buf = b := rfl
@[simp] theorem xjSB_guards (s : JS) (b) : (xjSB s b).guards = s.guards := rfl
@[simp] theorem xjSB_deoptExit (s : JS) (b) : (xjSB s b).deoptExit = s.deoptExit := rfl
@[simp] theorem xjSB_spb (s : JS) (b) : (xjSB s b).spb = s.spb := rfl
@[simp] theorem xjSB_spk (s : JS) (b) : (xjSB s b).spk = s.spk := rfl
@[simp] theorem xjSB_spa (s : JS) (b) : (xjSB s b).spa = s.spa := rfl

private theorem xjsb_jumpFwd (i : JIn) (S : JS) (b) :
    jexec jumpFwd i (xjSB S b) = (b.length + 1, xjSB S (b ++ [0xe9, 0, 0, 0, 0])) := jexec_jumpFwd i _
private theorem xjsb_patchAll (gs : List Nat) (i : JIn) (S : JS) (b) :
    jexec (patchAll gs) i (xjSB S b) = ((), xjSB S (xjPatchAllB b b.length gs)) := xjexec_patchAll gs i _
private theorem xjsb_LI (d : Nat) (v : Int) (i : JIn) (S : JS) (b) :
    jexec (LI d v) i (xjSB S b) = ((), xjSB S (b ++ xjLiB d v)) := xjexec_LI d v i _
private theorem xjsb_patchTo (a t : Nat) (i : JIn) (S : JS) (b) :
    jexec (patchTo a t) i (xjSB S b) = ((), xjSB S (xjSet4 b a (relTo a t))) := rfl
private theorem xjsb_stubN (k c : Nat) (i : JIn) (S : JS) (b) :
    jexec (stubN k c) i (xjSB S b) = ((), xjSB S (b ++ xjStubMB i.fc.nlocals S.spb S.spk S.spa k c)) :=
  xjexec_stubN i k c _
private theorem xjsb_len (i : JIn) (S : JS) (b) :
    jexec len i (xjSB S b) = (b.length, xjSB S b) := rfl

private theorem xjexec_genStub' (pc : Nat) (i : JIn) (S : JS) (b : List (BitVec 8)) (hg : S.guards ≠ [])
    (hb : ∀ g ∈ S.guards, g + 4 ≤ b.length) :
    (jexec (genStub pc) i (xjSB S b)).2 = xjSB S (xjPatchAllB b (b.length + 5) S.guards ++
      xjStubB pc (i.fc.depthAt pc) b.length
        (xjStubN pc (i.fc.depthAt pc) b.length (xjStubSB i pc S)) S.deoptExit (xjStubSB i pc S)) := by
  have hg' : S.guards.length ≠ 0 := by simpa using hg
  rw [genStub, jexec_bind, jexec_get]; dsimp only
  rw [xjSB_guards, if_pos hg', jexec_bind, xjsb_jumpFwd]; dsimp only
  rw [jexec_bind, jexec_get]; dsimp only
  rw [xjSB_guards, xj_seqv (xjsb_patchAll _ _ _ _), jexec_bind, jexec_get]; dsimp only
  rw [jexec_bind, jexec_read]; dsimp only
  rw [xjSB_spb, xj_seqv (xjsb_stubN _ _ _ _ _), xj_seqv (xjsb_LI _ _ _ _ _), jexec_bind, jexec_read]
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
  simp only [xjStubB, xjStubN, xjStubSB]
  have hPl := xjPatchAllB_length b (b.length + 5) S.guards
  generalize xjPatchAllB b (b.length + 5) S.guards = P at hPl ⊢
  generalize xjStubMB i.fc.nlocals S.spb S.spk S.spa S.spb (min (i.fc.depthAt pc - S.spb).toNat NPOOL) = sb
  generalize xjLiB RAX pc = l0
  generalize xjLiB RCX (i.fc.depthAt pc) = l1
  rw [show P ++ [233, 0, 0, 0, 0] ++ sb ++ l0 ++ l1 ++ [233, 0, 0, 0, 0] =
      (P ++ [233, 0, 0, 0, 0] ++ sb ++ l0 ++ l1) ++ (233 :: [0, 0, 0, 0] ++ []) by simp,
    show b.length + 5 + sb.length + l0.length + l1.length + 1 =
      (P ++ [233, 0, 0, 0, 0] ++ sb ++ l0 ++ l1).length + 1 by simp; omega, xjSet4_mid]
  rw [show (P ++ ([233, 0, 0, 0, 0] : List (BitVec 8)) ++ sb ++ l0 ++ l1).length + 1 =
    b.length + 5 + sb.length + l0.length + l1.length + 1 by simp; omega]
  rw [show b.length + 5 + sb.length + l0.length + l1.length + 5 - 4 =
    b.length + 5 + sb.length + l0.length + l1.length + 1 by omega]
  generalize relTo (b.length + 5 + sb.length + l0.length + l1.length + 1) S.deoptExit = v1
  rw [show P ++ [233, 0, 0, 0, 0] ++ sb ++ l0 ++ l1 ++ (233 :: le32 v1 ++ []) =
      P ++ (233 :: [0, 0, 0, 0] ++ (sb ++ l0 ++ l1 ++ 233 :: le32 v1)) by simp,
    show b.length + 1 = P.length + 1 by omega, xjSet4_mid]
  have hN : (P ++ (([233, 0, 0, 0, 0] : List (BitVec 8)) ++ (sb ++ l0 ++ l1 ++ 233 :: le32 v1))).length =
      b.length + 5 + sb.length + l0.length + l1.length + 5 := by
    simp [le32]; omega
  rw [hN]
  simp only [List.append_assoc, List.cons_append]

theorem xjexec_genStub (pc : Nat) (i : JIn) (S : JS) (hg : S.guards ≠ [])
    (hb : ∀ g ∈ S.guards, g + 4 ≤ S.buf.length) :
    (jexec (genStub pc) i S).2 = xjSB S (xjPatchAllB S.buf (S.buf.length + 5) S.guards ++
      xjStubB pc (i.fc.depthAt pc) S.buf.length
        (xjStubN pc (i.fc.depthAt pc) S.buf.length (xjStubSB i pc S)) S.deoptExit (xjStubSB i pc S)) :=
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

theorem XPre.xext {s s' : JS} (h : XPre (xjSnapE s) s') (hh : s'.head = s.head) : XExt s s' := by
  obtain ⟨⟨hb, -, -, -, -, hf, hc, hfl⟩, hg, hgd, hgw⟩ := h
  obtain ⟨bs, ebs⟩ := hb
  obtain ⟨fs, efs⟩ := hf
  obtain ⟨gs, egs⟩ := hg
  simp only [xjSnapE] at ebs efs egs hc hgd hfl
  refine ⟨⟨bs, ebs.symm⟩, ⟨fs, efs.symm, fun f hm => ?_⟩, ⟨gs, egs.symm, fun g hm => ?_⟩, fun h => ?_, hh⟩
  · refine ⟨hc.2.2 f (by rw [← efs, List.drop_left]; exact hm), hc.1 f (by rw [← efs]; simp [hm])⟩
  · exact ⟨hgd g (by rw [← egs, List.drop_left]; exact hm), hgw.1 g (by rw [← egs]; simp [hm])⟩
  · cases e : s.failed
    · rfl
    · have := hfl e; rw [h] at this; cases this

theorem xj_pre_snapE {s : JS} (hw : XFixOK s) (hg : XGuardW s.guards s.buf.length) : XPre (xjSnapE s) s :=
  ⟨⟨List.prefix_refl _, List.nil_prefix, rfl, rfl, rfl, List.prefix_refl _,
    ⟨hw.1, hw.2.1, by simp [xjSnapE]⟩, id⟩, List.prefix_refl _, by simp [xjSnapE], hg⟩

/-! ### The states of the code generation of step `m` -/
namespace XSt
variable (i : JIn) (p : Nat × JS)

/-- When the step sets its `pc_map` entry (the entry of the step's code). -/
abbrev sE : JS := xjPreInsn p.1 i p.2
/-- After the checks of the loop facts. -/
abbrev sC : JS := xjPreChk p.1 i p.2
/-- Where the code of the body starts (`sC` with its loop head recorded). -/
abbrev s0 : JS := xjPreBody p.1 i p.2
/-- `virtKeep`'s result. -/
def keep : Int :=
  (jexec (virtKeep p.1 (i.fc.byte p.1) (i.fc.depthAt p.1)) i (s0 i p)).1
/-- After the flush of the slots the op can't take pending. -/
def F1 : JS := (jexec (flushBelow (i.fc.depthAt p.1 - xjKeepC (keep i p))) i
  { s0 i p with virt := decide (0 ≤ keep i p) }).2
/-- At the start of the op's code (after the snapshot of the pending slots). -/
def sP : JS := (jexec (snapN (F1 i p).pb (min (i.fc.depthAt p.1 - (F1 i p).pb).toNat NPOOL)) i
  { F1 i p with spb := (F1 i p).pb }).2
/-- `genInsn`'s result. -/
def ins : Nat × JS :=
  jexec (genInsn p.1 (i.fc.byte p.1) (i.fc.depthAt p.1)) i (sP i p)
/-- At the end of the op's code. -/
def S1 : JS := (ins i p).2
/-- With the pending base of a non-virtual op reset. -/
def S2 : JS := (jexec (if !(S1 i p).virt then modify fun s => { s with pb := INT_MAX } else pure ()) i
  (S1 i p)).2
/-- The next pc. -/
def nx : Nat := p.1 + opSize (i.fc.byte p.1) + (ins i p).1
/-- After the flush before a following merge point. -/
def S3 : JS := (jexec (if nx i p < i.fc.len ∧ i.tgts.getD (nx i p) 0 ≠ 0 then
  flushBelow (i.fc.depthAt (nx i p)) else pure ()) i (S2 i p)).2

theorem S2_eq : S2 i p = if !(S1 i p).virt then { S1 i p with pb := INT_MAX } else S1 i p := by
  simp only [S2, xjexec_ite, jexec_modify', jexec_pure]; split <;> rfl

theorem S3_eq : S3 i p = if nx i p < i.fc.len ∧ i.tgts.getD (nx i p) 0 ≠ 0 then
    (jexec (flushBelow (i.fc.depthAt (nx i p))) i (S2 i p)).2 else S2 i p := by
  simp only [S3, xjexec_ite, jexec_pure]; split <;> rfl

/-- The pending base after the flush before the op. -/
def pb1 : Nat := if ((s0 i p).pb : Int) < i.fc.depthAt p.1 - xjKeepC (keep i p) then
  (i.fc.depthAt p.1 - xjKeepC (keep i p)).toNat else (s0 i p).pb
/-- The code of the flush before the op. -/
def fw1 : List (BitVec 8) := xjFlushB i.fc.nlocals (s0 i p).pkind (s0 i p).parg (s0 i p).pb
  (min (i.fc.depthAt p.1 - xjKeepC (keep i p) - (s0 i p).pb).toNat NPOOL)
/-- The number of pending slots in the snapshot. -/
def c2 : Nat := min (i.fc.depthAt p.1 - pb1 i p).toNat NPOOL

theorem sP_eq :
    sP i p = { (s0 i p) with
      buf := (s0 i p).buf ++ fw1 i p, virt := decide (0 ≤ keep i p), pb := pb1 i p, spb := pb1 i p,
      spk := xjSnapL (s0 i p).pkind 0 (pb1 i p) (pb1 i p) (c2 i p) (s0 i p).spk,
      spa := xjSnapL (s0 i p).parg 0 (pb1 i p) (pb1 i p) (c2 i p) (s0 i p).spa } := by
  unfold sP F1
  rw [xjexec_flushBelow, xjexec_snapN]
  rfl

/-- Whether the op is followed by a merge point (where everything is flushed). -/
abbrev cnd : Prop := nx i p < i.fc.len ∧ i.tgts.getD (nx i p) 0 ≠ 0
/-- The code of the flush before a following merge point. -/
def fw3 : List (BitVec 8) := xjFlushB i.fc.nlocals (S1 i p).pkind (S1 i p).parg (S2 i p).pb
  (min (i.fc.depthAt (nx i p) - (S2 i p).pb).toNat NPOOL)

theorem S2_fields : (S2 i p).buf = (S1 i p).buf ∧ (S2 i p).fix = (S1 i p).fix ∧
    (S2 i p).guards = (S1 i p).guards ∧ (S2 i p).pkind = (S1 i p).pkind ∧ (S2 i p).parg = (S1 i p).parg ∧
    (S2 i p).failed = (S1 i p).failed := by
  rw [S2_eq]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem S3_eq' :
    S3 i p = if cnd i p then { (S2 i p) with
        buf := (S1 i p).buf ++ fw3 i p,
        pb := if ((S2 i p).pb : Int) < i.fc.depthAt (nx i p) then (i.fc.depthAt (nx i p)).toNat
          else (S2 i p).pb }
      else S2 i p := by
  obtain ⟨e1, -, -, e4, e5, -⟩ := S2_fields i p
  rw [S3_eq]; unfold cnd; split
  · rw [xjexec_flushBelow]; simp only [fw3, e1, e4, e5]
  · rfl

theorem S3_fields : (S3 i p).fix = (S1 i p).fix ∧
    (S3 i p).guards = (S1 i p).guards ∧ (S3 i p).failed = (S1 i p).failed ∧
    (S3 i p).spb = (S1 i p).spb ∧ (S3 i p).spk = (S1 i p).spk ∧ (S3 i p).spa = (S1 i p).spa ∧
    (S3 i p).deoptExit = (S1 i p).deoptExit ∧ (S3 i p).head = (S1 i p).head ∧
    (S3 i p).buf = (if cnd i p then (S1 i p).buf ++ fw3 i p else (S1 i p).buf) := by
  rw [S3_eq' i p, S2_eq]; split <;> split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end XSt

theorem xjpostStub_eq (i : JIn) (p : Nat × JS) :
    xjPostStub p.1 i p.2 =
      ((XSt.ins i p).1, (jexec (genStub p.1) i (XSt.S3 i p)).2) := by
  show jexec (genBody _ _ _) i (XSt.s0 i p) = _
  unfold genBody
  rw [jexec_bind, jexec_read]; dsimp only
  rw [jexec_bind, show jexec (virtKeep p.1 (i.fc.byte p.1) (i.fc.depthAt p.1)) i (XSt.s0 i p) =
    (XSt.keep i p, XSt.s0 i p) from Prod.ext rfl (xjexec_virtKeep _ _ _ _ _)]
  dsimp only
  rw [show (if (if XSt.keep i p < 0 then 0 else XSt.keep i p) > ((NPOOL - 2 : Nat) : Int) then
      ((NPOOL - 2 : Nat) : Int) else if XSt.keep i p < 0 then 0 else XSt.keep i p) = xjKeepC (XSt.keep i p)
      from rfl]
  rw [jexec_bind, jexec_modify']; dsimp only
  rw [jexec_bind, show (jexec (flushBelow (i.fc.depthAt p.1 - xjKeepC (XSt.keep i p))) i _).2 = XSt.F1 i p
    from rfl]
  rw [jexec_bind, jexec_modify']; dsimp only
  rw [jexec_bind, jexec_get]; dsimp only
  rw [jexec_bind, jexec_get]; dsimp only
  rw [jexec_bind, show (jexec (snapN _ _) i _).2 = XSt.sP i p from rfl]
  rw [jexec_bind, show jexec (genInsn p.1 (i.fc.byte p.1) (i.fc.depthAt p.1)) i (XSt.sP i p) = XSt.ins i p
    from rfl]
  rw [jexec_bind, jexec_get]; dsimp only
  rw [show (XSt.ins i p).2 = XSt.S1 i p from rfl,
    show p.1 + opSize (i.fc.byte p.1) + (XSt.ins i p).1 = XSt.nx i p from rfl]
  rw [XSt.S3_eq, XSt.S2_eq]
  by_cases hv : (!(XSt.S1 i p).virt) = true
  · rw [xjexec_ite, if_pos hv, if_pos hv, jexec_bind, jexec_modify', jexec_bind, jexec_read]
    dsimp only
    by_cases hc : XSt.nx i p < i.fc.len ∧ i.tgts.getD (XSt.nx i p) 0 ≠ 0
    · rw [xjexec_ite, if_pos hc, if_pos hc, jexec_bind, jexec_bind]; rfl
    · rw [xjexec_ite, if_neg hc, if_neg hc, jexec_bind]; rfl
  · rw [xjexec_ite, if_neg hv, if_neg hv, jexec_bind, jexec_read]
    dsimp only
    by_cases hc : XSt.nx i p < i.fc.len ∧ i.tgts.getD (XSt.nx i p) 0 ≠ 0
    · rw [xjexec_ite, if_pos hc, if_pos hc, jexec_bind, jexec_bind]; rfl
    · rw [xjexec_ite, if_neg hc, if_neg hc, jexec_bind]; rfl

theorem XExt.of_eq {s s' : JS} {bs : List (BitVec 8)} (hb : s'.buf = s.buf ++ bs) (hf : s'.fix = s.fix)
    (hg : s'.guards = s.guards) (hl : s'.failed = s.failed) (hh : s'.head = s.head) : XExt s s' :=
  ⟨⟨bs, hb⟩, ⟨[], by simp [hf], by simp⟩, ⟨[], by simp [hg], by simp⟩, by rw [hl]; exact id, hh⟩

/-- The final code of a plain emission (possibly empty). -/
theorem XCF.seg' {i : JIn} {q : Nat} {s s' : JS} {bs : List (BitVec 8)} (hc : XCF i q s s')
    (hb : s'.buf = s.buf ++ bs) (hf : s'.fix = s.fix) (hg : s'.guards = s.guards) (hs : XStB s)
    (hl : s.buf.length ≤ (compile i).buf.length) : JSeg (compile i).buf s.buf.length bs := by
  by_cases hne : bs = []
  · subst hne; exact xb_jseg_of_getD (by simpa using hl) (fun k hk => by simp at hk)
  · exact hc.seg hb hf hg hs hne

namespace XSt
variable (i : JIn) (p : Nat × JS)

theorem ext_s0_sP : XExt (s0 i p) (sP i p) := by
  rw [sP_eq]; exact XExt.of_eq rfl rfl rfl rfl rfl

theorem ext_S1_S3 : XExt (S1 i p) (S3 i p) := by
  obtain ⟨f1, f2, f3, -, -, -, -, f8, f9⟩ := S3_fields i p
  split at f9
  · exact XExt.of_eq f9 f1 f2 f3 f8
  · exact XExt.of_eq (bs := []) (by rw [f9, List.append_nil]) f1 f2 f3 f8

end XSt

/-- The step of the main loop at a reachable instruction, by the states of `XSt`. -/
theorem xjtraj_succ_st (i : JIn) (m : Nat) (hpc : (xjTraj i m).1 < i.fc.len)
    (hd : ¬i.fc.depthAt (xjTraj i m).1 < 0) :
    (xjTraj i (m + 1)).2.buf = (jexec (genStub (xjTraj i m).1) i (XSt.S3 i (xjTraj i m))).2.buf ∧
    (xjTraj i (m + 1)).2.fix = (jexec (genStub (xjTraj i m).1) i (XSt.S3 i (xjTraj i m))).2.fix ∧
    (xjTraj i (m + 1)).2.failed = (jexec (genStub (xjTraj i m).1) i (XSt.S3 i (xjTraj i m))).2.failed ∧
    (xjTraj i (m + 1)).1 = XSt.nx i (xjTraj i m) := by
  have := xjtraj_succ_eq i m hpc hd
  rw [xjpostStub_eq] at this
  exact this

/-- The frames of a reachable step: from the entry state `sE` to the state after the checks of
the loop facts `sC` and to the start of the op's code `sP`, and from `sP` to the end of the op's
code `S1`. -/
theorem xj_step_pre (i : JIn) (m : Nat) :
    let p := xjTraj i m
    XPre (xjSnapE (XSt.sE i p)) (XSt.sC i p) ∧ XPre (xjSnapE (XSt.sE i p)) (XSt.sP i p) ∧
    XPre (xjSnapE (XSt.sP i p)) (XSt.S1 i p) ∧ (XSt.S1 i p).head = (XSt.sP i p).head := by
  dsimp only
  obtain ⟨hf0, hb0, -, hg0, -, -, -⟩ := xjPreInsn_facts (xjTraj i m).1 i (xjTraj i m).2
  have hw0 : XFixOK (XSt.sE i (xjTraj i m)) := by unfold XFixOK; rw [hf0, hb0]; exact xjtraj_ok i m
  have hE : XPre (xjSnapE (XSt.sE i (xjTraj i m))) (XSt.sE i (xjTraj i m)) := xj_pre_snapE hw0 (by simp [hg0, XGuardW])
  have hC : XPre (xjSnapE (XSt.sE i (xjTraj i m))) (XSt.sC i (xjTraj i m)) := by
    simp only [XSt.sC, xjPreChk]; split
    · exact xj_triple_jexec (xcheckFacts_spec _ _) i _ hE
    · exact hE
  have hB : XPre (xjSnapE (XSt.sE i (xjTraj i m))) (XSt.s0 i (xjTraj i m)) := hC
  have x1 : XPre (xjSnapE (XSt.sE i (xjTraj i m))) { XSt.s0 i (xjTraj i m) with virt := decide (0 ≤ XSt.keep i (xjTraj i m)) } := hB
  have x2 : XPre (xjSnapE (XSt.sE i (xjTraj i m))) (XSt.F1 i (xjTraj i m)) :=
    xj_triple_jexec (xflushBelow_spec _ _) i _ x1
  have x3 : XPre (xjSnapE (XSt.sE i (xjTraj i m))) { XSt.F1 i (xjTraj i m) with spb := (XSt.F1 i (xjTraj i m)).pb } := x2
  have hP : XPre (xjSnapE (XSt.sE i (xjTraj i m))) (XSt.sP i (xjTraj i m)) := xj_triple_jexec (xsnapN_spec _ _ _) i _ x3
  have hwP : XFixOK (XSt.sP i (xjTraj i m)) := hP.1.2.2.2.2.2.2.1.weak
  refine ⟨hC, hP, xj_triple_jexec (xgenInsn_spec (xjTraj i m).1 _ _ _ (by simp [xjSnapE])) i _
    (xj_pre_snapE hwP hP.2.2.2), xhk_exec (fun hd => XHK.genInsn_spec (hd := hd) _ _ _) i _⟩

theorem xj_genStub_len (pc : Nat) (i : JIn) (S : JS) (hb : ∀ g ∈ S.guards, g + 4 ≤ S.buf.length) :
    S.buf.length ≤ (jexec (genStub pc) i S).2.buf.length := by
  by_cases hg : S.guards = []
  · rw [xjexec_genStub_nil pc i S hg]; exact Nat.le_refl _
  · rw [xjexec_genStub pc i S hg hb]; simp

/-- The extensions within a reachable step, with the guards of its end in its code. -/
theorem xj_step_ext (i : JIn) (m : Nat) :
    let p := xjTraj i m
    XExt (XSt.s0 i p) (XSt.sP i p) ∧ XExt (XSt.sP i p) (XSt.S1 i p) ∧ XExt (XSt.S1 i p) (XSt.S3 i p) ∧
    XGuardW (XSt.S3 i p).guards (XSt.S3 i p).buf.length ∧
    (∀ f ∈ (XSt.S3 i p).fix, f.1 + 4 ≤ (XSt.S3 i p).buf.length) ∧
    (XSt.S3 i p).deoptExit = (xjStart i).deoptExit := by
  dsimp only
  obtain ⟨-, hP1, hP2, hh⟩ := xj_step_pre i m
  obtain ⟨-, -, -, -, -, hde0, -⟩ := xjPreInsn_facts (xjTraj i m).1 i (xjTraj i m).2
  have e1 := XSt.ext_s0_sP i (xjTraj i m)
  have e2 : XExt (XSt.sP i (xjTraj i m)) (XSt.S1 i (xjTraj i m)) := hP2.xext hh
  have e3 := XSt.ext_S1_S3 i (xjTraj i m)
  obtain ⟨f1, f2, -, -, -, -, f7, -⟩ := XSt.S3_fields i (xjTraj i m)
  have l3 := e3.len
  refine ⟨e1, e2, e3, ⟨fun g hm => ?_, ?_⟩, fun f hm => ?_, ?_⟩
  · rw [f2] at hm; have := hP2.2.2.2.1 g hm; omega
  · rw [f2]; exact hP2.2.2.2.2
  · rw [f1] at hm; have := hP2.1.2.2.2.2.2.2.1.1 f hm; omega
  · rw [f7, hP2.1.2.2.2.1]
    exact hP1.1.2.2.2.1.trans (hde0.trans (xjtraj_deopt i m))

/-- The loop heads of the main loop's states lie in their code. -/
theorem xj_traj_hb (i : JIn) (m : Nat) : xjHB (xjTraj i m).2 := by
  induction m with
  | zero =>
    intro t
    have : (xjTraj i 0).2.head = List.replicate i.fc.len (-1) := by
      show (xjStart i).head = _; rw [xjStart_eq]; rfl
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> simp
  | succ m ih =>
    have hl : (xjTraj i m).2.buf.length ≤ (xjTraj i (m + 1)).2.buf.length :=
      (xjtraj_ext_succ i m (xjtraj_ok i m)).1.length_le
    intro t
    rw [xjtraj_succ_head]; split
    · rename_i hp
      obtain ⟨e1, e2, e3, hg3, -⟩ := xj_step_ext i m
      obtain ⟨tb, -⟩ := xjtraj_succ_st i m hp.1 (by omega)
      have hS := xj_genStub_len (xjTraj i m).1 i _ hg3.1
      have hBS := (e1.trans (e2.trans e3)).len
      rw [xjPreBody_head]
      refine xj_getD_set_le (fun t => ?_) ?_
      · have := ih t; omega
      · rw [tb]; simp only [XSt.s0] at hBS; omega
    · have := ih t; omega

theorem xjtraj_deopt' (i : JIn) (m : Nat) :
    (xjPreBody (xjTraj i m).1 i (xjTraj i m).2).deoptExit = (xjStart i).deoptExit := by
  obtain ⟨h1, -⟩ := xj_step_pre i m
  obtain ⟨-, -, -, -, -, hde, -⟩ := xjPreInsn_facts (xjTraj i m).1 i (xjTraj i m).2
  exact h1.1.2.2.2.1.trans (hde.trans (xjtraj_deopt i m))

/-- The code facts of a reachable step, from its entry state to the end of its code before the
stub. -/
theorem xj_step_cf {i : JIn} (hok : (compile i).failed = false) (m : Nat)
    (hpc : (xjTraj i m).1 < i.fc.len) (hd : ¬i.fc.depthAt (xjTraj i m).1 < 0) :
    let p := xjTraj i m
    let pc := p.1
    let sE := XSt.sE i p
    let S3 := XSt.S3 i p
    let N := (xjTraj i (m + 1)).2.buf.length
    XCF i (S3.buf.length + 5) sE S3 ∧
    sE.buf.length = (xjTraj i m).2.buf.length ∧ S3.deoptExit = (xjStart i).deoptExit ∧
    (S3.guards = [] → S3.buf.length = N) ∧
    (S3.guards ≠ [] → N = xjStubN pc (i.fc.depthAt pc) S3.buf.length (xjStubSB i pc S3) ∧
      JSeg (compile i).buf S3.buf.length
        (xjStubB pc (i.fc.depthAt pc) S3.buf.length N (xjStart i).deoptExit (xjStubSB i pc S3))) := by
  intro p pc sE S3 N
  obtain ⟨hf0, hb0, -, hg0, -, -, -⟩ := xjPreInsn_facts pc i p.2
  obtain ⟨-, -, -, hgw', hfx', hde'⟩ := xj_step_ext i m
  have hgw : XGuardW S3.guards S3.buf.length := hgw'
  have hfx : ∀ f ∈ S3.fix, f.1 + 4 ≤ S3.buf.length := hfx'
  have hde : S3.deoptExit = (xjStart i).deoptExit := hde'
  have hS1 : ∀ g ∈ S3.guards, g + 4 ≤ S3.buf.length := hgw.1
  obtain ⟨tb, tf, tfl, -⟩ := xjtraj_succ_st i m hpc hd
  have hfl := xj_traj_failed i hok (m + 1)
  have hcl := xj_traj_buf_le i (m + 1)
  have hfin := xj_final_code i hok (m + 1)
  by_cases hg : S3.guards = []
  · have e2 : (jexec (genStub pc) i S3).2 = S3 := xjexec_genStub_nil pc i S3 hg
    rw [e2] at tb tf tfl
    refine ⟨⟨by rw [← tfl]; exact hfl, fun k hk1 hk2 => ?_⟩, by rw [hb0], hde,
      fun _ => by simp only [N, tb], fun h => absurd hg h⟩
    have hk3 : k < (xjTraj i (m + 1)).2.buf.length := by rw [tb]; exact hk2
    obtain ⟨c1, c2⟩ := hfin k hk3
    rw [tf] at c1 c2; rw [tb] at c2
    exact ⟨Nat.lt_of_lt_of_le hk3 hcl, c1, fun _ g h => by rw [hg] at h; simp at h,
      fun h _ => c2 h⟩
  · have e2 := xjexec_genStub pc i S3 hg hS1
    rw [e2] at tb tf tfl
    simp only [xjSB_buf] at tb
    change (xjTraj i (m + 1)).2.fix = S3.fix at tf
    change (xjTraj i (m + 1)).2.failed = S3.failed at tfl
    rw [hde] at tb
    have p1 := fun k => (xjPatchAllB_getD S3.buf (S3.buf.length + 5) S3.guards hgw.2 hS1 k).1
    have p2 := fun k => (xjPatchAllB_getD S3.buf (S3.buf.length + 5) S3.guards hgw.2 hS1 k).2
    have hlen : (xjStubB pc (i.fc.depthAt pc) S3.buf.length
        (xjStubN pc (i.fc.depthAt pc) S3.buf.length (xjStubSB i pc S3))
        (xjStart i).deoptExit (xjStubSB i pc S3)).length =
        xjStubN pc (i.fc.depthAt pc) S3.buf.length (xjStubSB i pc S3) - S3.buf.length := by
      simp only [xjStubB, xjStubN, le32, List.length_append, List.length_cons, List.length_nil]; omega
    have hN : N = xjStubN pc (i.fc.depthAt pc) S3.buf.length (xjStubSB i pc S3) := by
      simp only [N, tb, List.length_append, xjPatchAllB_length, hlen]
      simp only [xjStubN]; omega
    refine ⟨⟨by rw [← tfl]; exact hfl, fun k hk1 hk2 => ?_⟩, by rw [hb0], hde,
      fun h => absurd h hg, fun _ => ⟨hN, ?_⟩⟩
    · have hk3 : k < (xjTraj i (m + 1)).2.buf.length := by
        have : S3.buf.length ≤ N := by rw [hN]; simp only [xjStubN]; omega
        exact Nat.lt_of_lt_of_le hk2 this
      obtain ⟨c1, c2⟩ := hfin k hk3
      rw [tf] at c1 c2
      have hgk : (xjTraj i (m + 1)).2.buf.getD k 0 =
          (xjPatchAllB S3.buf (S3.buf.length + 5) S3.guards).getD k 0 := by
        rw [tb, xb_getD_app_l (by simpa using hk2)]
      refine ⟨Nat.lt_of_lt_of_le hk3 hcl, c1, fun hn g hm hin => ?_, fun hn hn' => ?_⟩
      · rw [c2 hn, hgk, (p2 k) g hm hin]
      · rw [c2 hn, hgk, (p1 k) (fun g hm => hn' g hm)]
    · rw [hN]
      have hNc : N ≤ (compile i).buf.length := hcl
      rw [hN] at hNc
      refine xb_jseg_of_getD (by rw [hlen]; simp only [xjStubN] at hNc ⊢; omega) fun k hk => ?_
      have hk3 : S3.buf.length + k < (xjTraj i (m + 1)).2.buf.length := by
        rw [tb]; simp only [List.length_append, xjPatchAllB_length]; omega
      have c2 := (hfin _ hk3).2 (fun a t hm hin => by
        rw [tf] at hm; have := hfx _ hm; simp at this; omega)
      rw [c2, tb, xb_getD_app_r (by simp)]
      simp

/-- **The code of a step** at a reachable instruction (with `p` its state of the main loop):
the checks of the loop facts (from `sE` to `sC`); from the start of the body `s0` (`sC` with its
loop head recorded), the flush `fw1` of the slots the op can't take pending; the code of
`genInsn` (from `sP` to `S1`); the flush `fw3` before a following merge point; all by `XCF` with
their guards patched to the stub at `S3.buf.length + 5`; and, if there are guards, the jump over
the deopt stub and the stub (with the materialization of the snapshot's pending slots). `N` is
where the next step's code starts. -/
theorem xj_step_code {i : JIn} (hok : (compile i).failed = false) (m : Nat)
    (hpc : (xjTraj i m).1 < i.fc.len) (hd : ¬i.fc.depthAt (xjTraj i m).1 < 0) :
    let p := xjTraj i m
    let pc := p.1
    let sE := XSt.sE i p
    let sC := XSt.sC i p
    let s0 := XSt.s0 i p
    let sP := XSt.sP i p
    let S1 := XSt.S1 i p
    let S3 := XSt.S3 i p
    let N := (xjTraj i (m + 1)).2.buf.length
    let q := S3.buf.length + 5
    XStB sE ∧ XExt sE sC ∧ XStB s0 ∧ XCF i q sE sC ∧
    JSeg (compile i).buf s0.buf.length (XSt.fw1 i p) ∧
    XStB sP ∧ XExt sP S1 ∧ XCF i q sP S1 ∧
    (XSt.cnd i p → JSeg (compile i).buf S1.buf.length (XSt.fw3 i p)) ∧
    XExt S1 S3 ∧ XStB S3 ∧
    sE.buf.length = (xjTraj i m).2.buf.length ∧ S3.deoptExit = (xjStart i).deoptExit ∧
    (S3.guards = [] → S3.buf.length = N) ∧
    (S3.guards ≠ [] → N = xjStubN pc (i.fc.depthAt pc) S3.buf.length (xjStubSB i pc S3) ∧
      JSeg (compile i).buf S3.buf.length
        (xjStubB pc (i.fc.depthAt pc) S3.buf.length N (xjStart i).deoptExit (xjStubSB i pc S3))) := by
  intro p pc sE sC s0 sP S1 S3 N q
  obtain ⟨hcf, hcf2⟩ := xj_step_cf hok m hpc hd
  obtain ⟨hC, -, -, -⟩ := xj_step_pre i m
  obtain ⟨e1', e2', e3', -⟩ := xj_step_ext i m
  have e1 : XExt s0 sP := e1'
  have e2 : XExt sP S1 := e2'
  have e3 : XExt S1 S3 := e3'
  obtain ⟨hf0, hb0, -, hg0, -, -, -⟩ := xjPreInsn_facts pc i p.2
  have hw0 : XFixOK sE := by unfold XFixOK; rw [hf0, hb0]; exact xjtraj_ok i m
  have hEC : XExt sE sC := hC.xext (by rw [xjPreChk_head, xjPreInsn_head])
  have hs0 : XStB sE := ⟨hw0.1, fun g hm => by
    rw [show sE.guards = [] from hg0] at hm; simp at hm, fun t => by
    rw [xjPreInsn_head, hb0]; exact xj_traj_hb i m t⟩
  have hsC : XStB sC := hEC.stB hs0
  have hsB : XStB s0 := ⟨hsC.1, hsC.2.1, fun t => by
    rw [xjPreBody_head]; refine xj_getD_set_le (fun t => ?_) (Int.le_refl _)
    have := hsC.2.2 t; rw [xjPreChk_head] at this; exact this⟩
  have hB3 : XExt s0 S3 := e1.trans (e2.trans e3)
  have hBC : XExt sC { S3 with head := sC.head } :=
    ⟨hB3.1, hB3.2.1, hB3.2.2.1, hB3.2.2.2.1, rfl⟩
  have hsp := XCF.split (s2 := { S3 with head := sC.head }) hcf hEC hBC
  have hcB3 : XCF i q s0 S3 := hsp.2
  obtain ⟨hcBP, hcP3⟩ := XCF.split hcB3 e1 (e2.trans e3)
  obtain ⟨hcP1, hc13⟩ := XCF.split hcP3 e2 e3
  have hsP : XStB sP := e1.stB hsB
  have hs1 : XStB S1 := e2.stB hsP
  have hcl : S3.buf.length ≤ (compile i).buf.length := by
    have hNl : N ≤ (compile i).buf.length := xj_traj_buf_le i (m + 1)
    by_cases hg : S3.guards = []
    · have h1 : S3.buf.length = N := hcf2.2.2.1 hg; omega
    · have h1 : N = xjStubN pc (i.fc.depthAt pc) S3.buf.length (xjStubSB i pc S3) := (hcf2.2.2.2 hg).1
      simp only [xjStubN] at h1; omega
  obtain ⟨f1, f2, -, -, -, -, -, -, f9⟩ := XSt.S3_fields i p
  have eP := XSt.sP_eq i p
  refine ⟨hs0, hEC, hsB, hsp.1, ?_, hsP, e2, hcP1, fun hc => ?_, e3, e3.stB hs1, hcf2⟩
  · refine XCF.seg' hcBP (by show (XSt.sP i p).buf = _; rw [eP]) (by show (XSt.sP i p).fix = _; rw [eP])
      (by show (XSt.sP i p).guards = _; rw [eP]) hsB ?_
    have := hB3.len; omega
  · refine XCF.seg' hc13 (by rw [f9, if_pos hc]) f1 f2 hs1 ?_
    have := e3.len; omega

end SafeJIT.X86.Jit
