import SafeJITX86.Jit.XDispBase
import SafeJITX86.Jit.XDispDup
import SafeJITX86.Jit.XBinOps
import SafeJITX86.Jit.XBinExec
import SafeJITX86.Jit.Intf.XOps2

set_option linter.unusedSectionVars false

/-! # x86 JIT dispatch: the code of every step of the main loop

`XSS_all` by Löb induction over the steps of the main loop, dispatching on the opcode to the
per-opcode rules (`Jit/Intf/XOps.lean`, `Jit/Intf/XOps2.lean`, `Jit/Intf/XBinOps.lean`, and
`xj_wp_DUP`), as in RV64's `SafeJIT.Jit.Dispatch`. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Facts about the compile model -/

/-- Only a binary operator fused with the following conditional jump consumes more bytecode. -/
theorem xj_genInsn_ret0 {pc op : Nat} {d : Int} {i : JIn} {s : JS}
    (h : ¬ (isBinop op ∧ fbAt i pc ≠ 0 ∧ xbFused i pc op)) : (jexec (genInsn pc op d) i s).1 = 0 := by
  by_cases hb : isBinop op = true
  · by_cases hfb : fbAt i pc = 0
    · have : collectsFeedback op = true := by simp [collectsFeedback, hb]
      rw [jexec_genInsn_nofb ⟨this, hfb⟩]
    · rw [jexec_genInsn_binN hb hfb (fun hu => h ⟨hb, hfb, hu⟩)]
  · simp only [genInsn, jexec_bind, jexec_read, apply_ite (fun m => jexec m i s), apply_ite Prod.fst,
      jexec_pure, ite_self, hb, Bool.false_eq_true, if_false]

theorem xj_ret0_nb {pc op : Nat} {d : Int} {i : JIn} {s : JS} (hb : isBinop op = false) :
    (jexec (genInsn pc op d) i s).1 = 0 :=
  xj_genInsn_ret0 (fun h => by rw [hb] at h; exact Bool.false_ne_true h.1)

theorem xjtraj_epi (i : JIn) (m : Nat) : (xjTraj i m).2.epilogue = (xjStart i).epilogue := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xjTraj]; split
    · exact (xj_genStep_pfx _ i _ (xjtraj_ok i m)).2.2.2.2.1.trans ih
    · exact ih

theorem xj_pre_epi (i : JIn) (m : Nat) :
    (xjPreInsn (xjTraj i m).1 i (xjTraj i m).2).epilogue = (xjStart i).epilogue :=
  (xjPreInsn_facts _ i _).2.2.2.2.2.2.trans (xjtraj_epi i m)

theorem xj_epi_lt {i : JIn} (hf : (compile i).failed = false) (hlen : (compile i).buf.length < 2 ^ 31) :
    (xjStart i).epilogue < 2 ^ 31 := by
  have := (xj_seg_epi i hf).le; omega

/-- The states before an instruction's code are well-formed. -/
theorem xj_stw_pre (i : JIn) (m : Nat) : XStW (xjPreInsn (xjTraj i m).1 i (xjTraj i m).2) := by
  obtain ⟨hf, hb, -, hg, -⟩ := xjPreInsn_facts (xjTraj i m).1 i (xjTraj i m).2
  have h := xjtraj_ok i m
  unfold XFixOK XFixC at h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hf, hb]; exact h.1
  · rw [hf]; exact h.2.1.imp (fun h => by omega)
  · rw [hg]; simp

/-- Bytecode labels are inside the code. -/
theorem xj_lab_lt {i : JIn} (hlen : (compile i).buf.length < 2 ^ 31) {t : Nat} (ht : t < i.fc.len) :
    xjLab i t < 2 ^ 31 := by
  obtain ⟨v, hv, -, hm⟩ := xjLoopEnd_pcMap i ht
  have hgv : (xjLoopEnd i).pcMap.getD t (-1) = v := by rw [List.getD_eq_getElem?_getD, hv]; rfl
  unfold xjLab; rw [hgv]
  by_cases h0 : 0 ≤ v
  · obtain ⟨m, -, -, rfl⟩ := hm h0
    have := xj_traj_buf_le i m; simp; omega
  · omega

theorem xj_split_last {α} (l : List α) (n : Nat) (h : n ≤ l.length) :
    ∃ a b, l = a ++ b ∧ b.length = n :=
  ⟨l.take (l.length - n), l.drop (l.length - n), by simp, by simp; omega⟩

theorem xj_split1 {α} {l : List α} (h : 1 ≤ l.length) : ∃ a v, l = a ++ [v] := by
  obtain ⟨a, b, rfl, hb⟩ := xj_split_last l 1 h
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hb
  exact ⟨a, v, rfl⟩

theorem xj_split2 {α} {l : List α} (h : 2 ≤ l.length) : ∃ r a b, l = r ++ [a, b] := by
  obtain ⟨r, t, rfl, ht⟩ := xj_split_last l 2 h
  match t, ht with
  | [a, b], _ => exact ⟨r, a, b, rfl⟩

theorem xj_split3 {α} {l : List α} (h : 3 ≤ l.length) : ∃ r a b c, l = r ++ [a, b, c] := by
  obtain ⟨r, t, rfl, ht⟩ := xj_split_last l 3 h
  match t, ht with
  | [a, b, c], _ => exact ⟨r, a, b, c, rfl⟩

theorem xj_effect_un {m : FnCode} {pc : Nat} (h1 : 27 ≤ m.byte pc) (h2 : m.byte pc ≤ 32) :
    m.effect pc = (1, 1) := by
  unfold FnCode.effect
  simp only [SafeJIT.Sep.Op.CONST, SafeJIT.Sep.Op.POP, SafeJIT.Sep.Op.DUP, SafeJIT.Sep.Op.DUP2,
    SafeJIT.Sep.Op.GET_LOCAL, SafeJIT.Sep.Op.SET_LOCAL, SafeJIT.Sep.Op.GET_GLOBAL,
    SafeJIT.Sep.Op.SET_GLOBAL, SafeJIT.Sep.Op.ADD, SafeJIT.Sep.Op.SNE, SafeJIT.Sep.Op.JMP,
    SafeJIT.Sep.Op.JMP_IF_FALSE, SafeJIT.Sep.Op.JMP_IF_TRUE, SafeJIT.Sep.Op.CALL, SafeJIT.Sep.Op.RETURN,
    SafeJIT.Sep.Op.NEW_ARRAY, SafeJIT.Sep.Op.GET_ELEM, SafeJIT.Sep.Op.SET_ELEM]
  repeat rw [if_neg (by omega)]

theorem xj_effect_bin {m : FnCode} {pc : Nat} (h1 : 8 ≤ m.byte pc) (h2 : m.byte pc ≤ 26) :
    m.effect pc = (2, 1) := by
  unfold FnCode.effect
  simp only [SafeJIT.Sep.Op.CONST, SafeJIT.Sep.Op.POP, SafeJIT.Sep.Op.DUP, SafeJIT.Sep.Op.DUP2,
    SafeJIT.Sep.Op.GET_LOCAL, SafeJIT.Sep.Op.SET_LOCAL, SafeJIT.Sep.Op.GET_GLOBAL,
    SafeJIT.Sep.Op.SET_GLOBAL, SafeJIT.Sep.Op.ADD, SafeJIT.Sep.Op.SNE, SafeJIT.Sep.Op.JMP,
    SafeJIT.Sep.Op.JMP_IF_FALSE, SafeJIT.Sep.Op.JMP_IF_TRUE, SafeJIT.Sep.Op.CALL, SafeJIT.Sep.Op.RETURN,
    SafeJIT.Sep.Op.NEW_ARRAY, SafeJIT.Sep.Op.GET_ELEM, SafeJIT.Sep.Op.SET_ELEM]
  repeat rw [if_neg (by omega)]
  rw [if_pos (by omega)]

theorem xj_opSize_1 {c : Nat} (h1 : 8 ≤ c) (h2 : c ≤ 32) : opSize c = 1 := by
  unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]

/-- Evaluate `effect`, `opSize` etc. at a known opcode. -/
macro "xjopsimp" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp +decide only [SafeJIT.Sep.FnCode.effect, SafeJIT.Sep.opSize, SafeJIT.Sep.opArgBytes,
    SafeJIT.Sep.Op.CONST, SafeJIT.Sep.Op.POP, SafeJIT.Sep.Op.DUP, SafeJIT.Sep.Op.DUP2,
    SafeJIT.Sep.Op.GET_LOCAL, SafeJIT.Sep.Op.SET_LOCAL, SafeJIT.Sep.Op.GET_GLOBAL,
    SafeJIT.Sep.Op.SET_GLOBAL, SafeJIT.Sep.Op.ADD, SafeJIT.Sep.Op.SNE, SafeJIT.Sep.Op.NEG,
    SafeJIT.Sep.Op.DEC, SafeJIT.Sep.Op.JMP, SafeJIT.Sep.Op.JMP_IF_FALSE, SafeJIT.Sep.Op.JMP_IF_TRUE,
    SafeJIT.Sep.Op.CALL, SafeJIT.Sep.Op.RETURN, SafeJIT.Sep.Op.NEW_ARRAY, SafeJIT.Sep.Op.GET_ELEM,
    SafeJIT.Sep.Op.SET_ELEM, SafeJIT.Sep.Op.GET_LENGTH, SafeJIT.Sep.Op.COUNT,
    if_true, if_false, true_or, or_true, false_or, or_false, Nat.sub_zero, Nat.add_zero, forall_const,
    true_implies, Nat.reduceAdd, ne_eq, not_false_eq_true, and_self, $hs,*] $(loc)?)

/-- The facts at the start of step `m`. -/
structure XSPre (ε : XJEnv) (m : Nat) (f : Regs) (ls st : List (BitVec 64)) : Prop where
  pc : (xjTraj ε.i m).1 < ε.i.fc.len
  d : ε.i.fc.depthAt (xjTraj ε.i m).1 = st.length
  r : XRegsOk ε f
  rip : f .RIP = jpc ε.B (xjTraj ε.i m).2.buf.length
  ls : ls.length = ε.i.fc.nlocals
  ok : (compile ε.i).failed = false
  wf : ε.i.fc.CodeWF
  tg : ε.i.fc.TgtWF ε.i.tgts
  len : (compile ε.i).buf.length < 2 ^ 31

theorem XSPre.setup {ε : XJEnv} {m : Nat} {f : Regs} {ls st : List (BitVec 64)} (P : XSPre ε m f ls st)
    {c : Nat} (hop : ε.i.fc.byte (xjTraj ε.i m).1 = c) :
    XStW (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2) ∧
    XCF ε.i (xjQ ε.i m) (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2)
      (jexec (genInsn (xjTraj ε.i m).1 c st.length) ε.i (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2)).2 ∧
    xjStepS ε.i m =
      (jexec (genInsn (xjTraj ε.i m).1 c st.length) ε.i (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2)).2 ∧
    (xjTraj ε.i (m + 1)).1 = (xjTraj ε.i m).1 + opSize c +
      (jexec (genInsn (xjTraj ε.i m).1 c st.length) ε.i (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2)).1 ∧
    ε.i.fc.InstWF (xjTraj ε.i m).1 st.length ∧
    f .RIP = jpc ε.B (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2).buf.length ∧
    xjQ ε.i m < 2 ^ 31 := by
  have hd0 : 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1 := by have := P.d; omega
  obtain ⟨-, -, hc, hbl, hq, -⟩ := xj_step_codeS P.ok P.wf P.len m P.pc hd0
  have hn := (xjtraj_succ_eq ε.i m P.pc (by omega)).2.2.2
  have hw := P.wf.2.2.2.2.2 (xjTraj ε.i m).1 hd0
  simp only [xjPostStub, xjPostStubG] at hn
  unfold xjStepS at hc
  rw [P.d, hop] at hc hn
  rw [P.d, Int.toNat_natCast] at hw
  refine ⟨xj_stw_pre ε.i m, hc, by unfold xjStepS; rw [P.d, hop], hn, hw, by rw [P.rip, hbl], hq⟩

section
variable [G : EngineGS] [HG : HeapGS]

/-- What remains to be shown for step `m`. -/
def XSGoal (ε : XJEnv) (Φ : Byte → IP) (m : Nat) (f : Regs) (ls st : List (BitVec 64)) : IP := iprop(
  xjCtx ε Φ -∗ □ ▷ (∀ m', XSS ε Φ m') -∗
  □ (∀ n : Nat, ⌜ε.i.fc.depthAt (xjTraj ε.i (m + 1)).1 = (n : Int)⌝ -∗
    ∀ HG1 : HeapGS, xjCtx (HG := HG1) ε Φ -∗ xjKF (HG := HG1) ε Φ (xjStepS ε.i m) n) -∗
  xtyOk (xjPreInsn (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2) ls st -∗ xjRes ε Φ ls st -∗
  ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }})

variable [SafeJIT.Holds xwp_exit.Stmt]
variable [SafeJIT.Holds xwp_POP.Stmt]
variable [SafeJIT.Holds xwp_DUP2.Stmt]
variable [SafeJIT.Holds xwp_GET_LOCAL.Stmt]
variable [SafeJIT.Holds xwp_SET_LOCAL.Stmt]
variable [SafeJIT.Holds xwp_GET_GLOBAL.Stmt]
variable [SafeJIT.Holds xwp_SET_GLOBAL.Stmt]
variable [SafeJIT.Holds xwp_CONST.Stmt]
variable [SafeJIT.Holds xwp_JMP.Stmt]
variable [SafeJIT.Holds xwp_RETURN.Stmt]
variable [SafeJIT.Holds xwp_CJ.Stmt]
variable [SafeJIT.Holds xwp_CALL.Stmt]
variable [SafeJIT.Holds xwp_NEW_ARRAY.Stmt]
variable [SafeJIT.Holds xwp_GET_ELEM.Stmt]
variable [SafeJIT.Holds xwp_SET_ELEM.Stmt]
variable [SafeJIT.Holds xwp_GET_LENGTH.Stmt]
variable [SafeJIT.Holds xwp_NEW_OBJECT.Stmt]
variable [SafeJIT.Holds xwp_GET_PROP.Stmt]
variable [SafeJIT.Holds xwp_SET_PROP.Stmt]
variable [SafeJIT.Holds xwp_NOFB.Stmt]
variable [SafeJIT.Holds xwp_BinN.Stmt]
variable [SafeJIT.Holds xwp_BinF.Stmt]
variable [SafeJIT.Holds xwp_Un.Stmt]
variable {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)}

theorem XSG_CONST {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.CONST) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  obtain ⟨-, -, -, -, hms, -, hu, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hms hu hnx en
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(by rw [en, hnx]; try omega) %HG Hj
  iapply (xwp_CONST P.r hrip P.ls hu (by omega) hs hc) $$ Hj K Ht R HV

theorem XSG_POP {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.POP) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hms hnx en
  obtain ⟨st, v, rfl⟩ := xj_split1 hp
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %st.length %(by rw [en, hnx]; try simp) %HG Hj
  iapply (xwp_POP P.r hrip P.ls) $$ Hj K Ht R HV

theorem XSG_DUP {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.DUP) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hms hnx en
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(by rw [en, hnx]; try omega) %HG Hj
  iapply (xj_wp_DUP P.r hrip P.ls (by omega) (by omega) hs hc) $$ Hj K Ht R HV

theorem XSG_DUP2 {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.DUP2) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hms hnx en
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 2) %(by rw [en, hnx]; try omega) %HG Hj
  iapply (xwp_DUP2 P.r hrip P.ls (by omega) (by omega) hs hc) $$ Hj K Ht R HV

theorem XSG_GET_LOCAL {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.GET_LOCAL) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, hu, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hms hu hnx en
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(by rw [en, hnx]; try omega) %HG Hj
  iapply (xwp_GET_LOCAL P.r hrip P.ls (by rw [P.ls]; exact hu) (by omega) hs hc) $$ Hj K Ht R HV

theorem XSG_SET_LOCAL {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.SET_LOCAL) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  obtain ⟨-, -, hp, -, -, -, -, hu, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hu hnx en
  obtain ⟨st, v, rfl⟩ := xj_split1 hp
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %st.length %(by rw [en, hnx]; try simp) %HG Hj
  iapply (xwp_SET_LOCAL P.r hrip P.ls (by rw [P.ls]; exact hu) hs hc) $$ Hj K Ht R HV

theorem XSG_GET_GLOBAL {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.GET_GLOBAL) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, -, hu, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hms hu hnx en
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(by rw [en, hnx]; try omega) %HG Hj
  iapply (xwp_GET_GLOBAL P.r hrip P.ls hu (by omega) hs hc) $$ Hj K Ht R HV

theorem XSG_SET_GLOBAL {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.SET_GLOBAL) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  obtain ⟨-, -, hp, -, -, -, -, -, hu, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hu hnx en
  obtain ⟨st, v, rfl⟩ := xj_split1 hp
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %st.length %(by rw [en, hnx]; try simp) %HG Hj
  iapply (xwp_SET_GLOBAL P.r hrip P.ls hu hs hc) $$ Hj K Ht R HV

theorem XSG_JMP {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.JMP) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  obtain ⟨-, -, -, -, -, -, -, -, -, hj, -, -⟩ := hw
  xjopsimp [hop] at hj
  have ht := P.tg _ (by rw [P.d]; omega) (Or.inl hop)
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave J := xj_KJ_of ht $$ IH
  iapply (xwp_JMP P.r hrip P.ls (by rw [hj]; try simp)
    (xj_lab_lt P.len (xj_depthAt_nonneg (by rw [hj]; omega))) hs hc) $$ Hj J R HV

theorem XSG_CJ {m : Nat} {f : Regs} (P : XSPre ε m f ls st) {c : Nat}
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = c) (hc' : c = Sep.Op.JMP_IF_FALSE ∨ c = Sep.Op.JMP_IF_TRUE)
    (hfb : fbAt ε.i (xjTraj ε.i m).1 ≠ 0) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, hq⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, hj, hnx, -⟩ := hw
  rw [xj_ret0_nb (by rcases hc' with rfl | rfl <;> decide)] at en
  have ht := P.tg _ (by rw [P.d]; omega) (Or.inr (hop ▸ hc'))
  rcases hc' with rfl | rfl <;> xjopsimp [hop] at hp hj hnx en <;>
  · obtain ⟨st, v, rfl⟩ := xj_split1 hp
    simp only [List.length_append, List.length_singleton] at hm0 hnx hj
    have hD := xj_KD_step (Φ := Φ) m P.pc P.d P.ls; rw [eS] at hD
    unfold XSGoal; rw [eS]
    iintro #Hj #IH #HK #Ht R HV
    ihave D := hD $$ Hj
    ihave K := HK $$ %st.length %(by rw [en, hnx]; try omega) %HG Hj
    ihave J := xj_KJ_of ht $$ IH
    iapply (xwp_CJ (by simp) hfb P.r hrip P.ls (by rw [hj]; try omega) (by omega)
      (xj_lab_lt P.len (xj_depthAt_nonneg (by rw [hj]; omega))) hq hs hc) $$ Hj D K J Ht R HV

theorem XSG_RETURN {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.RETURN) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  obtain ⟨-, -, hp, -, -, -, -, -, -, -, -, -⟩ := hw
  xjopsimp [hop] at hp
  obtain ⟨st, v, rfl⟩ := xj_split1 hp
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  iclear HV
  iapply (xwp_RETURN P.r hrip P.ls hs (xj_pre_epi _ _)
    (by rw [xj_pre_epi]; exact xj_epi_lt P.ok P.len) hc) $$ Hj R

theorem XSG_CALL {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.CALL) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hms hnx en
  obtain ⟨st, b, rfl, hb⟩ := xj_split_last st _ hp
  obtain ⟨c, args, rfl⟩ : ∃ c args, b = c :: args := by
    cases b with
    | nil => simp at hb
    | cons c args => exact ⟨c, args, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hb
  simp only [List.length_append, List.length_cons, hb] at hm0 hms hnx
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(by rw [en, hnx]; try omega)
  iapply (xwp_CALL hb.symm P.r hrip P.ls (by omega) hs hc) $$ Hj K Ht R HV

theorem XSG_NA {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.NEW_ARRAY) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hms hnx en
  obtain ⟨st, es, rfl, hes⟩ := xj_split_last st _ hp
  simp only [List.length_append, hes] at hm0 hms hnx
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(by rw [en, hnx]; try omega) %HG Hj
  iapply (xwp_NEW_ARRAY hes.symm P.r hrip P.ls (by omega) (by omega) hs hc) $$ Hj K Ht R HV

theorem XSG_NOFB {m : Nat} {f : Regs} (P : XSPre ε m f ls st) {c : Nat}
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = c) (h : collectsFeedback c ∧ fbAt ε.i (xjTraj ε.i m).1 = 0) :
    ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, -, -, hrip, hq⟩ := P.setup hop
  have hD := xj_KD_step (Φ := Φ) m P.pc P.d P.ls; rw [eS] at hD
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave D := hD $$ Hj
  iapply (xwp_NOFB h hq P.r hrip hs hc) $$ Hj D R

theorem XSG_GL {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.GET_LENGTH) (hfb : fbAt ε.i (xjTraj ε.i m).1 ≠ 0) :
    ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, hq⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hnx en
  obtain ⟨st, a, rfl⟩ := xj_split1 hp
  simp only [List.length_append, List.length_singleton] at hm0 hnx
  have hD := xj_KD_step (Φ := Φ) m P.pc P.d P.ls; rw [eS] at hD
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %(st.length + 1) %(by rw [en, hnx]; try omega) %HG Hj
  iapply (xwp_GET_LENGTH hfb P.r hrip P.ls (by omega) hq hs hc) $$ Hj D K Ht R HV

theorem XSG_GE {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.GET_ELEM) (hfb : fbAt ε.i (xjTraj ε.i m).1 ≠ 0) :
    ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, hq⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hnx en
  obtain ⟨st, a, b, rfl⟩ := xj_split2 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hm0 hnx
  have hD := xj_KD_step (Φ := Φ) m P.pc P.d P.ls; rw [eS] at hD
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %(st.length + 1) %(by rw [en, hnx]; try omega) %HG Hj
  iapply (xwp_GET_ELEM hfb P.r hrip P.ls (by omega) hq hs hc) $$ Hj D K Ht R HV

theorem XSG_SE {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.SET_ELEM) (hfb : fbAt ε.i (xjTraj ε.i m).1 ≠ 0) :
    ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, hq⟩ := P.setup hop
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hnx en
  obtain ⟨st, a, b, v, rfl⟩ := xj_split3 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hm0 hnx
  have hD := xj_KD_step (Φ := Φ) m P.pc P.d P.ls; rw [eS] at hD
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %(st.length + 1) %(by rw [en, hnx]; try omega) %HG Hj
  iapply (xwp_SET_ELEM hfb P.r hrip P.ls (by omega) hq hs hc) $$ Hj D K Ht R HV

theorem XSG_NO {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.NEW_OBJECT) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  obtain ⟨-, -, -, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hms hnx en
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(by rw [en, hnx]; try omega) %HG Hj
  iapply (xwp_NEW_OBJECT hop P.r hrip P.ls (by omega) hs hc) $$ Hj K Ht R HV

theorem XSG_GP {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.GET_PROP) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  have hd : 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1 := by rw [P.d]; omega
  obtain ⟨-, hp, hnx, hms, -⟩ := gp_wf hop hw
  rw [xj_ret0_nb (by decide)] at en
  obtain ⟨st, v, rfl⟩ := xj_split1 hp
  simp only [List.length_append, List.length_singleton] at hms hnx
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(by rw [en]; xjopsimp []; simpa using hnx) %HG Hj
  iapply (xwp_GET_PROP hop hd P.r hrip P.ls hms hs hc) $$ Hj K Ht R HV

theorem XSG_SP {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.SET_PROP) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, -⟩ := P.setup hop
  have hd : 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1 := by rw [P.d]; omega
  have hms : st.length ≤ ε.i.fc.maxStack := hw.2.2.2.1
  obtain ⟨-, hp, hnx, -⟩ := sp_wf hop hw
  rw [xj_ret0_nb (by decide)] at en
  obtain ⟨st, o, w, rfl⟩ := xj_split2 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hms hnx
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave K := HK $$ %(st.length + 1) %(by rw [en]; xjopsimp []; simpa using hnx) %HG Hj
  iapply (xwp_SET_PROP hop hd P.r hrip P.ls hms hs hc) $$ Hj K Ht R HV

theorem XSG_Un {m : Nat} {f : Regs} (P : XSPre ε m f ls st) {c : Nat}
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = c) (h1 : 27 ≤ c) (h2 : c ≤ 32)
    (hfb : fbAt ε.i (xjTraj ε.i m).1 ≠ 0) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, hc, eS, en, hw, hrip, hq⟩ := P.setup hop
  obtain ⟨-, -, hp, -, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by simp [isBinop, SafeJIT.Sep.Op.ADD, SafeJIT.Sep.Op.SNE]; omega)] at en
  have he := xj_effect_un (m := ε.i.fc) (pc := (xjTraj ε.i m).1) (by omega) (by omega)
  simp only [he, hop, xj_opSize_1 (by omega : 8 ≤ c) h2] at hp hnx en
  have hnx := hnx ⟨by simp [SafeJIT.Sep.Op.JMP]; omega, by simp [SafeJIT.Sep.Op.RETURN]; omega⟩
  have hD := xj_KD_step (Φ := Φ) m P.pc P.d P.ls; rw [eS] at hD
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %st.length %(by rw [en, hnx]; try omega) %HG Hj
  iapply (xwp_Un h1 h2 hfb hp hq P.r hrip P.ls hs hc) $$ Hj K D Ht R HV

theorem XSG_BinN {m : Nat} {f : Regs} (P : XSPre ε m f ls st) {c : Nat}
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = c) (h1 : 8 ≤ c) (h2 : c ≤ 26)
    (hfb : fbAt ε.i (xjTraj ε.i m).1 ≠ 0) (hn : ¬ xbFused ε.i (xjTraj ε.i m).1 c) :
    ⊢ XSGoal ε Φ m f ls st := by
  have hb : isBinop c := by simp [isBinop, SafeJIT.Sep.Op.ADD, SafeJIT.Sep.Op.SNE]; omega
  obtain ⟨hs, hc, eS, en, hw, hrip, hq⟩ := P.setup hop
  obtain ⟨-, -, hp, -, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_genInsn_ret0 (fun h => hn h.2.2)] at en
  have he := xj_effect_bin (m := ε.i.fc) (pc := (xjTraj ε.i m).1) (by omega) (by omega)
  simp only [he, hop, xj_opSize_1 (by omega : 8 ≤ c) (by omega)] at hp hnx en
  have hnx := hnx ⟨by simp [SafeJIT.Sep.Op.JMP]; omega, by simp [SafeJIT.Sep.Op.RETURN]; omega⟩
  have hD := xj_KD_step (Φ := Φ) m P.pc P.d P.ls; rw [eS] at hD
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %(st.length - 1) %(by rw [en, hnx]; omega) %HG Hj
  iapply (xwp_BinN hb hfb hn hp hq P.r hrip P.ls hs hc) $$ Hj K D Ht R HV

theorem XSG_BinF {m : Nat} {f : Regs} (P : XSPre ε m f ls st) {c : Nat}
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = c) (h1 : 8 ≤ c) (h2 : c ≤ 26)
    (hfb : fbAt ε.i (xjTraj ε.i m).1 ≠ 0) (hu : xbFused ε.i (xjTraj ε.i m).1 c) :
    ⊢ XSGoal ε Φ m f ls st := by
  have hb : isBinop c := by simp [isBinop, SafeJIT.Sep.Op.ADD, SafeJIT.Sep.Op.SNE]; omega
  obtain ⟨hs, hc, eS, en, hw, hrip, hq⟩ := P.setup hop
  obtain ⟨-, -, hp, -, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [jexec_genInsn_binF hb hfb hu] at en
  have h1' := xj_opSize_1 (by omega : 8 ≤ c) (by omega)
  have he := xj_effect_bin (m := ε.i.fc) (pc := (xjTraj ε.i m).1) (by omega) (by omega)
  simp only [he, hop, h1'] at hp hnx en
  have hnx := hnx ⟨by simp [SafeJIT.Sep.Op.JMP]; omega, by simp [SafeJIT.Sep.Op.RETURN]; omega⟩
  obtain ⟨-, hl1, hj1, -⟩ := id hu
  rw [h1'] at hl1 hj1
  have hw1 := P.wf.2.2.2.2.2 ((xjTraj ε.i m).1 + 1) (by rw [hnx]; omega)
  rw [hnx] at hw1
  obtain ⟨-, -, -, -, -, -, -, -, -, hj, hnx1, -⟩ := hw1
  have ht := P.tg ((xjTraj ε.i m).1 + 1) (by rw [hnx]; omega) (Or.inr hj1)
  have hk : ε.i.fc.depthAt (xjTraj ε.i (m + 1)).1 = ((st.length - 2 : Nat) : Int) ∧
      ε.i.fc.depthAt (ε.i.fc.u16 ((xjTraj ε.i m).1 + 1 + 1)) = ((st.length - 2 : Nat) : Int) := by
    rcases hj1 with h | h <;> xjopsimp [h] at hj hnx1 en <;> refine ⟨by rw [en]; rw [hnx1]; omega, by rw [hj]; omega⟩
  have hD := xj_KD_step (Φ := Φ) m P.pc P.d P.ls; rw [eS] at hD
  unfold XSGoal; rw [eS]
  iintro #Hj #IH #HK #Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %(st.length - 2) %hk.1 %HG Hj
  ihave J := xj_KJ_of ht $$ IH
  iapply (xwp_BinF hb hfb hu hp hk.2 hq P.r hrip P.ls hs hc) $$ Hj K J D Ht R HV

/-- The dispatch over the opcode. -/
theorem XSG_all {m : Nat} {f : Regs} (P : XSPre ε m f ls st) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨c, hop⟩ : ∃ c, ε.i.fc.byte (xjTraj ε.i m).1 = c := ⟨_, rfl⟩
  have hlt : c < 45 := by
    have := (P.wf.2.2.2.2.2 (xjTraj ε.i m).1 (by rw [P.d]; omega)).1
    rw [hop] at this; exact this
  by_cases hP : 42 ≤ c
  · obtain rfl | rfl | rfl : c = 42 ∨ c = 43 ∨ c = 44 := by omega
    · exact XSG_NO P hop
    · exact XSG_GP P hop
    · exact XSG_SP P hop
  have hlt : c < 42 := by omega
  by_cases hB : 8 ≤ c ∧ c ≤ 26
  · by_cases h0 : fbAt ε.i (xjTraj ε.i m).1 = 0
    · exact XSG_NOFB P hop ⟨by simp [collectsFeedback, isBinop, SafeJIT.Sep.Op.ADD, SafeJIT.Sep.Op.SNE]; omega, h0⟩
    by_cases hu : xbFused ε.i (xjTraj ε.i m).1 c
    · exact XSG_BinF P hop hB.1 hB.2 h0 hu
    · exact XSG_BinN P hop hB.1 hB.2 h0 hu
  by_cases hU : 27 ≤ c ∧ c ≤ 32
  · by_cases h0 : fbAt ε.i (xjTraj ε.i m).1 = 0
    · exact XSG_NOFB P hop ⟨by simp [collectsFeedback, SafeJIT.Sep.Op.NEG, SafeJIT.Sep.Op.DEC]; omega, h0⟩
    · exact XSG_Un P hop hU.1 hU.2 h0
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 33 ∨ c = 34 ∨ c = 35 ∨
    c = 36 ∨ c = 37 ∨ c = 38 ∨ c = 39 ∨ c = 40 ∨ c = 41 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact XSG_CONST P hop
  · exact XSG_POP P hop
  · exact XSG_DUP P hop
  · exact XSG_DUP2 P hop
  · exact XSG_GET_LOCAL P hop
  · exact XSG_SET_LOCAL P hop
  · exact XSG_GET_GLOBAL P hop
  · exact XSG_SET_GLOBAL P hop
  · exact XSG_JMP P hop
  all_goals first
    | exact XSG_CALL P hop
    | exact XSG_RETURN P hop
    | exact XSG_NA P hop
    | skip
  all_goals by_cases h0 : fbAt ε.i (xjTraj ε.i m).1 = 0
  all_goals first
    | exact XSG_NOFB P hop ⟨by decide, h0⟩
    | exact XSG_CJ P hop (by decide) h0
    | exact XSG_GE P hop h0
    | exact XSG_SE P hop h0
    | exact XSG_GL P hop h0

theorem xjHK_of {m : Nat} (hpc : (xjTraj ε.i m).1 < ε.i.fc.len) (hd0 : 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1) :
    ⊢ □ (∀ HG1 : HeapGS, xjCtx (HG := HG1) ε Φ -∗ XSS (HG := HG1) ε Φ (m + 1)) -∗
      □ (∀ n : Nat, ⌜ε.i.fc.depthAt (xjTraj ε.i (m + 1)).1 = (n : Int)⌝ -∗
        ∀ HG1 : HeapGS, xjCtx (HG := HG1) ε Φ -∗ xjKF (HG := HG1) ε Φ (xjStepS ε.i m) n) := by
  iintro #HS !> %n %hn %HG1 #Hj1
  ihave #HS1 := HS $$ %HG1 Hj1
  iapply (xj_KF_step (HG := HG1) m hpc hd0 n hn) $$ Hj1 HS1

/-- One step of the main loop, given the next in any heap epoch. -/
theorem xSS_step (m : Nat) : ⊢ xjCtx ε Φ -∗ □ ▷ (∀ m', XSS ε Φ m') -∗
    □ (∀ HG1 : HeapGS, xjCtx (HG := HG1) ε Φ -∗ XSS (HG := HG1) ε Φ (m + 1)) -∗ XSS ε Φ m := by
  iintro #Hj #IH #HS
  ihave %⟨hok, hwf, htg, hlen, -⟩ := xj_ctx_facts $$ Hj
  by_cases hp : (xjTraj ε.i m).1 < ε.i.fc.len ∧ 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1
  rotate_left
  · unfold XSS
    iintro !> %f %ls %st %⟨hpc, hd, -⟩
    exact absurd ⟨hpc, by omega⟩ hp
  ihave #HK := xjHK_of (Φ := Φ) hp.1 hp.2 $$ HS
  unfold XSS
  iintro !> %f %ls %st %⟨hpc, hd, hr, hf, hls⟩ #Ht R HV
  have P : XSPre ε m f ls st := ⟨hpc, hd, hr, hf, hls, hok, hwf, htg, hlen⟩
  have hG := XSG_all (Φ := Φ) P
  unfold XSGoal XSS at hG
  iapply hG $$ Hj IH HK Ht R HV

omit HG in
theorem xSS_ind (k : Nat) : ∀ m, ε.i.fc.len - (xjTraj ε.i m).1 ≤ k → ∀ HG0 : HeapGS,
    ⊢ xjCtx (HG := HG0) ε Φ -∗
      □ ▷ (∀ (HG1 : HeapGS) m', xjCtx (HG := HG1) ε Φ -∗ XSS (HG := HG1) ε Φ m') -∗
      XSS (HG := HG0) ε Φ m := by
  induction k with
  | zero =>
    intro m hk HG0
    iintro #Hj #IH
    unfold XSS
    iintro !> %f %ls %st %⟨hpc, -⟩
    exact absurd hpc (by omega)
  | succ k ih =>
    intro m hk HG0
    by_cases hp : (xjTraj ε.i m).1 < ε.i.fc.len ∧ 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1
    · have hn := (xjtraj_succ_eq ε.i m hp.1 (by omega)).2.2.2
      have : 1 ≤ opSize (ε.i.fc.byte (xjTraj ε.i m).1) := by unfold opSize; omega
      iintro #Hj #IH
      ihave #HS : □ (∀ HG1 : HeapGS, xjCtx (HG := HG1) ε Φ -∗ XSS (HG := HG1) ε Φ (m + 1)) $$ []
      · iintro !> %HG1 #Hj1
        iapply (ih (m + 1) (by omega) HG1) $$ Hj1 IH
      ihave #IH0 : ▷ (∀ m', XSS (HG := HG0) ε Φ m') $$ []
      · inext; iintro %m'; iapply IH $$ %HG0 %m' Hj
      iapply (xSS_step (HG := HG0) m) $$ Hj IH0 HS
    · iintro #Hj #IH
      unfold XSS
      iintro !> %f %ls %st %⟨hpc, hd, -⟩
      exact absurd ⟨hpc, by omega⟩ hp

omit HG in
/-- **Every step of the main loop meets its specification**, in every heap epoch. -/
theorem xSS_allG : ⊢ ∀ (HG1 : HeapGS) m, xjCtx (HG := HG1) ε Φ -∗ XSS (HG := HG1) ε Φ m := by
  iloeb as IH
  iintro %HG1 %m #Hj
  iapply (xSS_ind _ m (Nat.le_refl _) HG1) $$ Hj IH

spec_holds XSS_all := by
  iintro #Hj %m
  iapply (xSS_allG (ε := ε) (Φ := Φ)) $$ %HG %m Hj

end

end SafeJIT.X86.Jit
