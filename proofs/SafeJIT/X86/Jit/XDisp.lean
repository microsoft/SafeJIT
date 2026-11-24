import SafeJIT.X86.Jit.XDispBase
import SafeJIT.X86.Jit.Intf.XOps
import SafeJIT.X86.Jit.XBinOps
import SafeJIT.X86.Jit.XBinExec
import SafeJIT.X86.Jit.Intf.XOps2

set_option linter.unusedSectionVars false

/-! # x86 JIT dispatch: the code of every step of the main loop

`XSS_all` by Löb induction over the steps of the main loop, dispatching on the opcode to the
per-opcode rules (`Jit/Intf/XOps.lean`, `Jit/Intf/XOps2.lean`, `Jit/Intf/XBinOps.lean`, and
`xwp_DUP`), as in RV64's `SafeJIT.Jit.Dispatch`. -/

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

theorem xj_epi_lt {i : JIn} (hf : (compile i).failed = false) (hlen : (compile i).buf.length < 2 ^ 31) :
    (xjStart i).epilogue < 2 ^ 31 := by
  have := (xj_seg_epi i hf).le; omega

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

/-! ## `virtKeep` -/

/-- `virtKeep` as a function of the type state `sty`. -/
def xvkF (i : JIn) (sty : List Nat) (pc op : Nat) (d : Int) : Int :=
  if collectsFeedback op ∧ fbAt i pc = 0 then -1
  else if op = Sep.Op.CONST ∨ op = Sep.Op.POP ∨ op = Sep.Op.DUP ∨ op = Sep.Op.DUP2 ∨
      op = Sep.Op.GET_LOCAL ∨ op = Sep.Op.SET_LOCAL ∨ op = Sep.Op.GET_GLOBAL ∨
      op = Sep.Op.SET_GLOBAL then d
  else if op = Sep.Op.JMP_IF_FALSE ∨ op = Sep.Op.JMP_IF_TRUE then
    (if strategy i pc = S_BOOL ∨ strategy i pc = S_INT ∨ sty.getD (d - 1).toNat 0 = AT_BOOL then 1 else -1)
  else if op = Sep.Op.GET_ELEM ∨ op = Sep.Op.SET_ELEM ∨ op = Sep.Op.GET_LENGTH then
    (if strategy i pc = S_ARRAY then d else -1)
  else if op = Sep.Op.JMP ∨ op = Sep.Op.CALL ∨ op = Sep.Op.RETURN ∨ op = Sep.Op.NEW_ARRAY ∨
      (42 ≤ op ∧ op ≤ 44) then -1
  else if isBinop op then
    (if strategy i pc ≠ S_INT ∧ strategy i pc ≠ S_DOUBLE then -1
     else if isCompare op ∧ pc + opSize op < i.fc.len ∧
        (i.fc.byte (pc + opSize op) = Sep.Op.JMP_IF_FALSE ∨ i.fc.byte (pc + opSize op) = Sep.Op.JMP_IF_TRUE) ∧
        i.tgts.getD (pc + opSize op) 0 = 0 then 2
     else d)
  else if strategy i pc = S_INT ∨ strategy i pc = S_BOOL ∨ strategy i pc = S_DOUBLE then d else -1

theorem xjexec_virtKeep_fst (pc op : Nat) (d : Int) (i : JIn) (s : JS) :
    (jexec (virtKeep pc op d) i s).1 = xvkF i s.stype pc op d := by
  simp only [virtKeep, xvkF, jexec_bind, jexec_read, jexec_get, xjexec_ite, jexec_pure, stypeAt, xjexec_map_get]
  repeat' split
  all_goals first | rfl | (simp_all [jexec_bind, jexec_get, jexec_pure, xjexec_map_get]) | skip

theorem xjKeepC_neg {k : Int} (h : k < 0) : xjKeepC k = 0 := by
  unfold xjKeepC; simp only [NPOOL]; repeat' split
  all_goals omega
theorem xjKeepC_le_self {k : Int} (h : 0 ≤ k) : xjKeepC k ≤ k := by
  unfold xjKeepC; simp only [NPOOL]; repeat' split
  all_goals omega

theorem XSt.keep_eq (i : JIn) (p : Nat × JS) :
    XSt.keep i p = xvkF i (XSt.s0 i p).stype p.1 (i.fc.byte p.1) (i.fc.depthAt p.1) :=
  xjexec_virtKeep_fst _ _ _ _ _

theorem XSt.pb1_ge (i : JIn) (p : Nat × JS) :
    i.fc.depthAt p.1 - xjKeepC (XSt.keep i p) ≤ (XSt.pb1 i p : Int) := by
  unfold XSt.pb1; split <;> omega

section VK
variable {i : JIn} {sty : List Nat} {pc op : Nat} {d : Int}

macro "xvkcf" : tactic => `(tactic| (simp only [collectsFeedback, isBinop, Sep.Op.ADD, Sep.Op.SNE, Sep.Op.NEG,
  Sep.Op.DEC, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH,
  Sep.Op.JMP, Sep.Op.CALL, Sep.Op.RETURN, Sep.Op.NEW_ARRAY, decide_eq_true_eq, Bool.or_eq_true,
  Bool.decide_or, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at *; omega))
macro "xvkop" : tactic => `(tactic| (simp only [Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP, Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, Sep.Op.JMP, Sep.Op.CALL, Sep.Op.RETURN, Sep.Op.NEW_ARRAY, isBinop, Sep.Op.ADD, Sep.Op.SNE, decide_eq_true_eq, Bool.and_eq_true] at *; omega))

instance (i : JIn) (pc op : Nat) : Decidable (xbFused i pc op) := by unfold xbFused; infer_instance

theorem xvkF_nofb (h : collectsFeedback op ∧ fbAt i pc = 0) : xvkF i sty pc op d = -1 := by
  unfold xvkF; rw [if_pos h]
theorem xvkF_simple (h : op ≤ 7) : xvkF i sty pc op d = d := by
  unfold xvkF; rw [if_neg (fun h' => by have := h'.1; revert this; xvkcf), if_pos (by xvkop)]
theorem xvkF_cj (h : op = Sep.Op.JMP_IF_FALSE ∨ op = Sep.Op.JMP_IF_TRUE) (hfb : fbAt i pc ≠ 0) :
    xvkF i sty pc op d = if strategy i pc = S_BOOL ∨ strategy i pc = S_INT ∨
      sty.getD (d - 1).toNat 0 = AT_BOOL then 1 else -1 := by
  unfold xvkF; rw [if_neg (fun h' => hfb h'.2), if_neg (by xvkop), if_pos h]
theorem xvkF_arr (h : op = Sep.Op.GET_ELEM ∨ op = Sep.Op.SET_ELEM ∨ op = Sep.Op.GET_LENGTH)
    (hfb : fbAt i pc ≠ 0) : xvkF i sty pc op d = if strategy i pc = S_ARRAY then d else -1 := by
  unfold xvkF; rw [if_neg (fun h' => hfb h'.2), if_neg (by xvkop), if_neg (by xvkop), if_pos h]
theorem xvkF_m1 (h : op = Sep.Op.JMP ∨ op = Sep.Op.CALL ∨ op = Sep.Op.RETURN ∨ op = Sep.Op.NEW_ARRAY ∨
    (42 ≤ op ∧ op ≤ 44)) : xvkF i sty pc op d = -1 := by
  unfold xvkF; rw [if_neg (fun h' => by have := h'.1; revert this; xvkcf), if_neg (by xvkop), if_neg (by xvkop),
    if_neg (by xvkop), if_pos h]
theorem xvkF_bin (h1 : 8 ≤ op) (h2 : op ≤ 26) (hfb : fbAt i pc ≠ 0) :
    xvkF i sty pc op d = if strategy i pc ≠ S_INT ∧ strategy i pc ≠ S_DOUBLE then -1
      else if xbFused i pc op then 2 else d := by
  unfold xvkF xbFused; rw [if_neg (fun h' => hfb h'.2), if_neg (by xvkop), if_neg (by xvkop), if_neg (by xvkop),
    if_neg (by xvkop), if_pos (by xvkop)]
  congr
theorem xvkF_un (h1 : 27 ≤ op) (h2 : op ≤ 32) (hfb : fbAt i pc ≠ 0) :
    xvkF i sty pc op d = if strategy i pc = S_INT ∨ strategy i pc = S_BOOL ∨ strategy i pc = S_DOUBLE then d
      else -1 := by
  unfold xvkF; rw [if_neg (fun h' => hfb h'.2), if_neg (by xvkop), if_neg (by xvkop), if_neg (by xvkop),
    if_neg (by xvkop), if_neg (by xvkop)]
end VK

/-- A non-virtual op: nothing is pending at its start. -/
theorem xj_nv {s : JS} {k : Int} {n : Nat} (hk : k = -1) (hvt : s.virt = decide (0 ≤ k))
    (hpb : (n : Int) - xjKeepC k ≤ s.pb) : s.virt = false ∧ n ≤ s.pb := by
  subst hk
  refine ⟨by rw [hvt]; decide, ?_⟩
  rw [xjKeepC_neg (by decide)] at hpb; omega

/-! ## The start of the op's code -/

/-- The facts at the start of the op's code in step `m` (after the flush of the slots the op
can't take pending). -/
structure XSPre (ε : XJEnv) (m : Nat) (f : Regs) (ls st : List (BitVec 64)) : Prop where
  pc : (xjTraj ε.i m).1 < ε.i.fc.len
  d : ε.i.fc.depthAt (xjTraj ε.i m).1 = st.length
  r : XRegsOk ε f ls
  rip : f .RIP = jpc ε.B (XSt.sP ε.i (xjTraj ε.i m)).buf.length
  ls : ls.length = ε.i.fc.nlocals
  ok : (compile ε.i).failed = false
  wf : ε.i.fc.CodeWF
  tg : ε.i.fc.TgtWF ε.i.tgts
  len : (compile ε.i).buf.length < 2 ^ 31

theorem XSPre.setup {ε : XJEnv} {m : Nat} {f : Regs} {ls st : List (BitVec 64)} (P : XSPre ε m f ls st)
    {c : Nat} (hop : ε.i.fc.byte (xjTraj ε.i m).1 = c) :
    XStW (XSt.sP ε.i (xjTraj ε.i m)) ∧
    XSt.S1 ε.i (xjTraj ε.i m) =
      (jexec (genInsn (xjTraj ε.i m).1 c st.length) ε.i (XSt.sP ε.i (xjTraj ε.i m))).2 ∧
    (xjTraj ε.i (m + 1)).1 = (xjTraj ε.i m).1 + opSize c +
      (jexec (genInsn (xjTraj ε.i m).1 c st.length) ε.i (XSt.sP ε.i (xjTraj ε.i m))).1 ∧
    ε.i.fc.InstWF (xjTraj ε.i m).1 st.length ∧
    XVOk ε.i (XSt.sP ε.i (xjTraj ε.i m)) st.length ∧
    (XSt.sP ε.i (xjTraj ε.i m)).virt =
      decide (0 ≤ xvkF ε.i (XSt.sP ε.i (xjTraj ε.i m)).stype (xjTraj ε.i m).1 c st.length) ∧
    (st.length : Int) - xjKeepC (xvkF ε.i (XSt.sP ε.i (xjTraj ε.i m)).stype (xjTraj ε.i m).1 c st.length) ≤
      (XSt.sP ε.i (xjTraj ε.i m)).pb ∧
    (XSt.S1 ε.i (xjTraj ε.i m)).virt = (XSt.sP ε.i (xjTraj ε.i m)).virt := by
  have hd0 : 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1 := by have := P.d; omega
  obtain ⟨-, -, -, -, -, hsP, -⟩ := xj_step_code P.ok m P.pc (by omega)
  have hW0 := xj_stw_body P.ok m P.pc hd0
  have hke := XSt.keep_eq ε.i (xjTraj ε.i m)
  have hpb := XSt.pb1_ge ε.i (xjTraj ε.i m)
  have hln := XSt.ln_sP ε.i (xjTraj ε.i m) (xj_ln_traj ε.i m)
  have eP := XSt.sP_eq ε.i (xjTraj ε.i m)
  have hn := (xjtraj_succ_eq ε.i m P.pc (by omega)).2.2.2
  rw [xjpostStub_eq] at hn
  have hw := P.wf.2.2.2.2.2 (xjTraj ε.i m).1 hd0
  have hst : (XSt.sP ε.i (xjTraj ε.i m)).stype = (XSt.s0 ε.i (xjTraj ε.i m)).stype := by rw [eP]
  have hpbe : (XSt.sP ε.i (xjTraj ε.i m)).pb = XSt.pb1 ε.i (xjTraj ε.i m) := by rw [eP]
  have hve : (XSt.sP ε.i (xjTraj ε.i m)).virt = decide (0 ≤ XSt.keep ε.i (xjTraj ε.i m)) := by rw [eP]
  rw [P.d, hop] at hke
  rw [P.d] at hpb
  rw [hst, ← hke, hpbe, hve]
  have hk0 := xjKeepC_nonneg (XSt.keep ε.i (xjTraj ε.i m))
  have hk2 := xjKeepC_le (XSt.keep ε.i (xjTraj ε.i m))
  refine ⟨⟨⟨hsP.1, ?_⟩, hsP.2.1, hsP.2.2⟩, ?_, ?_, ?_, ⟨by omega, fun h => ?_, ?_, ?_⟩, rfl, hpb,
    (XSt.S1_snap ε.i (xjTraj ε.i m)).1.trans hve⟩
  · rw [eP]; exact hW0.1.2
  · unfold XSt.S1 XSt.ins; rw [hop, P.d]
  · rw [hn]; unfold XSt.ins; rw [hop, P.d]
  · rw [P.d, Int.toNat_natCast] at hw; exact hw
  · rw [hve] at h
    have : XSt.keep ε.i (xjTraj ε.i m) < 0 := by simpa using h
    rw [xjKeepC_neg this] at hpb; rw [hpbe]; omega
  · rw [hln.1]; exact Nat.le_max_left _ _
  · rw [hln.2.1]; exact Nat.le_max_left _ _

/-- The deopt stub's position. -/
theorem XSPre.q {ε : XJEnv} {m : Nat} {f : Regs} {ls st : List (BitVec 64)} (P : XSPre ε m f ls st) :
    ∃ q, q < 2 ^ 31 ∧ XCF ε.i q (XSt.sP ε.i (xjTraj ε.i m)) (XSt.S1 ε.i (xjTraj ε.i m)) ∧
      ((XSt.S1 ε.i (xjTraj ε.i m)).guards ≠ [] → q = (XSt.S3 ε.i (xjTraj ε.i m)).buf.length + 5) := by
  obtain ⟨-, -, -, -, -, -, -, hcf, -, -, -, -, -, -, hG⟩ :=
    xj_step_code P.ok m P.pc (by have := P.d; omega)
  have hle := xj_traj_buf_le ε.i (m + 1)
  have hl := P.len
  obtain ⟨-, f2, -⟩ := XSt.S3_fields ε.i (xjTraj ε.i m)
  by_cases hg : (XSt.S1 ε.i (xjTraj ε.i m)).guards = []
  · exact ⟨0, by omega, XCF.q_nil hcf hg, fun h => absurd hg h⟩
  · have := (hG (by rw [f2]; exact hg)).1; rw [xjStubN] at this
    exact ⟨_, by omega, hcf, fun _ => rfl⟩

/-- The loop heads at the start of the op's code in step `m`. -/
theorem XSPre.hd {ε : XJEnv} {m : Nat} {f : Regs} {ls st : List (BitVec 64)} (P : XSPre ε m f ls st) :
    XHdOk ε.i (XSt.sP ε.i (xjTraj ε.i m)).head := by
  have e : (XSt.sP ε.i (xjTraj ε.i m)).head = (xjPreBody (xjTraj ε.i m).1 ε.i (xjTraj ε.i m).2).head := by
    rw [XSt.sP_eq]
  rw [e, xjPreBody_head]; exact (xj_hdOk_traj ε.i m).set m P.pc (by have := P.d; omega)

/-- After an op that does not push past the depth at its start, the slots are pending only if it is
virtual. -/
theorem XSPre.kfp {ε : XJEnv} {m : Nat} {f : Regs} {ls st : List (BitVec 64)} (P : XSPre ε m f ls st)
    (hV : XVOk ε.i (XSt.sP ε.i (xjTraj ε.i m)) st.length) {n : Nat} (hn : n ≤ st.length) :
    (XSt.S1 ε.i (xjTraj ε.i m)).virt = true ∨ n ≤ (XSt.S1 ε.i (xjTraj ε.i m)).pb := by
  cases e : (XSt.sP ε.i (xjTraj ε.i m)).virt
  · right
    have := XSt.S1_pb_nv ε.i (xjTraj ε.i m) (hV.nv e) e (by rw [P.d]; simp)
    omega
  · left; rw [(XSt.S1_snap ε.i (xjTraj ε.i m)).1, e]

section
variable [G : EngineGS] [HG : HeapGS]

/-- What remains to be shown for step `m` at the start of the op's code. -/
def XSGoal (ε : XJEnv) (Φ : Byte → IP) (m : Nat) (f : Regs) (ls st : List (BitVec 64)) : IP := iprop(
  xjCtx ε Φ -∗ □ ▷ (∀ m', XSH ε Φ m') -∗
  □ (∀ n : Nat, ⌜ε.i.fc.depthAt (xjTraj ε.i (m + 1)).1 = (n : Int) ∧
      ((XSt.S1 ε.i (xjTraj ε.i m)).virt = true → n ≤ (XSt.S1 ε.i (xjTraj ε.i m)).pb)⌝ -∗
    ∀ HG1 : HeapGS, xjCtx (HG := HG1) ε Φ -∗ xjKF (HG := HG1) ε Φ (XSt.S1 ε.i (xjTraj ε.i m)) n) -∗
  □ (∀ n : Nat, ⌜ε.i.fc.depthAt (xjTraj ε.i (m + 1)).1 = (n : Int) ∧
      ((XSt.S1 ε.i (xjTraj ε.i m)).virt = true ∨ n ≤ (XSt.S1 ε.i (xjTraj ε.i m)).pb)⌝ -∗
    xjKFP ε Φ (XSt.S1 ε.i (xjTraj ε.i m)) n) -∗
  xtyOk (XSt.sP ε.i (xjTraj ε.i m)) ls st -∗
  xjResP ε Φ (XSt.sP ε.i (xjTraj ε.i m)).pkind (XSt.sP ε.i (xjTraj ε.i m)).parg
    (XSt.sP ε.i (xjTraj ε.i m)).pb f ls st -∗
  ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }})

/-- The deopt stub of the op. -/
theorem xj_KDP_q {ε : XJEnv} {Φ : Byte → IP} {m : Nat} {f : Regs} {ls st : List (BitVec 64)}
    (P : XSPre ε m f ls st) {q : Nat}
    (hq : (XSt.S1 ε.i (xjTraj ε.i m)).guards ≠ [] → q = (XSt.S3 ε.i (xjTraj ε.i m)).buf.length + 5) :
    ⊢ xjCtx ε Φ -∗ xjKDP ε Φ q (XSt.S1 ε.i (xjTraj ε.i m)) (XSt.sP ε.i (xjTraj ε.i m)) ls st := by
  iintro #Hx
  by_cases hg : (XSt.S1 ε.i (xjTraj ε.i m)).guards = []
  · unfold xjKDP; iintro %h; exact absurd hg h
  · rw [hq hg]; iapply (xj_KDP_step m P.pc P.d P.ls) $$ Hx

theorem xj_kf_kfp {ε : XJEnv} {Φ : Byte → IP} {s : JS} {n : Nat} (h : n ≤ s.pb) :
    xjKF ε Φ s n ⊢ xjKFP ε Φ s n := by
  unfold xjKFP xjKF
  iintro HK %f %ls %st %⟨h1, h2, h3, h4⟩ Hty HR HVC
  ihave HR := xb_resP_res (show st.length ≤ s.pb by omega) $$ HR
  iapply HK $$ %f %ls %st %⟨h1, h2, h3, h4⟩ Hty HR HVC

variable [SafeJIT.Holds xwp_exit.Stmt]
variable [SafeJIT.Holds xwp_POP.Stmt]
variable [SafeJIT.Holds xwp_DUP.Stmt]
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
  obtain ⟨-, eS, en, hw, hV, hvt, -, hS1⟩ := P.setup hop
  obtain ⟨-, -, -, -, hms, -, hu, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hms hu hnx en
  have hv : (XSt.sP ε.i (xjTraj ε.i m)).virt = true := by rw [hvt, xvkF_simple (by decide)]; simp
  unfold XSGoal; rw [eS] at hS1 ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave K := HKP $$ %(st.length + 1) %⟨by rw [en, hnx]; try omega, Or.inl (hS1.trans hv)⟩
  iapply (xwp_CONST P.r P.rip P.ls hu (by omega) hV hv) $$ Hj K Ht R HV

theorem XSG_POP {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.POP) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨-, eS, en, hw, hV, hvt, -, hS1⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hms hnx en
  have hK := P.kfp hV (n := st.length - 1) (by omega)
  obtain ⟨st, v, rfl⟩ := xj_split1 hp
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hK
  unfold XSGoal; rw [eS] at hK ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave K := HKP $$ %st.length %⟨by rw [en, hnx]; try simp, hK⟩
  iapply (xwp_POP P.r P.rip P.ls) $$ Hj K Ht R HV

theorem XSG_DUP {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.DUP) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, -, hS1⟩ := P.setup hop
  obtain ⟨q, hq, hc, -⟩ := P.q
  obtain ⟨-, -, hp, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hms hnx en
  have hv : (XSt.sP ε.i (xjTraj ε.i m)).virt = true := by rw [hvt, xvkF_simple (by decide)]; simp
  unfold XSGoal; rw [eS] at hS1 hc ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave K := HKP $$ %(st.length + 1) %⟨by rw [en, hnx]; try omega, Or.inl (hS1.trans hv)⟩
  iapply (xwp_DUP P.r P.rip P.ls (by omega) (by omega) hs hV hv hc) $$ Hj K Ht R HV

theorem XSG_DUP2 {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.DUP2) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, -, hS1⟩ := P.setup hop
  obtain ⟨q, hq, hc, -⟩ := P.q
  obtain ⟨-, -, hp, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hms hnx en
  have hv : (XSt.sP ε.i (xjTraj ε.i m)).virt = true := by rw [hvt, xvkF_simple (by decide)]; simp
  unfold XSGoal; rw [eS] at hS1 hc ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave K := HKP $$ %(st.length + 2) %⟨by rw [en, hnx]; try omega, Or.inl (hS1.trans hv)⟩
  iapply (xwp_DUP2 P.r P.rip P.ls (by omega) (by omega) hs hV hv hc) $$ Hj K Ht R HV

theorem XSG_GET_LOCAL {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.GET_LOCAL) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨-, eS, en, hw, hV, hvt, -, hS1⟩ := P.setup hop
  obtain ⟨-, -, hp, -, hms, -, -, hu, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hms hu hnx en
  have hv : (XSt.sP ε.i (xjTraj ε.i m)).virt = true := by rw [hvt, xvkF_simple (by decide)]; simp
  unfold XSGoal; rw [eS] at hS1 ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave K := HKP $$ %(st.length + 1) %⟨by rw [en, hnx]; try omega, Or.inl (hS1.trans hv)⟩
  iapply (xwp_GET_LOCAL P.r P.rip P.ls (by rw [P.ls]; exact hu) (by omega) hV hv) $$ Hj K Ht R HV

theorem XSG_SET_LOCAL {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.SET_LOCAL) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, -, hS1⟩ := P.setup hop
  obtain ⟨q, hq, hc, -⟩ := P.q
  obtain ⟨-, -, hp, -, -, -, -, hu, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hu hnx en
  have hv : (XSt.sP ε.i (xjTraj ε.i m)).virt = true := by rw [hvt, xvkF_simple (by decide)]; simp
  obtain ⟨st, v, rfl⟩ := xj_split1 hp
  unfold XSGoal; rw [eS] at hS1 hc ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave K := HKP $$ %st.length %⟨by rw [en, hnx]; try simp, Or.inl (hS1.trans hv)⟩
  iapply (xwp_SET_LOCAL P.r P.rip P.ls (by rw [P.ls]; exact hu) hs hV hv hc) $$ Hj K Ht R HV

theorem XSG_GET_GLOBAL {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.GET_GLOBAL) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, -, hS1⟩ := P.setup hop
  obtain ⟨q, hq, hc, -⟩ := P.q
  obtain ⟨-, -, hp, -, hms, -, -, -, hu, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hms hu hnx en
  have hv : (XSt.sP ε.i (xjTraj ε.i m)).virt = true := by rw [hvt, xvkF_simple (by decide)]; simp
  unfold XSGoal; rw [eS] at hS1 hc ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave K := HKP $$ %(st.length + 1) %⟨by rw [en, hnx]; try omega, Or.inl (hS1.trans hv)⟩
  iapply (xwp_GET_GLOBAL P.r P.rip P.ls hu (by omega) hs hV hv hc) $$ Hj K Ht R HV

theorem XSG_SET_GLOBAL {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.SET_GLOBAL) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, -, hS1⟩ := P.setup hop
  obtain ⟨q, hq, hc, -⟩ := P.q
  obtain ⟨-, -, hp, -, -, -, -, -, hu, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hu hnx en
  have hv : (XSt.sP ε.i (xjTraj ε.i m)).virt = true := by rw [hvt, xvkF_simple (by decide)]; simp
  obtain ⟨st, v, rfl⟩ := xj_split1 hp
  unfold XSGoal; rw [eS] at hS1 hc ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave K := HKP $$ %st.length %⟨by rw [en, hnx]; try simp, Or.inl (hS1.trans hv)⟩
  iapply (xwp_SET_GLOBAL P.r P.rip P.ls hu hs hV hv hc) $$ Hj K Ht R HV

theorem XSG_JMP {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.JMP) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, hpb, hS1⟩ := P.setup hop
  obtain ⟨q, hq, hc, -⟩ := P.q
  obtain ⟨-, -, -, -, -, -, -, -, -, hj, -, -⟩ := hw
  xjopsimp [hop] at hj
  have ht := P.tg _ (by rw [P.d]; omega) (Or.inl hop)
  obtain ⟨-, hP⟩ := xj_nv (xvkF_m1 (Or.inl rfl)) hvt hpb
  unfold XSGoal; rw [eS] at hc ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave R := xb_resP_res hP $$ R
  ihave J := xj_KJ_of ht P.hd $$ Hj IH
  iapply (xwp_JMP P.r P.rip P.ls (by rw [hj]; try simp)
    (xj_lab_lt P.len (xj_depthAt_nonneg (by rw [hj]; omega))) hs hc) $$ Hj J Ht R HV

theorem XSG_CJ {m : Nat} {f : Regs} (P : XSPre ε m f ls st) {c : Nat}
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = c) (hc' : c = Sep.Op.JMP_IF_FALSE ∨ c = Sep.Op.JMP_IF_TRUE)
    (hfb : fbAt ε.i (xjTraj ε.i m).1 ≠ 0) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, hpb, hS1⟩ := P.setup hop
  obtain ⟨q, hq, hc, hqe⟩ := P.q
  have hD := xj_KDP_q (Φ := Φ) P hqe
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, hj, hnx, -⟩ := hw
  rw [xj_ret0_nb (by rcases hc' with rfl | rfl <;> decide)] at en
  have ht := P.tg _ (by rw [P.d]; omega) (Or.inr (hop ▸ hc'))
  have hke := xvkF_cj (sty := (XSt.sP ε.i (xjTraj ε.i m)).stype) (d := (st.length : Int)) hc' hfb
  have hkc : xjKeepC (xvkF ε.i (XSt.sP ε.i (xjTraj ε.i m)).stype (xjTraj ε.i m).1 c st.length) ≤ 1 := by
    rw [hke]; split <;> decide
  have hvs : (XSt.sP ε.i (xjTraj ε.i m)).virt = true → strategy ε.i (xjTraj ε.i m).1 = S_BOOL ∨
      strategy ε.i (xjTraj ε.i m).1 = S_INT ∨
      (XSt.sP ε.i (xjTraj ε.i m)).stype.getD ((st.length : Int) - 1).toNat 0 = AT_BOOL := by
    intro h; rw [hvt, hke] at h; split at h
    · assumption
    · simp at h
  have hb1 : st.length - 1 ≤ (XSt.sP ε.i (xjTraj ε.i m)).pb := by omega
  have hK1 := XSt.S1_pb ε.i (xjTraj ε.i m) hb1 (Or.inr (by rw [hop]; exact hc'))
  rcases hc' with rfl | rfl <;> xjopsimp [hop] at hp hj hnx en <;>
  · obtain ⟨st, v, rfl⟩ := xj_split1 hp
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hm0 hnx hj hK1 hvs hpb hkc hV ⊢
    have hvs' : (XSt.sP ε.i (xjTraj ε.i m)).virt = true → strategy ε.i (xjTraj ε.i m).1 = S_BOOL ∨
        strategy ε.i (xjTraj ε.i m).1 = S_INT ∨
        (XSt.sP ε.i (xjTraj ε.i m)).stype.getD st.length 0 = AT_BOOL := by
      intro h; have := hvs h
      rwa [show ((st.length + 1 : Nat) : Int) - 1 = (st.length : Int) by omega, Int.toNat_natCast] at this
    unfold XSGoal; rw [eS] at hc hD hK1 ⊢
    iintro #Hj #IH #HK #HKP Ht R HV
    ihave D := hD $$ Hj
    ihave K := HK $$ %st.length %⟨by rw [en, hnx]; try omega, fun _ => hK1⟩ %HG Hj
    ihave J := xj_KJ_of ht P.hd $$ Hj IH
    iapply (xwp_CJ (by simp) hfb P.r P.rip P.ls (by rw [hj]; try omega) (by omega)
      (xj_lab_lt P.len (xj_depthAt_nonneg (by rw [hj]; omega))) hq hs (by omega) hV.nv hvs' hV.pk hV.pa hc)
      $$ Hj D K J Ht R HV

theorem XSG_RETURN {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.RETURN) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, hpb, hS1⟩ := P.setup hop
  obtain ⟨q, hq, hc, -⟩ := P.q
  obtain ⟨-, -, hp, -, -, -, -, -, -, -, -, -⟩ := hw
  xjopsimp [hop] at hp
  obtain ⟨hvf, hP⟩ := xj_nv (xvkF_m1 (Or.inr (Or.inr (Or.inl rfl)))) hvt hpb
  have hep : (XSt.sP ε.i (xjTraj ε.i m)).epilogue = (xjStart ε.i).epilogue := by
    rw [XSt.sP_eq]; exact xj_body_epi _ _
  obtain ⟨st, v, rfl⟩ := xj_split1 hp
  unfold XSGoal; rw [eS] at hc ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  iclear HV
  ihave R := xb_resP_res hP $$ R
  iapply (xwp_RETURN P.r P.rip P.ls hvf hs hep (by rw [hep]; exact xj_epi_lt P.ok P.len) hc) $$ Hj R

theorem XSG_CALL {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.CALL) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, hpb, hS1⟩ := P.setup hop
  obtain ⟨q, hq, hc, -⟩ := P.q
  obtain ⟨-, -, hp, hm0, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hms hnx en
  obtain ⟨hvf, hP⟩ := xj_nv (xvkF_m1 (Or.inr (Or.inl rfl))) hvt hpb
  obtain ⟨st, b, rfl, hb⟩ := xj_split_last st _ hp
  obtain ⟨c, args, rfl⟩ : ∃ c args, b = c :: args := by
    cases b with
    | nil => simp at hb
    | cons c args => exact ⟨c, args, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hb
  simp only [List.length_append, List.length_cons, hb] at hm0 hms hnx
  unfold XSGoal; rw [eS] at hc hS1 ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave R := xb_resP_res hP $$ R
  ihave K := HK $$ %(st.length + 1) %⟨by rw [en, hnx]; try omega, fun h => by rw [hS1, hvf] at h; cases h⟩
  iapply (xwp_CALL hb.symm P.r P.rip P.ls (by omega) hs hvf hc) $$ Hj K Ht R HV

theorem XSG_NA {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.NEW_ARRAY) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, hpb, hS1⟩ := P.setup hop
  obtain ⟨q, hq, hc, -⟩ := P.q
  obtain ⟨-, -, hp, hm0, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hms hnx en
  obtain ⟨hvf, hP⟩ := xj_nv (xvkF_m1 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hvt hpb
  obtain ⟨st, es, rfl, hes⟩ := xj_split_last st _ hp
  simp only [List.length_append, hes] at hm0 hms hnx
  unfold XSGoal; rw [eS] at hc hS1 ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave R := xb_resP_res hP $$ R
  ihave K := HK $$ %(st.length + 1) %⟨by rw [en, hnx]; try omega, fun h => by rw [hS1, hvf] at h; cases h⟩
    %HG Hj
  iapply (xwp_NEW_ARRAY hes.symm P.r P.rip P.ls (by omega) (by omega) hs hvf hc) $$ Hj K Ht R HV

theorem XSG_NOFB {m : Nat} {f : Regs} (P : XSPre ε m f ls st) {c : Nat}
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = c) (h : collectsFeedback c ∧ fbAt ε.i (xjTraj ε.i m).1 = 0) :
    ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, -, -, -, hvt, hpb, -⟩ := P.setup hop
  obtain ⟨q, hq, hc, hqe⟩ := P.q
  have hD := xj_KDP_q (Φ := Φ) P hqe
  obtain ⟨-, hP⟩ := xj_nv (xvkF_nofb h) hvt hpb
  unfold XSGoal; rw [eS] at hc hD ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave D := hD $$ Hj
  ihave D := xb_kdp_kd hP $$ D
  ihave R := xb_resP_res hP $$ R
  iapply (xwp_NOFB h hq P.r P.rip hs hc) $$ Hj D R

theorem XSG_GL {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.GET_LENGTH) (hfb : fbAt ε.i (xjTraj ε.i m).1 ≠ 0) :
    ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, -, -⟩ := P.setup hop
  obtain ⟨q, hq, hc, hqe⟩ := P.q
  have hD := xj_KDP_q (Φ := Φ) P hqe
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hnx en
  have hvs : (XSt.sP ε.i (xjTraj ε.i m)).virt = true → strategy ε.i (xjTraj ε.i m).1 = S_ARRAY := by
    intro h; rw [hvt, xvkF_arr (Or.inr (Or.inr rfl)) hfb] at h; split at h
    · assumption
    · simp at h
  have hK := P.kfp hV (n := st.length) (le_refl _)
  obtain ⟨st, a, rfl⟩ := xj_split1 hp
  simp only [List.length_append, List.length_singleton] at hm0 hnx hK hV
  unfold XSGoal; rw [eS] at hc hD hK ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave D := hD $$ Hj
  ihave K := HKP $$ %(st.length + 1) %⟨by rw [en, hnx]; try omega, hK⟩
  iapply (xwp_GET_LENGTH hfb P.r P.rip P.ls (by omega) hq hs hV hvs hc) $$ Hj D K Ht R HV

theorem XSG_GE {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.GET_ELEM) (hfb : fbAt ε.i (xjTraj ε.i m).1 ≠ 0) :
    ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, -, -⟩ := P.setup hop
  obtain ⟨q, hq, hc, hqe⟩ := P.q
  have hD := xj_KDP_q (Φ := Φ) P hqe
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hnx en
  have hvs : (XSt.sP ε.i (xjTraj ε.i m)).virt = true → strategy ε.i (xjTraj ε.i m).1 = S_ARRAY := by
    intro h; rw [hvt, xvkF_arr (Or.inl rfl) hfb] at h; split at h
    · assumption
    · simp at h
  have hK := P.kfp hV (n := st.length - 1) (by omega)
  obtain ⟨st, a, b, rfl⟩ := xj_split2 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hm0 hnx hK hV
  unfold XSGoal; rw [eS] at hc hD hK ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave D := hD $$ Hj
  ihave K := HKP $$ %(st.length + 1) %⟨by rw [en, hnx]; try omega, hK⟩
  iapply (xwp_GET_ELEM hfb P.r P.rip P.ls (by omega) hq hs hV hvs hc) $$ Hj D K Ht R HV

theorem XSG_SE {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.SET_ELEM) (hfb : fbAt ε.i (xjTraj ε.i m).1 ≠ 0) :
    ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, -, -⟩ := P.setup hop
  obtain ⟨q, hq, hc, hqe⟩ := P.q
  have hD := xj_KDP_q (Φ := Φ) P hqe
  obtain ⟨-, -, hp, hm0, -, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hp hnx en
  have hvs : (XSt.sP ε.i (xjTraj ε.i m)).virt = true → strategy ε.i (xjTraj ε.i m).1 = S_ARRAY := by
    intro h; rw [hvt, xvkF_arr (Or.inr (Or.inl rfl)) hfb] at h; split at h
    · assumption
    · simp at h
  have hK := P.kfp hV (n := st.length - 2) (by omega)
  obtain ⟨st, a, b, v, rfl⟩ := xj_split3 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hm0 hnx hK hV
  unfold XSGoal; rw [eS] at hc hD hK ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave D := hD $$ Hj
  ihave K := HKP $$ %(st.length + 1) %⟨by rw [en, hnx]; try omega, hK⟩
  iapply (xwp_SET_ELEM hfb P.r P.rip P.ls (by omega) hq hs hV hvs hc) $$ Hj D K Ht R HV

theorem XSG_NO {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.NEW_OBJECT) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, hpb, hS1⟩ := P.setup hop
  obtain ⟨q, hq, hc, -⟩ := P.q
  obtain ⟨-, -, -, -, hms, -, -, -, -, -, hnx, -⟩ := hw
  rw [xj_ret0_nb (by decide)] at en
  xjopsimp [hop] at hms hnx en
  obtain ⟨hvf, hP⟩ := xj_nv (xvkF_m1 (op := Sep.Op.NEW_OBJECT)
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩))))) hvt hpb
  unfold XSGoal; rw [eS] at hc hS1 ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave R := xb_resP_res hP $$ R
  ihave K := HK $$ %(st.length + 1) %⟨by rw [en, hnx]; try omega, fun h => by rw [hS1, hvf] at h; cases h⟩
    %HG Hj
  iapply (xwp_NEW_OBJECT hop P.r P.rip P.ls (by omega) hs hvf hc) $$ Hj K Ht R HV

theorem XSG_GP {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.GET_PROP) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, hpb, hS1⟩ := P.setup hop
  obtain ⟨q, hq, hc, -⟩ := P.q
  have hd : 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1 := by rw [P.d]; omega
  obtain ⟨hvf, hP⟩ := xj_nv (xvkF_m1 (op := Sep.Op.GET_PROP)
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩))))) hvt hpb
  obtain ⟨-, hp, hnx, hms, -⟩ := gp_wf hop hw
  rw [xj_ret0_nb (by decide)] at en
  obtain ⟨st, v, rfl⟩ := xj_split1 hp
  simp only [List.length_append, List.length_singleton] at hms hnx
  unfold XSGoal; rw [eS] at hc hS1 ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave R := xb_resP_res hP $$ R
  ihave K := HK $$ %(st.length + 1) %⟨by rw [en]; xjopsimp []; simpa using hnx,
    fun h => by rw [hS1, hvf] at h; cases h⟩ %HG Hj
  iapply (xwp_GET_PROP hop hd P.r P.rip P.ls hms hs hvf hc) $$ Hj K Ht R HV

theorem XSG_SP {m : Nat} {f : Regs} (P : XSPre ε m f ls st)
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = Sep.Op.SET_PROP) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, hpb, hS1⟩ := P.setup hop
  obtain ⟨q, hq, hc, -⟩ := P.q
  have hd : 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1 := by rw [P.d]; omega
  obtain ⟨hvf, hP⟩ := xj_nv (xvkF_m1 (op := Sep.Op.SET_PROP)
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩))))) hvt hpb
  have hms : st.length ≤ ε.i.fc.maxStack := hw.2.2.2.1
  obtain ⟨-, hp, hnx, -⟩ := sp_wf hop hw
  rw [xj_ret0_nb (by decide)] at en
  obtain ⟨st, o, w, rfl⟩ := xj_split2 hp
  simp only [List.length_append, List.length_cons, List.length_nil] at hms hnx
  unfold XSGoal; rw [eS] at hc hS1 ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave R := xb_resP_res hP $$ R
  ihave K := HK $$ %(st.length + 1) %⟨by rw [en]; xjopsimp []; simpa using hnx,
    fun h => by rw [hS1, hvf] at h; cases h⟩ %HG Hj
  iapply (xwp_SET_PROP hop hd P.r P.rip P.ls hms hs hvf hc) $$ Hj K Ht R HV

theorem XSG_Un {m : Nat} {f : Regs} (P : XSPre ε m f ls st) {c : Nat}
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = c) (h1 : 27 ≤ c) (h2 : c ≤ 32)
    (hfb : fbAt ε.i (xjTraj ε.i m).1 ≠ 0) : ⊢ XSGoal ε Φ m f ls st := by
  obtain ⟨hs, eS, en, hw, hV, hvt, -, -⟩ := P.setup hop
  obtain ⟨q, hq, hc, hqe⟩ := P.q
  have hD := xj_KDP_q (Φ := Φ) P hqe
  obtain ⟨-, -, hp, -, -, -, -, -, -, -, hnx, -⟩ := hw
  have hms := xcwf_ms P.wf P.d
  rw [xj_ret0_nb (by simp [isBinop, SafeJIT.Sep.Op.ADD, SafeJIT.Sep.Op.SNE]; omega)] at en
  have he := xj_effect_un (m := ε.i.fc) (pc := (xjTraj ε.i m).1) (by omega) (by omega)
  simp only [he, hop, xj_opSize_1 (by omega : 8 ≤ c) h2] at hp hnx en
  have hnx := hnx ⟨by simp [SafeJIT.Sep.Op.JMP]; omega, by simp [SafeJIT.Sep.Op.RETURN]; omega⟩
  have hvs : xbVirtOk ε.i (xjTraj ε.i m).1 c (XSt.sP ε.i (xjTraj ε.i m)) := by
    intro ha hb hc3
    have hb' : strategy ε.i (xjTraj ε.i m).1 ≠ S_BOOL := by
      rcases hc3 with h | h
      · exfalso; revert h; simp [isBinop, SafeJIT.Sep.Op.ADD, SafeJIT.Sep.Op.SNE]; omega
      · exact h
    rw [hvt, xvkF_un h1 h2 hfb, if_neg (by rintro (h | h | h) <;> contradiction)]; decide
  have hK := P.kfp hV (n := st.length) (le_refl _)
  unfold XSGoal; rw [eS] at hc hD hK ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave D := hD $$ Hj
  ihave K := HKP $$ %st.length %⟨by rw [en, hnx]; try omega, hK⟩
  iapply (xwp_Un h1 h2 hfb hp hms hq P.r P.rip P.ls hs hV hvs hc) $$ Hj K D Ht R HV

theorem XSG_BinN {m : Nat} {f : Regs} (P : XSPre ε m f ls st) {c : Nat}
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = c) (h1 : 8 ≤ c) (h2 : c ≤ 26)
    (hfb : fbAt ε.i (xjTraj ε.i m).1 ≠ 0) (hn : ¬ xbFused ε.i (xjTraj ε.i m).1 c) :
    ⊢ XSGoal ε Φ m f ls st := by
  have hb : isBinop c := by simp [isBinop, SafeJIT.Sep.Op.ADD, SafeJIT.Sep.Op.SNE]; omega
  obtain ⟨hs, eS, en, hw, hV, hvt, -, -⟩ := P.setup hop
  obtain ⟨q, hq, hc, hqe⟩ := P.q
  have hD := xj_KDP_q (Φ := Φ) P hqe
  obtain ⟨-, -, hp, -, -, -, -, -, -, -, hnx, -⟩ := hw
  have hms := xcwf_ms P.wf P.d
  rw [xj_genInsn_ret0 (fun h => hn h.2.2)] at en
  have he := xj_effect_bin (m := ε.i.fc) (pc := (xjTraj ε.i m).1) (by omega) (by omega)
  simp only [he, hop, xj_opSize_1 (by omega : 8 ≤ c) (by omega)] at hp hnx en
  have hnx := hnx ⟨by simp [SafeJIT.Sep.Op.JMP]; omega, by simp [SafeJIT.Sep.Op.RETURN]; omega⟩
  have hvs : xbVirtOk ε.i (xjTraj ε.i m).1 c (XSt.sP ε.i (xjTraj ε.i m)) := by
    intro ha hb' _
    rw [hvt, xvkF_bin h1 h2 hfb, if_pos ⟨ha, hb'⟩]; decide
  have hK := P.kfp hV (n := st.length - 1) (by omega)
  unfold XSGoal; rw [eS] at hc hD hK ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave D := hD $$ Hj
  ihave K := HKP $$ %(st.length - 1) %⟨by rw [en, hnx]; omega, hK⟩
  iapply (xwp_BinN hb hfb hn hp hms hq P.r P.rip P.ls hs hV hvs hc) $$ Hj K D Ht R HV

theorem XSG_BinF {m : Nat} {f : Regs} (P : XSPre ε m f ls st) {c : Nat}
    (hop : ε.i.fc.byte (xjTraj ε.i m).1 = c) (h1 : 8 ≤ c) (h2 : c ≤ 26)
    (hfb : fbAt ε.i (xjTraj ε.i m).1 ≠ 0) (hu : xbFused ε.i (xjTraj ε.i m).1 c) :
    ⊢ XSGoal ε Φ m f ls st := by
  have hb : isBinop c := by simp [isBinop, SafeJIT.Sep.Op.ADD, SafeJIT.Sep.Op.SNE]; omega
  obtain ⟨hs, eS, en, hw, hV, hvt, -, -⟩ := P.setup hop
  obtain ⟨q, hq, hc, hqe⟩ := P.q
  have hD := xj_KDP_q (Φ := Φ) P hqe
  obtain ⟨-, -, hp, -, -, -, -, -, -, -, hnx, -⟩ := hw
  have hms := xcwf_ms P.wf P.d
  rw [jexec_genInsn_binF hb hfb hu] at en
  have h1' := xj_opSize_1 (by omega : 8 ≤ c) (by omega)
  have he := xj_effect_bin (m := ε.i.fc) (pc := (xjTraj ε.i m).1) (by omega) (by omega)
  simp only [he, hop, h1'] at hp hnx en
  have hnx := hnx ⟨by simp [SafeJIT.Sep.Op.JMP]; omega, by simp [SafeJIT.Sep.Op.RETURN]; omega⟩
  have hvs : xbVirtOk ε.i (xjTraj ε.i m).1 c (XSt.sP ε.i (xjTraj ε.i m)) := by
    intro ha hb' _
    rw [hvt, xvkF_bin h1 h2 hfb, if_pos ⟨ha, hb'⟩]; decide
  have hK1 := XSt.S1_pb ε.i (xjTraj ε.i m) (b := st.length - 2) (by have := hV.pb; omega)
    (Or.inl ⟨by rw [hop]; exact hb, by rw [P.d]; omega⟩)
  obtain ⟨-, hl1, hj1, -⟩ := id hu
  rw [h1'] at hl1 hj1
  have hw1 := P.wf.2.2.2.2.2 ((xjTraj ε.i m).1 + 1) (by rw [hnx]; omega)
  rw [hnx] at hw1
  obtain ⟨-, -, -, -, -, -, -, -, -, hj, hnx1, -⟩ := hw1
  have ht := P.tg ((xjTraj ε.i m).1 + 1) (by rw [hnx]; omega) (Or.inr hj1)
  have hk : ε.i.fc.depthAt (xjTraj ε.i (m + 1)).1 = ((st.length - 2 : Nat) : Int) ∧
      ε.i.fc.depthAt (ε.i.fc.u16 ((xjTraj ε.i m).1 + 1 + 1)) = ((st.length - 2 : Nat) : Int) := by
    rcases hj1 with h | h <;> xjopsimp [h] at hj hnx1 en <;> refine ⟨by rw [en]; rw [hnx1]; omega, by rw [hj]; omega⟩
  unfold XSGoal; rw [eS] at hc hD hK1 ⊢
  iintro #Hj #IH #HK #HKP Ht R HV
  ihave D := hD $$ Hj
  ihave K := HK $$ %(st.length - 2) %⟨hk.1, fun _ => hK1⟩ %HG Hj
  ihave J := xj_KJ_of ht P.hd $$ Hj IH
  iapply (xwp_BinF hb hfb hu hp hms hk.2 hq P.r P.rip P.ls hs hV hvs hc) $$ Hj K J D Ht R HV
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
    ⊢ □ (∀ HG1 : HeapGS, xjCtx (HG := HG1) ε Φ -∗ XSH (HG := HG1) ε Φ (m + 1)) -∗
      □ (∀ n : Nat, ⌜ε.i.fc.depthAt (xjTraj ε.i (m + 1)).1 = (n : Int) ∧
          ((XSt.S1 ε.i (xjTraj ε.i m)).virt = true → n ≤ (XSt.S1 ε.i (xjTraj ε.i m)).pb)⌝ -∗
        ∀ HG1 : HeapGS, xjCtx (HG := HG1) ε Φ -∗ xjKF (HG := HG1) ε Φ (XSt.S1 ε.i (xjTraj ε.i m)) n) := by
  iintro #HS !> %n %⟨hn, hv⟩ %HG1 #Hj1
  ihave #HH1 := HS $$ %HG1 Hj1
  ihave #HS1 := XSS_of_XSH (HG := HG1) (m + 1) $$ Hj1 HH1
  iapply (xj_KF_step (HG := HG1) m hpc hd0 n hn hv) $$ Hj1 HS1

theorem xjHKP_of {m : Nat} (hpc : (xjTraj ε.i m).1 < ε.i.fc.len) (hd0 : 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1) :
    ⊢ xjCtx ε Φ -∗ □ (∀ HG1 : HeapGS, xjCtx (HG := HG1) ε Φ -∗ XSH (HG := HG1) ε Φ (m + 1)) -∗
      □ (∀ n : Nat, ⌜ε.i.fc.depthAt (xjTraj ε.i (m + 1)).1 = (n : Int) ∧
          ((XSt.S1 ε.i (xjTraj ε.i m)).virt = true ∨ n ≤ (XSt.S1 ε.i (xjTraj ε.i m)).pb)⌝ -∗
        xjKFP ε Φ (XSt.S1 ε.i (xjTraj ε.i m)) n) := by
  iintro #Hj #HS !> %n %⟨hn, hv⟩
  ihave #HH1 := HS $$ %HG Hj
  ihave #HS1 := XSS_of_XSH (m + 1) $$ Hj HH1
  cases e : (XSt.S1 ε.i (xjTraj ε.i m)).virt
  · have hle : n ≤ (XSt.S1 ε.i (xjTraj ε.i m)).pb := by rw [e] at hv; simpa using hv
    ihave K := (xj_KF_step m hpc hd0 n hn (fun h => hle)) $$ Hj HS1
    iapply (xj_kf_kfp hle) $$ K
  · iapply (xj_KFP_step m hpc hd0 n hn e) $$ Hj HS1

/-- One step of the main loop, given the next in any heap epoch. -/
theorem xSS_step (m : Nat) : ⊢ xjCtx ε Φ -∗ □ ▷ (∀ m', XSH ε Φ m') -∗
    □ (∀ HG1 : HeapGS, xjCtx (HG := HG1) ε Φ -∗ XSH (HG := HG1) ε Φ (m + 1)) -∗ XSH ε Φ m := by
  iintro #Hj #IH #HS
  ihave %⟨hok, hwf, htg, hlen, hfc⟩ := xj_ctx_facts $$ Hj
  by_cases hp : (xjTraj ε.i m).1 < ε.i.fc.len ∧ 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1
  rotate_left
  · unfold XSH
    iintro !> %f %ls %st %⟨hpc, hd, -⟩
    exact absurd ⟨hpc, by omega⟩ hp
  ihave #HK := xjHK_of (Φ := Φ) hp.1 hp.2 $$ HS
  ihave #HKP := xjHKP_of (Φ := Φ) hp.1 hp.2 $$ Hj HS
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hj
  obtain ⟨-, hfit, hNl, hEe⟩ := hx
  obtain ⟨-, -, -, -, hj, -⟩ := xj_step_code hok m hp.1 (by omega)
  have eP := XSt.sP_eq ε.i (xjTraj ε.i m)
  have hk0 := xjKeepC_nonneg (XSt.keep ε.i (xjTraj ε.i m))
  unfold XSH
  iintro !> %f %ls %st %⟨hpc, hd, hr, hf, hls⟩ #Ht R HV
  have hms := xcwf_ms hwf hd
  ihave ⟨%hN8, R⟩ := xo_resP_hN hEe $$ R
  have hlt : ls.length + st.length ≤ ε.N := by rw [hfc] at hls hms; omega
  unfold XSt.fw1 at hj
  rw [hd] at hj
  iapply (xv_wp_flushBelow (ls := ls) (st := st) (by omega) hr hls hN8 hlt hj hfit hf) $$ Hc R
  iintro %g %⟨hcg, hrg, hgg⟩ R
  have hr' : XRegsOk ε g ls := xo_regs_agree hr hcg (fun r h => hgg r (by simp only [T1, R10]; omega))
  have hrip : g .RIP = jpc ε.B (XSt.sP ε.i (xjTraj ε.i m)).buf.length := by
    rw [hrg, eP, List.length_append]; unfold XSt.fw1; rw [hd]
  have P : XSPre ε m g ls st := ⟨hpc, hd, hr', hrip, hls, hok, hwf, htg, hlen⟩
  have e1 : (XSt.sP ε.i (xjTraj ε.i m)).pkind = (XSt.s0 ε.i (xjTraj ε.i m)).pkind := by rw [eP]
  have e2 : (XSt.sP ε.i (xjTraj ε.i m)).parg = (XSt.s0 ε.i (xjTraj ε.i m)).parg := by rw [eP]
  have e3 : (XSt.sP ε.i (xjTraj ε.i m)).pb =
      (if ((XSt.s0 ε.i (xjTraj ε.i m)).pb : Int) < (st.length : Int) - xjKeepC (XSt.keep ε.i (xjTraj ε.i m))
        then ((st.length : Int) - xjKeepC (XSt.keep ε.i (xjTraj ε.i m))).toNat
        else (XSt.s0 ε.i (xjTraj ε.i m)).pb) := by
    rw [eP]; unfold XSt.pb1; rw [hd]
  have hG := XSG_all (Φ := Φ) P
  unfold XSGoal XSH at hG
  rw [e1, e2, e3] at hG
  ihave Ht := xo_ty_congr (s := XSt.s0 ε.i (xjTraj ε.i m)) (s' := XSt.sP ε.i (xjTraj ε.i m))
    (by rw [eP]) (by rw [eP]) (by rw [eP]) $$ Ht
  iapply hG $$ Hj IH HK HKP Ht R HV
omit HG in
theorem xSS_ind (k : Nat) : ∀ m, ε.i.fc.len - (xjTraj ε.i m).1 ≤ k → ∀ HG0 : HeapGS,
    ⊢ xjCtx (HG := HG0) ε Φ -∗
      □ ▷ (∀ (HG1 : HeapGS) m', xjCtx (HG := HG1) ε Φ -∗ XSH (HG := HG1) ε Φ m') -∗
      XSH (HG := HG0) ε Φ m := by
  induction k with
  | zero =>
    intro m hk HG0
    iintro #Hj #IH
    unfold XSH
    iintro !> %f %ls %st %⟨hpc, -⟩
    exact absurd hpc (by omega)
  | succ k ih =>
    intro m hk HG0
    by_cases hp : (xjTraj ε.i m).1 < ε.i.fc.len ∧ 0 ≤ ε.i.fc.depthAt (xjTraj ε.i m).1
    · have hn := (xjtraj_succ_eq ε.i m hp.1 (by omega)).2.2.2
      have : 1 ≤ opSize (ε.i.fc.byte (xjTraj ε.i m).1) := by unfold opSize; omega
      iintro #Hj #IH
      ihave #HS : □ (∀ HG1 : HeapGS, xjCtx (HG := HG1) ε Φ -∗ XSH (HG := HG1) ε Φ (m + 1)) $$ []
      · iintro !> %HG1 #Hj1
        iapply (ih (m + 1) (by omega) HG1) $$ Hj1 IH
      ihave #IH0 : ▷ (∀ m', XSH (HG := HG0) ε Φ m') $$ []
      · inext; iintro %m'; iapply IH $$ %HG0 %m' Hj
      iapply (xSS_step (HG := HG0) m) $$ Hj IH0 HS
    · iintro #Hj #IH
      unfold XSH
      iintro !> %f %ls %st %⟨hpc, hd, -⟩
      exact absurd ⟨hpc, by omega⟩ hp

omit HG in
/-- **Every step's body meets its specification**, in every heap epoch. -/
theorem xSH_allG : ⊢ ∀ (HG1 : HeapGS) m, xjCtx (HG := HG1) ε Φ -∗ XSH (HG := HG1) ε Φ m := by
  iloeb as IH
  iintro %HG1 %m #Hj
  iapply (xSS_ind _ m (Nat.le_refl _) HG1) $$ Hj IH

spec_holds XSS_all := by
  iintro #Hj %m
  ihave #HH := (xSH_allG (ε := ε) (Φ := Φ)) $$ %HG %m Hj
  iapply (XSS_of_XSH m) $$ Hj HH

end

end SafeJIT.X86.Jit
