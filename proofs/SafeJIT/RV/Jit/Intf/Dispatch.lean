import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.Call
import SafeJIT.RV.Jit.Intf.ArrSet
import SafeJIT.RV.Jit.Intf.ObjRt
import SafeJIT.RV.Jit.Intf.PropRt
import SafeJIT.RV.Jit.Intf.Facts

/-! The interface of `SafeJIT.Jit.Dispatch`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# The dispatch: the code of every step of the main loop
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem depthAt_nonneg {m : FnCode} {pc : Nat} (h : 0 ≤ m.depthAt pc) : pc < m.len := by
  unfold FnCode.depthAt at h; split at h
  · assumption
  · omega
theorem getD_replicate_self {α} (n : Nat) (a : α) (k : Nat) : (List.replicate n a).getD k a = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem genInsn_ret0 {pc op : Nat} {d : Int} {i : JIn} {s : JS}
    (h : ¬ (isBinop op ∧ fbAt i pc ≠ 0 ∧ binFused i pc op)) : (exec (genInsn pc op d) i s).1 = 0 := by
  unfold binFused at h
  simp only [genInsn, exec_bind, exec_read, exec_ite, exec_pure, apply_ite Prod.fst, ite_self]
  by_cases hb : isBinop op = true
  · by_cases hfb : fbAt i pc = 0
    · have : collectsFeedback op = true := by simp [collectsFeedback, hb]
      simp [this, hfb]
    · have h1 : opSize op = 1 := by
        have hb' := hb
        simp only [isBinop, Op.ADD, Op.SNE, decide_eq_true_eq] at hb'
        simp only [opSize, opArgBytes]; split
        · omega
        · split <;> omega
      have hF : ¬(isCompare op = true ∧ pc + 1 < i.fc.len ∧
          (i.fc.byte (pc + 1) = Op.JMP_IF_FALSE ∨ i.fc.byte (pc + 1) = Op.JMP_IF_TRUE) ∧
          i.tgts.getD (pc + 1) 0 = 0) := fun hF => h ⟨hb, hfb, hF⟩
      rw [h1]; simp only [hF, if_false, ite_self]
  · simp only [hb, if_false, ite_self, Bool.false_eq_true]
/-- At a jump target nothing is pending. -/
theorem preInsn_pb_tgt {pc : Nat} {i : JIn} {s : JS} (ht : i.tgts.getD pc 0 ≠ 0) :
    (preInsn pc i s).pb = (i.fc.depthAt pc).toNat := by
  unfold preInsn; dsimp only; rw [if_pos ht]; split <;> rfl

section
variable [G : EngineGS] [HG : HeapGS]

/-- The specification of the code of step `m` of the main loop (at a reachable instruction): the
stack slots from the pending base on are pending as the compiler's state says. -/
def SS (ε : JEnv) (Φ : Byte → IP) (m : Nat) : IP := iprop(
  □ ∀ (x f : Nat → BitVec 64) (ls st : List (BitVec 64)),
    ⌜(traj ε.i m).1 < ε.i.fc.len ∧ ε.i.fc.depthAt (traj ε.i m).1 = st.length ∧ RegsOk ε x ls ∧
      FKeep ε.f0 f ∧ ls.length = ε.i.fc.nlocals ∧ ε.Reach ⟨(traj ε.i m).1, ls, st⟩⌝ -∗
    tyOk (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2) ls st -∗
    jResP ε Φ (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2).pkind (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2).parg
      (preInsn (traj ε.i m).1 ε.i (traj ε.i m).2).pb x ls st -∗ ▷ VC -∗
    WP (AExpr.run ⟨ipc ε.B (traj ε.i m).2.buf.length, x, f⟩) {{ Φ }})

instance {ε Φ m} : Persistent (SS (G := G) (HG := HG) ε Φ m) := by unfold SS; infer_instance

variable {ε : JEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)}

/-- The forgotten type state says nothing. -/
theorem tyOk_fa (i : JIn) (s : JS) : ⊢ tyOk (G := G) (HG := HG) (faState i s) ls st := by
  unfold tyOk faState
  simp only [show AT_UNKNOWN = 0 from rfl, getD_replicate_self]
  iintro
  isplit
  · ipureintro; intro k _ h; omega
  isplit
  · iintro !> %k %v %_
    iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))
  · iintro !> %k %v %_
    iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))
/-- At a jump target the compiler forgets all types. -/
theorem tyOk_pre_tgt {pc : Nat} {i : JIn} {s : JS} (ht : i.tgts.getD pc 0 ≠ 0) :
    ⊢ tyOk (G := G) (HG := HG) (preInsn pc i s) ls st := by
  have e : (preInsn pc i s).stype = (faState i s).stype ∧ (preInsn pc i s).ssrc = (faState i s).ssrc ∧
      (preInsn pc i s).ltype = (faState i s).ltype := by
    simp only [preInsn, if_pos ht]; exact ⟨rfl, rfl, rfl⟩
  exact (tyOk_fa i s).trans (tyOk_congr e.1 e.2.1 e.2.2)
/-- Evaluate `effect`, `opSize` etc. at a known opcode. -/
macro "opsimp" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp +decide only [FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL,
    Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.NEG, Op.DEC, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH, Op.COUNT,
    if_true, if_false, true_or, or_true, false_or, or_false, Nat.sub_zero, Nat.add_zero, forall_const, true_implies, Nat.reduceAdd, ne_eq, not_false_eq_true, and_self, $hs,*] $(loc)?)
/-- The facts at the start of step `m`. -/
structure SPre (ε : JEnv) (m : Nat) (x f : Nat → BitVec 64) (ls st : List (BitVec 64)) : Prop where
  pc : (traj ε.i m).1 < ε.i.fc.len
  d : ε.i.fc.depthAt (traj ε.i m).1 = st.length
  r : RegsOk ε x ls
  f : FKeep ε.f0 f
  rc : ε.Reach ⟨(traj ε.i m).1, ls, st⟩
  ls : ls.length = ε.i.fc.nlocals
  ok : (compile ε.i).failed = false
  wf : ε.i.fc.CodeWF
  tg : ε.i.fc.TgtWF ε.i.tgts
spec_theorem SS_all : ⊢ jCtx ε Φ -∗ ∀ m, SS ε Φ m

end
end SafeJIT.Jit
