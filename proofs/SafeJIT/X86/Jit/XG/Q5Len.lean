import SafeJIT.X86.Jit.Intf.Helpers

/-! (group q5 copy of `XG/BinopLen`, renamed to avoid clashes) Bounds on the code a compiler action appends (`QGr k m`: at most `k` bytes, and the fixups
unchanged), for the buffer headroom of the calls of the binary-operation generators. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit

/-- `m` appends at most `k` bytes and keeps the fixups. -/
structure QGr {α} (k : Nat) (m : JM α) : Prop where
  h : ∀ i s, (jexec m i s).2.buf.length ≤ s.buf.length + k ∧ (jexec m i s).2.fix = s.fix

theorem qgr_mono {α} {a b : Nat} {m : JM α} (h : QGr a m) (hk : a ≤ b) : QGr b m := ⟨fun i s =>
  ⟨by have := (h.h i s).1; omega, (h.h i s).2⟩⟩

theorem qgr_bind {α β} {a b : Nat} {m : JM α} {k : α → JM β} (h1 : QGr a m) (h2 : ∀ x, QGr b (k x)) :
    QGr (a + b) (m >>= k) := ⟨fun i s => by
  rw [jexec_bind]
  have ⟨l1, f1⟩ := h1.h i s
  have ⟨l2, f2⟩ := (h2 (jexec m i s).1).h i (jexec m i s).2
  exact ⟨by omega, f2.trans f1⟩⟩

theorem qgr_ite {α} {a : Nat} {c : Prop} [Decidable c] {m1 m2 : JM α} (h1 : QGr a m1) (h2 : QGr a m2) :
    QGr a (if c then m1 else m2) := by
  split <;> assumption

theorem qgr_ite' {α} {a b : Nat} {c : Prop} [Decidable c] {m1 m2 : JM α} (h1 : QGr a m1) (h2 : QGr b m2) :
    QGr (max a b) (if c then m1 else m2) := by
  split
  · exact qgr_mono h1 (by omega)
  · exact qgr_mono h2 (by omega)

theorem qgr_pure {α} (x : α) : QGr 0 (pure x : JM α) := ⟨fun _ _ => ⟨by simp, rfl⟩⟩
theorem qgr_get : QGr 0 (get : JM JS) := ⟨fun _ _ => ⟨by simp, rfl⟩⟩
theorem qgr_read : QGr 0 (read : JM JIn) := ⟨fun _ _ => ⟨by simp, rfl⟩⟩
theorem qgr_modify {g : JS → JS} (h : ∀ s, (g s).buf.length = s.buf.length ∧ (g s).fix = s.fix) :
    QGr 0 (modify g : JM PUnit) := ⟨fun i s => by
  have e : jexec (modify g : JM PUnit) i s = ((), g s) := rfl
  rw [e]; exact ⟨by have := (h s).1; dsimp only; omega, (h s).2⟩⟩
theorem qgr_put8 (b : BitVec 8) : QGr 1 (put8 b) := ⟨fun i s => by simp⟩
theorem qgr_put32 (v : BitVec 32) : QGr 4 (put32 v) := ⟨fun i s => by simp [le32]⟩
theorem qgr_emit (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    QGr 10 (emit pfx w opc reg mem rm disp) := ⟨fun i s => by
  rw [jexec_emit]
  refine ⟨?_, rfl⟩
  have : (emitB pfx w opc reg mem rm disp).length ≤ 10 := by
    cases mem <;> simp only [emitB, memB, List.length_append,
      apply_ite List.length, List.length_cons, List.length_nil, Bool.not_true, Bool.not_false,
      le32] <;> (repeat' split) <;> omega
  simp only [List.length_append]; omega⟩
theorem qgr_LI (d : Nat) (v : Int) : QGr 14 (LI d v) := ⟨fun i s => by
  rw [jexec_LI]
  refine ⟨?_, rfl⟩
  have : (emitB 0 1 0xc7 0 false d 0).length ≤ 10 := ((qgr_emit 0 1 0xc7 0 false d 0).h i s).1 |>
    fun h => by rw [jexec_emit] at h; simpa using h
  simp only [liB, List.length_append]
  repeat' split
  all_goals simp_all [le32]
  all_goals omega⟩
theorem qgr_patchTo (a t : Nat) : QGr 0 (patchTo a t) := by
  unfold patchTo
  exact qgr_modify fun s => ⟨by simp, rfl⟩
theorem qgr_len : QGr 0 len := ⟨fun i s => ⟨Nat.le_add_right _ _, rfl⟩⟩
theorem qgr_branchFwd (cc : Option Nat) : QGr 6 (branchFwd cc) := ⟨fun i s => by
  rw [jexec_branchFwdB]
  refine ⟨?_, rfl⟩
  cases cc <;> simp [branchFwdB, le32]⟩

theorem qgr_patchHere (a : Nat) : QGr 0 (patchHere a) := by
  unfold patchHere
  exact (qgr_bind qgr_len fun x => qgr_patchTo a x)

theorem qgr_E {pfx w opc reg : Nat} {mem : Bool} {rm : Nat} {disp : Int} :
    QGr 10 (emit pfx w opc reg mem rm disp) := qgr_emit ..

theorem qgr_bind_le {α β} {n a b : Nat} {m : JM α} {k : α → JM β} (h1 : QGr a m)
    (h2 : ∀ x, QGr b (k x)) (h : a + b ≤ n) : QGr n (m >>= k) := qgr_mono (qgr_bind h1 h2) h

theorem qgr_ite_le {α} {n a b : Nat} {c : Prop} [Decidable c] {m1 m2 : JM α} (h1 : QGr a m1)
    (h2 : QGr b m2) (h : max a b ≤ n) : QGr n (if c then m1 else m2) := qgr_mono (qgr_ite' h1 h2) h

/-- Leaf steps of `qgr` (extended below by the compound lemmas). -/
syntax "qgr_leaf" : tactic
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_E)
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_put8 _)
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_put32 _)
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_LI _ _)
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_pure _)
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_get)
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_read)
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_len)
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_branchFwd _)
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_patchTo _ _)
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_patchHere _)
macro_rules | `(tactic| qgr_leaf) => `(tactic| (with_reducible_and_instances apply qgr_modify; intro _; exact ⟨rfl, rfl⟩))

macro "qgr_le" : tactic => `(tactic| first | exact Nat.le_refl _ | omega)

/-- Prove `QGr n m` structurally. -/
syntax "qgr" : tactic
macro_rules
  | `(tactic| qgr) => `(tactic| first
    | (dsimp only; qgr)
    | qgr_leaf
    | (with_reducible_and_instances apply qgr_bind_le; (· qgr); (· intro _; qgr); (· qgr_le))
    | (with_reducible_and_instances apply qgr_ite_le; (· qgr); (· qgr); (· qgr_le))
    | (intro _; qgr))

theorem qgr_loadStack (rd : Nat) (k : Int) : QGr 14 (loadStack rd k) := by
  unfold loadStack stackOff loadLocal loadConst LOAD MOV; qgr
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_loadStack _ _)

theorem qgr_storeStack (rs : Nat) (k : Int) (t : Nat) : QGr 10 (storeStack rs k t) := by
  unfold storeStack stackOff STORE MOV setPending; qgr
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_storeStack _ _ _)

theorem qgr_spillN : ∀ (l n : Nat), QGr (10 * n) (spillN l n)
  | _, 0 => by unfold spillN; exact qgr_pure _
  | l, n + 1 => by
    unfold spillN STORE
    exact qgr_bind_le qgr_E (fun _ => qgr_spillN (l + 1) n) (by omega)

theorem qgr_emitAbs (w opc reg : Nat) (addr : BitVec 64) : QGr 8 (emitAbs w opc reg addr) := by
  unfold emitAbs; qgr

theorem qgr_spillLocals : QGr 40 spillLocals := ⟨fun i s => by
  have e : jexec spillLocals i s = jexec (spillN 0 (min i.fc.nlocals NLREG)) i s := rfl
  rw [e]
  have := (qgr_spillN 0 (min i.fc.nlocals NLREG)).h i s
  have hm : min i.fc.nlocals NLREG ≤ 4 := Nat.min_le_right _ _
  exact ⟨by omega, this.2⟩⟩

theorem qgr_callHelper (h : Nat) : QGr 48 (callHelper h) := by
  unfold callHelper CALL_ABS
  exact qgr_bind_le (a := 40) (b := 8) qgr_spillLocals
    (fun _ => qgr_bind_le (a := 0) (b := 8) qgr_read (fun _ => qgr_emitAbs ..) (by omega)) (by omega)
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_callHelper _)

theorem qgr_deoptIf (cc : Option Nat) : QGr 6 (deoptIf cc) := by
  unfold deoptIf fail
  qgr
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_deoptIf _)

theorem qgr_refine (k : Int) (t : Nat) : QGr 0 (refine k t) := by
  unfold refine
  qgr
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_refine _ _)

theorem qgr_ALUI (op w d : Nat) (imm : Int) : QGr 14 (ALUI op w d imm) := by
  unfold ALUI
  qgr
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_ALUI _ _ _ _)

theorem qgr_tagOf (r : Nat) : QGr 21 (tagOf r) := by
  unfold tagOf MOV SHIFTI
  qgr
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_tagOf _)

theorem qgr_guardInt (r : Nat) (k : Int) : QGr 51 (guardInt r k) := by
  unfold guardInt stypeAt MOVSXD; qgr
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_guardInt _ _)

theorem qgr_loadDouble (x : Nat) (k : Int) : QGr 100 (loadDouble x k) := by
  unfold loadDouble stypeAt CVTSI2SD32 MOVQ_XR jumpFwd; qgr
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_loadDouble _ _)

theorem qgr_canonNan (r : Nat) : QGr 44 (canonNan r) := by
  unfold canonNan ALU; qgr
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_canonNan _)

theorem qgr_boxInt (r : Nat) : QGr 34 (boxInt r) := by
  unfold boxInt MOV32 ALU; qgr
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_boxInt _)

theorem qgr_boxBool (r : Nat) : QGr 24 (boxBool r) := by
  unfold boxBool ALU; qgr
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_boxBool _)

theorem qgr_guardBool (r : Nat) (k : Int) : QGr 44 (guardBool r k) := by
  unfold guardBool stypeAt ALU; qgr
macro_rules | `(tactic| qgr_leaf) => `(tactic| with_reducible_and_instances exact qgr_guardBool _ _)

end SafeJIT.X86.Jit
