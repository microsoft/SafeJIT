import SafeJIT.X86.Jit.Intf.Helpers

/-! Bounds on the code a compiler action appends (`JGr k m`: at most `k` bytes, and the fixups
unchanged), for the buffer headroom of the calls of the binary-operation generators. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit

/-- `m` appends at most `k` bytes and keeps the fixups. -/
structure JGr {α} (k : Nat) (m : JM α) : Prop where
  h : ∀ i s, (jexec m i s).2.buf.length ≤ s.buf.length + k ∧ (jexec m i s).2.fix = s.fix

theorem jgr_mono {α} {a b : Nat} {m : JM α} (h : JGr a m) (hk : a ≤ b) : JGr b m := ⟨fun i s =>
  ⟨by have := (h.h i s).1; omega, (h.h i s).2⟩⟩

theorem jgr_bind {α β} {a b : Nat} {m : JM α} {k : α → JM β} (h1 : JGr a m) (h2 : ∀ x, JGr b (k x)) :
    JGr (a + b) (m >>= k) := ⟨fun i s => by
  rw [jexec_bind]
  have ⟨l1, f1⟩ := h1.h i s
  have ⟨l2, f2⟩ := (h2 (jexec m i s).1).h i (jexec m i s).2
  exact ⟨by omega, f2.trans f1⟩⟩

theorem jgr_ite {α} {a : Nat} {c : Prop} [Decidable c] {m1 m2 : JM α} (h1 : JGr a m1) (h2 : JGr a m2) :
    JGr a (if c then m1 else m2) := by
  split <;> assumption

theorem jgr_ite' {α} {a b : Nat} {c : Prop} [Decidable c] {m1 m2 : JM α} (h1 : JGr a m1) (h2 : JGr b m2) :
    JGr (max a b) (if c then m1 else m2) := by
  split
  · exact jgr_mono h1 (by omega)
  · exact jgr_mono h2 (by omega)

theorem jgr_pure {α} (x : α) : JGr 0 (pure x : JM α) := ⟨fun _ _ => ⟨by simp, rfl⟩⟩
theorem jgr_get : JGr 0 (get : JM JS) := ⟨fun _ _ => ⟨by simp, rfl⟩⟩
theorem jgr_read : JGr 0 (read : JM JIn) := ⟨fun _ _ => ⟨by simp, rfl⟩⟩
theorem jgr_modify {g : JS → JS} (h : ∀ s, (g s).buf.length = s.buf.length ∧ (g s).fix = s.fix) :
    JGr 0 (modify g : JM PUnit) := ⟨fun i s => by
  have e : jexec (modify g : JM PUnit) i s = ((), g s) := rfl
  rw [e]; exact ⟨by have := (h s).1; dsimp only; omega, (h s).2⟩⟩
theorem jgr_put8 (b : BitVec 8) : JGr 1 (put8 b) := ⟨fun i s => by simp⟩
theorem jgr_put32 (v : BitVec 32) : JGr 4 (put32 v) := ⟨fun i s => by simp [le32]⟩
theorem jgr_emit (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) :
    JGr 10 (emit pfx w opc reg mem rm disp) := ⟨fun i s => by
  rw [jexec_emit]
  refine ⟨?_, rfl⟩
  have : (emitB pfx w opc reg mem rm disp).length ≤ 10 := by
    cases mem <;> simp only [emitB, memB, List.length_append,
      apply_ite List.length, List.length_cons, List.length_nil, Bool.not_true, Bool.not_false,
      le32] <;> (repeat' split) <;> omega
  simp only [List.length_append]; omega⟩
theorem jgr_LI (d : Nat) (v : Int) : JGr 14 (LI d v) := ⟨fun i s => by
  rw [jexec_LI]
  refine ⟨?_, rfl⟩
  have : (emitB 0 1 0xc7 0 false d 0).length ≤ 10 := ((jgr_emit 0 1 0xc7 0 false d 0).h i s).1 |>
    fun h => by rw [jexec_emit] at h; simpa using h
  simp only [liB, List.length_append]
  repeat' split
  all_goals simp_all [le32]
  all_goals omega⟩
theorem jgr_patchTo (a t : Nat) : JGr 0 (patchTo a t) := by
  unfold patchTo
  exact jgr_modify fun s => ⟨by simp, rfl⟩
theorem jgr_len : JGr 0 len := ⟨fun i s => ⟨Nat.le_add_right _ _, rfl⟩⟩
theorem jgr_branchFwd (cc : Option Nat) : JGr 6 (branchFwd cc) := ⟨fun i s => by
  rw [jexec_branchFwdB]
  refine ⟨?_, rfl⟩
  cases cc <;> simp [branchFwdB, le32]⟩

theorem jgr_patchHere (a : Nat) : JGr 0 (patchHere a) := by
  unfold patchHere
  exact (jgr_bind jgr_len fun x => jgr_patchTo a x)

theorem jgr_E {pfx w opc reg : Nat} {mem : Bool} {rm : Nat} {disp : Int} :
    JGr 10 (emit pfx w opc reg mem rm disp) := jgr_emit ..

theorem jgr_bind_le {α β} {n a b : Nat} {m : JM α} {k : α → JM β} (h1 : JGr a m)
    (h2 : ∀ x, JGr b (k x)) (h : a + b ≤ n) : JGr n (m >>= k) := jgr_mono (jgr_bind h1 h2) h

theorem jgr_ite_le {α} {n a b : Nat} {c : Prop} [Decidable c] {m1 m2 : JM α} (h1 : JGr a m1)
    (h2 : JGr b m2) (h : max a b ≤ n) : JGr n (if c then m1 else m2) := jgr_mono (jgr_ite' h1 h2) h

/-- Leaf steps of `jgr` (extended below by the compound lemmas). -/
syntax "jgr_leaf" : tactic
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_E)
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_put8 _)
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_put32 _)
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_LI _ _)
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_pure _)
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_get)
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_read)
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_len)
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_branchFwd _)
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_patchTo _ _)
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_patchHere _)
macro_rules | `(tactic| jgr_leaf) => `(tactic| (with_reducible_and_instances apply jgr_modify; intro _; exact ⟨rfl, rfl⟩))

macro "jgr_le" : tactic => `(tactic| first | exact Nat.le_refl _ | omega)

/-- Prove `JGr n m` structurally. -/
syntax "jgr" : tactic
macro_rules
  | `(tactic| jgr) => `(tactic| first
    | (dsimp only; jgr)
    | jgr_leaf
    | (with_reducible_and_instances apply jgr_bind_le; (· jgr); (· intro _; jgr); (· jgr_le))
    | (with_reducible_and_instances apply jgr_ite_le; (· jgr); (· jgr); (· jgr_le))
    | (intro _; jgr))

theorem jgr_loadStack (rd : Nat) (k : Int) : JGr 14 (loadStack rd k) := by
  unfold loadStack stackOff loadLocal loadConst LOAD MOV; jgr
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_loadStack _ _)

theorem jgr_storeStack (rs : Nat) (k : Int) (t : Nat) : JGr 10 (storeStack rs k t) := by
  unfold storeStack stackOff STORE MOV setPending; jgr
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_storeStack _ _ _)

theorem jgr_spillN : ∀ (l n : Nat), JGr (10 * n) (spillN l n)
  | _, 0 => by unfold spillN; exact jgr_pure _
  | l, n + 1 => by
    unfold spillN STORE
    exact jgr_bind_le jgr_E (fun _ => jgr_spillN (l + 1) n) (by omega)

theorem jgr_emitAbs (w opc reg : Nat) (addr : BitVec 64) : JGr 8 (emitAbs w opc reg addr) := by
  unfold emitAbs; jgr

theorem jgr_spillLocals : JGr 40 spillLocals := ⟨fun i s => by
  have e : jexec spillLocals i s = jexec (spillN 0 (min i.fc.nlocals NLREG)) i s := rfl
  rw [e]
  have := (jgr_spillN 0 (min i.fc.nlocals NLREG)).h i s
  have hm : min i.fc.nlocals NLREG ≤ 4 := Nat.min_le_right _ _
  exact ⟨by omega, this.2⟩⟩

theorem jgr_callHelper (h : Nat) : JGr 48 (callHelper h) := by
  unfold callHelper CALL_ABS
  exact jgr_bind_le (a := 40) (b := 8) jgr_spillLocals
    (fun _ => jgr_bind_le (a := 0) (b := 8) jgr_read (fun _ => jgr_emitAbs ..) (by omega)) (by omega)
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_callHelper _)

theorem jgr_deoptIf (cc : Option Nat) : JGr 6 (deoptIf cc) := by
  unfold deoptIf fail
  jgr
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_deoptIf _)

theorem jgr_refine (k : Int) (t : Nat) : JGr 0 (refine k t) := by
  unfold refine
  jgr
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_refine _ _)

theorem jgr_ALUI (op w d : Nat) (imm : Int) : JGr 14 (ALUI op w d imm) := by
  unfold ALUI
  jgr
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_ALUI _ _ _ _)

theorem jgr_tagOf (r : Nat) : JGr 21 (tagOf r) := by
  unfold tagOf MOV SHIFTI
  jgr
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_tagOf _)

theorem jgr_guardInt (r : Nat) (k : Int) : JGr 51 (guardInt r k) := by
  unfold guardInt stypeAt MOVSXD; jgr
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_guardInt _ _)

theorem jgr_loadDouble (x : Nat) (k : Int) : JGr 100 (loadDouble x k) := by
  unfold loadDouble stypeAt CVTSI2SD32 MOVQ_XR jumpFwd; jgr
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_loadDouble _ _)

theorem jgr_canonNan (r : Nat) : JGr 44 (canonNan r) := by
  unfold canonNan ALU; jgr
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_canonNan _)

theorem jgr_boxInt (r : Nat) : JGr 34 (boxInt r) := by
  unfold boxInt MOV32 ALU; jgr
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_boxInt _)

theorem jgr_boxBool (r : Nat) : JGr 24 (boxBool r) := by
  unfold boxBool ALU; jgr
macro_rules | `(tactic| jgr_leaf) => `(tactic| with_reducible_and_instances exact jgr_boxBool _)

end SafeJIT.X86.Jit
