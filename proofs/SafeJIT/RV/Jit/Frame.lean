import SafeJIT.RV.Jit.Model
import Std.Tactic.Do
open Std.Do SafeJIT.Jit
set_option mvcgen.warning false

/-!
# Frame properties of the JIT model

The code generator only ever appends to the code buffer or patches branches it emitted
itself (forward branches of the current instruction, its guards, or the jump just emitted).
So once a bytecode instruction is compiled, its code is final (`genFrom_spec`), except for the
jumps to bytecode pcs, which `genFixups` patches at the end.

These are Hoare triples in `Std.Do`, proved by `mvcgen`. The invariant `Pre σ s` says that the
code starts with `B0` and every pending guard lies past it (`patchAll` patches the guards).
It names the frozen prefix `B0` rather than its length so that `mvcgen` can't instantiate the
length with a patch position.
-/

namespace SafeJIT.Jit

/-- A snapshot of the compiler state: the parts that later code generation leaves alone. -/
structure Snap where
  /-- the code so far -/
  B0 : List W
  /-- the pc map so far -/
  P : List Int
  /-- the length of the pc map -/
  L : Nat
  deoptExit : Nat
  epilogue : Nat
  /-- the jumps to bytecode pcs so far -/
  F : List (Nat × Nat)
  /-- whether compilation had failed (failure is sticky) -/
  fl : Bool
  /-- the pending guards that may lie inside the frozen code -/
  G : List Nat

/-- The jumps `F` to bytecode pcs are at increasing positions in the code (of length `L`), and
those after the first `j` are at or after `n`. -/
def FixC (n j : Nat) (F : List (Nat × Nat)) (L : Nat) : Prop :=
  (∀ f ∈ F, f.1 < L) ∧ (F.map Prod.fst).Pairwise (· < ·) ∧ ∀ f ∈ F.drop j, n ≤ f.1

theorem FixC.mono {n j L L' : Nat} {F : List (Nat × Nat)} (h : FixC n j F L) (hl : L ≤ L') :
    FixC n j F L' :=
  ⟨fun f hf => Nat.lt_of_lt_of_le (h.1 f hf) hl, h.2⟩

@[simp] theorem FixC.succ {n j L : Nat} {F : List (Nat × Nat)} (h : FixC n j F L) : FixC n j F (L + 1) :=
  h.mono (Nat.le_succ L)

/-- The state extends the snapshot `σ`. -/
def Pfx (σ : Snap) (s : JS) : Prop :=
  σ.B0 <+: s.buf ∧ σ.P <+: s.pcMap ∧ s.pcMap.length = σ.L ∧ s.deoptExit = σ.deoptExit ∧
    s.epilogue = σ.epilogue ∧ σ.F <+: s.fix ∧ FixC σ.B0.length σ.F.length s.fix s.buf.length ∧
    (σ.fl = true → s.failed = true)

/-- … and the pending guards are `σ.G` followed by guards past the frozen code. -/
def Pre (σ : Snap) (s : JS) : Prop :=
  Pfx σ s ∧ σ.G <+: s.guards ∧ (∀ g ∈ s.guards.drop σ.G.length, σ.B0.length ≤ g) ∧
    ∀ g ∈ s.guards, g < s.buf.length

theorem prefix_set {α} {B l : List α} {i : Nat} {x : α} (h : B <+: l) (hi : B.length ≤ i) :
    B <+: l.set i x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.set_append_right _ _ hi]; exact List.prefix_append _ _

theorem prefix_snoc {α} {B l : List α} {x : α} (h : B <+: l) : B <+: l ++ [x] :=
  h.trans (List.prefix_append _ _)

theorem FixC.weak {n j L : Nat} {F : List (Nat × Nat)} (h : FixC n j F L) : FixC 0 0 F L :=
  ⟨h.1, h.2.1, fun _ _ => Nat.zero_le _⟩

/-- The jumps to bytecode pcs are at increasing positions inside the code. -/
abbrev FixW (s : JS) : Prop := FixC 0 0 s.fix s.buf.length

theorem Pfx.mono {σ : Snap} {s s' : JS} (h : Pfx σ s) (hb : σ.B0 <+: s'.buf)
    (hl : s.buf.length ≤ s'.buf.length) (hp : s'.pcMap = s.pcMap) (hd : s'.deoptExit = s.deoptExit)
    (he : s'.epilogue = s.epilogue) (hf : s'.fix = s.fix) (hfl : s.failed = true → s'.failed = true) :
    Pfx σ s' := by
  obtain ⟨_, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨hb, hp ▸ h2, hp ▸ h3, hd ▸ h4, he ▸ h5, hf ▸ h6, hf ▸ h7.mono hl, fun h => hfl (h8 h)⟩

theorem Pfx.put {σ : Snap} {s : JS} {w : W} (h : Pfx σ s) : Pfx σ { s with buf := s.buf ++ [w] } :=
  h.mono (prefix_snoc h.1) (by simp) rfl rfl rfl rfl id

theorem Pfx.set {σ : Snap} {s : JS} {a : Nat} {w : W} {b : Bool} (h : Pfx σ s) (ha : σ.B0.length ≤ a) :
    Pfx σ { s with buf := s.buf.set a w, failed := s.failed || b } :=
  h.mono (prefix_set h.1 ha) (by simp) rfl rfl rfl rfl (by simp_all)

theorem Pfx.jump {σ : Snap} {s : JS} {t : Nat} {w : W} (h : Pfx σ s) :
    Pfx σ { s with fix := s.fix ++ [(s.buf.length, t)], buf := s.buf ++ [w] } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨h7, h8, h9⟩, h10⟩ := h
  refine ⟨prefix_snoc h1, h2, h3, h4, h5, prefix_snoc h6, ⟨?_, ?_, ?_⟩, h10⟩
  · intro f hf
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · have := h7 f hf; simp; omega
    · simp
  · simp only [List.map_append, List.map_cons, List.map_nil, List.pairwise_append, List.pairwise_singleton,
      List.mem_singleton, forall_eq, true_and, List.mem_map]
    refine ⟨h8, ?_⟩
    rintro _ ⟨f, hf, rfl⟩; exact h7 f hf
  · intro f hf
    rw [List.drop_append_of_le_length h6.length_le] at hf
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · exact h9 f hf
    · exact h1.length_le

theorem Pre.put {σ : Snap} {s : JS} {w : W} (h : Pre σ s) : Pre σ { s with buf := s.buf ++ [w] } :=
  ⟨h.1.put, h.2.1, h.2.2.1, fun g hg => by
    simp only [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt (h.2.2.2 g hg)⟩

@[spec] theorem put_spec (w : W) (σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (put w : JM Unit) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [put]
  exact Pre.put ‹_›

@[spec] theorem fail_spec (σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (fail : JM Unit) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [fail]
  rename_i h _
  exact ⟨h.1.mono h.1.1 (Nat.le_refl _) rfl rfl rfl rfl (fun _ => rfl), h.2⟩

@[spec] theorem patchTo_spec (at_ t σ) (h : σ.B0.length ≤ at_) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (patchTo at_ t : JM Unit) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [patchTo]
  all_goals (simp_all +zetaDelta [Pre, Pfx, prefix_set])

@[spec] theorem branchFwd_spec (f a b σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (branchFwd f a b) ⦃⇓ g _ s => ⌜Pre σ s ∧ σ.B0.length ≤ g ∧ g < s.buf.length⌝⦄ := by
  simp only [branchFwd, put]
  mvcgen [len]
  have h := ‹Pre σ _›
  refine ⟨h.put, ?_, ?_⟩ <;> simp +zetaDelta [h.1.1.length_le]

attribute [spec] ADD SUB SLT SLTU XOR OR AND MUL DIV REM ADDW SUBW SLLW SRLW SRAW ADDI SLTIU XORI ANDI SLLI SRLI ADDIW LD LWU SD SW LUI JALR SEXT_W FADD_D FSUB_D FMUL_D FDIV_D FNEG_D FLE_D FLT_D FEQ_D FCVT_D_W FMV_X_D FMV_D_X len stackOff stypeAt

theorem Pfx.setPcMap {σ : Snap} {s : JS} {j : Nat} {v : Int} (hp : Pfx σ s) (h : σ.P.length ≤ j) :
    Pfx σ { s with pcMap := s.pcMap.set j v } :=
  ⟨hp.1, prefix_set hp.2.1 h, by simp [hp.2.2.1], hp.2.2.2⟩

@[spec] theorem setPcMap_spec (j v σ) (h : σ.P.length ≤ j) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (setPcMap j v) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [setPcMap]
  rename_i hp _
  exact ⟨hp.1.setPcMap h, hp.2⟩

@[spec] theorem patchHere_spec (at_ σ) (h : σ.B0.length ≤ at_) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (patchHere at_ : JM Unit) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [patchHere, len]

@[spec] theorem LI_spec (rd : Nat) (v : Int) (σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (LI rd v) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  induction v using LI.induct with
  | case1 v h => rw [LI, if_pos h]; mvcgen <;> simp_all
  | case2 v h1 h2 => rw [LI, if_neg h1, if_pos h2]; mvcgen <;> simp_all
  | case3 v h1 h2 ih => rw [LI, if_neg h1, if_neg h2]; mvcgen [ih] <;> simp_all

@[spec] theorem LDX_spec (rd b off σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (LDX rd b off) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [LDX] <;> simp_all
@[spec] theorem SDX_spec (rd b off σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (SDX rd b off) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [SDX] <;> simp_all
@[spec] theorem jumpFwd_spec (σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ jumpFwd ⦃⇓ g _ s => ⌜Pre σ s ∧ σ.B0.length ≤ g⌝⦄ := by
  simp only [jumpFwd, put]
  mvcgen [len]
  have h := ‹Pre σ _›
  refine ⟨h.put, ?_⟩; simp +zetaDelta [h.1.1.length_le]
@[spec] theorem jumpBack_spec (t σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (jumpBack t) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  simp only [jumpBack, put]
  mvcgen [len]
  all_goals first
    | exact Pre.put ‹_›
    | (have h := ‹Pre σ _›; simp +zetaDelta [h.1.1.length_le])
@[spec] theorem jumpToPc_spec (t σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (jumpToPc t) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  simp only [jumpToPc, put]
  mvcgen [len]
  have h := ‹Pre σ _›
  exact ⟨h.1.jump, h.2.1, h.2.2.1, fun g hg => by
    exact Nat.lt_of_lt_of_le (h.2.2.2 g hg) (by simp +zetaDelta)⟩
@[spec] theorem jumpToPcUnless_spec (f a b t σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (jumpToPcUnless f a b t) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [jumpToPcUnless] <;> simp_all
@[spec] theorem deoptIf_spec (f a b σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (deoptIf f a b) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [deoptIf]
  all_goals (simp_all +zetaDelta [Pre, Pfx]; try (rintro g (h | rfl) <;> simp_all))
  rename_i h1
  refine ⟨h1.1.2.1.trans (List.prefix_append _ _), ?_, ?_⟩
  · intro g hg
    rw [List.drop_append_of_le_length h1.1.2.1.length_le] at hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact h1.1.2.2.1 g hg
    · exact h1.2.1
  · intro g hg
    rcases hg with hg | rfl
    · exact h1.1.2.2.2 g hg
    · exact h1.2.2
@[spec] theorem spillN_spec (l n σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (spillN l n) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [spillN] <;> simp_all
  | succ n ih => mvcgen [spillN, ih] <;> simp_all
@[spec] theorem spillLocals_spec (σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ spillLocals ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [spillLocals, nlreg] <;> simp_all
@[spec] theorem fillN_spec (l n σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (fillN l n) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [fillN] <;> simp_all
  | succ n ih => mvcgen [fillN, ih] <;> simp_all
@[spec] theorem fillLocals_spec (σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ fillLocals ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [fillLocals, nlreg] <;> simp_all
@[spec] theorem callHelper_spec (h σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (callHelper h) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [callHelper] <;> simp_all
@[spec] theorem boxInt_spec (r σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (boxInt r) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [boxInt] <;> simp_all
@[spec] theorem loadLocal_spec (r l σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (loadLocal r l) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [loadLocal] <;> simp_all
@[spec] theorem loadConst_spec (r v σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (loadConst r v) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [loadConst] <;> simp_all
@[spec] theorem setPending_spec (k t a σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (setPending k t a) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [setPending] <;> simp_all; all_goals simp_all [Pre, Pfx]
@[spec] theorem materialize_spec (k t a σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (materialize k t a) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [materialize] <;> simp_all
@[spec] theorem flushN_spec (k n σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (flushN k n) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [flushN] <;> simp_all
  | succ n ih => mvcgen [flushN, ih] <;> simp_all
@[spec] theorem flushBelow_spec (n σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (flushBelow n) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [flushBelow] <;> simp_all; all_goals simp_all [Pre, Pfx]
@[spec] theorem convLocal_spec (l k n σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (convLocal l k n) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [convLocal] <;> simp_all
  | succ n ih => mvcgen [convLocal, ih] <;> simp_all; all_goals simp_all [Pre, Pfx]
@[spec] theorem stubN_spec (k n σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (stubN k n) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [stubN] <;> simp_all
  | succ n ih => mvcgen [stubN, ih] <;> simp_all
@[spec] theorem snapN_spec (k n σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (snapN k n) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [snapN] <;> simp_all
  | succ n ih => mvcgen [snapN, ih] <;> simp_all; all_goals simp_all [Pre, Pfx]
@[spec] theorem virtKeep_spec (pc op d σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (virtKeep pc op d) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [virtKeep, stypeAt] <;> simp_all
@[spec] theorem loadStack_spec (r k σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (loadStack r k) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [loadStack] <;> simp_all
@[spec] theorem storeStack_spec (r k t σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (storeStack r k t) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [storeStack] <;> simp_all; all_goals simp_all [Pre, Pfx]
@[spec] theorem refine_spec (k t σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (refine k t) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [refine] <;> simp_all; all_goals simp_all [Pre, Pfx]
@[spec] theorem guardInt_spec (r k σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (guardInt r k) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [guardInt] <;> simp_all
@[spec] theorem guardBool_spec (r k σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (guardBool r k) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [guardBool] <;> simp_all
@[spec] theorem guardArray_spec (r k σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (guardArray r k) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [guardArray] <;> simp_all
@[spec] theorem loadDouble_spec (r k σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (loadDouble r k) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [loadDouble] <;> simp_all
@[spec] theorem canonNan_spec (r σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (canonNan r) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [canonNan] <;> simp_all
@[spec] theorem boxBool_spec (r σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (boxBool r) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [boxBool] <;> simp_all
@[spec] theorem genIntArith_spec (op σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (genIntArith op) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [genIntArith] <;> simp_all
@[spec] theorem genBinop_spec (pc op d br σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (genBinop pc op d br) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  rcases br with _ | ⟨_, _⟩ <;> mvcgen [genBinop] <;> simp_all
@[spec] theorem genUnop_spec (pc op d σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (genUnop pc op d) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [genUnop] <;> simp_all
@[spec] theorem genCondJump_spec (pc op d t σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (genCondJump pc op d t) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [genCondJump] <;> simp_all
@[spec] theorem genGetElem_spec (pc d σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (genGetElem pc d) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [genGetElem] <;> simp_all
@[spec] theorem genSetElem_spec (pc d σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (genSetElem pc d) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [genSetElem] <;> simp_all
@[spec] theorem genGetLength_spec (pc d σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (genGetLength pc d) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen [genGetLength] <;> simp_all
@[spec] theorem patchAll_spec (gs σ) (h : ∀ g ∈ gs, σ.B0.length ≤ g) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (patchAll gs) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  induction gs with
  | nil => mvcgen [patchAll]
  | cons g gs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    mvcgen [patchAll, ih] <;> simp_all

@[spec] theorem genIcCheck_spec (a b σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (genIcCheck a b) ⦃⇓ ms _ s => ⌜Pre σ s ∧ ∀ g ∈ ms, σ.B0.length ≤ g⌝⦄ := by
  mvcgen [genIcCheck] <;> simp_all
set_option maxHeartbeats 4000000 in
@[spec] theorem genGetProp_spec (pc d σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (genGetProp pc d) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [genGetProp] <;> simp_all
  rintro g (hg | rfl)
  · exact (‹Pre σ _ ∧ ∀ g ∈ _, σ.B0.length ≤ g›).2 g hg
  · exact (‹Pre σ _ ∧ σ.B0.length ≤ _ ∧ _ < _›).2.1
@[spec] theorem setPropHit_spec (σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ setPropHit ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [setPropHit] <;> simp_all
@[spec] theorem setPropTail_spec (ms σ) (h : ∀ g ∈ ms, σ.B0.length ≤ g) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (setPropTail ms) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [setPropTail] <;> simp_all
@[spec] theorem setPropHead_spec (pc d σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (setPropHead pc d) ⦃⇓ ms _ s => ⌜Pre σ s ∧ ∀ g ∈ ms, σ.B0.length ≤ g⌝⦄ := by
  mvcgen [setPropHead] <;> simp_all
@[spec] theorem genSetProp_spec (pc d σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (genSetProp pc d) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [genSetProp] <;> simp_all
@[spec] theorem genObjOp_spec (pc d σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (genObjOp pc d) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [genObjOp] <;> simp_all
set_option maxRecDepth 10000 in
@[spec] theorem genInsn_spec (pc op d σ) (h : σ.P.length ≤ pc + 1) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (genInsn pc op d) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [genInsn] <;> simp_all
  all_goals (simp +zetaDelta only [Sep.opSize]; omega)

@[spec] theorem genStub_spec (pc σ) (hG : σ.G = []) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (genStub pc) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [genStub] <;> simp_all [Pre, Pfx]

@[spec] theorem clearPcMap_spec (a k σ) (h : σ.P.length ≤ a) :
    ⦃fun _ s => ⌜Pfx σ s⌝⦄ (clearPcMap a k) ⦃⇓ _ _ s => ⌜Pfx σ s⌝⦄ := by
  induction k generalizing a with
  | zero => mvcgen [clearPcMap]
  | succ k ih =>
    mvcgen [clearPcMap, setPcMap, ih]
    · omega
    · exact Pfx.setPcMap ‹_› h

@[spec] theorem forgetAll_pre (σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ forgetAll ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [forgetAll] <;> simp_all [Pre, Pfx]

@[spec] theorem genBody_spec (pc op d σ) (h : σ.P.length ≤ pc + 1) (hG : σ.G = []) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (genBody pc op d) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [genBody] <;> simp_all +zetaDelta [Pre, Pfx]

@[spec] theorem checkOne_spec (l t σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (checkOne l t) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [checkOne] <;> simp_all

@[spec] theorem checkN_spec (f l n σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (checkN f l n) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [checkN]
  | succ n ih => mvcgen [checkN, ih] <;> simp_all

@[spec] theorem checkFacts_spec (f σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (checkFacts f) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [checkFacts]

@[spec] theorem setHead_spec (pc v σ) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (setHead pc v) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [setHead] <;> simp_all [Pre, Pfx]

/-- One step of the main loop leaves the state so far alone (whatever the pending guards). -/
theorem genStep_spec' (pc σ) (h : σ.P.length ≤ pc) (hG : σ.G = []) :
    ⦃fun _ s => ⌜Pfx σ s⌝⦄ (genStep pc) ⦃⇓ _ _ s => ⌜Pfx σ s⌝⦄ := by
  mvcgen [genStep, setPcMap] <;> simp_all +zetaDelta [Pre, Pfx, prefix_set] <;> omega

theorem genStep_spec (pc σ) (h : σ.P.length ≤ pc) :
    ⦃fun _ s => ⌜Pfx σ s⌝⦄ (genStep pc) ⦃⇓ _ _ s => ⌜Pfx σ s⌝⦄ :=
  genStep_spec' pc { σ with G := [] } h rfl

theorem genFrom_spec (L pc σ) (h : σ.P.length ≤ pc) :
    ⦃fun _ s => ⌜Pfx σ s⌝⦄ (genFrom L pc) ⦃⇓ _ _ s => ⌜Pfx σ s⌝⦄ := by
  induction pc using genFrom.induct L with
  | case1 pc hl ih => rw [genFrom, if_pos hl]; mvcgen [ih, genStep_spec] <;> simp_all <;> omega
  | case2 pc hl => rw [genFrom, if_neg hl]; mvcgen

end SafeJIT.Jit
