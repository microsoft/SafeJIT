import SafeJIT.X86.Jit.Traj
import Std.Tactic.Do
open Std.Do
set_option mvcgen.warning false
set_option maxHeartbeats 1000000

/-!
# Frame properties of the x86 compile model

As on RV64 (`SafeJIT.Jit.Frame`): the code generator only appends to the code buffer or patches
`rel32` fields of branches it emitted itself (forward branches of the current instruction, its
guards, or the jump just emitted). So once a bytecode instruction is compiled, its code is final,
except for the `rel32` fields of the jumps to bytecode pcs, which `genFixups` patches at the end.

Hoare triples in `Std.Do`, proved by `mvcgen`. `XPre σ s` says that the code starts with `B0`
and every pending guard's field lies past it; fields (of jumps to bytecode pcs, and of the
guards) are disjoint and inside the code.
-/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- A snapshot of the compiler state: the parts that later code generation leaves alone. -/
structure XSnap where
  /-- the code so far -/
  B0 : List (BitVec 8)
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

/-- The `rel32` fields of the jumps `F` to bytecode pcs are disjoint, at increasing positions
in the code (of length `L`), and those after the first `j` are at or after `n`. -/
def XFixC (n j : Nat) (F : List (Nat × Nat)) (L : Nat) : Prop :=
  (∀ f ∈ F, f.1 + 4 ≤ L) ∧ (F.map Prod.fst).Pairwise (· + 4 ≤ ·) ∧ ∀ f ∈ F.drop j, n ≤ f.1

theorem XFixC.mono {n j L L' : Nat} {F : List (Nat × Nat)} (h : XFixC n j F L) (hl : L ≤ L') :
    XFixC n j F L' :=
  ⟨fun f hf => Nat.le_trans (h.1 f hf) hl, h.2⟩

theorem XFixC.weak {n j L : Nat} {F : List (Nat × Nat)} (h : XFixC n j F L) : XFixC 0 0 F L :=
  ⟨h.1, h.2.1, fun _ _ => Nat.zero_le _⟩

/-- The state extends the snapshot `σ`. -/
def XPfx (σ : XSnap) (s : JS) : Prop :=
  σ.B0 <+: s.buf ∧ σ.P <+: s.pcMap ∧ s.pcMap.length = σ.L ∧ s.deoptExit = σ.deoptExit ∧
    s.epilogue = σ.epilogue ∧ σ.F <+: s.fix ∧ XFixC σ.B0.length σ.F.length s.fix s.buf.length ∧
    (σ.fl = true → s.failed = true)

/-- The pending guards' fields are disjoint, at increasing positions inside the code. -/
def XGuardW (gs : List Nat) (L : Nat) : Prop := (∀ g ∈ gs, g + 4 ≤ L) ∧ gs.Pairwise (· + 4 ≤ ·)

/-- … and the pending guards are `σ.G` followed by guards past the frozen code. -/
def XPre (σ : XSnap) (s : JS) : Prop :=
  XPfx σ s ∧ σ.G <+: s.guards ∧ (∀ g ∈ s.guards.drop σ.G.length, σ.B0.length ≤ g) ∧
    XGuardW s.guards s.buf.length

theorem xj_prefix_set {α} {B l : List α} {i : Nat} {x : α} (h : B <+: l) (hi : B.length ≤ i) :
    B <+: l.set i x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.set_append_right _ _ hi]; exact List.prefix_append _ _

theorem xj_prefix_app {α} {B l : List α} {x : List α} (h : B <+: l) : B <+: l ++ x :=
  h.trans (List.prefix_append _ _)

theorem XPfx.mono {σ : XSnap} {s s' : JS} (h : XPfx σ s) (hb : σ.B0 <+: s'.buf)
    (hl : s.buf.length ≤ s'.buf.length) (hp : s'.pcMap = s.pcMap) (hd : s'.deoptExit = s.deoptExit)
    (he : s'.epilogue = s.epilogue) (hf : s'.fix = s.fix) (hfl : s.failed = true → s'.failed = true) :
    XPfx σ s' := by
  obtain ⟨_, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨hb, hp ▸ h2, hp ▸ h3, hd ▸ h4, he ▸ h5, hf ▸ h6, hf ▸ h7.mono hl, fun h => hfl (h8 h)⟩

theorem XGuardW.mono {gs : List Nat} {L L' : Nat} (h : XGuardW gs L) (hl : L ≤ L') : XGuardW gs L' :=
  ⟨fun g hg => Nat.le_trans (h.1 g hg) hl, h.2⟩

theorem XPre.put8 {σ : XSnap} {s : JS} {b : BitVec 8} (h : XPre σ s) :
    XPre σ { s with buf := s.buf ++ [b] } :=
  ⟨h.1.mono (xj_prefix_app h.1.1) (by simp) rfl rfl rfl rfl id, h.2.1, h.2.2.1,
    h.2.2.2.mono (by simp)⟩

theorem XPre.app {σ : XSnap} {s : JS} {bs : List (BitVec 8)} (h : XPre σ s) :
    XPre σ { s with buf := s.buf ++ bs } :=
  ⟨h.1.mono (xj_prefix_app h.1.1) (by simp) rfl rfl rfl rfl id, h.2.1, h.2.2.1,
    h.2.2.2.mono (by simp)⟩

/-- A Hoare triple from the action's effect. -/
theorem xj_triple_of {α} {m : JM α} {P : JS → Prop} {Q : α → JS → Prop}
    (h : ∀ i s, P s → Q (jexec m i s).1 (jexec m i s).2) :
    ⦃fun _ s => ⌜P s⌝⦄ m ⦃⇓ r _ s => ⌜Q r s⌝⦄ := by
  intro i s hs
  simp [wp]
  exact h i s hs

/-- … and back. -/
theorem xj_triple_jexec {α} {m : JM α} {P : JS → Prop} {Q : α → JS → Prop}
    (h : ⦃fun _ s => ⌜P s⌝⦄ m ⦃⇓ r _ s => ⌜Q r s⌝⦄) (i : JIn) (s : JS) (hs : P s) :
    Q (jexec m i s).1 (jexec m i s).2 := by
  have := h i s hs
  simp [wp] at this
  exact this

@[spec] theorem xput8_spec (b : BitVec 8) (σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (put8 b : JM Unit) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [put8]
  exact XPre.put8 ‹_›

@[spec] theorem xput32_spec (v : BitVec 32) (σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (put32 v : JM Unit) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [put32]

@[spec] theorem xput64_spec (v : BitVec 64) (σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (put64 v : JM Unit) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [put64]

@[spec] theorem xemit_spec (pfx w opc reg mem rm disp σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (emit pfx w opc reg mem rm disp) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [emit]

@[spec] theorem xfail_spec (σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (fail : JM Unit) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [fail]
  rename_i h _
  exact ⟨h.1.mono h.1.1 (Nat.le_refl _) rfl rfl rfl rfl (fun _ => rfl), h.2⟩

theorem XPre.set {σ : XSnap} {s : JS} {a : Nat} {b : BitVec 8} (h : XPre σ s) (ha : σ.B0.length ≤ a) :
    XPre σ { s with buf := s.buf.set a b } :=
  ⟨h.1.mono (xj_prefix_set h.1.1 ha) (by simp) rfl rfl rfl rfl id, h.2.1, h.2.2.1,
    h.2.2.2.mono (by simp)⟩

@[spec] theorem xpatchTo_spec (at_ t σ) (h : σ.B0.length ≤ at_) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (patchTo at_ t : JM Unit) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [patchTo]
  rename_i hp _
  exact (((hp.set h).set (by omega)).set (by omega)).set (by omega)

/-- The opcode bytes of `branchFwd cc`. -/
def xjBrOp : Option Nat → List (BitVec 8)
  | none => [0xe9]
  | some c => [0x0f, BitVec.ofNat 8 (0x80 ||| c)]

@[simp] theorem xj_jexec_map_get {α} (g : JS → α) (i : JIn) (s : JS) :
    jexec (g <$> (get : JM JS)) i s = (g s, s) := rfl

theorem jexec_branchFwd (cc : Option Nat) (i : JIn) (s : JS) :
    jexec (branchFwd cc) i s =
      (s.buf.length + (xjBrOp cc).length, { s with buf := s.buf ++ xjBrOp cc ++ le32 0 }) := by
  cases cc <;> simp [branchFwd, jexec_bind, len, xjBrOp, le32]

@[spec] theorem xbranchFwd_spec (cc σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (branchFwd cc)
      ⦃⇓ g _ s => ⌜XPre σ s ∧ σ.B0.length ≤ g ∧ g + 4 = s.buf.length⌝⦄ := by
  refine xj_triple_of fun i s h => ?_
  rw [jexec_branchFwd]
  refine ⟨by simpa using h.app (bs := xjBrOp cc ++ le32 0), ?_, ?_⟩
  · have := h.1.1.length_le; omega
  · simp [le32]; omega

/-- Closes `mvcgen`'s side conditions: the invariant, or a bound on a branch field, from
`branchFwd`'s postcondition. -/
macro "xjvc" : tactic => `(tactic| all_goals (intros; first | assumption | (simp_all only []; done) | (simp_all only []; omega)))

attribute [spec] MOV MOV32 LOAD LOAD32 STORE STORE32 LEA ALU ALUI TEST IMUL IDIV CQO NEG Jit.NOT SHIFT_CL
  SHIFTI BTC MOVSXD SETCC MOVZX8 PUSH POP Jit.RET JMP_R CALL_ABS LOAD_ABS STORE_ABS MOVQ_XR MOVQ_RX ADDSD MULSD SUBSD DIVSD
  CVTSI2SD32 UCOMISD len stackOff stypeAt localOff

theorem XPfx.setPcMap {σ : XSnap} {s : JS} {j : Nat} {v : Int} (hp : XPfx σ s) (h : σ.P.length ≤ j) :
    XPfx σ { s with pcMap := s.pcMap.set j v } :=
  ⟨hp.1, xj_prefix_set hp.2.1 h, by simp [hp.2.2.1], hp.2.2.2⟩

@[spec] theorem xsetPcMap_spec (j v σ) (h : σ.P.length ≤ j) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (setPcMap j v) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [setPcMap]
  rename_i hp _
  exact ⟨hp.1.setPcMap h, hp.2⟩

@[spec] theorem xpatchHere_spec (at_ σ) (h : σ.B0.length ≤ at_) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (patchHere at_ : JM Unit) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [patchHere]

@[spec] theorem xLI_spec (rd : Nat) (v : Int) (σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (LI rd v) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [LI]

@[spec] theorem xemitAbs_spec (w opc reg addr σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (emitAbs w opc reg addr) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [emitAbs]

@[spec] theorem xjumpFwd_spec (σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ jumpFwd ⦃⇓ g _ s => ⌜XPre σ s ∧ σ.B0.length ≤ g ∧ g + 4 = s.buf.length⌝⦄ := by
  mvcgen [jumpFwd]

@[spec] theorem xjumpBack_spec (t σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (jumpBack t) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [jumpBack]; xjvc


/-- A jump to the entry of `t` (patched at the end). -/
theorem jexec_jumpToPcIf_fix (cc : Option Nat) (t : Nat) (i : JIn) (s : JS) (hj : ¬ xjHead i s t) :
    jexec (jumpToPcIf cc t) i s = ((), { s with
      buf := s.buf ++ xjBrOp cc ++ le32 0
      fix := s.fix ++ [(s.buf.length + (xjBrOp cc).length, t)] }) := by
  unfold xjHead at hj
  simp only [jumpToPcIf, jexec_bind, jexec_get, jexec_read, hj, ↓reduceIte]
  simp [jexec_bind, jexec_branchFwd]; rfl

/-- A jump straight to the head of `t`. -/
theorem jexec_jumpToPcIf_head (cc : Option Nat) (t : Nat) (i : JIn) (s : JS) (hj : xjHead i s t) :
    jexec (jumpToPcIf cc t) i s = jexec (patchTo (s.buf.length + (xjBrOp cc).length)
      (s.head.getD t (-1)).toNat) i { s with buf := s.buf ++ xjBrOp cc ++ le32 0 } := by
  unfold xjHead at hj
  simp only [jumpToPcIf, jexec_bind, jexec_get, jexec_read, hj, and_self, ↓reduceIte]
  simp only [jexec_bind, jexec_branchFwd]

/-- The fields of `s` after a jump to an entry. -/
theorem XPre.jfix {σ : XSnap} {s : JS} (cc : Option Nat) (t : Nat) (h : XPre σ s) :
    XPre σ { s with
      buf := s.buf ++ xjBrOp cc ++ le32 0
      fix := s.fix ++ [(s.buf.length + (xjBrOp cc).length, t)] } := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, ⟨h7, h8, h9⟩, h10⟩, g1, g2, g3⟩ := h
  have hB := h1.length_le
  refine ⟨⟨xj_prefix_app (xj_prefix_app h1), h2, h3, h4, h5, xj_prefix_app h6, ⟨?_, ?_, ?_⟩, h10⟩, g1, g2,
    g3.mono (by simp)⟩
  · intro f hf
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · have := h7 f hf; simp [le32]; omega
    · simp [le32]; omega
  · simp only [List.map_append, List.map_cons, List.map_nil, List.pairwise_append,
      List.pairwise_singleton, List.mem_singleton, forall_eq, true_and, List.mem_map]
    refine ⟨h8, ?_⟩
    rintro _ ⟨f, hf, rfl⟩; have := h7 f hf; omega
  · intro f hf
    rw [List.drop_append_of_le_length h6.length_le] at hf
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · exact h9 f hf
    · simp; omega

@[spec] theorem xjumpToPcIf_spec (cc t σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (jumpToPcIf cc t) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  refine xj_triple_of fun i s h => ?_
  by_cases hj : xjHead i s t
  · rw [jexec_jumpToPcIf_head _ _ _ _ hj]
    have hB := h.1.1.length_le
    exact xj_triple_jexec (xpatchTo_spec _ _ σ (by omega)) i _ (by simpa using h.app (bs := xjBrOp cc ++ le32 0))
  · rw [jexec_jumpToPcIf_fix _ _ _ _ hj]
    exact h.jfix cc t

@[simp] theorem jexec_modify' (g : JS → JS) (i : JIn) (s : JS) :
    jexec (modify g : JM Unit) i s = ((), g s) := rfl

@[spec] theorem xdeoptIf_spec (cc σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (deoptIf cc) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  refine xj_triple_of fun i s h => ?_
  simp only [deoptIf, jexec_bind, jexec_get]
  by_cases hg : s.guards.length = 64 <;> simp only [hg, ↓reduceIte]
  · exact xj_triple_jexec (xfail_spec σ) i s h
  · simp only [jexec_bind, jexec_branchFwd, jexec_modify']
    obtain ⟨hp, g1, g2, ⟨g3, g4⟩⟩ := h
    have hB := hp.1.length_le
    have hl : s.buf.length ≤ (s.buf ++ xjBrOp cc ++ le32 0).length := by simp
    refine ⟨hp.mono (xj_prefix_app (xj_prefix_app hp.1)) hl rfl rfl rfl rfl id,
      xj_prefix_app g1, ?_, ?_, ?_⟩
    · intro g hg
      rw [List.drop_append_of_le_length g1.length_le] at hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact g2 g hg
      · omega
    · intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact Nat.le_trans (g3 g hg) hl
      · simp [le32]; omega
    · show List.Pairwise _ (_ ++ _)
      simp only [List.pairwise_append, List.pairwise_singleton, List.mem_singleton, forall_eq]
      exact ⟨g4, trivial, fun g hg => by have := g3 g hg; omega⟩

@[spec] theorem xspillN_spec (l n σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (spillN l n) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [spillN]
  | succ n ih => mvcgen [spillN, ih]
@[spec] theorem xfillN_spec (l n σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (fillN l n) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [fillN]
  | succ n ih => mvcgen [fillN, ih]
@[spec] theorem xspillLocals_spec (σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ spillLocals ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [spillLocals, nlreg]
@[spec] theorem xfillLocals_spec (σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ fillLocals ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [fillLocals, nlreg]
@[spec] theorem xcallHelper_spec (h σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (callHelper h) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [callHelper]
@[spec] theorem xloadLocal_spec (r l σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (loadLocal r l) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [loadLocal]
@[spec] theorem xloadConst_spec (r v σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (loadConst r v) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [loadConst]
@[spec] theorem xsetPending_spec (k t a σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (setPending k t a) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [setPending] <;> simp_all [XPre, XPfx]
@[spec] theorem xmaterialize_spec (k t a σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (materialize k t a) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [materialize]
@[spec] theorem xflushN_spec (k n σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (flushN k n) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [flushN]
  | succ n ih => mvcgen [flushN, ih]
@[spec] theorem xflushBelow_spec (n σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (flushBelow n) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [flushBelow] <;> simp_all [XPre, XPfx]
@[spec] theorem xconvLocal_spec (l k n σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (convLocal l k n) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [convLocal]
  | succ n ih => mvcgen [convLocal, ih] <;> simp_all [XPre, XPfx]
@[spec] theorem xstubN_spec (k n σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (stubN k n) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [stubN]
  | succ n ih => mvcgen [stubN, ih]
@[spec] theorem xsnapN_spec (k n σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (snapN k n) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [snapN]
  | succ n ih => mvcgen [snapN, ih] <;> simp_all [XPre, XPfx]
@[spec] theorem xvirtKeep_spec (pc op d σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (virtKeep pc op d) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [virtKeep]
@[spec] theorem xloadStack_spec (r k σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (loadStack r k) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [loadStack]
@[spec] theorem xstoreStack_spec (r k t σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (storeStack r k t) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [storeStack] <;> simp_all [XPre, XPfx]
@[spec] theorem xrefine_spec (k t σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (refine k t) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [refine] <;> simp_all [XPre, XPfx]
@[spec] theorem xtagOf_spec (r σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (tagOf r) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [tagOf]
@[spec] theorem xguardInt_spec (r k σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (guardInt r k) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [guardInt]
@[spec] theorem xguardBool_spec (r k σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (guardBool r k) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [guardBool]
@[spec] theorem xguardArray_spec (r k σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (guardArray r k) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [guardArray]
@[spec] theorem xloadDouble_spec (r k σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (loadDouble r k) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [loadDouble]; xjvc
@[spec] theorem xcanonNan_spec (r σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (canonNan r) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  unfold canonNan
  generalize INT_BOX.toInt = c1
  generalize CANON_NAN.toInt = c2
  mvcgen; xjvc
@[spec] theorem xboxInt_spec (r σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (boxInt r) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [boxInt]
@[spec] theorem xboxBool_spec (r σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (boxBool r) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [boxBool]
@[spec] theorem xsetBool_spec (cc σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (setBool cc) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [setBool]
@[spec] theorem xgenIntArith_spec (op σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genIntArith op) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [genIntArith]; xjvc
@[spec] theorem xgenDblCompare_spec (op σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genDblCompare op) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [genDblCompare]

@[spec] theorem xgenBinop_spec (pc op d br σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genBinop pc op d br) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  rcases br with _ | ⟨_, _⟩ <;> mvcgen [genBinop, genBinopInt, genBinopDouble, genBinopGeneric] <;> xjvc
@[spec] theorem xgenUnop_spec (pc op d σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genUnop pc op d) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [genUnop, genUnopInt, genUnopBool, genUnopDouble, genUnopGeneric]; xjvc
@[spec] theorem xgenCondJump_spec (pc op d t σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genCondJump pc op d t) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [genCondJump]; xjvc
@[spec] theorem xelemAddr_spec (σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ elemAddr ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by mvcgen [elemAddr]
@[spec] theorem xgenGetElem_spec (pc d σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genGetElem pc d) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [genGetElem]; xjvc
@[spec] theorem xgenSetElem_spec (pc d σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genSetElem pc d) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [genSetElem]; xjvc
@[spec] theorem xgenGetLength_spec (pc d σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genGetLength pc d) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [genGetLength]; xjvc
@[spec] theorem xpatchAll_spec (gs σ) (h : ∀ g ∈ gs, σ.B0.length ≤ g) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (patchAll gs) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  induction gs with
  | nil => mvcgen [patchAll]
  | cons g gs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    refine xj_triple_of fun i s hs => ?_
    simp only [patchAll, jexec_bind]
    exact xj_triple_jexec (ih h.2) i _ (xj_triple_jexec (xpatchHere_spec g σ h.1) i s hs)
@[spec] theorem xgenIcCheck_spec (a b σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genIcCheck a b) ⦃⇓ ms _ s => ⌜XPre σ s ∧ ∀ g ∈ ms, σ.B0.length ≤ g⌝⦄ := by
  mvcgen [genIcCheck]
  all_goals (intros; simp_all only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, and_true]; try omega)
@[spec] theorem xgenGetProp_spec (pc d σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genGetProp pc d) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [genGetProp]
  all_goals (intros; simp_all only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; try omega)
  rename_i h
  rcases h with h | h
  · exact (‹XPre σ _ ∧ ∀ g ∈ _, σ.B0.length ≤ g›).2 _ h
  · subst h; omega
@[spec] theorem xgenSetProp_spec (pc d σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genSetProp pc d) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [genSetProp]; xjvc
@[spec] theorem xgenObjOp_spec (pc d σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genObjOp pc d) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [genObjOp]

set_option maxRecDepth 10000 in
@[spec] theorem xgenInsn_spec (pc op d σ) (h : σ.P.length ≤ pc + 1) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genInsn pc op d) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [genInsn, genConst, genDup, genDup2, genGetLocal, genSetLocal, genGetGlobal, genSetGlobal,
    genCall, genReturn, genNewArray]
  all_goals first
    | (simp_all only [XPre, XPfx]; done)
    | (simp +zetaDelta only [Sep.opSize]; omega)

theorem XPre.guards_ge {σ : XSnap} {s : JS} (h : XPre σ s) (hG : σ.G = []) :
    ∀ g ∈ s.guards, σ.B0.length ≤ g := by
  have := h.2.2.1; simp only [hG, List.length_nil, List.drop_zero] at this; exact this

@[spec] theorem xgenStub_spec (pc σ) (hG : σ.G = []) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genStub pc) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [genStub]
  all_goals first
    | (rename_i h; exact h.guards_ge hG)
    | (rename_i h; exact h.1.guards_ge hG)
    | xjvc

@[spec] theorem xclearPcMap_spec (a k σ) (h : σ.P.length ≤ a) :
    ⦃fun _ s => ⌜XPfx σ s⌝⦄ (clearPcMap a k) ⦃⇓ _ _ s => ⌜XPfx σ s⌝⦄ := by
  induction k generalizing a with
  | zero => mvcgen [clearPcMap]
  | succ k ih =>
    refine xj_triple_of fun i s hs => ?_
    simp only [clearPcMap, jexec_bind]
    exact xj_triple_jexec (ih (a + 1) (by omega)) i _ (hs.setPcMap h)

@[spec] theorem xforgetAll_spec (σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ forgetAll ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  refine xj_triple_of fun i s hs => ?_
  simp only [jexec_forgetAll]; exact hs

@[spec] theorem xcheckOne_spec (l t σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (checkOne l t) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [checkOne] <;> simp_all [XPre, XPfx]

@[spec] theorem xcheckN_spec (f n l σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (checkN f l n) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [checkN]
  | succ n ih => mvcgen [checkN, ih]

@[spec] theorem xcheckFacts_spec (f σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (checkFacts f) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [checkFacts]

@[spec] theorem xsetHead_spec (pc v σ) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (setHead pc v) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [setHead] <;> simp_all [XPre, XPfx]

@[spec] theorem xgenBody_spec (pc op d σ) (h : σ.P.length ≤ pc + 1) (hG : σ.G = []) :
    ⦃fun _ s => ⌜XPre σ s⌝⦄ (genBody pc op d) ⦃⇓ _ _ s => ⌜XPre σ s⌝⦄ := by
  mvcgen [genBody] <;> simp_all +zetaDelta [XPre, XPfx]

/-- One step of the main loop leaves the state so far alone (whatever the pending guards). -/
theorem xgenStep_spec' (pc σ) (h : σ.P.length ≤ pc) (hG : σ.G = []) :
    ⦃fun _ s => ⌜XPfx σ s⌝⦄ (genStep pc) ⦃⇓ _ _ s => ⌜XPfx σ s⌝⦄ := by
  mvcgen [genStep, setPcMap]
  all_goals first
    | omega
    | (simp_all +zetaDelta [XPre, XPfx, XGuardW, xj_prefix_set]; done)
    | (simp_all +zetaDelta [XPre, XPfx, XGuardW, xj_prefix_set]; omega)

theorem xgenStep_spec (pc σ) (h : σ.P.length ≤ pc) :
    ⦃fun _ s => ⌜XPfx σ s⌝⦄ (genStep pc) ⦃⇓ _ _ s => ⌜XPfx σ s⌝⦄ :=
  xgenStep_spec' pc { σ with G := [] } h rfl

theorem xgenFrom_spec (L pc σ) (h : σ.P.length ≤ pc) :
    ⦃fun _ s => ⌜XPfx σ s⌝⦄ (genFrom L pc) ⦃⇓ _ _ s => ⌜XPfx σ s⌝⦄ := by
  induction pc using genFrom.induct L with
  | case1 pc hl ih => rw [genFrom, if_pos hl]; mvcgen [ih, xgenStep_spec] <;> simp_all <;> omega
  | case2 pc hl => rw [genFrom, if_neg hl]; mvcgen

end SafeJIT.X86.Jit
