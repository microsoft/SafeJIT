import JuicySteak.Jit.Arith

/-!
# JIT code for binary operators with the `S_INT` strategy

The guarded inline integer paths of `genBinop`: arithmetic (`wp_BinIA`), comparisons producing a
boolean (`wp_BinIC`), and comparisons fused with the following conditional jump (`wp_BinIF`).
-/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

open Std.Do in
theorem intT_spec (k : Int) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (boxInt A3 >>= fun _ => storeStack A3 k AT_INT) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  Std.Do.Triple.bind _ _ (boxInt_spec A3 σ) (fun _ => storeStack_spec A3 k AT_INT σ)



open Std.Do in
theorem CF.bindK {α β} {i : JIn} {q : Nat} {s : JS} {a : JM α} {b : JM β}
    (ha : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ a ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄)
    (hb : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ b ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄)
    (hs : StW s) (hc : CF i q s (exec (a >>= fun _ => b) i s).2) :
    CF i q s (exec a i s).2 ∧ CF i q (exec a i s).2 (exec b i (exec a i s).2).2 :=
  CF.bind (f := fun _ => b) ha (fun σ => hb σ) hs hc

/-! ## Static types along the `S_INT` paths -/

/-- `s'` only refines static types of `s` to `AT_INT` (which carries no information). -/
def IntRef (s s' : JS) : Prop :=
  s'.ssrc = s.ssrc ∧ (∀ k, s'.stype.getD k 0 = s.stype.getD k 0 ∨ s'.stype.getD k 0 = AT_INT) ∧
    (∀ j, s'.ltype.getD j 0 = s.ltype.getD j 0 ∨ s'.ltype.getD j 0 = AT_INT)

theorem IntRef.trans {s1 s2 s3 : JS} (h1 : IntRef s1 s2) (h2 : IntRef s2 s3) : IntRef s1 s3 := by
  refine ⟨h2.1.trans h1.1, fun k => ?_, fun j => ?_⟩
  · rcases h2.2.1 k with e | e <;> rw [e]
    · exact h1.2.1 k
    · exact .inr rfl
  · rcases h2.2.2 j with e | e <;> rw [e]
    · exact h1.2.2 j
    · exact .inr rfl

theorem IntRef.ofEq {s s' : JS} (h1 : s'.stype = s.stype) (h2 : s'.ssrc = s.ssrc) (h3 : s'.ltype = s.ltype) :
    IntRef s s' :=
  ⟨h2, fun k => .inl (by rw [h1]), fun j => .inl (by rw [h3])⟩

theorem getD_set_int (l : List Nat) (k k' : Nat) :
    (l.set k' AT_INT).getD k 0 = l.getD k 0 ∨ (l.set k' AT_INT).getD k 0 = AT_INT := by
  by_cases h : k' = k
  · subst h
    by_cases hk : k' < l.length
    · right; simp [List.getD_eq_getElem?_getD, hk]
    · left; simp [List.getD_eq_getElem?_getD, hk]
  · left; simp [List.getD_eq_getElem?_getD, h]

theorem IntRef.ofRefined {s s' : JS} {k : Nat} (h : Refined s s' k AT_INT) : IntRef s s' := by
  refine ⟨h.2.2, fun k' => by rw [h.1]; exact getD_set_int _ _ _, fun j => ?_⟩
  rw [h.2.1]; split
  · exact getD_set_int _ _ _
  · exact .inl rfl

theorem guardInt_int (r k : Nat) (i : JIn) (s : JS) : IntRef s (exec (guardInt r (k : Int)) i s).2 := by
  by_cases hb : s.stype.getD k 0 = AT_INT
  · obtain ⟨e1, e2, e3⟩ := guardInt_types_triv (r := r) (i := i) hb
    exact IntRef.ofEq e1 e2 e3
  · exact IntRef.ofRefined (guardInt_types hb)

/-- `m` leaves the static types alone. -/
def TyK {α} (m : JM α) : Prop :=
  ∀ i s, (exec m i s).2.stype = s.stype ∧ (exec m i s).2.ssrc = s.ssrc ∧ (exec m i s).2.ltype = s.ltype

theorem TyK.bind {α β} {m : JM α} {f : α → JM β} (h1 : TyK m) (h2 : ∀ a, TyK (f a)) : TyK (m >>= f) := by
  intro i s
  simp only [exec_bind]
  obtain ⟨a1, a2, a3⟩ := h1 i s
  obtain ⟨b1, b2, b3⟩ := h2 (exec m i s).1 i (exec m i s).2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩

theorem tyK_put (w : W) : TyK (put w) := by intro i s; simp
theorem tyK_pure : TyK (pure () : JM Unit) := by intro i s; simp
theorem tyK_deoptIf (F a b : Nat) : TyK (deoptIf F a b) := fun i s => deoptIf_types F a b i s
theorem tyK_branchFwd (F a b : Nat) : TyK (branchFwd F a b) := by intro i s; simp [exec_branchFwd]
theorem tyK_patchHere (g : Nat) : TyK (patchHere g) := by intro i s; simp [exec_patchHere, exec_patchTo]

theorem deoptIf_stype (F a b : Nat) (i : JIn) (s : JS) : (exec (deoptIf F a b) i s).2.stype = s.stype :=
  (deoptIf_types F a b i s).1
theorem deoptIf_ssrc (F a b : Nat) (i : JIn) (s : JS) : (exec (deoptIf F a b) i s).2.ssrc = s.ssrc :=
  (deoptIf_types F a b i s).2.1
theorem deoptIf_ltype (F a b : Nat) (i : JIn) (s : JS) : (exec (deoptIf F a b) i s).2.ltype = s.ltype :=
  (deoptIf_types F a b i s).2.2

theorem tyK_genIntArith (op : Nat) : TyK (genIntArith op) := by
  intro i s
  unfold genIntArith
  repeat' split
  all_goals simp only [exec_bind, JuicySteak.Jit.ADD, JuicySteak.Jit.SUB, JuicySteak.Jit.MUL,
    JuicySteak.Jit.DIV, JuicySteak.Jit.REM, JuicySteak.Jit.AND, JuicySteak.Jit.OR, JuicySteak.Jit.XOR,
    ADDW, SUBW, SLLW, SRAW, SRLW, SEXT_W, ADDIW, exec_put, exec_branchFwd, exec_patchHere, exec_patchTo,
    deoptIf_stype, deoptIf_ssrc, deoptIf_ltype, exec_pure]
  all_goals simp

/-- The `S_INT` arithmetic path of `genBinop` after loading the operands of slots `k`, `k + 1`. -/
def intG (op k : Nat) : JM Unit :=
  guardInt A0 (k : Int) >>= fun _ => guardInt A1 ((k : Int) + 1) >>= fun _ => genIntArith op

def intA (op k : Nat) : JM Unit :=
  intG op k >>= fun _ => boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT

/-- The `S_INT` comparison without a fused branch: `r := (a f3 b) ? 1 : 0`. -/
def cmpB (r f3 a b : Nat) : JM Unit :=
  if f3 = BLT then SLT r a b
  else if f3 = BGE then SLT r a b >>= fun _ => XORI r r 1
  else XOR r a b >>= fun _ => if f3 = BEQ then SLTIU r r 1 else SLTU r ZERO r

open Std.Do in
/-- Sequencing of `Pre`-preserving computations (use with `@` to avoid unfolding concrete triples). -/
theorem jm_bind_spec {α β} (a : JM α) (b : JM β) (ha : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ a ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄)
    (hb : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ b ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (a >>= fun _ => b) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  Std.Do.Triple.bind _ _ (ha σ) (fun _ => hb σ)

open Std.Do in
theorem intG_spec' (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ intG op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [intG] <;> simp_all

open Std.Do in
theorem intA_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ intA op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold intA
  exact @jm_bind_spec _ _ (intG op k) _ (@intG_spec' op k) (@intT_spec k) σ

def cmpX (op : Nat) : Nat := if (compareCond op).2 then A1 else A0
def cmpY (op : Nat) : Nat := if (compareCond op).2 then A0 else A1

theorem cmpX_lt (op : Nat) : cmpX op < 32 := by unfold cmpX; split <;> decide
theorem cmpY_lt (op : Nat) : cmpY op < 32 := by unfold cmpY; split <;> decide

def g2 (k : Nat) : JM Unit := guardInt A0 (k : Int) >>= fun _ => guardInt A1 ((k : Int) + 1)

def cmpT (op : Nat) (k : Int) : JM Unit :=
  cmpB A3 (compareCond op).1 (cmpX op) (cmpY op) >>= fun _ => boxBool A3 >>= fun _ => storeStack A3 k AT_BOOL

def cmpN (op k : Nat) : JM Unit := g2 k >>= fun _ => cmpT op (k : Int)

/-- The words of `cmpB`. -/
def cmpW (r f3 a b : Nat) : List W :=
  if f3 = BLT then [(Instr.slt (rg r) (rg a) (rg b)).encode]
  else if f3 = BGE then [(Instr.slt (rg r) (rg a) (rg b)).encode, (Instr.xori (rg r) (rg r) (BitVec.ofInt 12 1)).encode]
  else [(Instr.xor (rg r) (rg a) (rg b)).encode,
    if f3 = BEQ then (Instr.sltiu (rg r) (rg r) (BitVec.ofInt 12 1)).encode
    else (Instr.sltu (rg r) (rg ZERO) (rg r)).encode]

theorem exec_cmpB {r f3 a b : Nat} (hr : r < 32) (ha : a < 32) (hb : b < 32) (i : JIn) (s : JS) :
    exec (cmpB r f3 a b) i s = ((), { s with buf := s.buf ++ cmpW r f3 a b }) := by
  unfold cmpB cmpW
  repeat' split
  all_goals simp [exec_bind, SLT_eq hr ha hb, XORI_eq 1 hr hr, XOR_eq hr ha hb, SLTIU_eq 1 hr hr,
    SLTU_eq hr (show ZERO < 32 by decide) hr]

theorem exec_boxBool {r : Nat} (h : r < 32) (i : JIn) (s : JS) :
    exec (boxBool r) i s = ((), { s with buf := s.buf ++ [(Instr.or (rg r) (rg r) (rg S3)).encode] }) := by
  simp [boxBool, OR_eq h h (show S3 < 32 by decide)]

open Std.Do in
theorem cmpB_spec {r f3 a b : Nat} (hr : r < 32) (ha : a < 32) (hb : b < 32) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ cmpB r f3 a b ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  have pS : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ SLT r a b ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [SLT_eq hr ha hb]; exact put_spec _ σ
  have pX : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ XOR r a b ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [XOR_eq hr ha hb]; exact put_spec _ σ
  have pXI : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ XORI r r 1 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [XORI_eq 1 hr hr]; exact put_spec _ σ
  have pT : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (if f3 = BEQ then SLTIU r r 1 else SLTU r ZERO r)
      ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    split
    · rw [SLTIU_eq 1 hr hr]; exact put_spec _ σ
    · rw [SLTU_eq hr (show ZERO < 32 by decide) hr]; exact put_spec _ σ
  unfold cmpB
  split
  · exact pS σ
  split
  · exact @jm_bind_spec _ _ _ _ pS pXI σ
  · exact @jm_bind_spec _ _ _ _ pX pT σ

open Std.Do in
theorem cmpT_spec (op : Nat) (k : Int) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ cmpT op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold cmpT
  exact @jm_bind_spec _ _ _ _ (@cmpB_spec A3 _ _ _ (by decide) (cmpX_lt op) (cmpY_lt op))
    (@jm_bind_spec _ _ (boxBool A3) (storeStack A3 k AT_BOOL) (@boxBool_spec A3) (@storeStack_spec A3 k AT_BOOL)) σ

open Std.Do in
theorem g2_spec (k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ g2 k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold g2
  generalize ((k : Nat) : Int) = k'
  exact @jm_bind_spec _ _ _ _ (@guardInt_spec A0 k') (@guardInt_spec A1 (k' + 1)) σ

open Std.Do in
theorem cmpN_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ cmpN op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold cmpN
  exact @jm_bind_spec _ _ _ _ (@g2_spec k) (@cmpT_spec op k) σ

theorem intRef_g2 (k : Nat) (i : JIn) (s : JS) : IntRef s (exec (g2 k) i s).2 := by
  simp only [g2, exec_bind]
  have h2 := guardInt_int A1 (k + 1) i (exec (guardInt A0 (k : Int)) i s).2
  push_cast at h2
  exact (guardInt_int A0 k i s).trans h2

theorem exec_genBinopICN {pc op k : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_INT) (hcp : isCompare op = true) (hd : d = (k : Int) + 2)
    (hn : i.fc.nlocals + k + 2 < 2 ^ 59) :
    exec (genBinop pc op d none) i s =
      exec (cmpN op k) i { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) ++ ldxCode A1 S1 (((i.fc.nlocals : Int) + ((k : Int) + 1)) * 8) } := by
  subst hd
  have e1 : (k : Int) + 2 - 2 = k := by omega
  have e2 : (k : Int) + 2 - 1 = (k : Int) + 1 := by omega
  simp only [genBinop, exec_bind, exec_read, h1, if_true, e1, e2, loadStack_exec, hcp,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega) (by omega),
    exec_LDX (show A1 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + ((k : Int) + 1)) * 8)
      (by omega) (by omega)]
  simp only [cmpN, g2, cmpT, cmpB, cmpX, cmpY, exec_bind]
  generalize (compareCond op).1 = f3
  by_cases hA : f3 = BLT
  · simp only [if_pos hA, exec_bind]
  by_cases hB : f3 = BGE
  · simp only [if_neg hA, if_pos hB, exec_bind]
  simp only [if_neg hA, if_neg hB, exec_bind]
  by_cases hC : f3 = BEQ
  · simp only [if_pos hC, exec_bind]
  · simp only [if_neg hC, exec_bind]

def cmpF (k F op t : Nat) : JM Unit := g2 k >>= fun _ => jumpToPcUnless F (cmpX op) (cmpY op) t

open Std.Do in
theorem cmpF_spec (k F op t : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ cmpF k F op t ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold cmpF
  exact @jm_bind_spec _ _ _ _ (@g2_spec k) (@jumpToPcUnless_spec F (cmpX op) (cmpY op) t) σ

theorem compareCond_cases (op : Nat) :
    (compareCond op).1 = BLT ∨ (compareCond op).1 = BGE ∨ (compareCond op).1 = BEQ ∨ (compareCond op).1 = BNE := by
  unfold compareCond; repeat' split
  all_goals simp

theorem compareCond_brF3 (op : Nat) (p : Prop) [Decidable p] :
    BrF3 (if p then (compareCond op).1 ^^^ 1 else (compareCond op).1) := by
  rcases compareCond_cases op with h | h | h | h <;> rw [h] <;> split <;> (unfold BrF3; decide)

theorem exec_genBinopICF {pc op k nop t : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_INT) (hcp : isCompare op = true) (hd : d = (k : Int) + 2)
    (hn : i.fc.nlocals + k + 2 < 2 ^ 59) :
    exec (genBinop pc op d (some (nop, t))) i s =
      exec (cmpF k (if nop = Sep.Op.JMP_IF_TRUE then (compareCond op).1 ^^^ 1 else (compareCond op).1) op t) i
        { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) ++ ldxCode A1 S1 (((i.fc.nlocals : Int) + ((k : Int) + 1)) * 8) } := by
  subst hd
  have e1 : (k : Int) + 2 - 2 = k := by omega
  have e2 : (k : Int) + 2 - 1 = (k : Int) + 1 := by omega
  simp only [genBinop, exec_bind, exec_read, h1, if_true, e1, e2, loadStack_exec, hcp,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega) (by omega),
    exec_LDX (show A1 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + ((k : Int) + 1)) * 8)
      (by omega) (by omega)]
  simp only [cmpF, g2, cmpX, cmpY, exec_bind, Option.map_some, Option.some.injEq]

theorem exec_genBinopIA {pc op k : Nat} {d : Int} {br : Option (Nat × Nat)} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_INT) (hnc : isCompare op = false) (hd : d = (k : Int) + 2)
    (hn : i.fc.nlocals + k + 2 < 2 ^ 59) :
    exec (genBinop pc op d br) i s =
      exec (intA op k) i { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) ++ ldxCode A1 S1 (((i.fc.nlocals : Int) + ((k : Int) + 1)) * 8) } := by
  subst hd
  have e1 : (k : Int) + 2 - 2 = k := by omega
  have e2 : (k : Int) + 2 - 1 = (k : Int) + 1 := by omega
  simp only [genBinop, exec_bind, exec_read, h1, if_true, e1, e2, loadStack_exec, hnc,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega) (by omega),
    exec_LDX (show A1 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + ((k : Int) + 1)) * 8)
      (by omega) (by omega)]
  simp [intA, intG, exec_bind]

/-- The words of `boxInt r`. -/
def boxWr (r : Nat) : List W :=
  [(Instr.slli (rg r) (rg r) (BitVec.ofInt 6 32)).encode, (Instr.srli (rg r) (rg r) (BitVec.ofInt 6 32)).encode,
    (Instr.or (rg r) (rg r) (rg S2)).encode]

theorem exec_boxInt {r : Nat} (h : r < 32) (i : JIn) (s : JS) :
    exec (boxInt r) i s = ((), { s with buf := s.buf ++ boxWr r }) := by
  simp [boxInt, exec_bind, boxWr,
    SLLI_eq h h (show (0 : Int) ≤ 32 ∧ (32 : Int) < 64 by decide),
    SRLI_eq h h (show (0 : Int) ≤ 32 ∧ (32 : Int) < 64 by decide),
    OR_eq h h (show S2 < 32 by decide)]

theorem intRef_intG (op k : Nat) (i : JIn) (s : JS) : IntRef s (exec (intG op k) i s).2 := by
  simp only [intG, exec_bind]
  have h2 := guardInt_int A1 (k + 1) i (exec (guardInt A0 (k : Int)) i s).2
  push_cast at h2
  obtain ⟨t1, t2, t3⟩ := tyK_genIntArith op i
    (exec (guardInt A1 ((k : Int) + 1)) i (exec (guardInt A0 (k : Int)) i s).2).2
  exact ((guardInt_int A0 k i s).trans h2).trans (IntRef.ofEq t1 t2 t3)

theorem fkeep_trans {f g h : Nat → BitVec 64} (a : FKeep f g) (b : FKeep g h) : FKeep f h :=
  fun r hr => (b r hr).trans (a r hr)

section
variable [G : JuicyGS]

open Std.Do in
/-- `m` emits scratch code: it only clobbers caller-saved registers, and either deoptimizes (after
having emitted a guard) or falls through to its end. -/
def ScrSeg (m : JM Unit) : Prop :=
  (∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) ∧
  ∀ {ε : JEnv} {Φ : Byte → IP} {q : Nat} {s : JS} {x f : Nat → BitVec 64},
    StW s → CF ε.i q s (exec m ε.i s).2 → RegsOk ε x →
    ⊢ codeAt ε.B (compile ε.i).buf -∗
      ((∀ x' f', Iris.BI.BIBase.pure (RegsOk ε x' ∧ FKeep f f' ∧ (exec m ε.i s).2.guards ≠ []) -∗
          WP (AExpr.run ⟨ipc ε.B q, x', f'⟩) {{ Φ }}) ∧
       (∀ x' f', Iris.BI.BIBase.pure (RegsOk ε x' ∧ FKeep f f') -∗
          WP (AExpr.run ⟨ipc ε.B (exec m ε.i s).2.buf.length, x', f'⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

theorem ScrSeg.bind {m1 m2 : JM Unit} (h1 : ScrSeg m1) (h2 : ScrSeg m2) : ScrSeg (m1 >>= fun _ => m2) := by
  refine ⟨fun σ => Std.Do.Triple.bind m1 (fun _ => m2) (h1.1 σ) (fun _ => h2.1 σ), ?_⟩
  intro ε Φ q s x f hs hc hr
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => m2) h1.1 h2.1 hs hc
  have hs1 := (ext_exec h1.1 ε.i hs).sw
  simp only [exec_bind] at c1 ⊢
  iintro #Hc K
  iapply (h1.2 hs c0 hr) $$ Hc
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %⟨hr', hf', Ext.guards_ne (ext_exec h2.1 ε.i hs1) hg⟩
  · iintro %x' %f' %⟨hr', hf'⟩
    iapply (h2.2 (f := f') hs1 c1 hr') $$ Hc
    isplit
    · iintro %x'' %f'' %⟨a, b, c⟩
      icases K with ⟨K, -⟩
      iapply K $$ %x'' %f'' %⟨a, fkeep_trans hf' b, c⟩
    · iintro %x'' %f'' %⟨a, b⟩
      icases K with ⟨-, K⟩
      iapply K $$ %x'' %f'' %⟨a, fkeep_trans hf' b⟩

open Std.Do in
/-- A single instruction writing the caller-saved register `rd`. -/
theorem ScrSeg.instr {m : JM Unit} {rd : Nat} (hrd : rd ∈ callerSaved)
    (hsp : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) (g : (Nat → BitVec 64) → BitVec 64)
    (hw : ∀ {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP},
      StW s → CF i q s (exec m i s).2 →
      ⊢ codeAt B (compile i).buf -∗
        ▷ WP (AExpr.run ⟨ipc B (exec m i s).2.buf.length, updX x rd (g x), f⟩) {{ Φ }} -∗
        WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }}) : ScrSeg m := by
  refine ⟨hsp, ?_⟩
  intro ε Φ q s x f hs hc hr
  iintro #Hc K
  iapply (hw hs hc) $$ Hc
  iintro !>
  icases K with ⟨-, K⟩
  iapply K $$ %_ %_ %⟨hr.upd hrd _, (fun _ _ => rfl)⟩

theorem ScrSeg.rr {X : Nat → Nat → Nat → JM Unit} {op : BitVec 64 → BitVec 64 → BitVec 64} {rd a b : Nat}
    (hR : RRule (G := G) X op) (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32)
    {w : W} (he : X rd a b = put w) : ScrSeg (X rd a b) :=
  ScrSeg.instr hrd (fun σ => by rw [he]; exact put_spec _ σ) (fun x => op (x a) (x b))
    (fun hs hc => hR h1 h2 h3 hs hc)

theorem ScrSeg.ir {X : Nat → Nat → Int → JM Unit} {op : BitVec 64 → Int → BitVec 64} {rd a : Nat} {imm : Int}
    (hR : IRule (G := G) X op) (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32)
    {w : W} (he : X rd a imm = put w) : ScrSeg (X rd a imm) :=
  ScrSeg.instr hrd (fun σ => by rw [he]; exact put_spec _ σ) (fun x => op (x a) imm)
    (fun hs hc => hR h1 h2 hs hc)

theorem ScrSeg.deoptIf {f3 a b : Nat} (hf : BrF3 f3) (h1 : a < 32) (h2 : b < 32) : ScrSeg (deoptIf f3 a b) := by
  refine ⟨fun σ => deoptIf_spec _ _ _ σ, ?_⟩
  intro ε Φ q s x f hs hc hr
  iintro #Hc K
  iapply (wp_deoptIf h1 h2 hf hs hc) $$ Hc
  iintro !>
  split
  · icases K with ⟨K, -⟩
    iapply K $$ %x %f %⟨hr, (fun _ _ => rfl), ?_⟩
    by_cases hg : s.guards.length = 64
    · exfalso; have := hc.1; simp [JuicySteak.Jit.deoptIf, exec_bind, hg, fail] at this
    · rw [exec_deoptIf _ _ _ _ _ hg]; simp
  · icases K with ⟨-, K⟩
    iapply K $$ %x %f %⟨hr, (fun _ _ => rfl)⟩

open Std.Do in
/-- A forward branch over `body`. -/
theorem ScrSeg.fwd {f3 a b : Nat} {body : JM Unit} (hf : BrF3 f3) (h1 : a < 32) (h2 : b < 32)
    (hb : ScrSeg body) : ScrSeg (branchFwd f3 a b >>= fun g => body >>= fun _ => patchHere g) := by
  refine ⟨fun σ => ?_, ?_⟩
  · have hb1 := hb.1
    mvcgen [hb1]
    all_goals (intros; simp_all)
  intro ε Φ q s x f hs hc hr
  simp only [exec_bind, exec_branchFwd, exec_patchHere] at hc ⊢
  generalize hs1 : ({ s with buf := s.buf ++ [encB 0 b a f3] } : JS) = s1 at hc ⊢
  have w1 : StW s1 := by subst hs1; exact StW.app hs (by simp) rfl rfl
  have hx := ext_exec hb.1 ε.i w1
  subst hs1
  have hcf := CF.fwd hs hf h1 h2 hx hc
  iintro #Hc K
  iapply (wp_fwd (x := x) (f := f) hs hf h1 h2 hx hc) $$ Hc
  iintro !>
  split
  · icases K with ⟨-, K⟩
    simp only [patchTo_len]
    iapply K $$ %x %f %⟨hr, (fun _ _ => rfl)⟩
  · rw [show s.buf.length + 1 = ({ s with buf := s.buf ++ [encB 0 b a f3] } : JS).buf.length by simp]
    iapply (hb.2 w1 hcf.1 hr) $$ Hc
    isplit
    · iintro %x' %f' %⟨hr', hf', hg⟩
      icases K with ⟨K, -⟩
      iapply K $$ %x' %f' %⟨hr', hf', by simpa using hg⟩
    · iintro %x' %f' %hr'
      icases K with ⟨-, K⟩
      simp only [patchTo_len]
      iapply K $$ %x' %f' %hr'

theorem scr_ADD {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.ADD rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [ADD_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (· + ·) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_ADD (E := ⊤) h1 h2 h3 hs hc

theorem scr_SUB {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.SUB rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [SUB_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => ((· - ·)) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_SUB (E := ⊤) h1 h2 h3 hs hc

theorem scr_SLT {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.SLT rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [SLT_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => if u.slt v then 1 else 0) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_SLT (E := ⊤) h1 h2 h3 hs hc

theorem scr_SLTU {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.SLTU rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [SLTU_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => if u < v then 1 else 0) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_SLTU (E := ⊤) h1 h2 h3 hs hc

theorem scr_XOR {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.XOR rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [XOR_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => ((· ^^^ ·)) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_XOR (E := ⊤) h1 h2 h3 hs hc

theorem scr_OR {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.OR rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [OR_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => ((· ||| ·)) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_OR (E := ⊤) h1 h2 h3 hs hc

theorem scr_AND {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.AND rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [AND_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => ((· &&& ·)) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_AND (E := ⊤) h1 h2 h3 hs hc

theorem scr_MUL {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.MUL rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [MUL_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => ((· * ·)) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_MUL (E := ⊤) h1 h2 h3 hs hc

theorem scr_DIV {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.DIV rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [DIV_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => if v = 0 then -1 else u.sdiv v) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_DIV (E := ⊤) h1 h2 h3 hs hc

theorem scr_REM {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.REM rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [REM_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => u.srem v) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_REM (E := ⊤) h1 h2 h3 hs hc

theorem scr_ADDW {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.ADDW rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [ADDW_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => (u.extractLsb' 0 32 + v.extractLsb' 0 32).signExtend 64) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_ADDW (E := ⊤) h1 h2 h3 hs hc

theorem scr_SUBW {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.SUBW rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [SUBW_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => (u.extractLsb' 0 32 - v.extractLsb' 0 32).signExtend 64) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_SUBW (E := ⊤) h1 h2 h3 hs hc

theorem scr_SLLW {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.SLLW rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [SLLW_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => (u.extractLsb' 0 32 <<< v.extractLsb' 0 5).signExtend 64) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_SLLW (E := ⊤) h1 h2 h3 hs hc

theorem scr_SRLW {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.SRLW rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [SRLW_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => (u.extractLsb' 0 32 >>> v.extractLsb' 0 5).signExtend 64) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_SRLW (E := ⊤) h1 h2 h3 hs hc

theorem scr_SRAW {rd a b : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (JuicySteak.Jit.SRAW rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [SRAW_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => ((u.extractLsb' 0 32).sshiftRight (v.extractLsb' 0 5).toNat).signExtend 64) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_SRAW (E := ⊤) h1 h2 h3 hs hc

theorem scr_SEXT_W {rd a : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (SEXT_W rd a) :=
  ScrSeg.instr (m := SEXT_W rd a) hrd (fun σ => by rw [SEXT_W_eq h1 h2]; exact put_spec _ σ)
    (fun x => (x a).extractLsb' 0 32 |>.signExtend 64) (fun hs hc => wp_SEXT_W (E := ⊤) h1 h2 hs hc)

theorem scr_pure : ScrSeg (pure () : JM Unit) := by
  refine ⟨fun σ => by mvcgen, ?_⟩
  intro ε Φ q s x f hs hc hr
  iintro #Hc K
  icases K with ⟨-, K⟩
  simp only [exec_pure]
  iapply K $$ %x %f %⟨hr, (fun _ _ => rfl)⟩

theorem ScrSeg.fwdk {f3 a b : Nat} {body rest : JM Unit} (hf : BrF3 f3) (h1 : a < 32) (h2 : b < 32)
    (hb : ScrSeg body) (hr : ScrSeg rest) :
    ScrSeg (branchFwd f3 a b >>= fun g => body >>= fun _ => patchHere g >>= fun _ => rest) := by
  have := (ScrSeg.fwd hf h1 h2 hb).bind hr
  simpa only [bind_assoc] using this

theorem ScrSeg.fwd2 {f3 a b : Nat} {m1 m2 : JM Unit} (hf : BrF3 f3) (h1 : a < 32) (h2 : b < 32)
    (hb1 : ScrSeg m1) (hb2 : ScrSeg m2) :
    ScrSeg (branchFwd f3 a b >>= fun g => m1 >>= fun _ => m2 >>= fun _ => patchHere g) := by
  have := ScrSeg.fwd hf h1 h2 (hb1.bind hb2)
  simpa only [bind_assoc] using this

theorem StW.patch {p t : Nat} {i : JIn} {s : JS} (h : StW s) : StW (exec (patchTo p t) i s).2 := by
  simp only [StW, FixW, patchTo_fix, patchTo_len, patchTo_guards]; exact h

open Std.Do in
/-- An if-then-else: `g ← branchFwd f3 a b; m1; j ← jumpFwd; patchHere g; m2; patchHere j`. -/
theorem ScrSeg.ite {f3 a b : Nat} {m1 m2 : JM Unit} (hf : BrF3 f3) (h1 : a < 32) (h2 : b < 32)
    (hb1 : ScrSeg m1) (hb2 : ScrSeg m2) :
    ScrSeg (branchFwd f3 a b >>= fun g => m1 >>= fun _ => jumpFwd >>= fun j => patchHere g >>= fun _ =>
      m2 >>= fun _ => patchHere j) := by
  refine ⟨fun σ => ?_, ?_⟩
  · have hb1' := hb1.1
    have hb2' := hb2.1
    mvcgen [hb1', hb2']
    all_goals (intros; simp_all)
    all_goals omega
  intro ε Φ q s x f hs hc hr
  simp only [exec_bind, exec_branchFwd, exec_jumpFwd, exec_patchHere] at hc ⊢
  generalize hs1 : ({ s with buf := s.buf ++ [encB 0 b a f3] } : JS) = s1 at hc ⊢
  have w1 : StW s1 := by subst hs1; exact StW.app hs (by simp) rfl rfl
  have l1 : s1.buf.length = s.buf.length + 1 := by subst hs1; simp
  have g1 : s1.buf.getD s.buf.length 0 = encB 0 b a f3 := by subst hs1; simp [List.getD_eq_getElem?_getD]
  have fx1 : s1.fix = s.fix := by subst hs1; rfl
  have gd1 : s1.guards = s.guards := by subst hs1; rfl
  have e12 := ext_exec hb1.1 ε.i w1
  generalize hs2 : (exec m1 ε.i s1).2 = s2 at hc ⊢ e12
  have w2 := e12.sw
  generalize hs3 : ({ s2 with buf := s2.buf ++ [encJ 0 ZERO] } : JS) = s3 at hc ⊢
  have w3 : StW s3 := by subst hs3; exact StW.app w2 (by simp) rfl rfl
  have l3 : s3.buf.length = s2.buf.length + 1 := by subst hs3; simp
  have l3' : (s2.buf ++ [encJ 0 ZERO]).length = s3.buf.length := by subst hs3; rfl
  simp only [l3'] at hc ⊢
  have e23 : Ext s2 s3 := by
    subst hs3; exact ext_exec (e := put (encJ 0 ZERO)) (fun σ => put_spec _ σ) ε.i w2
  have g3 : s3.buf.getD s2.buf.length 0 = encJ 0 ZERO := by subst hs3; simp [List.getD_eq_getElem?_getD]
  have l12 := e12.len
  generalize hs4 : (exec (patchTo s.buf.length s3.buf.length) ε.i s3).2 = s4 at hc ⊢
  have w4 : StW s4 := hs4 ▸ StW.patch w3
  have l4 : s4.buf.length = s3.buf.length := by rw [← hs4]; simp
  have fx4 : s4.fix = s3.fix := by rw [← hs4]; simp
  have gd4 : s4.guards = s3.guards := by rw [← hs4]; simp
  have g4 : s4.buf.getD s2.buf.length 0 = encJ 0 ZERO := by
    rw [← hs4, exec_patchTo]; rw [getD_set_ne (show s.buf.length ≠ s2.buf.length by omega)]; exact g3
  have e45 := ext_exec hb2.1 ε.i w4
  generalize hs5 : (exec m2 ε.i s4).2 = s5 at hc ⊢ e45
  have l45 := e45.len
  -- the jump at `p = s2.buf.length`
  have hp1 : s2.buf.length < s4.buf.length := by omega
  obtain ⟨c5, hoJ, hCJ⟩ := CFx.unpatch (s0 := s) (s2 := s5) (p := s2.buf.length) (t := s5.buf.length) (X := [])
    (by omega) (by omega)
    (fun t h => by
      rw [e45.fix_iff hp1, fx4] at h; subst hs3; have := w2.1.1 _ h; simp at this)
    (fun h => by
      rw [e45.guard_iff hp1, gd4] at h; subst hs3; have := w2.2 _ h; simp at this)
    List.not_mem_nil hc.cfx
  rw [e45.getD hp1, g4] at hoJ hCJ
  rw [patchW_encJ _ _ (by decide)] at hCJ
  obtain ⟨c4, c45⟩ := CFx.split (by omega) e45 c5
  have c45' : CF ε.i q s4 s5 := c45.cf (fun x hx => by simp at hx; omega)
  -- the branch at `g = s.buf.length`
  have hg2 : s.buf.length < s2.buf.length := by omega
  have hg1 : s.buf.length < s1.buf.length := by omega
  rw [← hs4] at c4
  obtain ⟨c3, hoB, hCB⟩ := CFx.unpatch (s0 := s) (s2 := s3) (p := s.buf.length) (t := s3.buf.length)
    (X := [s2.buf.length]) (Nat.le_refl _) (by omega)
    (fun t h => by
      subst hs3; rw [e12.fix_iff hg1, fx1] at h; have := hs.1.1 _ h; simp at this)
    (fun h => by
      subst hs3; rw [e12.guard_iff hg1, gd1] at h; have := hs.2 _ h; omega)
    (by simp; omega) c4
  have gB : s3.buf.getD s.buf.length 0 = encB 0 b a f3 := by
    rw [← g1, ← e12.getD hg1]; subst hs3
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hg2]
  rw [gB] at hoB hCB
  rw [patchW_encB _ _ h2 h1 hf.lt] at hCB
  have e13 : Ext s1 s3 := by
    subst hs3 hs2
    exact ext_exec (e := m1 >>= fun _ => put (encJ 0 ZERO))
      (fun σ => Std.Do.Triple.bind _ _ (hb1.1 σ) (fun _ => put_spec _ σ)) ε.i w1
  obtain ⟨-, c13⟩ := CFx.split (by omega) e13 c3
  obtain ⟨c12, -⟩ := CFx.split (by omega) e23 c13
  have c12' : CF ε.i q s1 s2 := c12.cf (fun x hx => by simp at hx; omega)
  -- the run
  iintro #Hc K
  iapply (wp_encB (x := x) (f := f) hCB h1 h2 hf hoB) $$ Hc
  iintro !>
  split
  · rw [← l4]
    iapply (hb2.2 w4 (by rw [hs5]; exact c45') hr) $$ Hc
    rw [hs5]
    isplit
    · iintro %x' %f' %⟨hr', hf', hg⟩
      icases K with ⟨K, -⟩
      iapply K $$ %x' %f' %⟨hr', hf', by simpa using hg⟩
    · iintro %x' %f' %hr'
      icases K with ⟨-, K⟩
      simp only [patchTo_len]
      iapply K $$ %x' %f' %hr'
  · rw [show s.buf.length + 1 = s1.buf.length by omega, ← hs2]
    iapply (hb1.2 w1 (hs2 ▸ c12') hr) $$ Hc
    rw [hs2]
    isplit
    · iintro %x' %f' %⟨hr', hf', hg⟩
      icases K with ⟨K, -⟩
      iapply K $$ %x' %f' %⟨hr', hf', ?_⟩
      have h3 : s3.guards ≠ [] := e23.guards_ne hg
      rw [← gd4] at h3
      simpa using e45.guards_ne h3
    · iintro %x' %f' %hr'
      icases K with ⟨-, K⟩
      iapply (wp_encJ (x := x') (f := f') hCJ hoJ) $$ Hc
      iintro !>
      simp only [patchTo_len]
      iapply K $$ %x' %f' %hr'

open Std.Do in
theorem scr_guardInt {r : Nat} {k : Int} (hrc : r ∈ callerSaved) (h1 : r < 32) (hT : r ≠ T0) :
    ScrSeg (guardInt r k) := by
  refine ⟨fun σ => guardInt_spec _ _ σ, ?_⟩
  intro ε Φ q s x f hs hc hr
  iintro #Hc K
  iapply (wp_guardInt (x := x) (f := f) h1 hT hs hc) $$ Hc
  iintro !>
  isplit
  · iintro %hg
    icases K with ⟨K, -⟩
    iapply K $$ %_ %f %⟨hr.upd (show T0 ∈ callerSaved by decide) _, (fun _ _ => rfl), hg⟩
  · icases K with ⟨-, K⟩
    iapply K $$ %_ %f %⟨?_, (fun _ _ => rfl)⟩
    split
    · exact hr.upd hrc _
    · exact (hr.upd (show T0 ∈ callerSaved by decide) _).upd hrc _

theorem scr_genIntArith (op : Nat) : ScrSeg (genIntArith op) := by
  have dI : ∀ {f3 a b : Nat}, BrF3 f3 → a < 32 → b < 32 → ScrSeg (deoptIf f3 a b) :=
    fun hf h1 h2 => ScrSeg.deoptIf hf h1 h2
  have bne : BrF3 BNE := by unfold BrF3; decide
  have blt : BrF3 BLT := by unfold BrF3; decide
  have beq : BrF3 BEQ := by unfold BrF3; decide
  have cA2 : A2 ∈ callerSaved := by decide
  have cA3 : A3 ∈ callerSaved := by decide
  have cT0 : T0 ∈ callerSaved := by decide
  unfold genIntArith
  split
  · exact (scr_ADD cA2 (by decide) (by decide) (by decide)).bind
      ((scr_ADDW cA3 (by decide) (by decide) (by decide)).bind (dI bne (by decide) (by decide)))
  split
  · exact (scr_SUB cA2 (by decide) (by decide) (by decide)).bind
      ((scr_SUBW cA3 (by decide) (by decide) (by decide)).bind (dI bne (by decide) (by decide)))
  split
  · exact (scr_MUL cA2 (by decide) (by decide) (by decide)).bind
      ((scr_SEXT_W cA3 (by decide) (by decide)).bind ((dI bne (by decide) (by decide)).bind
        (ScrSeg.fwd2 bne (by decide) (by decide) (scr_OR cT0 (by decide) (by decide) (by decide))
          (dI blt (by decide) (by decide)))))
  split
  · exact (dI beq (by decide) (by decide)).bind ((scr_REM cA2 (by decide) (by decide) (by decide)).bind
      ((dI bne (by decide) (by decide)).bind
        (ScrSeg.fwdk bne (by decide) (by decide) (dI blt (by decide) (by decide))
          ((scr_DIV cA2 (by decide) (by decide) (by decide)).bind
            ((scr_SEXT_W cA3 (by decide) (by decide)).bind (dI bne (by decide) (by decide)))))))
  split
  · exact (dI beq (by decide) (by decide)).bind ((scr_REM cA3 (by decide) (by decide) (by decide)).bind
      (ScrSeg.fwd bne (by decide) (by decide) (dI blt (by decide) (by decide))))
  split
  · exact scr_AND cA3 (by decide) (by decide) (by decide)
  split
  · exact scr_OR cA3 (by decide) (by decide) (by decide)
  split
  · exact scr_XOR cA3 (by decide) (by decide) (by decide)
  split
  · exact scr_SLLW cA3 (by decide) (by decide) (by decide)
  split
  · exact scr_SRAW cA3 (by decide) (by decide) (by decide)
  split
  · exact (scr_SRLW cA3 (by decide) (by decide) (by decide)).bind (dI blt (by decide) (by decide))
  · exact scr_pure

theorem scr_intG (op k : Nat) : ScrSeg (intG op k) :=
  (scr_guardInt (by decide) (by decide) (by decide)).bind
    ((scr_guardInt (by decide) (by decide) (by decide)).bind (scr_genIntArith op))

theorem scr_g2 (k : Nat) : ScrSeg (g2 k) :=
  (scr_guardInt (by decide) (by decide) (by decide)).bind (scr_guardInt (by decide) (by decide) (by decide))

open Std.Do in
theorem intG_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ intG op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  (scr_intG op k).1 σ

theorem wp_boxWr {r : Nat} (hr : r < 32) (h0 : r ≠ 0) (hS : r ≠ S2) {i : JIn} {E : CoPset} {B : Addr} {n : Nat}
    {x f : Nat → BitVec 64} {Φ : Byte → IP} (hC : Seg (compile i).buf n (boxWr r)) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (n + 3), updX x r (((x r <<< 32) >>> 32) ||| x S2), f⟩)
        @ Stuckness.NotStuck; E {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B n, x, f⟩) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h1 := Seg.cons.1 hC
  have h2 := Seg.cons.1 h1.2
  have c1 : Seg (compile i).buf n [(Instr.slli (rg r) (rg r) (BitVec.ofInt 6 32)).encode] :=
    Seg.cons.2 ⟨h1.1, fun _ h => by simp at h⟩
  have c2 : Seg (compile i).buf (n + 1) [(Instr.srli (rg r) (rg r) (BitVec.ofInt 6 32)).encode] :=
    Seg.cons.2 ⟨h2.1, fun _ h => by simp at h⟩
  have c3 : Seg (compile i).buf (n + 1 + 1) [(Instr.or (rg r) (rg r) (rg S2)).encode] := h2.2
  have tS : S2 < 32 := by decide
  have hsh : (0 : Int) ≤ 32 ∧ (32 : Int) < 64 := by decide
  iintro #Hc H
  iapply (wp_seg (x' := updX x r (x r <<< (BitVec.ofInt 6 32))) (f' := f)
    (fun s => by rw [SLLI_eq hr hr hsh, exec_put])
    (fun s hs hc => wp_SLLI hr hr hsh hs hc) c1 (Nat.le_of_lt (Seg.lt hC))) $$ Hc
  inext
  iapply (wp_seg (x' := updX (updX x r (x r <<< (BitVec.ofInt 6 32))) r
      ((updX x r (x r <<< (BitVec.ofInt 6 32))) r >>> (BitVec.ofInt 6 32))) (f' := f)
    (fun s => by rw [SRLI_eq hr hr hsh, exec_put])
    (fun s hs hc => wp_SRLI hr hr hsh hs hc) c2 (Nat.le_of_lt (Seg.lt h1.2))) $$ Hc
  inext
  iapply (wp_seg (fun s => by rw [OR_eq hr hr tS, exec_put])
    (fun s hs hc => wp_OR hr hr tS hs hc) c3 (Nat.le_of_lt (Seg.lt h2.2))) $$ Hc
  have e : updX (updX (updX x r (x r <<< BitVec.ofInt 6 32)) r
                (updX x r (x r <<< BitVec.ofInt 6 32) r >>> BitVec.ofInt 6 32)) r
              ((updX (updX x r (x r <<< BitVec.ofInt 6 32)) r
                  (updX x r (x r <<< BitVec.ofInt 6 32) r >>> BitVec.ofInt 6 32) r) |||
                (updX (updX x r (x r <<< BitVec.ofInt 6 32)) r
                  (updX x r (x r <<< BitVec.ofInt 6 32) r >>> BitVec.ofInt 6 32) S2)) =
      updX x r (((x r <<< 32) >>> 32) ||| x S2) := by
    funext j; by_cases hj : j = r <;> simp [updX, hj, h0, Ne.symm hS] <;> rfl
  simp only [e, List.length_singleton, show n + 1 + 1 + 1 = n + 3 by omega]
  iexact H

open Std.Do in
/-- `cmpB` leaves `0` or `1` in `r`. -/
theorem wp_cmpB {r f3 a b : Nat} (hr : r < 32) (h0 : r ≠ 0) (ha : a < 32) (hb : b < 32) {i : JIn} {q : Nat}
    {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP} (hs : StW s)
    (hc : CF i q s (exec (cmpB r f3 a b) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      (∀ v : BitVec 64, Iris.BI.BIBase.pure (v = 0#64 ∨ v = 1#64) -∗
        WP (AExpr.run ⟨ipc B (exec (cmpB r f3 a b) i s).2.buf.length, updX x r v, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }} := by
  have pS : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ SLT r a b ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [SLT_eq hr ha hb]; exact put_spec _ σ
  have pX : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ XOR r a b ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [XOR_eq hr ha hb]; exact put_spec _ σ
  have pXI : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ XORI r r 1 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    rw [XORI_eq 1 hr hr]; exact put_spec _ σ
  have pT : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (if f3 = BEQ then SLTIU r r 1 else SLTU r ZERO r)
      ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by
    split
    · rw [SLTIU_eq 1 hr hr]; exact put_spec _ σ
    · rw [SLTU_eq hr (show ZERO < 32 by decide) hr]; exact put_spec _ σ
  unfold cmpB at hc ⊢
  by_cases h1 : f3 = BLT
  · rw [if_pos h1] at hc ⊢
    iintro #Hc K
    iapply (wp_SLT (E := ⊤) hr ha hb hs hc) $$ Hc
    iintro !>
    iapply K $$ %_ %(by (try dsimp only); split <;> simp)
  rw [if_neg h1] at hc ⊢
  by_cases h2 : f3 = BGE
  · rw [if_pos h2] at hc ⊢
    obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => XORI r r 1) pS (fun σ => pXI σ) hs hc
    have s1 := (ext_exec pS i hs).sw
    simp only [exec_bind] at c1 ⊢
    iintro #Hc K
    iapply (wp_SLT (E := ⊤) hr ha hb hs c0) $$ Hc
    iintro !>
    iapply (wp_XORI (E := ⊤) hr hr s1 c1) $$ Hc
    iintro !>
    rw [updX_updX_same, updX_same _ _ _ h0]
    iapply K $$ %_ %(by (try dsimp only); split <;> decide)
  rw [if_neg h2] at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => if f3 = BEQ then SLTIU r r 1 else SLTU r ZERO r) pX
    (fun σ => pT σ) hs hc
  have s1 := (ext_exec pX i hs).sw
  simp only [exec_bind] at c1 ⊢
  by_cases h3 : f3 = BEQ
  · rw [if_pos h3] at c1 ⊢
    iintro #Hc K
    iapply (wp_XOR (E := ⊤) hr ha hb hs c0) $$ Hc
    iintro !>
    iapply (wp_SLTIU (E := ⊤) hr hr s1 c1) $$ Hc
    iintro !>
    rw [updX_updX_same]
    iapply K $$ %_ %(by (try dsimp only); split <;> simp)
  · rw [if_neg h3] at c1 ⊢
    iintro #Hc K
    iapply (wp_XOR (E := ⊤) hr ha hb hs c0) $$ Hc
    iintro !>
    iapply (wp_SLTU (E := ⊤) hr (show ZERO < 32 by decide) hr s1 c1) $$ Hc
    iintro !>
    rw [updX_updX_same]
    iapply K $$ %_ %(by (try dsimp only); split <;> simp)

theorem boxBool_special {v : BitVec 64} (h : v = 0#64 ∨ v = 1#64) : IsSpecial (v ||| V_FALSE) := by
  rcases h with rfl | rfl <;> (unfold IsSpecial V_FALSE ptrMask; decide)

theorem boxBool_tf {v : BitVec 64} (h : v = 0#64 ∨ v = 1#64) : v ||| V_FALSE = V_TRUE ∨ v ||| V_FALSE = V_FALSE := by
  rcases h with rfl | rfl <;> decide

theorem boxInt_isNum (v : BitVec 64) : IsNum (((v <<< 32) >>> 32) ||| INT_BOX) := by
  right; unfold INT_BOX; bv_decide

section
variable [HG : HeapGS]

theorem tyOk_int {s s' : JS} {ls st : List (BitVec 64)} (h : IntRef s s') :
    tyOk (G := G) (HG := HG) s ls st ⊢ tyOk s' ls st := by
  unfold tyOk
  iintro ⟨%hs, #Hst, #Hls⟩
  isplitl []
  · ipureintro; rw [h.1]; exact hs
  isplitl []
  · imodintro; iintro %k %v %hk
    rcases h.2.1 k with e | e <;> rw [e]
    · iapply Hst $$ %k %v %hk
    · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))
  · imodintro; iintro %j %v %hj
    rcases h.2.2 j with e | e <;> rw [e]
    · iapply Hls $$ %j %v %hj
    · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))

end

section
variable [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- Load the operands `a` (stack slot `k`) and `b` (slot `k + 1`) into `A0`, `A1`. -/
theorem wp_ld2 {n : Nat} {a b : BitVec 64} (hr : RegsOk ε x)
    (hls : ls.length = ε.i.fc.nlocals) (hN : ls.length + st.length + 2 < 2 ^ 59)
    (hC : Seg (compile ε.i).buf n (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
      ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8))) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls (st ++ [a, b]) -∗
      ▷ (∀ x', ⌜RegsOk ε x' ∧ x' A0 = a ∧ x' A1 = b⌝ -∗
        jRes ε Φ ls (st ++ [a, b]) -∗ □ valOk a -∗ □ valOk b -∗
        WP (AExpr.run ⟨ipc ε.B (n + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length +
          (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)).length), x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }} := by
  iintro #Hj R K
  obtain ⟨c2, c3⟩ := Seg.append.1 hC
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨-, -, haE, -⟩ := hp
  have hja : ε.i.fc.nlocals + st.length < (ls ++ (st ++ [a, b])).length := by simp; omega
  have hjb : ε.i.fc.nlocals + (st.length + 1) < (ls ++ (st ++ [a, b])).length := by simp; omega
  have hva : (ls ++ (st ++ [a, b]))[ε.i.fc.nlocals + st.length] = a := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  have hvb : (ls ++ (st ++ [a, b]))[ε.i.fc.nlocals + (st.length + 1)] = b := by
    rw [List.getElem_append_right (by omega)]; simp [hls]
  iapply (wp_ldF (ls := ls) (st := st ++ [a, b]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide)
    c2 hr (by push_cast; rfl) hja (by omega)) $$ Hj R
  rw [hva]
  iintro !> R #Ha
  have hr2 := (hr.scr S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).upd (j := A0) (by decide) a
  iapply (wp_ldF (ls := ls) (st := st ++ [a, b]) (j := ε.i.fc.nlocals + (st.length + 1)) (show A1 < 32 by decide)
    c3 hr2 (by push_cast; rfl) hjb (by omega)) $$ Hj R
  rw [hvb]
  iintro !> R #Hb
  iapply K $$ %_ %⟨(hr2.scr _ _).upd (by decide) _, ?_, ?_⟩ R Ha Hb
  all_goals (simp only [updX, scr, A0, A1, S1, T6]; repeat' split) <;> simp_all

/-- The `S_INT` arithmetic path after loading the operands. -/
theorem wp_intA {op : Nat} {a b : BitVec 64} (hr : RegsOk ε x) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (intA op st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (intA op st.length) ε.i s).2 ls (st ++ [a, b]) -∗
      KF ε Φ (exec (intA op st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold intA at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  generalize hk : ((st.length : Nat) : Int) = k at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (intG_spec op st.length) (intT_spec k) hs hc
  subst hk
  have s1 := (ext_exec (intG_spec op st.length) ε.i hs).sw
  have ir := intRef_intG op st.length ε.i s
  have W := (scr_intG op st.length).2 (Φ := Φ) (f := f) hs c0 hr
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (intG op st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 ir W
  rw [hs2]
  rw [exec_boxInt (show A3 < 32 by decide)] at c1 ⊢
  rw [exec_storeStack (show A3 < 32 by decide) _ _ (by omega) (by omega)] at c1 ⊢
  have hC := CF.app' s1 (ws := boxWr A3 ++ sdxCode A3 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8))
    (by simp) (by rfl) (by rfl) c1
  obtain ⟨cb, cs⟩ := Seg.append.1 hC
  rw [show (boxWr A3).length = 3 from rfl] at cs
  iapply W $$ Hc
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩
    unfold KD
    iapply D $$ %(by simpa using hg) %x' %f' %⟨hr', hf.trans hf'⟩ R
  · iintro %x' %f' %⟨hr', hf'⟩
    replace hf := hf.trans hf'
    iapply (wp_boxWr (show A3 < 32 by decide) (by decide) (by decide) cb) $$ Hc
    iintro !>
    rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
    ihave R := jRes_pop $$ R
    have hv : IsNum (updX x' A3 (((x' A3 <<< 32) >>> 32) ||| x' S2) A3) := by
      rw [show x' S2 = INT_BOX from hr'.2.2.2.1]; simp only [updX, A3]; simp; exact boxInt_isNum _
    iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A3 < 32 by decide)
      (by decide) cs (hr'.upd (show A3 ∈ callerSaved by decide) _) (by push_cast; rfl) (by simp; omega) (by omega)
      (ls' := ls) (st' := st ++ [updX x' A3 (((x' A3 <<< 32) >>> 32) ||| x' S2) A3])
      ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R []
    · imodintro; iapply (isNum_valOk hv)
    iintro !> R
    unfold KF
    simp only [List.length_append, boxWr, List.length_cons, List.length_nil]
    iapply K $$ %_ %f' %ls %(st ++ [_]) %⟨((hr'.upd (show A3 ∈ callerSaved by decide) _).scr _ _), hf, hls, by simp⟩ [] R HV
    iapply (tyOk_pushT (s := s2) (t := AT_INT) (by simp) (by simp) (by simp))
    isplit
    · iapply (tyOk_int ir)
      iapply tyOk_pop
      iapply tyOk_pop $$ Ht
    · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))


/-- The `S_INT` comparison path (no fused branch) after loading the operands. -/
theorem wp_cmpN {op : Nat} {a b : BitVec 64} (hr : RegsOk ε x) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (cmpN op st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (cmpN op st.length) ε.i s).2 ls (st ++ [a, b]) -∗
      KF ε Φ (exec (cmpN op st.length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold cmpN at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  generalize hk : ((st.length : Nat) : Int) = k at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (g2_spec st.length) (cmpT_spec op k) hs hc
  have s1 := (ext_exec (g2_spec st.length) ε.i hs).sw
  have ir := intRef_g2 st.length ε.i s
  have W := (scr_g2 st.length).2 (Φ := Φ) (f := f) hs c0 hr
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (g2 st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 ir W
  rw [hs2]
  unfold cmpT at c1 ⊢
  obtain ⟨c2, c3⟩ := CF.bind (f := fun _ => boxBool A3 >>= fun _ => storeStack A3 k AT_BOOL)
    (@cmpB_spec A3 _ _ _ (by decide) (cmpX_lt op) (cmpY_lt op))
    (fun σ => @jm_bind_spec _ _ (boxBool A3) (storeStack A3 k AT_BOOL) (@boxBool_spec A3)
      (@storeStack_spec A3 k AT_BOOL) σ) s1 c1
  subst hk
  simp only [exec_bind] at c3 ⊢
  rw [exec_cmpB (show A3 < 32 by decide) (cmpX_lt op) (cmpY_lt op)] at c3 ⊢
  rw [exec_boxBool (show A3 < 32 by decide)] at c3 ⊢
  rw [exec_storeStack (show A3 < 32 by decide) _ _ (by simp; omega) (by simp; omega)] at c3 ⊢
  have s3 : StW { s2 with buf := s2.buf ++ cmpW A3 (compareCond op).1 (cmpX op) (cmpY op) } :=
    StW.app s1 (by simp) rfl rfl
  have hC := CF.app' s3 (ws := [(Instr.or (rg A3) (rg A3) (rg S3)).encode] ++
      sdxCode A3 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) c3
  obtain ⟨cb, cs⟩ := Seg.append.1 hC
  iapply W $$ Hc
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩
    unfold KD
    iapply D $$ %(by simpa using hg) %x' %f' %⟨hr', hf.trans hf'⟩ R
  · iintro %x' %f' %⟨hr', hf'⟩
    replace hf := hf.trans hf'
    iapply (wp_cmpB (show A3 < 32 by decide) (by decide) (cmpX_lt op) (cmpY_lt op) s1 c2) $$ Hc
    iintro %v %hv
    rw [exec_cmpB (show A3 < 32 by decide) (cmpX_lt op) (cmpY_lt op)]
    iapply (wp_seg (fun s => by rw [OR_eq (show A3 < 32 by decide) (show A3 < 32 by decide)
      (show S3 < 32 by decide), exec_put])
      (fun s hs hc => wp_OR (show A3 < 32 by decide) (show A3 < 32 by decide) (show S3 < 32 by decide) hs hc)
      cb (Nat.le_of_lt (Seg.lt cb))) $$ Hc
    iintro !>
    have e : updX (updX x' A3 v) A3 (updX x' A3 v A3 ||| updX x' A3 v S3) = updX x' A3 (v ||| V_FALSE) := by
      rw [updX_updX_same, show updX x' A3 v S3 = x' S3 by simp [updX, A3, S3],
        show x' S3 = V_FALSE from hr'.2.2.2.2.1]
      simp [updX, A3]
    rw [e]
    rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
    ihave R := jRes_pop $$ R
    have hv' : updX x' A3 (v ||| V_FALSE) A3 = v ||| V_FALSE := by simp [updX, A3]
    iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A3 < 32 by decide)
      (by decide) cs (hr'.upd (show A3 ∈ callerSaved by decide) _) (by push_cast; rfl) (by simp; omega) (by omega)
      (ls' := ls) (st' := st ++ [updX x' A3 (v ||| V_FALSE) A3])
      ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R []
    · imodintro; rw [hv']; iapply (special_valOk (boxBool_special hv))
    iintro !> R
    unfold KF
    simp only [List.length_append, List.length_cons, List.length_nil]
    iapply K $$ %_ %f' %ls %(st ++ [_]) %⟨((hr'.upd (show A3 ∈ callerSaved by decide) _).scr _ _), hf, hls, by simp⟩ [] R HV
    iapply (tyOk_pushT (s := s2) (t := AT_BOOL) (by simp) (by simp) (by simp))
    isplit
    · iapply (tyOk_int ir)
      iapply tyOk_pop
      iapply tyOk_pop $$ Ht
    · rw [hv']
      iapply (tyV_triv (by decide) (fun _ => boxBool_tf hv))

/-- A comparison with the `S_INT` strategy that is not fused with a following branch. -/
theorem wp_BinIC {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_INT) (hcp : isCompare op = true) (hn : ¬ binFused ε.i pc op)
    (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 ls (st ++ [a, b]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  rw [exec_BinN hb hfb hn] at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have e := exec_genBinopICN (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a, b]).length) (pc := pc)
    h1 hcp (by simp <;> omega) (by omega)
  simp only [e, List.append_assoc] at hc ⊢
  generalize hP : ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
    ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8) = P at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ P } := StW.app hs (by simp) rfl rfl
  obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => @cmpN_spec op st.length σ) ε.i hs1) hc
  have hC := CF.app hs rfl c0
  subst hP
  iapply (wp_ld2 (a := a) (b := b) hr hls (by omega) hC) $$ Hj R
  iintro !> %x' %⟨hr', -, -⟩ R #Ha #Hb
  have hl : ({ s with buf := s.buf ++ (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
      ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)) } : JS).buf.length =
      s.buf.length + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length +
        (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)).length := by simp; omega
  rw [← hl]
  iapply (wp_cmpN hr' hf hls hms hs1 c1) $$ Hj D K [] R HV
  iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
  iexact Ht

theorem KD_pcMap (p : List Int) (s' : JS) (ls st : List (BitVec 64)) :
    KD ε Φ q { s' with pcMap := p } ls st = KD ε Φ q s' ls st := rfl

/-- The `S_INT` comparison path fused with a conditional jump, after loading the operands. -/
theorem wp_cmpF {F op t : Nat} {a b : BitVec 64} (hF : BrF3 F) (hr : RegsOk ε x) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hd : ε.i.fc.depthAt t = st.length) (hs : StW s)
    (hc : CF ε.i q s (exec (cmpF st.length F op t) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (cmpF st.length F op t) ε.i s).2 ls (st ++ [a, b]) -∗
      KF ε Φ (exec (cmpF st.length F op t) ε.i s).2 st.length -∗ ▷ KJ ε Φ t -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold cmpF at hc ⊢
  iintro #Hj D K KJ #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨c0, c1⟩ := CF.bindK (g2_spec st.length) (jumpToPcUnless_spec F (cmpX op) (cmpY op) t) hs hc
  have s1 := (ext_exec (g2_spec st.length) ε.i hs).sw
  have ir := intRef_g2 st.length ε.i s
  have W := (scr_g2 st.length).2 (Φ := Φ) (f := f) hs c0 hr
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (g2 st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 ir W
  rw [hs2]
  iapply W $$ Hc
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩
    unfold KD
    iapply D $$ %(by simpa [jumpToPcUnless, exec_bind, exec_jumpToPc, put] using hg) %x' %f' %⟨hr', hf.trans hf'⟩ R
  · iintro %x' %f' %⟨hr', hf'⟩
    replace hf := hf.trans hf'
    rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
    ihave R := jRes_pop $$ R
    iapply (wp_cjTail (v := a) (cmpX_lt op) (cmpY_lt op) hF hr' hf hls hd s1 c1) $$ Hj K KJ [] R HV
    iapply (tyOk_int ir)
    iapply tyOk_pop
    iapply tyOk_pop $$ Ht

/-- A comparison with the `S_INT` strategy, fused with the following conditional jump. -/
theorem wp_BinIF {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (hu : binFused ε.i pc op) (h1 : strategy ε.i pc = S_INT)
    (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hd : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 2)) = st.length) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 ls (st ++ [a, b]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 st.length -∗
      ▷ KJ ε Φ (ε.i.fc.u16 (pc + 2)) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  have hcp : isCompare op = true := hu.1
  rw [exec_BinF hb hfb hu] at hc ⊢
  rw [KF_pcMap, KD_pcMap]
  replace hc : CF ε.i q s (exec (genBinop pc op (st ++ [a, b]).length
    (some (ε.i.fc.byte (pc + 1), ε.i.fc.u16 (pc + 2)))) ε.i s).2 := hc
  iintro #Hj D K KJ #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have e := exec_genBinopICF (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a, b]).length) (pc := pc)
    (nop := ε.i.fc.byte (pc + 1)) (t := ε.i.fc.u16 (pc + 2)) h1 hcp (by simp <;> omega) (by omega)
  simp only [e, List.append_assoc] at hc ⊢
  generalize hP : ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
    ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8) = P at hc ⊢
  generalize hF : (if ε.i.fc.byte (pc + 1) = Sep.Op.JMP_IF_TRUE then (compareCond op).1 ^^^ 1
    else (compareCond op).1) = F at hc ⊢
  have hF3 : BrF3 F := hF ▸ compareCond_brF3 op _
  have hs1 : StW { s with buf := s.buf ++ P } := StW.app hs (by simp) rfl rfl
  obtain ⟨c0, c1⟩ := CF.split (by simp)
    (ext_exec (fun σ => @cmpF_spec st.length F op (ε.i.fc.u16 (pc + 2)) σ) ε.i hs1) hc
  have hC := CF.app hs rfl c0
  subst hP
  iapply (wp_ld2 (a := a) (b := b) hr hls (by omega) hC) $$ Hj R
  iintro !> %x' %⟨hr', -, -⟩ R #Ha #Hb
  have hl : ({ s with buf := s.buf ++ (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
      ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)) } : JS).buf.length =
      s.buf.length + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length +
        (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)).length := by simp; omega
  rw [← hl]
  iapply (wp_cmpF hF3 hr' hf hls hd hs1 c1) $$ Hj D K KJ [] R HV
  iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
  iexact Ht

/-- A non-comparison binary operator with the `S_INT` strategy: guarded inline integer arithmetic. -/
theorem wp_BinIA {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_INT) (hnc : isCompare op = false)
    (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 ls (st ++ [a, b]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  have hn : ¬ binFused ε.i pc op := fun h => by have := h.1; simp [hnc] at this
  rw [exec_BinN hb hfb hn] at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have e := exec_genBinopIA (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a, b]).length) (br := none)
    h1 hnc (by simp <;> omega) (by omega)
  simp only [e, List.append_assoc] at hc ⊢
  generalize hP : ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
    ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8) = P at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ P } := StW.app hs (by simp) rfl rfl
  obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => @intA_spec op st.length σ) ε.i hs1) hc
  have hC := CF.app hs rfl c0
  subst hP
  iapply (wp_ld2 (a := a) (b := b) hr hls (by omega) hC) $$ Hj R
  iintro !> %x' %⟨hr', -, -⟩ R #Ha #Hb
  have hl : ({ s with buf := s.buf ++ (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) ++
      ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)) } : JS).buf.length =
      s.buf.length + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length +
        (ldxCode A1 S1 (((ε.i.fc.nlocals : Int) + (st.length + 1)) * 8)).length := by simp; omega
  rw [← hl]
  iapply (wp_intA hr' hf hls hms hs1 c1) $$ Hj D K [] R HV
  iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
  iexact Ht

end

end

end JuicySteak.Jit
