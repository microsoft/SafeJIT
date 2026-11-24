import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.Arith

/-! The interface of `SafeJIT.Jit.IntOps`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# JIT code for binary operators with the `S_INT` strategy

The guarded inline integer paths of `genBinop`: arithmetic (`wp_BinIA`), comparisons producing a
boolean (`wp_BinIC`), and comparisons fused with the following conditional jump (`wp_BinIF`).
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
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
/-- `m` leaves the pending stack alone. -/
def PK {α} (m : JM α) : Prop :=
  ∀ i s, (exec m i s).2.pkind = s.pkind ∧ (exec m i s).2.parg = s.parg ∧ (exec m i s).2.pb = s.pb ∧
    (exec m i s).2.virt = s.virt
theorem PK.bind {α β} {m : JM α} {f : α → JM β} (h1 : PK m) (h2 : ∀ a, PK (f a)) : PK (m >>= f) := by
  intro i s
  simp only [exec_bind]
  obtain ⟨a1, a2, a3, a4⟩ := h1 i s
  obtain ⟨b1, b2, b3, b4⟩ := h2 (exec m i s).1 i (exec m i s).2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩
theorem pk_put (w : W) : PK (put w) := by intro i s; simp
theorem pk_pure {α} (a : α) : PK (pure a : JM α) := by intro i s; simp
theorem pk_get : PK (get : JM JS) := by intro i s; simp
theorem pk_fail : PK fail := by intro i s; simp [fail]
theorem pk_ite {α} {c : Prop} [Decidable c] {a b : JM α} (ha : PK a) (hb : PK b) : PK (if c then a else b) := by
  split <;> assumption
theorem pk_deoptIf (F a b : Nat) : PK (deoptIf F a b) := by
  intro i s; unfold deoptIf; simp only [exec_bind, exec_get]; split <;> simp [fail, branchFwd, exec_bind, exec_modify]
theorem pk_refine (k : Int) (t : Nat) : PK (refine k t) := by
  intro i s; unfold refine; simp only [exec_bind, exec_get, exec_modify]; split <;> simp
theorem pk_branchFwd (F a b : Nat) : PK (branchFwd F a b) := by intro i s; simp [exec_branchFwd]
theorem pk_jumpFwd : PK jumpFwd := by intro i s; simp [exec_jumpFwd]
theorem pk_patchHere (g : Nat) : PK (patchHere g) := by
  intro i s; simp only [patchHere, patchTo, exec_bind, exec_get]
  repeat' split
  all_goals simp [fail, exec_bind, exec_modify]
theorem pk_read : PK (read : JM JIn) := by intro i s; simp [exec_read]
theorem pk_LI (rd : Nat) (v : Int) : PK (LI rd v) := by
  induction v using LI.induct with
  | case1 v h => rw [LI, if_pos h]; exact pk_put _
  | case2 v h1 h2 => rw [LI, if_neg h1, if_pos h2]; exact PK.bind (pk_put _) fun _ => pk_ite (pk_put _) (pk_pure _)
  | case3 v h1 h2 ih =>
    rw [LI, if_neg h1, if_neg h2]
    exact PK.bind ih fun _ => PK.bind (pk_put _) fun _ => pk_ite (pk_put _) (pk_pure _)
theorem pk_LDX (rd b : Nat) (off : Int) : PK (LDX rd b off) := by
  unfold LDX; split
  · exact pk_put _
  · exact PK.bind (pk_LI _ _) fun _ => PK.bind (pk_put _) fun _ => pk_put _
set_option hygiene false in
macro "pk_tac" : tactic => `(tactic| repeat' (first
  | with_reducible exact pk_put _
  | with_reducible exact pk_pure _
  | with_reducible exact pk_get
  | with_reducible exact pk_deoptIf _ _ _
  | with_reducible exact pk_refine _ _
  | with_reducible exact pk_branchFwd _ _ _
  | with_reducible exact pk_jumpFwd
  | with_reducible exact pk_patchHere _
  | with_reducible exact pk_fail
  | with_reducible exact pk_read
  | with_reducible exact pk_LI _ _
  | with_reducible exact pk_LDX _ _ _
  | with_reducible exact pk_loadStack _ _
  | assumption
  | (with_reducible apply PK.bind; rotate_left; intro _; rotate_left)
  | with_reducible apply pk_ite
  | dsimp only))
theorem pk_loadStack' (rd : Nat) (k : Int) : PK (loadStack rd k) := by
  unfold loadStack loadLocal loadConst stackOff ADDI boxInt SLLI SRLI OR
  pk_tac
theorem pk_loadStack (rd : Nat) (k : Int) : PK (loadStack rd k) := pk_loadStack' rd k
theorem pk_guardInt (r : Nat) (k : Int) : PK (guardInt r k) := by
  unfold guardInt stypeAt SEXT_W ADDIW SRLI; pk_tac
theorem ite_min (a b : Nat) : (if (a : Int) < (b : Int) then a else b) = min a b := by
  split <;> omega
theorem nA3 (k : Nat) : preg k ≠ A3 := fun h => absurd (h ▸ preg_mem k) (by decide)
theorem tyK_pure : TyK (pure () : JM Unit) := by intro i s; simp
theorem deoptIf_stype (F a b : Nat) (i : JIn) (s : JS) : (exec (deoptIf F a b) i s).2.stype = s.stype :=
  (deoptIf_types F a b i s).1
theorem deoptIf_ssrc (F a b : Nat) (i : JIn) (s : JS) : (exec (deoptIf F a b) i s).2.ssrc = s.ssrc :=
  (deoptIf_types F a b i s).2.1
theorem deoptIf_ltype (F a b : Nat) (i : JIn) (s : JS) : (exec (deoptIf F a b) i s).2.ltype = s.ltype :=
  (deoptIf_types F a b i s).2.2
open Std.Do in
/-- Sequencing of `Pre`-preserving computations (use with `@` to avoid unfolding concrete triples). -/
theorem jm_bind_spec {α β} (a : JM α) (b : JM β) (ha : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ a ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄)
    (hb : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ b ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (a >>= fun _ => b) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  Std.Do.Triple.bind _ _ (ha σ) (fun _ => hb σ)
theorem exec_boxBool {r : Nat} (h : r < 32) (i : JIn) (s : JS) :
    exec (boxBool r) i s = ((), { s with buf := s.buf ++ [(Instr.or (rg r) (rg r) (rg S3)).encode] }) := by
  simp [boxBool, OR_eq h h (show S3 < 32 by decide)]
theorem fkeep_trans {f g h : Nat → BitVec 64} (a : FKeep f g) (b : FKeep g h) : FKeep f h :=
  fun r hr => (b r hr).trans (a r hr)
section
variable [G : EngineGS]

/-- `x'` satisfies `RegsOk` and keeps the pool registers of `x` (which hold pending stack slots). -/
def RegsK (ε : JEnv) (x x' : Nat → BitVec 64) (ls : List (BitVec 64)) : Prop :=
  RegsOk ε x' ls ∧ ∀ j ∈ pool, x' j = x j
theorem RegsK.refl {ε : JEnv} {x : Nat → BitVec 64} {ls : List (BitVec 64)} (h : RegsOk ε x ls) :
    RegsK ε x x ls := ⟨h, fun _ _ => rfl⟩
theorem RegsK.trans {ε : JEnv} {x y z : Nat → BitVec 64} {ls : List (BitVec 64)} (h1 : RegsK ε x y ls)
    (h2 : RegsK ε y z ls) : RegsK ε x z ls := ⟨h2.1, fun j hj => (h2.2 j hj).trans (h1.2 j hj)⟩
/-- A scratch register: caller-saved and not in the pool. -/
abbrev ScrR (r : Nat) : Prop := r ∈ callerSaved ∧ r ∉ pool
theorem RegsK.upd {ε : JEnv} {x : Nat → BitVec 64} {ls : List (BitVec 64)} {r : Nat} (h : RegsOk ε x ls)
    (hr : ScrR r) (v : BitVec 64) : RegsK ε x (updX x r v) ls :=
  ⟨h.upd hr.1 v, fun j hj => updX_ne _ _ _ _ (fun e => hr.2 (e ▸ hj))⟩

open Std.Do in
/-- `m` emits scratch code: it only clobbers caller-saved registers outside the pool, and either deoptimizes (after
having emitted a guard) or falls through to its end. -/
def ScrSeg (m : JM Unit) : Prop :=
  (∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) ∧
  ∀ {ε : JEnv} {Φ : Byte → IP} {q : Nat} {s : JS} {x f : Nat → BitVec 64} {ls : List (BitVec 64)},
    StW s → CF ε.i q s (exec m ε.i s).2 → RegsOk ε x ls →
    ⊢ codeAt ε.B (compile ε.i).buf -∗
      ((∀ x' f', Iris.BI.BIBase.pure (RegsK ε x x' ls ∧ FKeep f f' ∧ (exec m ε.i s).2.guards ≠ []) -∗
          WP (AExpr.run ⟨ipc ε.B q, x', f'⟩) {{ Φ }}) ∧
       (∀ x' f', Iris.BI.BIBase.pure (RegsK ε x x' ls ∧ FKeep f f') -∗
          WP (AExpr.run ⟨ipc ε.B (exec m ε.i s).2.buf.length, x', f'⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}
theorem ScrSeg.bind {m1 m2 : JM Unit} (h1 : ScrSeg m1) (h2 : ScrSeg m2) : ScrSeg (m1 >>= fun _ => m2) := by
  refine ⟨fun σ => Std.Do.Triple.bind m1 (fun _ => m2) (h1.1 σ) (fun _ => h2.1 σ), ?_⟩
  intro ε Φ q s x f ls hs hc hr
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
    iapply (h2.2 (f := f') hs1 c1 hr'.1) $$ Hc
    isplit
    · iintro %x'' %f'' %⟨a, b, c⟩
      icases K with ⟨K, -⟩
      iapply K $$ %x'' %f'' %⟨hr'.trans a, fkeep_trans hf' b, c⟩
    · iintro %x'' %f'' %⟨a, b⟩
      icases K with ⟨-, K⟩
      iapply K $$ %x'' %f'' %⟨hr'.trans a, fkeep_trans hf' b⟩
open Std.Do in
/-- A single instruction writing the caller-saved register `rd`. -/
theorem ScrSeg.instr {m : JM Unit} {rd : Nat} (hrd : ScrR rd)
    (hsp : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) (g : (Nat → BitVec 64) → BitVec 64)
    (hw : ∀ {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP},
      StW s → CF i q s (exec m i s).2 →
      ⊢ codeAt B (compile i).buf -∗
        ▷ WP (AExpr.run ⟨ipc B (exec m i s).2.buf.length, updX x rd (g x), f⟩) {{ Φ }} -∗
        WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }}) : ScrSeg m := by
  refine ⟨hsp, ?_⟩
  intro ε Φ q s x f ls hs hc hr
  iintro #Hc K
  iapply (hw hs hc) $$ Hc
  iintro !>
  icases K with ⟨-, K⟩
  iapply K $$ %_ %_ %⟨RegsK.upd hr hrd _, (fun _ _ => rfl)⟩
theorem ScrSeg.ir {X : Nat → Nat → Int → JM Unit} {op : BitVec 64 → Int → BitVec 64} {rd a : Nat} {imm : Int}
    (hR : IRule (G := G) X op) (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32)
    {w : W} (he : X rd a imm = put w) : ScrSeg (X rd a imm) :=
  ScrSeg.instr hrd (fun σ => by rw [he]; exact put_spec _ σ) (fun x => op (x a) imm)
    (fun hs hc => hR h1 h2 hs hc)
spec_theorem ScrSeg.deoptIf {f3 a b : Nat} (hf : BrF3 f3) (h1 : a < 32) (h2 : b < 32) : ScrSeg (deoptIf f3 a b)

spec_theorem scr_SUB {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.SUB rd a b)

spec_theorem scr_SEXT_W {rd a : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (SEXT_W rd a)

theorem scr_pure : ScrSeg (pure () : JM Unit) := by
  refine ⟨fun σ => by mvcgen, ?_⟩
  intro ε Φ q s x f ls hs hc hr
  iintro #Hc K
  icases K with ⟨-, K⟩
  simp only [exec_pure]
  iapply K $$ %x %f %⟨RegsK.refl hr, (fun _ _ => rfl)⟩
open Std.Do in
/-- An if-then-else: `g ← branchFwd f3 a b; m1; j ← jumpFwd; patchHere g; m2; patchHere j`. -/
spec_theorem ScrSeg.ite {f3 a b : Nat} {m1 m2 : JM Unit} (hf : BrF3 f3) (h1 : a < 32) (h2 : b < 32)
    (hb1 : ScrSeg m1) (hb2 : ScrSeg m2) :
    ScrSeg (branchFwd f3 a b >>= fun g => m1 >>= fun _ => jumpFwd >>= fun j => patchHere g >>= fun _ =>
      m2 >>= fun _ => patchHere j)

open Std.Do in
spec_theorem scr_guardInt {r : Nat} {k : Int} (hrc : ScrR r) (h1 : r < 32) (hT : r ≠ T0) :
    ScrSeg (guardInt r k)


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
spec_theorem wp_ld2 {n : Nat} {a b : BitVec 64} (hr : RegsOk ε x ls) (hv : s.virt = true)
    (hls : ls.length = ε.i.fc.nlocals) (hN : ls.length + st.length + 2 < 2 ^ 40)
    (hC : Seg (compile ε.i).buf n (lsW ε.i.fc.nlocals s A0 st.length ++
      lsW ε.i.fc.nlocals s A1 ((st.length : Int) + 1))) :
    ⊢ jCtx ε Φ -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a, b]) -∗
      ▷ (∀ x', ⌜RegsK ε x x' ls ∧ x' A0 = a ∧ x' A1 = b⌝ -∗
        jResP ε Φ s.pkind s.parg s.pb x' ls (st ++ [a, b]) -∗ □ valOk a -∗ □ valOk b -∗
        WP (AExpr.run ⟨ipc ε.B (n + (lsW ε.i.fc.nlocals s A0 st.length).length +
          (lsW ε.i.fc.nlocals s A1 ((st.length : Int) + 1)).length), x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }}

/-- A comparison with the `S_INT` strategy that is not fused with a following branch. -/
spec_theorem wp_BinIC {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_INT) (hcp : isCompare op = true) (hn : ¬ binFused ε.i pc op)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s) (hV : VOk ε.i s (st.length + 2))
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 s ls (st ++ [a, b]) -∗
      KFP ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a, b]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

theorem KD_pcMap (p : List Int) (s' : JS) (ls st : List (BitVec 64)) :
    KD ε Φ q { s' with pcMap := p } ls st = KD ε Φ q s' ls st := rfl
theorem KDP_pcMap (p : List Int) (s' s0 : JS) (ls st : List (BitVec 64)) :
    KDP ε Φ q { s' with pcMap := p } s0 ls st = KDP ε Φ q s' s0 ls st := rfl
theorem KFP_pcMap (p : List Int) (s' : JS) (n : Nat) :
    KFP ε Φ { s' with pcMap := p } n = KFP ε Φ s' n := rfl
/-- A comparison with the `S_INT` strategy, fused with the following conditional jump. -/
spec_theorem wp_BinIF {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (hu : binFused ε.i pc op) (h1 : strategy ε.i pc = S_INT)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hd : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 2)) = st.length) (hs : StW s)
    (hV : VOk ε.i s (st.length + 2)) (hpb : st.length ≤ s.pb)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 s ls (st ++ [a, b]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 st.length -∗
      ▷ KJ ε Φ (ε.i.fc.u16 (pc + 2)) s.head -∗
      tyOk s ls (st ++ [a, b]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

/-- A non-comparison binary operator with the `S_INT` strategy: guarded inline integer arithmetic. -/
spec_theorem wp_BinIA {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_INT) (hnc : isCompare op = false)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s) (hV : VOk ε.i s (st.length + 2))
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 s ls (st ++ [a, b]) -∗
      KFP ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a, b]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

end

end SafeJIT.Jit
