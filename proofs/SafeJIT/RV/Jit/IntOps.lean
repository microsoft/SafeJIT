import SafeJIT.RV.Jit.Intf.IntOps
import SafeJIT.RV.Jit.Intf.Arith

set_option linter.unusedSectionVars false

/-!
# JIT code for binary operators with the `S_INT` strategy

The guarded inline integer paths of `genBinop`: arithmetic (`wp_BinIA`), comparisons producing a
boolean (`wp_BinIC`), and comparisons fused with the following conditional jump (`wp_BinIF`).
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Static types along the `S_INT` paths -/

theorem tyK_deoptIf (F a b : Nat) : TyK (deoptIf F a b) := fun i s => deoptIf_types F a b i s
theorem tyK_branchFwd (F a b : Nat) : TyK (branchFwd F a b) := by intro i s; simp [exec_branchFwd]
theorem tyK_patchHere (g : Nat) : TyK (patchHere g) := by intro i s; simp [exec_patchHere, exec_patchTo]

theorem tyK_genIntArith (op : Nat) : TyK (genIntArith op) := by
  intro i s
  unfold genIntArith
  repeat' split
  all_goals simp only [exec_bind, SafeJIT.Jit.ADD, SafeJIT.Jit.SUB, SafeJIT.Jit.MUL,
    SafeJIT.Jit.DIV, SafeJIT.Jit.REM, SafeJIT.Jit.AND, SafeJIT.Jit.OR, SafeJIT.Jit.XOR,
    ADDW, SUBW, SLLW, SRAW, SRLW, SEXT_W, ADDIW, exec_put, exec_branchFwd, exec_patchHere, exec_patchTo,
    deoptIf_stype, deoptIf_ssrc, deoptIf_ltype, exec_pure]
  all_goals simp

theorem pk_genIntArith (op : Nat) : PK (genIntArith op) := by
  unfold genIntArith
  simp only [SafeJIT.Jit.ADD, SafeJIT.Jit.SUB, SafeJIT.Jit.MUL,
    SafeJIT.Jit.DIV, SafeJIT.Jit.REM, SafeJIT.Jit.AND, SafeJIT.Jit.OR, SafeJIT.Jit.XOR,
    ADDW, SUBW, SLLW, SRAW, SRLW, SEXT_W, ADDIW]
  pk_tac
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

theorem pk_intG (op k : Nat) : PK (intG op k) :=
  (pk_guardInt _ _).bind fun _ => (pk_guardInt _ _).bind fun _ => pk_genIntArith op
theorem pk_g2 (k : Nat) : PK (g2 k) := (pk_guardInt _ _).bind fun _ => pk_guardInt _ _

theorem intRef_g2 {ls st : List (BitVec 64)} {a b : BitVec 64} {x : Nat → BitVec 64} (i : JIn) (s : JS)
    (hsrc : SrcOk s ls (st ++ [a, b]))
    (hP : GIntOk A0 (st.length : Int) s x ∧ GIntOk A1 ((st.length : Int) + 1) s x)
    (ha : x A0 = a) (hb : x A1 = b) : IntRef ls (st ++ [a, b]) s (exec (g2 st.length) i s).2 := by
  simp only [g2, exec_bind]
  unfold GIntOk at hP
  rw [ha, hb, Int.toNat_natCast, show ((st.length : Int) + 1).toNat = st.length + 1 by omega] at hP
  have h1 := guardInt_int A0 st.length i s hsrc (by simp) hP.1
  have hI2 : (exec (guardInt A0 (st.length : Int)) i s).2.stype.getD (st.length + 1) 0 = AT_INT ∨
      Sep.Bc.IsInt b := by
    rcases h1.2.1 (st.length + 1) with e | ⟨e, -⟩
    · rw [e]; exact hP.2
    · exact .inl e
  have h2 := guardInt_int A1 (st.length + 1) i _ (hsrc.congr h1.1) (by simp) hI2
  push_cast at h2
  exact h1.trans h2

theorem exec_genBinopICN {pc op k : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_INT) (hcp : isCompare op = true) (hd : d = (k : Int) + 2)
    (hn : i.fc.nlocals + k + 2 < 2 ^ 40) :
    exec (genBinop pc op d none) i s =
      exec (cmpN op k) i { s with buf := s.buf ++ lsW i.fc.nlocals s A0 k ++ lsW i.fc.nlocals s A1 ((k : Int) + 1) } := by
  subst hd
  have e1 : (k : Int) + 2 - 2 = k := by omega
  have e2 : (k : Int) + 2 - 1 = (k : Int) + 1 := by omega
  simp only [genBinop, exec_bind, exec_read, h1, if_true, e1, e2, hcp,
    exec_loadStack (show A0 < 32 by decide) i (show SmallS i (k : Int) by unfold SmallS; omega),
    exec_loadStack (show A1 < 32 by decide) i (show SmallS i ((k : Int) + 1) by unfold SmallS; omega), lsW_buf]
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

/-- The branch condition of `compareCond op` on the sign-extended int32s (swapped as `cmpX` and
`cmpY` do) is `Bc.cmpOp`, and its negation is the opposite. -/
theorem brCond_cmpOp {op : Nat} {p q : BitVec 32} {c : Bool} (hc : Sep.Bc.cmpOp op p q = some c) :
    brCond (compareCond op).1 (if (compareCond op).2 then q.signExtend 64 else p.signExtend 64)
      (if (compareCond op).2 then p.signExtend 64 else q.signExtend 64) = c ∧
    brCond ((compareCond op).1 ^^^ 1) (if (compareCond op).2 then q.signExtend 64 else p.signExtend 64)
      (if (compareCond op).2 then p.signExtend 64 else q.signExtend 64) = !c := by
  have h := Sep.Bc.cmpOp_range hc
  have : op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Sep.Bc.cmpOp] at hc <;> simp at hc <;> subst hc <;>
    simp [compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.SEQ, BLT, BGE, BEQ, BNE, brCond] <;>
    bv_decide

/-- The boxed result of `cmpB` on the guarded operands is the boolean `Bc.cmpOp`. -/
theorem cmp_res {op : Nat} {x : Nat → BitVec 64} {a b v : BitVec 64}
    (hA0 : x A0 = (Sep.Bc.lo32 a).signExtend 64) (hA1 : x A1 = (Sep.Bc.lo32 b).signExtend 64)
    (hv : v = if brCond (compareCond op).1 (x (cmpX op)) (x (cmpY op)) then 1#64 else 0#64)
    (hI : Sep.Bc.IsInt a ∧ Sep.Bc.IsInt b) :
    Sep.Bc.CmpRes op a b (v ||| V_FALSE) := by
  refine Sep.Bc.CmpRes.of_int hI fun _ c hc => ?_
  have h := (brCond_cmpOp hc).1
  unfold cmpX cmpY at hv
  by_cases hs : (compareCond op).2 <;> simp only [hs, if_true, if_false, Bool.false_eq_true] at hv h <;>
    rw [hA0, hA1, h] at hv <;> subst hv <;> cases c <;> decide

/-- The fused branch on the guarded operands goes the way of `Bc.cmpOp`. -/
theorem cmp_dir {op nop F : Nat} {x : Nat → BitVec 64} {a b : BitVec 64}
    (hA0 : x A0 = (Sep.Bc.lo32 a).signExtend 64) (hA1 : x A1 = (Sep.Bc.lo32 b).signExtend 64)
    (hF : F = if nop = Sep.Op.JMP_IF_TRUE then (compareCond op).1 ^^^ 1 else (compareCond op).1)
    (hI : Sep.Bc.IsInt a ∧ Sep.Bc.IsInt b) :
    (brCond F (x (cmpX op)) (x (cmpY op)) = true →
      Sep.Bc.CmpDir op a b (!decide (nop = Sep.Op.JMP_IF_TRUE))) ∧
    (brCond F (x (cmpX op)) (x (cmpY op)) = false →
      Sep.Bc.CmpDir op a b (decide (nop = Sep.Op.JMP_IF_TRUE))) := by
  subst hF
  constructor <;> intro h <;> refine Sep.Bc.CmpDir.of_int hI fun _ c hc => ?_ <;>
    have h2 := brCond_cmpOp hc <;> unfold cmpX cmpY at h <;>
    by_cases hs : (compareCond op).2 <;> simp only [hs, if_true, if_false, Bool.false_eq_true] at h h2 <;>
    rw [hA0, hA1] at h <;> by_cases hn : nop = Sep.Op.JMP_IF_TRUE <;> simp only [hn, if_true, if_false] at h <;>
    simp_all

theorem exec_genBinopICF {pc op k nop t : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_INT) (hcp : isCompare op = true) (hd : d = (k : Int) + 2)
    (hn : i.fc.nlocals + k + 2 < 2 ^ 40) :
    exec (genBinop pc op d (some (nop, t))) i s =
      exec (cmpF k (if nop = Sep.Op.JMP_IF_TRUE then (compareCond op).1 ^^^ 1 else (compareCond op).1) op t) i
        { s with buf := s.buf ++ lsW i.fc.nlocals s A0 k ++ lsW i.fc.nlocals s A1 ((k : Int) + 1) } := by
  subst hd
  have e1 : (k : Int) + 2 - 2 = k := by omega
  have e2 : (k : Int) + 2 - 1 = (k : Int) + 1 := by omega
  simp only [genBinop, exec_bind, exec_read, h1, if_true, e1, e2, hcp,
    exec_loadStack (show A0 < 32 by decide) i (show SmallS i (k : Int) by unfold SmallS; omega),
    exec_loadStack (show A1 < 32 by decide) i (show SmallS i ((k : Int) + 1) by unfold SmallS; omega), lsW_buf]
  simp only [cmpF, g2, cmpX, cmpY, exec_bind, Option.map_some, Option.some.injEq]

theorem exec_genBinopIA {pc op k : Nat} {d : Int} {br : Option (Nat × Nat)} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_INT) (hnc : isCompare op = false) (hd : d = (k : Int) + 2)
    (hn : i.fc.nlocals + k + 2 < 2 ^ 40) :
    exec (genBinop pc op d br) i s =
      exec (intA op k) i { s with buf := s.buf ++ lsW i.fc.nlocals s A0 k ++ lsW i.fc.nlocals s A1 ((k : Int) + 1) } := by
  subst hd
  have e1 : (k : Int) + 2 - 2 = k := by omega
  have e2 : (k : Int) + 2 - 1 = (k : Int) + 1 := by omega
  simp only [genBinop, exec_bind, exec_read, h1, if_true, e1, e2, hnc,
    exec_loadStack (show A0 < 32 by decide) i (show SmallS i (k : Int) by unfold SmallS; omega),
    exec_loadStack (show A1 < 32 by decide) i (show SmallS i ((k : Int) + 1) by unfold SmallS; omega), lsW_buf]
  simp [intA, intG, exec_bind]

theorem intRef_intG {ls st : List (BitVec 64)} {a b : BitVec 64} {x : Nat → BitVec 64} (op : Nat) (i : JIn)
    (s : JS) (hsrc : SrcOk s ls (st ++ [a, b]))
    (hP : GIntOk A0 (st.length : Int) s x ∧ GIntOk A1 ((st.length : Int) + 1) s x)
    (ha : x A0 = a) (hb : x A1 = b) : IntRef ls (st ++ [a, b]) s (exec (intG op st.length) i s).2 := by
  have h := intRef_g2 i s hsrc hP ha hb
  simp only [g2, exec_bind] at h
  simp only [intG, exec_bind]
  obtain ⟨t1, t2, t3⟩ := tyK_genIntArith op i
    (exec (guardInt A1 ((st.length : Int) + 1)) i (exec (guardInt A0 (st.length : Int)) i s).2).2
  exact h.trans (IntRef.ofEq t1 t2 t3)

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_guardInt.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]

theorem ScrSeg.rr {X : Nat → Nat → Nat → JM Unit} {op : BitVec 64 → BitVec 64 → BitVec 64} {rd a b : Nat}
    (hR : RRule (G := G) X op) (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32)
    {w : W} (he : X rd a b = put w) : ScrSeg (X rd a b) :=
  ScrSeg.instr hrd (fun σ => by rw [he]; exact put_spec _ σ) (fun x => op (x a) (x b))
    (fun hs hc => hR h1 h2 h3 hs hc)

spec_holds ScrSeg.deoptIf := by
  refine ⟨fun σ => deoptIf_spec _ _ _ σ, ?_⟩
  intro ε Φ q s x f ls hs hc hr
  iintro #Hc K
  iapply (wp_deoptIf h1 h2 hf hs hc) $$ Hc
  iintro !>
  split
  · icases K with ⟨K, -⟩
    iapply K $$ %x %f %⟨RegsK.refl hr, (fun _ _ => rfl), ?_⟩
    by_cases hg : s.guards.length = 64
    · exfalso; have := hc.1; simp [SafeJIT.Jit.deoptIf, exec_bind, hg, fail] at this
    · rw [exec_deoptIf _ _ _ _ _ hg]; simp
  · icases K with ⟨-, K⟩
    iapply K $$ %x %f %⟨RegsK.refl hr, (fun _ _ => rfl)⟩

open Std.Do in
/-- A forward branch over `body`. -/
theorem ScrSeg.fwd {f3 a b : Nat} {body : JM Unit} (hf : BrF3 f3) (h1 : a < 32) (h2 : b < 32)
    (hb : ScrSeg body) : ScrSeg (branchFwd f3 a b >>= fun g => body >>= fun _ => patchHere g) := by
  refine ⟨fun σ => ?_, ?_⟩
  · have hb1 := hb.1
    mvcgen [hb1]
    all_goals (intros; simp_all)
  intro ε Φ q s x f ls hs hc hr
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
    iapply K $$ %x %f %⟨RegsK.refl hr, (fun _ _ => rfl)⟩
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

theorem scr_ADD {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.ADD rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [ADD_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (· + ·) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_ADD (E := ⊤) h1 h2 h3 hs hc

spec_holds scr_SUB := by
  refine ScrSeg.instr hrd (fun σ => by rw [SUB_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => ((· - ·)) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_SUB (E := ⊤) h1 h2 h3 hs hc

theorem scr_SLT {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.SLT rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [SLT_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => if u.slt v then 1 else 0) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_SLT (E := ⊤) h1 h2 h3 hs hc

theorem scr_SLTU {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.SLTU rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [SLTU_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => if u < v then 1 else 0) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_SLTU (E := ⊤) h1 h2 h3 hs hc

theorem scr_XOR {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.XOR rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [XOR_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => ((· ^^^ ·)) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_XOR (E := ⊤) h1 h2 h3 hs hc

theorem scr_OR {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.OR rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [OR_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => ((· ||| ·)) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_OR (E := ⊤) h1 h2 h3 hs hc

theorem scr_AND {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.AND rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [AND_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => ((· &&& ·)) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_AND (E := ⊤) h1 h2 h3 hs hc

theorem scr_MUL {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.MUL rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [MUL_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => ((· * ·)) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_MUL (E := ⊤) h1 h2 h3 hs hc

theorem scr_DIV {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.DIV rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [DIV_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => if v = 0 then -1 else u.sdiv v) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_DIV (E := ⊤) h1 h2 h3 hs hc

theorem scr_REM {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.REM rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [REM_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => u.srem v) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_REM (E := ⊤) h1 h2 h3 hs hc

theorem scr_ADDW {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.ADDW rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [ADDW_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => (u.extractLsb' 0 32 + v.extractLsb' 0 32).signExtend 64) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_ADDW (E := ⊤) h1 h2 h3 hs hc

theorem scr_SUBW {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.SUBW rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [SUBW_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => (u.extractLsb' 0 32 - v.extractLsb' 0 32).signExtend 64) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_SUBW (E := ⊤) h1 h2 h3 hs hc

theorem scr_SLLW {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.SLLW rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [SLLW_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => (u.extractLsb' 0 32 <<< v.extractLsb' 0 5).signExtend 64) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_SLLW (E := ⊤) h1 h2 h3 hs hc

theorem scr_SRLW {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.SRLW rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [SRLW_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => (u.extractLsb' 0 32 >>> v.extractLsb' 0 5).signExtend 64) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_SRLW (E := ⊤) h1 h2 h3 hs hc

theorem scr_SRAW {rd a b : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ScrSeg (SafeJIT.Jit.SRAW rd a b) := by
  refine ScrSeg.instr hrd (fun σ => by rw [SRAW_eq h1 h2 h3]; exact put_spec _ σ)
    (fun x => (fun u v => ((u.extractLsb' 0 32).sshiftRight (v.extractLsb' 0 5).toNat).signExtend 64) (x a) (x b)) ?_
  intro i q s B x f Φ hs hc
  exact wp_SRAW (E := ⊤) h1 h2 h3 hs hc

spec_holds scr_SEXT_W :=
  ScrSeg.instr (m := SEXT_W rd a) hrd (fun σ => by rw [SEXT_W_eq h1 h2]; exact put_spec _ σ)
    (fun x => (x a).extractLsb' 0 32 |>.signExtend 64) (fun hs hc => wp_SEXT_W (E := ⊤) h1 h2 hs hc)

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

open Std.Do in

spec_holds ScrSeg.ite := by
  refine ⟨fun σ => ?_, ?_⟩
  · have hb1' := hb1.1
    have hb2' := hb2.1
    mvcgen [hb1', hb2']
    all_goals (intros; simp_all)
    all_goals omega
  intro ε Φ q s x f ls hs hc hr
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
spec_holds scr_guardInt := by
  refine ⟨fun σ => guardInt_spec _ _ σ, ?_⟩
  intro ε Φ q s x f ls hs hc hr
  iintro #Hc K
  iapply (wp_guardInt (x := x) (f := f) h1 hT hs hr.2.2.2.2.2.1 hc) $$ Hc
  iintro !>
  isplit
  · iintro %hg
    icases K with ⟨K, -⟩
    iapply K $$ %_ %f %⟨RegsK.upd hr (show ScrR T0 by decide) _, (fun _ _ => rfl), hg⟩
  · iintro %-
    icases K with ⟨-, K⟩
    iapply K $$ %_ %f %⟨?_, (fun _ _ => rfl)⟩
    split
    · exact RegsK.upd hr hrc _
    · exact (RegsK.upd hr (show ScrR T0 by decide) _).trans (RegsK.upd (RegsK.upd hr (show ScrR T0 by decide) _).1 hrc _)

open Std.Do in
spec_holds scrP_guardInt := by
  refine ⟨fun σ => guardInt_spec _ _ σ, ?_⟩
  intro ε Φ q s x f ls hs hc hr
  iintro #Hc K
  iapply (wp_guardInt (x := x) (f := f) h1 hT hs hr.2.2.2.2.2.1 hc) $$ Hc
  iintro !>
  isplit
  · iintro %hg
    icases K with ⟨K, -⟩
    iapply K $$ %_ %f %⟨RegsK.upd hr (show ScrR T0 by decide) _, (fun _ _ => rfl), hg⟩
  · iintro %hI
    icases K with ⟨-, K⟩
    iapply K $$ %_ %f %⟨?_, (fun _ _ => rfl), hI⟩
    split
    · exact RegsK.upd hr hrc _
    · exact (RegsK.upd hr (show ScrR T0 by decide) _).trans (RegsK.upd (RegsK.upd hr (show ScrR T0 by decide) _).1 hrc _)

open Std.Do in
spec_holds scrP_g2 := by
  refine ⟨fun σ => Std.Do.Triple.bind _ (fun _ => m) (guardInt_spec A0 _ σ) (fun _ => h2.1 σ), ?_⟩
  intro ε Φ q s x f ls hs hc hr
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => m) (fun σ => guardInt_spec A0 (k : Int) σ) h2.1 hs hc
  have hs1 := (ext_exec (fun σ => guardInt_spec A0 (k : Int) σ) ε.i hs).sw
  have hst : (exec (guardInt A0 (k : Int)) ε.i s).2.stype.getD (k + 1) 0 = s.stype.getD (k + 1) 0 := by
    by_cases hb : s.stype.getD k 0 = AT_INT
    · rw [(guardInt_types_triv (r := A0) (i := ε.i) hb).1]
    · rw [(guardInt_types (r := A0) (i := ε.i) hb).1]
      simp [List.getD_eq_getElem?_getD]
  simp only [exec_bind] at c1 ⊢
  iintro #Hc K
  iapply (wp_guardInt (x := x) (f := f) (show A0 < 32 by decide) (by decide) hs hr.2.2.2.2.2.1 c0) $$ Hc
  iintro !>
  isplit
  · iintro %hg
    icases K with ⟨K, -⟩
    iapply K $$ %_ %f %⟨RegsK.upd hr (show ScrR T0 by decide) _, (fun _ _ => rfl),
      Ext.guards_ne (ext_exec h2.1 ε.i hs1) hg⟩
  · iintro %hI
    generalize hx1 : updX (if s.stype.getD (k : Int).toNat 0 = AT_INT then x
      else updX x T0 (x A0 >>> BitVec.ofInt 6 (48 : Int))) A0
        ((x A0).extractLsb' 0 32 |>.signExtend 64) = x1
    have hr1 : RegsK ε x x1 ls := by
      rw [← hx1]; split
      · exact RegsK.upd hr (show ScrR A0 by decide) _
      · exact (RegsK.upd hr (show ScrR T0 by decide) _).trans (RegsK.upd (RegsK.upd hr (show ScrR T0 by decide) _).1 (show ScrR A0 by decide) _)
    have hx1A1 : x1 A1 = x A1 := by
      rw [← hx1, updX_ne _ _ _ _ (by decide)]; split
      · rfl
      · exact updX_ne _ _ _ _ (by decide)
    iapply (h2.2 (f := f) hs1 c1 hr1.1) $$ Hc
    isplit
    · iintro %x' %f' %⟨h1, h2, h3⟩
      icases K with ⟨K, -⟩
      iapply K $$ %x' %f' %⟨hr1.trans h1, h2, h3⟩
    · iintro %x' %f' %⟨h1, h2, hP⟩
      icases K with ⟨-, K⟩
      iapply K $$ %x' %f' %⟨hr1.trans h1, h2, hI, ?_⟩
      unfold GIntOk at hP ⊢
      rw [hx1A1, show ((k : Int) + 1).toNat = k + 1 by omega, hst] at hP
      rw [show ((k : Int) + 1).toNat = k + 1 by omega]
      exact hP

set_option maxHeartbeats 1000000 in
theorem scr_genIntArith (op : Nat) : ScrSeg (genIntArith op) := by
  have dI : ∀ {f3 a b : Nat}, BrF3 f3 → a < 32 → b < 32 → ScrSeg (deoptIf f3 a b) :=
    fun hf h1 h2 => ScrSeg.deoptIf hf h1 h2
  have bne : BrF3 BNE := by unfold BrF3; decide
  have blt : BrF3 BLT := by unfold BrF3; decide
  have beq : BrF3 BEQ := by unfold BrF3; decide
  have cA2 : ScrR A2 := by decide
  have cA3 : ScrR A3 := by decide
  have cT0 : ScrR T0 := by decide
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

theorem scrP_intG (op k : Nat) :
    ScrSegP (fun s x => GIntOk A0 (k : Int) s x ∧ GIntOk A1 ((k : Int) + 1) s x) (intG op k) :=
  scrP_g2 ((scrP_guardInt (by decide) (by decide) (by decide)).bind (scr_genIntArith op))

theorem scrP_g2' (k : Nat) :
    ScrSegP (fun s x => GIntOk A0 (k : Int) s x ∧ GIntOk A1 ((k : Int) + 1) s x) (g2 k) :=
  scrP_g2 (scrP_guardInt (by decide) (by decide) (by decide))

open Std.Do in
spec_holds scrV_guardInt := by
  refine ⟨fun σ => guardInt_spec _ _ σ, ?_⟩
  intro ε Φ q s x f ls hs hc hr
  iintro #Hc K
  iapply (wp_guardInt (x := x) (f := f) h1 hT hs hr.2.2.2.2.2.1 hc) $$ Hc
  iintro !>
  isplit
  · iintro %hg
    icases K with ⟨K, -⟩
    iapply K $$ %_ %f %⟨RegsK.upd hr (show ScrR T0 by decide) _, (fun _ _ => rfl), hg⟩
  · iintro %hI
    icases K with ⟨-, K⟩
    have hr0 : r ≠ 0 := by rintro rfl; exact absurd hrc.1 (by decide)
    have hR : RegsK ε x (updX (if s.stype.getD k.toNat 0 = AT_INT then x
        else updX x T0 (x r >>> BitVec.ofInt 6 (48 : Int))) r ((x r).extractLsb' 0 32 |>.signExtend 64)) ls := by
      split
      · exact RegsK.upd hr hrc _
      · exact (RegsK.upd hr (show ScrR T0 by decide) _).trans (RegsK.upd (RegsK.upd hr (show ScrR T0 by decide) _).1 hrc _)
    iapply K $$ %_ %f %⟨hR, (fun _ _ => rfl), hI, updX_same _ _ _ hr0, fun j hj hjT => by
      rw [updX_ne _ _ _ _ hj]; split
      · rfl
      · exact updX_ne _ _ _ _ hjT⟩

/-- The bitwise operators of `genIntArith` compute `bitOp` of the low 32 bits of `A0` and `A1`. -/
def BitV (op : Nat) (y z : Nat → BitVec 64) : Prop :=
  ∀ w, Sep.Bc.bitOp op (Sep.Bc.lo32 (y A0)) (Sep.Bc.lo32 (y A1)) = some w → boxV (z A3) = Sep.Bc.mkInt w

/-- `genIntArith` computes `bitOp` (for the bitwise operators) and `arith` (for `+`, `-`, `*`, when
it does not deoptimize) of the low 32 bits of `A0` and `A1`. -/
def ArithV (op : Nat) (y z : Nat → BitVec 64) : Prop :=
  BitV op y z ∧ ∀ v, Sep.Bc.arith op (Sep.Bc.lo32 (y A0)).toInt (Sep.Bc.lo32 (y A1)).toInt = some v →
    Sep.Bc.IsI32 v ∧ boxV (z A3) = Sep.Bc.mkInt (BitVec.ofInt 32 v)

spec_holds ScrSegV.deoptIf := by
  refine ⟨fun σ => deoptIf_spec _ _ _ σ, ?_⟩
  intro ε Φ q s x f ls hs hc hr
  iintro #Hc K
  iapply (wp_deoptIf h1 h2 hf hs hc) $$ Hc
  iintro !>
  split
  · icases K with ⟨K, -⟩
    iapply K $$ %x %f %⟨RegsK.refl hr, (fun _ _ => rfl), ?_⟩
    by_cases hg : s.guards.length = 64
    · exfalso; have := hc.1; simp [SafeJIT.Jit.deoptIf, exec_bind, hg, fail] at this
    · rw [exec_deoptIf _ _ _ _ _ hg]; simp
  · icases K with ⟨-, K⟩
    iapply K $$ %x %f %⟨RegsK.refl hr, (fun _ _ => rfl), rfl⟩

spec_holds ScrSegV.deoptIfC := by
  refine ⟨fun σ => deoptIf_spec _ _ _ σ, ?_⟩
  intro ε Φ q s x f ls hs hc hr
  iintro #Hc K
  iapply (wp_deoptIf h1 h2 hf hs hc) $$ Hc
  iintro !>
  split
  · icases K with ⟨K, -⟩
    iapply K $$ %x %f %⟨RegsK.refl hr, (fun _ _ => rfl), ?_⟩
    by_cases hg : s.guards.length = 64
    · exfalso; have := hc.1; simp [SafeJIT.Jit.deoptIf, exec_bind, hg, fail] at this
    · rw [exec_deoptIf _ _ _ _ _ hg]; simp
  · rename_i hb
    icases K with ⟨-, K⟩
    iapply K $$ %x %f %⟨RegsK.refl hr, (fun _ _ => rfl), rfl, by simpa using hb, hr.1⟩

open Std.Do in
/-- A forward branch over `body`, which changes no register but `r`. -/
theorem ScrSegV.fwd {f3 a b r : Nat} {body : JM Unit} (hf : BrF3 f3) (h1 : a < 32) (h2 : b < 32)
    (hb : ScrSegV (fun _ x x' => ∀ j, j ≠ r → x' j = x j) body) :
    ScrSegV (fun _ x x' => ∀ j, j ≠ r → x' j = x j)
      (branchFwd f3 a b >>= fun g => body >>= fun _ => patchHere g) := by
  refine ⟨fun σ => ?_, ?_⟩
  · have hb1 := hb.1
    mvcgen [hb1]
    all_goals (intros; simp_all)
  intro ε Φ q s x f ls hs hc hr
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
    iapply K $$ %x %f %⟨RegsK.refl hr, (fun _ _ => rfl), fun _ _ => rfl⟩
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

set_option maxHeartbeats 1000000 in
theorem scrV_genIntArithB (op : Nat) : ScrSegV (fun _ y z => BitV op y z) (genIntArith op) := by
  have cA3 : ScrR A3 := by decide
  by_cases hb : 13 ≤ op ∧ op ≤ 17
  · have : op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨ op = 17 := by omega
    have hA3 : A3 < 32 := by decide
    have hA0 : A0 < 32 := by decide
    have hA1 : A1 < 32 := by decide
    rcases this with rfl | rfl | rfl | rfl | rfl
    · rw [show genIntArith 13 = AND A3 A0 A1 from rfl]
      refine (ScrSegV.instr cA3 (by decide) (fun σ => by rw [AND_eq hA3 hA0 hA1]; exact put_spec _ σ)
        (fun x => x A0 &&& x A1) (fun hs hc => wp_AND (E := ⊤) hA3 hA0 hA1 hs hc)).mono ?_
      intro _ y z h w hw
      simp only [Sep.Bc.bitOp, Option.some.injEq, reduceIte] at hw
      subst hw; rw [h]; unfold boxV Sep.Bc.mkInt Sep.Bc.lo32 INT_BOX; bv_decide
    · rw [show genIntArith 14 = OR A3 A0 A1 from rfl]
      refine (ScrSegV.instr cA3 (by decide) (fun σ => by rw [OR_eq hA3 hA0 hA1]; exact put_spec _ σ)
        (fun x => x A0 ||| x A1) (fun hs hc => wp_OR (E := ⊤) hA3 hA0 hA1 hs hc)).mono ?_
      intro _ y z h w hw
      simp only [Sep.Bc.bitOp, Option.some.injEq, reduceIte, Nat.reduceEqDiff] at hw
      subst hw; rw [h]; unfold boxV Sep.Bc.mkInt Sep.Bc.lo32 INT_BOX; bv_decide
    · rw [show genIntArith 15 = XOR A3 A0 A1 from rfl]
      refine (ScrSegV.instr cA3 (by decide) (fun σ => by rw [XOR_eq hA3 hA0 hA1]; exact put_spec _ σ)
        (fun x => x A0 ^^^ x A1) (fun hs hc => wp_XOR (E := ⊤) hA3 hA0 hA1 hs hc)).mono ?_
      intro _ y z h w hw
      simp only [Sep.Bc.bitOp, Option.some.injEq, reduceIte, Nat.reduceEqDiff] at hw
      subst hw; rw [h]; unfold boxV Sep.Bc.mkInt Sep.Bc.lo32 INT_BOX; bv_decide
    · rw [show genIntArith 16 = SLLW A3 A0 A1 from rfl]
      refine (ScrSegV.instr cA3 (by decide) (fun σ => by rw [SLLW_eq hA3 hA0 hA1]; exact put_spec _ σ)
        (fun x => ((x A0).extractLsb' 0 32 <<< (x A1).extractLsb' 0 5).signExtend 64)
        (fun hs hc => wp_SLLW (E := ⊤) hA3 hA0 hA1 hs hc)).mono ?_
      intro _ y z h w hw
      simp only [Sep.Bc.bitOp, Option.some.injEq, reduceIte, Nat.reduceEqDiff] at hw
      subst hw; rw [h]; unfold boxV Sep.Bc.mkInt Sep.Bc.lo32 INT_BOX; bv_decide
    · rw [show genIntArith 17 = SRAW A3 A0 A1 from rfl]
      refine (ScrSegV.instr cA3 (by decide) (fun σ => by rw [SRAW_eq hA3 hA0 hA1]; exact put_spec _ σ)
        (fun x => (((x A0).extractLsb' 0 32).sshiftRight ((x A1).extractLsb' 0 5).toNat).signExtend 64)
        (fun hs hc => wp_SRAW (E := ⊤) hA3 hA0 hA1 hs hc)).mono ?_
      intro _ y z h w hw
      simp only [Sep.Bc.bitOp, Option.some.injEq, reduceIte, Nat.reduceEqDiff] at hw
      subst hw; rw [h]; unfold boxV Sep.Bc.mkInt Sep.Bc.lo32 INT_BOX; bv_decide
  · exact (ScrSegV.ofScr (scr_genIntArith op)).mono fun _ _ _ _ w hw => absurd (Sep.Bc.bitOp_range hw) hb

/-- `A0` and `A1` hold sign-extended int32s (as `intG`'s guards leave them). -/
def SExt (y : Nat → BitVec 64) : Prop :=
  y A0 = ((y A0).extractLsb' 0 32).signExtend 64 ∧ y A1 = ((y A1).extractLsb' 0 32).signExtend 64

/-- The boxed result of RISC-V `div` (then `sext.w`) on sign-extended int32s is their exact
quotient. -/
theorem div_box {u w z : BitVec 64} (hu : u = (u.extractLsb' 0 32).signExtend 64)
    (hw : w = (w.extractLsb' 0 32).signExtend 64)
    (hd : (Sep.Bc.lo32 u).toInt % (Sep.Bc.lo32 w).toInt = 0) (h0 : (Sep.Bc.lo32 w).toInt ≠ 0)
    (hz : z = ((if w = 0 then -1 else u.sdiv w).extractLsb' 0 32).signExtend 64) :
    boxV z = Sep.Bc.mkInt (BitVec.ofInt 32 ((Sep.Bc.lo32 u).toInt / (Sep.Bc.lo32 w).toInt)) := by
  subst hz
  have hw0 : w ≠ 0 := by intro e; apply h0; rw [e]; rfl
  have e1 : (Sep.Bc.lo32 u).signExtend 64 = u := by unfold Sep.Bc.lo32; generalize u = a at hu; bv_decide
  have e2 : (Sep.Bc.lo32 w).signExtend 64 = w := by unfold Sep.Bc.lo32; generalize w = a at hw; bv_decide
  rw [Sep.Bc.ofInt_div _ _ hd, e1, e2, if_neg hw0]
  generalize u.sdiv w = q
  unfold boxV Sep.Bc.mkInt INT_BOX; bv_decide

theorem sext_lo {u w : BitVec 64} (hu : u = (u.extractLsb' 0 32).signExtend 64)
    (hw : w = (w.extractLsb' 0 32).signExtend 64) : ∃ a b : BitVec 32,
    u = a.signExtend 64 ∧ w = b.signExtend 64 ∧ Sep.Bc.lo32 u = a ∧ Sep.Bc.lo32 w = b :=
  ⟨_, _, hu, hw, by unfold Sep.Bc.lo32; bv_decide, by unfold Sep.Bc.lo32; bv_decide⟩

/-! The guards on the 64-bit results of sign-extended int32s leave int32 results only. -/
theorem add_i32 {u w : BitVec 64} (hu : u = (u.extractLsb' 0 32).signExtend 64)
    (hw : w = (w.extractLsb' 0 32).signExtend 64) (hc : u + w = ((u + w).extractLsb' 0 32).signExtend 64) :
    Sep.Bc.IsI32 ((Sep.Bc.lo32 u).toInt + (Sep.Bc.lo32 w).toInt) := by
  obtain ⟨a, b, rfl, rfl, ea, eb⟩ := sext_lo hu hw
  rw [ea, eb]; exact Sep.Bc.i32_add _ _ (by bv_decide)
theorem sub_i32 {u w : BitVec 64} (hu : u = (u.extractLsb' 0 32).signExtend 64)
    (hw : w = (w.extractLsb' 0 32).signExtend 64) (hc : u - w = ((u - w).extractLsb' 0 32).signExtend 64) :
    Sep.Bc.IsI32 ((Sep.Bc.lo32 u).toInt - (Sep.Bc.lo32 w).toInt) := by
  obtain ⟨a, b, rfl, rfl, ea, eb⟩ := sext_lo hu hw
  rw [ea, eb]; exact Sep.Bc.i32_sub _ _ (by bv_decide)
theorem mul_i32 {u w : BitVec 64} (hu : u = (u.extractLsb' 0 32).signExtend 64)
    (hw : w = (w.extractLsb' 0 32).signExtend 64) (hc : u * w = ((u * w).extractLsb' 0 32).signExtend 64) :
    Sep.Bc.IsI32 ((Sep.Bc.lo32 u).toInt * (Sep.Bc.lo32 w).toInt) := by
  obtain ⟨a, b, rfl, rfl, ea, eb⟩ := sext_lo hu hw
  rw [ea, eb]; exact Sep.Bc.i32_mul _ _ (by bv_decide)
theorem div_i32 {u w : BitVec 64} (hu : u = (u.extractLsb' 0 32).signExtend 64)
    (hw : w = (w.extractLsb' 0 32).signExtend 64) (h0 : (Sep.Bc.lo32 w).toInt ≠ 0)
    (hc : (if w = 0 then -1 else u.sdiv w) =
      ((if w = 0 then -1 else u.sdiv w).extractLsb' 0 32).signExtend 64) :
    Sep.Bc.IsI32 ((Sep.Bc.lo32 u).toInt / (Sep.Bc.lo32 w).toInt) := by
  have hw0 : w ≠ 0 := by intro e; apply h0; rw [e]; rfl
  rw [if_neg hw0] at hc
  obtain ⟨a, b, rfl, rfl, ea, eb⟩ := sext_lo hu hw
  rw [ea, eb]; exact Sep.Bc.i32_div _ _ (by bv_decide)

set_option maxHeartbeats 4000000 in
theorem scrV_genIntArith (op : Nat) : ScrSegV (fun _ y z => SExt y → ArithV op y z) (genIntArith op) := by
  by_cases ha : op = 8 ∨ op = 9 ∨ op = 10
  · have cA2 : ScrR A2 := by decide
    have cA3 : ScrR A3 := by decide
    have cT0 : ScrR T0 := by decide
    have hA0 : A0 < 32 := by decide
    have hA1 : A1 < 32 := by decide
    have hA2 : A2 < 32 := by decide
    have hA3 : A3 < 32 := by decide
    have hT0 : T0 < 32 := by decide
    have hZ : ZERO < 32 := by decide
    have bne : BrF3 BNE := by unfold BrF3; decide
    have blt : BrF3 BLT := by unfold BrF3; decide
    rcases ha with rfl | rfl | rfl
    · rw [show genIntArith 8 = (do SafeJIT.Jit.ADD A2 A0 A1; ADDW A3 A0 A1; deoptIf BNE A2 A3) from rfl]
      refine (ScrSegV.bind (ScrSegV.instrF cA2 (by decide)
          (fun σ => by rw [ADD_eq hA2 hA0 hA1]; exact put_spec _ σ) (fun x => x A0 + x A1)
          (fun hs hc => wp_ADD (E := ⊤) hA2 hA0 hA1 hs hc))
        (ScrSegV.bind (ScrSegV.instrF cA3 (by decide)
            (fun σ => by rw [ADDW_eq hA3 hA0 hA1]; exact put_spec _ σ)
            (fun x => ((x A0).extractLsb' 0 32 + (x A1).extractLsb' 0 32).signExtend 64)
            (fun hs hc => wp_ADDW (E := ⊤) hA3 hA0 hA1 hs hc))
          (ScrSegV.deoptIfC bne hA2 hA3)
          (R := fun _ y z => z A3 = ((y A0).extractLsb' 0 32 + (y A1).extractLsb' 0 32).signExtend 64 ∧
            y A2 = z A3)
          (fun _ _ _ _ _ h1 h2 => by
            obtain ⟨rfl, hb, -⟩ := h2
            exact ⟨h1.1, by rw [h1.2 A2 (by decide)] at hb; simpa [brCond, BNE] using hb⟩))
        (R := fun _ x z => z A3 = ((x A0).extractLsb' 0 32 + (x A1).extractLsb' 0 32).signExtend 64 ∧
          x A0 + x A1 = z A3)
        (fun _ _ _ _ _ h1 h2 => ⟨by rw [h2.1, h1.2 A0 (by decide), h1.2 A1 (by decide)], by rw [← h1.1, h2.2]⟩)).mono ?_
      intro _ y z ⟨h, hc⟩ ⟨hs0, hs1⟩
      refine ⟨fun w hw => absurd (Sep.Bc.bitOp_range hw).1 (by decide), fun v hv => ?_⟩
      rw [Sep.Bc.arith_8 hv]
      refine ⟨add_i32 hs0 hs1 (by rw [hc, h]; bv_decide), ?_⟩
      rw [Sep.Bc.ofInt_add, h]; unfold boxV Sep.Bc.mkInt Sep.Bc.lo32 INT_BOX; bv_decide
    · rw [show genIntArith 9 = (do SafeJIT.Jit.SUB A2 A0 A1; SUBW A3 A0 A1; deoptIf BNE A2 A3) from rfl]
      refine (ScrSegV.bind (ScrSegV.instrF cA2 (by decide)
          (fun σ => by rw [SUB_eq hA2 hA0 hA1]; exact put_spec _ σ) (fun x => x A0 - x A1)
          (fun hs hc => wp_SUB (E := ⊤) hA2 hA0 hA1 hs hc))
        (ScrSegV.bind (ScrSegV.instrF cA3 (by decide)
            (fun σ => by rw [SUBW_eq hA3 hA0 hA1]; exact put_spec _ σ)
            (fun x => ((x A0).extractLsb' 0 32 - (x A1).extractLsb' 0 32).signExtend 64)
            (fun hs hc => wp_SUBW (E := ⊤) hA3 hA0 hA1 hs hc))
          (ScrSegV.deoptIfC bne hA2 hA3)
          (R := fun _ y z => z A3 = ((y A0).extractLsb' 0 32 - (y A1).extractLsb' 0 32).signExtend 64 ∧
            y A2 = z A3)
          (fun _ _ _ _ _ h1 h2 => by
            obtain ⟨rfl, hb, -⟩ := h2
            exact ⟨h1.1, by rw [h1.2 A2 (by decide)] at hb; simpa [brCond, BNE] using hb⟩))
        (R := fun _ x z => z A3 = ((x A0).extractLsb' 0 32 - (x A1).extractLsb' 0 32).signExtend 64 ∧
          x A0 - x A1 = z A3)
        (fun _ _ _ _ _ h1 h2 => ⟨by rw [h2.1, h1.2 A0 (by decide), h1.2 A1 (by decide)], by rw [← h1.1, h2.2]⟩)).mono ?_
      intro _ y z ⟨h, hc⟩ ⟨hs0, hs1⟩
      refine ⟨fun w hw => absurd (Sep.Bc.bitOp_range hw).1 (by decide), fun v hv => ?_⟩
      rw [Sep.Bc.arith_9 hv]
      refine ⟨sub_i32 hs0 hs1 (by rw [hc, h]; bv_decide), ?_⟩
      rw [Sep.Bc.ofInt_sub, h]; unfold boxV Sep.Bc.mkInt Sep.Bc.lo32 INT_BOX; bv_decide
    · rw [show genIntArith 10 = (do
          SafeJIT.Jit.MUL A2 A0 A1
          SEXT_W A3 A2
          deoptIf BNE A2 A3
          let nonzero ← branchFwd BNE A3 ZERO
          OR T0 A0 A1
          deoptIf BLT T0 ZERO
          patchHere nonzero) from rfl]
      have tl := ScrSegV.fwd (r := T0) bne hA3 hZ (ScrSegV.bind (ScrSegV.instrF cT0 (by decide)
          (fun σ => by rw [OR_eq hT0 hA0 hA1]; exact put_spec _ σ) (fun x => x A0 ||| x A1)
          (fun hs hc => wp_OR (E := ⊤) hT0 hA0 hA1 hs hc))
        (ScrSegV.deoptIf blt hT0 hZ)
        (R := fun _ x z => ∀ j, j ≠ T0 → z j = x j)
        (fun _ _ _ _ _ h1 h2 j hj => by rw [h2]; exact h1.2 j hj))
      simp only [bind_assoc] at tl
      refine (ScrSegV.bind (ScrSegV.instrF cA2 (by decide)
          (fun σ => by rw [MUL_eq hA2 hA0 hA1]; exact put_spec _ σ) (fun x => x A0 * x A1)
          (fun hs hc => wp_MUL (E := ⊤) hA2 hA0 hA1 hs hc))
        (ScrSegV.bind (ScrSegV.instrF cA3 (by decide)
            (fun σ => by rw [SEXT_W_eq hA3 hA2]; exact put_spec _ σ)
            (fun x => ((x A2).extractLsb' 0 32).signExtend 64)
            (fun hs hc => wp_SEXT_W (E := ⊤) hA3 hA2 hs hc))
          (ScrSegV.bind (ScrSegV.deoptIfC bne hA2 hA3) tl
            (R := fun _ y z => (∀ j, j ≠ T0 → z j = y j) ∧ y A2 = y A3)
            (fun _ _ _ _ _ h1 h2 => by
              obtain ⟨rfl, hb, -⟩ := h1
              exact ⟨fun j hj => h2 j hj, by simpa [brCond, BNE] using hb⟩))
          (R := fun _ y z => z A3 = ((y A2).extractLsb' 0 32).signExtend 64 ∧ y A2 = z A3)
          (fun _ _ _ _ _ h1 h2 => ⟨by rw [h2.1 A3 (by decide)]; exact h1.1,
            by rw [h2.1 A3 (by decide), ← h2.2, h1.2 A2 (by decide)]⟩))
        (R := fun _ x z => z A3 = ((x A0 * x A1).extractLsb' 0 32).signExtend 64 ∧ x A0 * x A1 = z A3)
        (fun _ _ _ _ _ h1 h2 => ⟨by rw [h2.1, h1.1], by rw [← h1.1, h2.2]⟩)).mono ?_
      intro _ y z ⟨h, hc⟩ ⟨hs0, hs1⟩
      refine ⟨fun w hw => absurd (Sep.Bc.bitOp_range hw).1 (by decide), fun v hv => ?_⟩
      rw [Sep.Bc.arith_10 hv]
      refine ⟨mul_i32 hs0 hs1 (by rw [hc, h]; bv_decide), ?_⟩
      rw [Sep.Bc.ofInt_mul, h]; unfold boxV Sep.Bc.mkInt Sep.Bc.lo32 INT_BOX; bv_decide
  by_cases h11 : op = 11
  · subst h11
    have cA2 : ScrR A2 := by decide
    have cA3 : ScrR A3 := by decide
    have hA0 : A0 < 32 := by decide
    have hA1 : A1 < 32 := by decide
    have hA2 : A2 < 32 := by decide
    have hA3 : A3 < 32 := by decide
    have hZ : ZERO < 32 := by decide
    have bne : BrF3 BNE := by unfold BrF3; decide
    have beq : BrF3 BEQ := by unfold BrF3; decide
    have blt : BrF3 BLT := by unfold BrF3; decide
    rw [show genIntArith 11 = (deoptIf BEQ A1 ZERO >>= fun _ => SafeJIT.Jit.REM A2 A0 A1 >>= fun _ =>
        deoptIf BNE A2 ZERO >>= fun _ =>
        (branchFwd BNE A0 ZERO >>= fun g => deoptIf BLT A1 ZERO >>= fun _ => patchHere g) >>= fun _ =>
        SafeJIT.Jit.DIV A2 A0 A1 >>= fun _ => SEXT_W A3 A2 >>= fun _ => deoptIf BNE A2 A3) by
      rw [bind_assoc]; rfl]
    have fw := ScrSegV.fwd (r := T0) bne hA0 hZ
      ((ScrSegV.deoptIf blt hA1 hZ).mono fun _ x x' h j _ => by rw [h])
    have t3 := ScrSegV.bind (ScrSegV.instrF cA2 (by decide)
        (fun σ => by rw [DIV_eq hA2 hA0 hA1]; exact put_spec _ σ)
        (fun x => if x A1 = 0 then -1 else (x A0).sdiv (x A1))
        (fun hs hc => wp_DIV (E := ⊤) hA2 hA0 hA1 hs hc))
      (ScrSegV.bind (ScrSegV.instrF cA3 (by decide)
          (fun σ => by rw [SEXT_W_eq hA3 hA2]; exact put_spec _ σ)
          (fun x => ((x A2).extractLsb' 0 32).signExtend 64)
          (fun hs hc => wp_SEXT_W (E := ⊤) hA3 hA2 hs hc))
        (ScrSegV.deoptIfC bne hA2 hA3)
        (R := fun _ y z => z A3 = ((y A2).extractLsb' 0 32).signExtend 64 ∧ y A2 = z A3)
        (fun _ _ _ _ _ h1 h2 => by
          obtain ⟨rfl, hb, -⟩ := h2
          exact ⟨h1.1, by rw [h1.2 A2 (by decide)] at hb; simpa [brCond, BNE] using hb⟩))
      (R := fun _ x z => z A3 = ((if x A1 = 0 then -1 else (x A0).sdiv (x A1)).extractLsb' 0 32).signExtend 64 ∧ (if x A1 = 0 then -1 else (x A0).sdiv (x A1)) = z A3)
      (fun _ _ _ _ _ h1 h2 => ⟨by rw [h2.1, h1.1], by rw [← h1.1, h2.2]⟩)
    have t2 := ScrSegV.bind fw t3
      (R := fun _ x z => z A3 = ((if x A1 = 0 then -1 else (x A0).sdiv (x A1)).extractLsb' 0 32).signExtend 64 ∧ (if x A1 = 0 then -1 else (x A0).sdiv (x A1)) = z A3)
      (fun _ _ _ _ _ h1 h2 => by rw [← h1 A0 (by decide), ← h1 A1 (by decide)]; exact h2)
    have t1 := ScrSegV.bind (ScrSegV.deoptIf bne hA2 hZ) t2
      (R := fun _ x z => z A3 = ((if x A1 = 0 then -1 else (x A0).sdiv (x A1)).extractLsb' 0 32).signExtend 64 ∧ (if x A1 = 0 then -1 else (x A0).sdiv (x A1)) = z A3)
      (fun _ _ _ _ _ h1 h2 => by subst h1; exact h2)
    have t0 := ScrSegV.bind (ScrSegV.instrF cA2 (by decide)
        (fun σ => by rw [REM_eq hA2 hA0 hA1]; exact put_spec _ σ) (fun x => (x A0).srem (x A1))
        (fun hs hc => wp_REM (E := ⊤) hA2 hA0 hA1 hs hc)) t1
      (R := fun _ x z => z A3 = ((if x A1 = 0 then -1 else (x A0).sdiv (x A1)).extractLsb' 0 32).signExtend 64 ∧ (if x A1 = 0 then -1 else (x A0).sdiv (x A1)) = z A3)
      (fun _ _ _ _ _ h1 h2 => by rw [← h1.2 A0 (by decide), ← h1.2 A1 (by decide)]; exact h2)
    refine (ScrSegV.bind (ScrSegV.deoptIf beq hA1 hZ) t0
      (R := fun _ x z => z A3 = ((if x A1 = 0 then -1 else (x A0).sdiv (x A1)).extractLsb' 0 32).signExtend 64 ∧ (if x A1 = 0 then -1 else (x A0).sdiv (x A1)) = z A3)
      (fun _ _ _ _ _ h1 h2 => by subst h1; exact h2)).mono ?_
    intro _ y z ⟨h, hc⟩ ⟨hs0, hs1⟩
    refine ⟨fun w hw => absurd (Sep.Bc.bitOp_range hw).1 (by decide), fun v hv => ?_⟩
    obtain ⟨⟨hy0, hd, -⟩, rfl⟩ := Sep.Bc.arith_11 hv
    exact ⟨div_i32 hs0 hs1 hy0 (by
      rw [hc, h]; generalize (if y A1 = 0 then -1 else (y A0).sdiv (y A1)) = q; bv_decide),
      div_box hs0 hs1 hd hy0 h⟩
  by_cases h18 : op = 18
  · subst h18
    have cA3 : ScrR A3 := by decide
    have hA0 : A0 < 32 := by decide
    have hA1 : A1 < 32 := by decide
    have hA3 : A3 < 32 := by decide
    have hZ : ZERO < 32 := by decide
    have blt : BrF3 BLT := by unfold BrF3; decide
    rw [show genIntArith 18 = (SRLW A3 A0 A1 >>= fun _ => deoptIf BLT A3 ZERO) from rfl]
    refine (ScrSegV.bind (ScrSegV.instrF cA3 (by decide)
        (fun σ => by rw [SRLW_eq hA3 hA0 hA1]; exact put_spec _ σ)
        (fun x => ((x A0).extractLsb' 0 32 >>> (x A1).extractLsb' 0 5).signExtend 64)
        (fun hs hc => wp_SRLW (E := ⊤) hA3 hA0 hA1 hs hc))
      (ScrSegV.deoptIfC blt hA3 hZ)
      (R := fun _ x z => z A3 = ((x A0).extractLsb' 0 32 >>> (x A1).extractLsb' 0 5).signExtend 64 ∧
        (z A3).slt 0 = false)
      (fun _ _ _ _ _ h1 h2 => by
        obtain ⟨rfl, hb, h0⟩ := h2
        exact ⟨h1.1, by simpa [brCond, BLT, ZERO, h0] using hb⟩)).mono ?_
    intro _ y z ⟨h, hc⟩ _
    refine ⟨fun w hw => absurd (Sep.Bc.bitOp_range hw).2 (by decide), fun v hv => ?_⟩
    rw [Sep.Bc.arith_18 hv]
    simp only [BitVec.ofInt_toInt, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine ⟨Sep.Bc.i32_nat _ (by rw [h] at hc; unfold Sep.Bc.lo32; bv_decide), ?_⟩
    rw [h]; unfold boxV Sep.Bc.mkInt Sep.Bc.lo32 INT_BOX; bv_decide
  · exact (scrV_genIntArithB op).mono fun _ _ _ h _ =>
      ⟨h, fun v hv => absurd (Sep.Bc.arith_range hv) (by omega)⟩

theorem guardInt_stype_succ {k : Nat} {i : JIn} {s : JS} :
    (exec (guardInt A0 (k : Int)) i s).2.stype.getD (k + 1) 0 = s.stype.getD (k + 1) 0 := by
  by_cases hb : s.stype.getD k 0 = AT_INT
  · rw [(guardInt_types_triv (r := A0) (i := i) hb).1]
  · rw [(guardInt_types (r := A0) (i := i) hb).1]
    simp [List.getD_eq_getElem?_getD]

/-- `intG` with the values of the bitwise operators. -/
theorem scrV_intG (op k : Nat) :
    ScrSegV (fun s x x' => GIntOk A0 (k : Int) s x ∧ GIntOk A1 ((k : Int) + 1) s x ∧
      ArithV op x x') (intG op k) := by
  unfold intG
  refine ScrSegV.bind (scrV_guardInt (r := A0) (k := (k : Int)) (by decide) (by decide) (by decide))
    (ScrSegV.bind (scrV_guardInt (r := A1) (k := (k : Int) + 1) (by decide) (by decide) (by decide))
      (scrV_genIntArith op)
      (R := fun s y z => GIntOk A1 ((k : Int) + 1) s y ∧
        (y A0 = ((y A0).extractLsb' 0 32).signExtend 64 → ArithV op y z))
      ?_) ?_
  · intro i s y y' z ⟨hg, h1, h2⟩ hQ'
    refine ⟨hg, fun hy0 => ?_⟩
    have hQ := hQ' ⟨by rw [h2 A0 (by decide) (by decide)]; exact hy0,
      by rw [h1]; generalize y A1 = a; bv_decide⟩
    have e0 : Sep.Bc.lo32 (y' A0) = Sep.Bc.lo32 (y A0) := by rw [h2 A0 (by decide) (by decide)]
    have e1 : Sep.Bc.lo32 (y' A1) = Sep.Bc.lo32 (y A1) := by rw [h1, lo32_sext]
    exact ⟨fun w hw => hQ.1 w (by rw [e0, e1]; exact hw), fun v hv => hQ.2 v (by rw [e0, e1]; exact hv)⟩
  · intro i s x y z ⟨hg, h1, h2⟩ ⟨hg2, hQ'⟩
    have hQ := hQ' (by rw [h1]; generalize x A0 = a; bv_decide)
    have e0 : Sep.Bc.lo32 (y A0) = Sep.Bc.lo32 (x A0) := by rw [h1, lo32_sext]
    have e1 : Sep.Bc.lo32 (y A1) = Sep.Bc.lo32 (x A1) := by rw [h2 A1 (by decide) (by decide)]
    refine ⟨hg, ?_, fun w hw => hQ.1 w (by rw [e0, e1]; exact hw), fun v hv => hQ.2 v (by rw [e0, e1]; exact hv)⟩
    · unfold GIntOk at hg2 ⊢
      rw [h2 A1 (by decide) (by decide), show ((k : Int) + 1).toNat = k + 1 by omega,
        guardInt_stype_succ] at hg2
      rw [show ((k : Int) + 1).toNat = k + 1 by omega]
      exact hg2

/-- `g2` with the values of the guarded operands. -/
theorem scrV_g2 (k : Nat) :
    ScrSegV (fun s x x' => (GIntOk A0 (k : Int) s x ∧ GIntOk A1 ((k : Int) + 1) s x) ∧
      x' A0 = (Sep.Bc.lo32 (x A0)).signExtend 64 ∧ x' A1 = (Sep.Bc.lo32 (x A1)).signExtend 64) (g2 k) := by
  unfold g2
  refine ScrSegV.bind (scrV_guardInt (r := A0) (k := (k : Int)) (by decide) (by decide) (by decide))
    (scrV_guardInt (r := A1) (k := (k : Int) + 1) (by decide) (by decide) (by decide)) ?_
  intro i s x y z ⟨hg, h1, h2⟩ ⟨hg2, h1', h2'⟩
  have e : ∀ v : BitVec 64, v.extractLsb' 0 32 = Sep.Bc.lo32 v := fun v => by unfold Sep.Bc.lo32; bv_decide
  refine ⟨⟨hg, ?_⟩, ?_, ?_⟩
  · unfold GIntOk at hg2 ⊢
    rw [h2 A1 (by decide) (by decide), show ((k : Int) + 1).toNat = k + 1 by omega,
      guardInt_stype_succ] at hg2
    rw [show ((k : Int) + 1).toNat = k + 1 by omega]
    exact hg2
  · rw [h2' A0 (by decide) (by decide), h1, e]
  · rw [h1', h2 A1 (by decide) (by decide), e]

open Std.Do in
theorem intG_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ intG op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  (scr_intG op k).1 σ

end

section
variable [G : EngineGS]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]

spec_holds wp_boxWr := by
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
end

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_guardInt.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]

open Std.Do in
/-- `cmpB` leaves the branch condition `f3` of `a` and `b` (as `0` or `1`) in `r`. -/
theorem wp_cmpB {r f3 a b : Nat} (hr : r < 32) (h0 : r ≠ 0) (ha : a < 32) (hb : b < 32)
    (hf3 : f3 = BLT ∨ f3 = BGE ∨ f3 = BEQ ∨ f3 = BNE) {i : JIn} {q : Nat}
    {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP} (hz : x 0 = 0) (hs : StW s)
    (hc : CF i q s (exec (cmpB r f3 a b) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      (∀ v : BitVec 64, Iris.BI.BIBase.pure (v = if brCond f3 (x a) (x b) then 1#64 else 0#64) -∗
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
    iapply K $$ %_ %(by (try dsimp only); subst_vars; simp only [brCond, BLT, BGE, BEQ, BNE]; (repeat' split) <;> first | rfl | (exfalso; simp_all; done) | simp_all | bv_decide)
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
    iapply K $$ %_ %(by (try dsimp only); subst_vars; simp only [brCond, BLT, BGE, BEQ, BNE]; (repeat' split) <;> first | rfl | (exfalso; simp_all; done) | simp_all | bv_decide)
  rw [if_neg h2] at hc ⊢
  have h4 : f3 = BEQ ∨ f3 = BNE := by rcases hf3 with e|e|e|e <;> simp_all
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
    iapply K $$ %_ %(by (try dsimp only); subst_vars; simp only [brCond, BLT, BGE, BEQ, BNE]; (repeat' split) <;> first | rfl | (exfalso; simp_all; done) | simp_all | bv_decide)
  · rw [if_neg h3] at c1 ⊢
    have h5 : f3 = BNE := h4.resolve_left h3
    have hz' : ∀ v, updX x r v ZERO = 0 := fun v => by
      simp only [updX, ZERO]; rw [if_neg (fun h => h0 h.1.symm)]; exact hz
    iintro #Hc K
    iapply (wp_XOR (E := ⊤) hr ha hb hs c0) $$ Hc
    iintro !>
    iapply (wp_SLTU (E := ⊤) hr (show ZERO < 32 by decide) hr s1 c1) $$ Hc
    iintro !>
    rw [updX_updX_same]
    iapply K $$ %_ %(by (try dsimp only); subst_vars; (try simp only [hz'] at *); simp only [brCond, BLT, BGE, BEQ, BNE]; (repeat' split) <;> first | rfl | (exfalso; simp_all; done) | simp_all | bv_decide)

section
variable [HG : HeapGS]

end

section
variable [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

spec_holds wp_ld2 := by
  iintro #Hj R K
  obtain ⟨c2, c3⟩ := Seg.append.1 hC
  have e1 : ((st.length : Int) + 1) = ((st.length + 1 : Nat) : Int) := by push_cast; rfl
  rw [e1] at c3 ⊢
  have ga : ∀ h, (st ++ [a, b])[st.length]'h = a := by simp
  have gb : ∀ h, (st ++ [a, b])[st.length + 1]'h = b := by simp
  iapply (wp_fetch (s := s) (st := st ++ [a, b]) (k := st.length) (show A0 < 32 by decide) (by decide) (by decide)
    c2 hr hls (by simp) (by omega) (.inr hv)) $$ Hj R
  simp only [ga]
  iintro !> %x1 %⟨h1, h2⟩ R #Ha
  have hr1 : RegsOk ε x1 ls := hr.fetch (by decide) h2
  ihave R := jResP_agree (y := x1) (fun k _ _ => h2 _ (preg_nA0 k) (preg_nT6 k)) $$ R
  iapply (wp_fetch (s := s) (st := st ++ [a, b]) (k := st.length + 1) (show A1 < 32 by decide) (by decide)
    (by decide) c3 hr1 hls (by simp) (by omega) (.inr hv)) $$ Hj R
  simp only [gb]
  iintro !> %x2 %⟨h3, h4⟩ R #Hb
  have nA1 : ∀ k, preg k ≠ A1 := fun k h => absurd (h ▸ preg_mem k) (by decide)
  ihave R := jResP_agree (y := x2) (fun k _ _ => h4 _ (nA1 k) (preg_nT6 k)) $$ R
  have hp : ∀ j ∈ pool, x2 j = x j := fun j hj => by
    rw [h4 j (fun e => absurd (e ▸ hj) (by decide)) (fun e => absurd (e ▸ hj) (by decide)),
      h2 j (fun e => absurd (e ▸ hj) (by decide)) (fun e => absurd (e ▸ hj) (by decide))]
  iapply K $$ %x2 %⟨⟨hr1.fetch (by decide) h4, hp⟩, by rw [h4 _ (by decide) (by decide), h1], h3⟩ R Ha Hb


/-- The `S_INT` arithmetic path after loading the operands. -/
theorem wp_intA {op : Nat} {a b : BitVec 64} (hr : RegsOk ε x ls) (hva : x A0 = a) (hvb : x A1 = b) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hV : VOk ε.i s (st.length + 2)) {p : JS} (hpk : p.pkind = s.pkind) (hpa : p.parg = s.parg) (hpp : p.pb = s.pb)
    (hc : CF ε.i q s (exec (intA op st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (intA op st.length) ε.i s).2 p ls (st ++ [a, b]) -∗
      KFP ε Φ (exec (intA op st.length) ε.i s).2 (st.length + 1)
        (RRes ls st (IntQ op a b)) -∗
      tyOk s ls (st ++ [a, b]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  rw [show ∀ X st', KDP ε Φ q X p ls st' = KDP ε Φ q X s ls st' from fun _ _ => by unfold KDP; rw [hpk, hpa, hpp]]
  unfold intA at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  generalize hk : ((st.length : Nat) : Int) = k at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (intG_spec op st.length) (intT_spec k) hs hc
  subst hk
  have s1 := (ext_exec (intG_spec op st.length) ε.i hs).sw
  ihave %hsrc := tyOk_src $$ Ht
  have ir := fun hP => (intRef_intG op ε.i s hsrc hP hva hvb).prefix
  obtain ⟨p1, p2, p3, p4⟩ := pk_intG op st.length ε.i s
  have W := (scrV_intG op st.length).2 (Φ := Φ) (f := f) hs c0 hr
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (intG op st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 ir W p1 p2 p3 p4
  rw [hs2]
  have hv2 : s2.virt = true := p4.trans hV.virt
  rw [exec_boxInt (show A3 < 32 by decide)] at c1 ⊢
  rw [exec_storeStack (show A3 < 32 by decide) _ (by unfold SmallS; omega)] at c1 ⊢
  simp only [ssW, hv2, if_true, true_and, Int.toNat_natCast, ite_min, p1, p2, p3] at c1 ⊢
  have hC := CF.app' s1 (ws := boxWr A3 ++ [wMV (preg st.length) A3]) (by simp) (by rfl) (by rfl) c1
  obtain ⟨cb, cs⟩ := Seg.append.1 hC
  rw [show (boxWr A3).length = 3 from rfl] at cs
  iapply W $$ Hc
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩
    unfold KDP
    iapply D $$ %(by simpa using hg) %x' %f' %⟨hr'.1, hf.trans hf'⟩
    iapply (jResP_agree (fun k _ _ => hr'.2 _ (preg_mem k))) $$ R
  · iintro %x' %f' %⟨hr', hf', hP1, hP2, hVal⟩
    replace hf := hf.trans hf'
    replace ir := ir ⟨hP1, hP2⟩
    ihave %hta := tyOk_isInt (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length) (v := a) (by simp) $$ Ht
    ihave %htb := tyOk_isInt (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length + 1) (v := b) (by simp) $$ Ht
    have hIa : Sep.Bc.IsInt a := by
      rcases hP1 with h | h
      · exact hta (by simpa using h)
      · rwa [hva] at h
    have hIb : Sep.Bc.IsInt b := by
      rcases hP2 with h | h
      · exact htb (by simpa using h)
      · rwa [hvb] at h
    iapply (wp_boxWr (show A3 < 32 by decide) (by decide) (by decide) cb) $$ Hc
    iintro !>
    generalize hx1 : updX x' A3 (((x' A3 <<< 32) >>> 32) ||| x' S2) = x1
    have hv : IsNum (x1 A3) := by
      rw [← hx1, show x' S2 = INT_BOX from hr'.1.2.2.2.1]; simp only [updX, A3]; simp; exact boxInt_isNum _
    have hr1 : RegsOk ε x1 ls := hx1 ▸ hr'.1.upd (show A3 ∈ callerSaved by decide) _
    rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
    ihave R := jResP_pop $$ R
    ihave R := jResP_pop $$ R
    ihave R := jResP_agree (y := x1)
      (fun k _ _ => by rw [← hx1, updX_ne _ _ _ _ (nA3 k)]; exact hr'.2 _ (preg_mem k)) $$ R
    iapply (wp_pushV (pk := s.pkind) (pa := s.parg) (pb := s.pb) (st := st) (rs := A3) (show A3 < 32 by decide) cs (by have := hV.pb; simp only [NPOOL]; omega)
      (by have := hV.pk; omega) (by have := hV.pa; omega)) $$ Hj R []
    · imodintro; iapply (isNum_valOk hv)
    iintro !> R
    unfold KFP
    simp only [List.length_append, boxWr, List.length_cons, List.length_nil]
    iapply K $$ %_ %f' %ls %(st ++ [_]) %⟨hr1.upd (preg_cs _) _, hf, hls, by simp, rfl, _,
      ⟨fun _ _ w hw => by
        rw [← hx1, updX_same _ _ _ (by decide), show x' S2 = INT_BOX from hr'.1.2.2.2.1]
        rw [← hva, ← hvb] at hw; exact hVal.1 w hw,
       fun _ _ hm hn v hv => by
        rw [hm.int hIa, hn.int hIb] at hv
        rw [← hx1, updX_same _ _ _ (by decide), show x' S2 = INT_BOX from hr'.1.2.2.2.1]
        rw [← hva, ← hvb] at hv; exact hVal.2 v hv⟩, rfl⟩ [] R HV
    iapply (tyOk_pushT (s := s2) (t := AT_INT) (by simp) (by simp) (by simp))
    isplit
    · iapply (tyOk_int ir)
      iapply tyOk_pop
      iapply tyOk_pop $$ Ht
    · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)) (fun _ => by
        rw [← hx1, show x' S2 = INT_BOX from hr'.1.2.2.2.1]; simp only [updX, A3]; simp; exact boxInt_isInt _))

/-- The `S_INT` comparison path (no fused branch) after loading the operands. -/
theorem wp_cmpN {op : Nat} {a b : BitVec 64} (hr : RegsOk ε x ls) (hva : x A0 = a) (hvb : x A1 = b) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hV : VOk ε.i s (st.length + 2)) {p : JS} (hpk : p.pkind = s.pkind) (hpa : p.parg = s.parg) (hpp : p.pb = s.pb)
    (hc : CF ε.i q s (exec (cmpN op st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (cmpN op st.length) ε.i s).2 p ls (st ++ [a, b]) -∗
      KFP ε Φ (exec (cmpN op st.length) ε.i s).2 (st.length + 1)
        (RRes ls st (fun r => Bc.IsBool r ∧ Bc.CmpRes op a b r)) -∗
      tyOk s ls (st ++ [a, b]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  rw [show ∀ X st', KDP ε Φ q X p ls st' = KDP ε Φ q X s ls st' from fun _ _ => by unfold KDP; rw [hpk, hpa, hpp]]
  unfold cmpN at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  generalize hk : ((st.length : Nat) : Int) = k at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (g2_spec st.length) (cmpT_spec op k) hs hc
  have s1 := (ext_exec (g2_spec st.length) ε.i hs).sw
  ihave %hsrc := tyOk_src $$ Ht
  have ir := fun hP => (intRef_g2 ε.i s hsrc hP hva hvb).prefix
  obtain ⟨p1, p2, p3, p4⟩ := pk_g2 st.length ε.i s
  have W := (scrV_g2 st.length).2 (Φ := Φ) (f := f) hs c0 hr
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (g2 st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 ir W p1 p2 p3 p4
  rw [hs2]
  have hv2 : s2.virt = true := p4.trans hV.virt
  unfold cmpT at c1 ⊢
  obtain ⟨c2, c3⟩ := CF.bind (f := fun _ => boxBool A3 >>= fun _ => storeStack A3 k AT_BOOL)
    (@cmpB_spec A3 _ _ _ (by decide) (cmpX_lt op) (cmpY_lt op))
    (fun σ => @jm_bind_spec _ _ (boxBool A3) (storeStack A3 k AT_BOOL) (@boxBool_spec A3)
      (@storeStack_spec A3 k AT_BOOL) σ) s1 c1
  subst hk
  simp only [exec_bind] at c3 ⊢
  rw [exec_cmpB (show A3 < 32 by decide) (cmpX_lt op) (cmpY_lt op)] at c3 ⊢
  rw [exec_boxBool (show A3 < 32 by decide)] at c3 ⊢
  rw [exec_storeStack (show A3 < 32 by decide) _ (by unfold SmallS; omega)] at c3 ⊢
  simp only [ssW, hv2, if_true, true_and, Int.toNat_natCast, ite_min, p1, p2, p3] at c3 ⊢
  have s3 : StW { s2 with buf := s2.buf ++ cmpW A3 (compareCond op).1 (cmpX op) (cmpY op) } :=
    StW.app s1 (by simp) rfl rfl
  have hC := CF.app' s3 (ws := [(Instr.or (rg A3) (rg A3) (rg S3)).encode] ++ [wMV (preg st.length) A3])
    (by simp) (by rfl) (by rfl) c3
  obtain ⟨cb, cs⟩ := Seg.append.1 hC
  iapply W $$ Hc
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩
    unfold KDP
    iapply D $$ %(by simpa using hg) %x' %f' %⟨hr'.1, hf.trans hf'⟩
    iapply (jResP_agree (fun k _ _ => hr'.2 _ (preg_mem k))) $$ R
  · iintro %x' %f' %⟨hr', hf', hP, hA0, hA1⟩
    replace hf := hf.trans hf'
    replace ir := ir hP
    ihave %hta := tyOk_isInt (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length) (v := a) (by simp) $$ Ht
    ihave %htb := tyOk_isInt (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length + 1) (v := b) (by simp) $$ Ht
    have hII : Sep.Bc.IsInt a ∧ Sep.Bc.IsInt b := by
      refine ⟨?_, ?_⟩
      · rcases hP.1 with h | h
        · exact hta (by simpa using h)
        · rwa [hva] at h
      · rcases hP.2 with h | h
        · exact htb (by simpa using h)
        · rwa [hvb] at h
    rw [hva] at hA0; rw [hvb] at hA1
    iapply (wp_cmpB (show A3 < 32 by decide) (by decide) (cmpX_lt op) (cmpY_lt op) (compareCond_cases op) hr'.1.1 s1 c2) $$ Hc
    iintro %v %hvv
    have hcr := cmp_res hA0 hA1 hvv hII
    have hv : v = 0#64 ∨ v = 1#64 := by rw [hvv]; split <;> simp
    rw [exec_cmpB (show A3 < 32 by decide) (cmpX_lt op) (cmpY_lt op)]
    iapply (wp_seg (fun s => by rw [OR_eq (show A3 < 32 by decide) (show A3 < 32 by decide)
      (show S3 < 32 by decide), exec_put])
      (fun s hs hc => wp_OR (show A3 < 32 by decide) (show A3 < 32 by decide) (show S3 < 32 by decide) hs hc)
      cb (Nat.le_of_lt (Seg.lt cb))) $$ Hc
    iintro !>
    have e : updX (updX x' A3 v) A3 (updX x' A3 v A3 ||| updX x' A3 v S3) = updX x' A3 (v ||| V_FALSE) := by
      rw [updX_updX_same, show updX x' A3 v S3 = x' S3 by simp [updX, A3, S3],
        show x' S3 = V_FALSE from hr'.1.2.2.2.2.1]
      simp [updX, A3]
    rw [e]
    generalize hx1 : updX x' A3 (v ||| V_FALSE) = x1
    have hv' : x1 A3 = v ||| V_FALSE := by rw [← hx1]; simp [updX, A3]
    have hr1 : RegsOk ε x1 ls := hx1 ▸ hr'.1.upd (show A3 ∈ callerSaved by decide) _
    rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
    ihave R := jResP_pop $$ R
    ihave R := jResP_pop $$ R
    ihave R := jResP_agree (y := x1)
      (fun k _ _ => by rw [← hx1, updX_ne _ _ _ _ (nA3 k)]; exact hr'.2 _ (preg_mem k)) $$ R
    iapply (wp_pushV (pk := s.pkind) (pa := s.parg) (pb := s.pb) (st := st) (rs := A3) (show A3 < 32 by decide) cs (by have := hV.pb; simp only [NPOOL]; omega)
      (by have := hV.pk; omega) (by have := hV.pa; omega)) $$ Hj R []
    · imodintro; rw [hv']; iapply (special_valOk (boxBool_special hv))
    iintro !> R
    unfold KFP
    simp only [List.length_append, List.length_cons, List.length_nil]
    iapply K $$ %_ %f' %ls %(st ++ [_]) %⟨hr1.upd (preg_cs _) _, hf, hls, by simp, rfl, _,
      ⟨by rw [hv']; exact isBool_of (boxBool_tf hv), by rw [hv']; exact hcr⟩, rfl⟩ [] R HV
    iapply (tyOk_pushT (s := s2) (t := AT_BOOL) (by simp) (by simp) (by simp))
    isplit
    · iapply (tyOk_int ir)
      iapply tyOk_pop
      iapply tyOk_pop $$ Ht
    · rw [hv']
      iapply (tyV_triv (by decide) (fun _ => boxBool_tf hv))

spec_holds wp_BinIC := by
  rw [exec_BinN hb hfb hn] at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have e := exec_genBinopICN (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a, b]).length) (pc := pc)
    h1 hcp (by simp <;> omega) (by omega)
  simp only [e, List.append_assoc] at hc ⊢
  generalize hP : lsW ε.i.fc.nlocals s A0 st.length ++ lsW ε.i.fc.nlocals s A1 ((st.length : Int) + 1) = P at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ P } := StW.app hs (by simp) rfl rfl
  obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => @cmpN_spec op st.length σ) ε.i hs1) hc
  have hC := CF.app hs rfl c0
  subst hP
  iapply (wp_ld2 (a := a) (b := b) hr hV.virt hls (by omega) hC) $$ Hj R
  iintro !> %x' %⟨hr', hva, hvb⟩ R #Ha #Hb
  rw [← lsW_len2]
  iapply (wp_cmpN hr'.1 hva hvb hf hls hms hs1 ⟨hV.1, hV.2, hV.3, hV.4⟩ (p := s) rfl rfl rfl c1) $$ Hj D K [] R HV
  iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
  iexact Ht

/-- The `S_INT` comparison path fused with a conditional jump, after loading the operands. -/
theorem wp_cmpF {F op nop t : Nat} {a b : BitVec 64} (hF : BrF3 F)
    (hFe : F = if nop = Sep.Op.JMP_IF_TRUE then (compareCond op).1 ^^^ 1 else (compareCond op).1) (hr : RegsOk ε x ls) (hva : x A0 = a)
    (hvb : x A1 = b) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hd : ε.i.fc.depthAt t = st.length) (hs : StW s)
    (hpb : st.length ≤ s.pb) {p : JS} (hpk : p.pkind = s.pkind) (hpa : p.parg = s.parg) (hpp : p.pb = s.pb)
    {hd' : List Int} (hh : s.head = hd')
    (hc : CF ε.i q s (exec (cmpF st.length F op t) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (cmpF st.length F op t) ε.i s).2 p ls (st ++ [a, b]) -∗
      KF ε Φ (exec (cmpF st.length F op t) ε.i s).2 st.length (RCmp op a b (!decide (nop = Sep.Op.JMP_IF_TRUE)) ls st) -∗
      ▷ KJ ε Φ t hd' (RCmp op a b (decide (nop = Sep.Op.JMP_IF_TRUE)) ls st) -∗
      tyOk s ls (st ++ [a, b]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  rw [show ∀ X st', KDP ε Φ q X p ls st' = KDP ε Φ q X s ls st' from fun _ _ => by unfold KDP; rw [hpk, hpa, hpp]]
  unfold cmpF at hc ⊢
  iintro #Hj D K KJ #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨c0, c1⟩ := CF.bindK (g2_spec st.length) (jumpToPcUnless_spec F (cmpX op) (cmpY op) t) hs hc
  have s1 := (ext_exec (g2_spec st.length) ε.i hs).sw
  ihave %hsrc := tyOk_src $$ Ht
  have ir := fun hP => (intRef_g2 ε.i s hsrc hP hva hvb).prefix
  have W := (scrV_g2 st.length).2 (Φ := Φ) (f := f) hs c0 hr
  have hh2 : (exec (g2 st.length) ε.i s).2.head = hd' := by
    rw [← hh]; simp only [g2, exec_bind]
    rw [head_exec (fun hd => HK.guardInt_spec hd _ _), head_exec (fun hd => HK.guardInt_spec hd _ _)]
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (g2 st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 ir W hh2
  rw [hs2]
  iapply W $$ Hc
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩
    unfold KDP
    iapply D $$ %(by rw [(jtu_keeps _ _ _ _ _ _).1]; exact hg) %x' %f' %⟨hr'.1, hf.trans hf'⟩
    iapply (jResP_agree (fun k _ _ => hr'.2 _ (preg_mem k))) $$ R
  · iintro %x' %f' %⟨hr', hf', hP, hA0, hA1⟩
    replace hf := hf.trans hf'
    replace ir := ir hP
    ihave %hta := tyOk_isInt (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length) (v := a) (by simp) $$ Ht
    ihave %htb := tyOk_isInt (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length + 1) (v := b) (by simp) $$ Ht
    have hII : Sep.Bc.IsInt a ∧ Sep.Bc.IsInt b := by
      refine ⟨?_, ?_⟩
      · rcases hP.1 with h | h
        · exact hta (by simpa using h)
        · rwa [hva] at h
      · rcases hP.2 with h | h
        · exact htb (by simpa using h)
        · rwa [hvb] at h
    rw [hva] at hA0; rw [hvb] at hA1
    have hD := cmp_dir (nop := nop) hA0 hA1 hFe hII
    rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
    ihave R := jResP_pop $$ R
    ihave R := (jResP_pop (v := a)).trans (jResP_to hpb) $$ R
    iapply (wp_cjTail (cmpX_lt op) (cmpY_lt op) hF hr'.1 hf hls hd s1 hh2 c1
      (fun h => ⟨⟨rfl, by simp⟩, hD.1 h⟩) (fun h => ⟨⟨rfl, by simp⟩, hD.2 h⟩)) $$ Hj K KJ [] R HV
    iapply (tyOk_int ir)
    iapply tyOk_pop
    iapply tyOk_pop $$ Ht

spec_holds wp_BinIF := by
  have hcp : isCompare op = true := hu.1
  rw [exec_BinF hb hfb hu] at hc ⊢
  rw [KF_pcMap, KDP_pcMap]
  replace hc : CF ε.i q s (exec (genBinop pc op (st ++ [a, b]).length
    (some (ε.i.fc.byte (pc + 1), ε.i.fc.u16 (pc + 2)))) ε.i s).2 := hc
  iintro #Hj D K KJ #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have e := exec_genBinopICF (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a, b]).length) (pc := pc)
    (nop := ε.i.fc.byte (pc + 1)) (t := ε.i.fc.u16 (pc + 2)) h1 hcp (by simp <;> omega) (by omega)
  simp only [e, List.append_assoc] at hc ⊢
  generalize hP : lsW ε.i.fc.nlocals s A0 st.length ++ lsW ε.i.fc.nlocals s A1 ((st.length : Int) + 1) = P at hc ⊢
  generalize hF : (if ε.i.fc.byte (pc + 1) = Sep.Op.JMP_IF_TRUE then (compareCond op).1 ^^^ 1
    else (compareCond op).1) = F at hc ⊢
  have hF3 : BrF3 F := hF ▸ compareCond_brF3 op _
  have hs1 : StW { s with buf := s.buf ++ P } := StW.app hs (by simp) rfl rfl
  obtain ⟨c0, c1⟩ := CF.split (by simp)
    (ext_exec (fun σ => @cmpF_spec st.length F op (ε.i.fc.u16 (pc + 2)) σ) ε.i hs1) hc
  have hC := CF.app hs rfl c0
  subst hP
  iapply (wp_ld2 (a := a) (b := b) hr hV.virt hls (by omega) hC) $$ Hj R
  iintro !> %x' %⟨hr', hva, hvb⟩ R #Ha #Hb
  rw [← lsW_len2]
  iapply (wp_cmpF hF3 hF.symm hr'.1 hva hvb hf hls hd hs1 hpb (p := s) rfl rfl rfl rfl c1) $$ Hj D K KJ [] R HV
  iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
  iexact Ht

spec_holds wp_BinIA := by
  have hn : ¬ binFused ε.i pc op := fun h => by have := h.1; simp [hnc] at this
  rw [exec_BinN hb hfb hn] at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have e := exec_genBinopIA (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a, b]).length) (br := none)
    h1 hnc (by simp <;> omega) (by omega)
  simp only [e, List.append_assoc] at hc ⊢
  generalize hP : lsW ε.i.fc.nlocals s A0 st.length ++ lsW ε.i.fc.nlocals s A1 ((st.length : Int) + 1) = P at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ P } := StW.app hs (by simp) rfl rfl
  obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => @intA_spec op st.length σ) ε.i hs1) hc
  have hC := CF.app hs rfl c0
  subst hP
  iapply (wp_ld2 (a := a) (b := b) hr hV.virt hls (by omega) hC) $$ Hj R
  iintro !> %x' %⟨hr', hva, hvb⟩ R #Ha #Hb
  rw [← lsW_len2]
  iapply (wp_intA hr'.1 hva hvb hf hls hms hs1 ⟨hV.1, hV.2, hV.3, hV.4⟩ (p := s) rfl rfl rfl c1) $$ Hj D K [] R HV
  iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
  iexact Ht

end

end

end SafeJIT.Jit
