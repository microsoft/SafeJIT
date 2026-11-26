import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.IntOps

/-! The interface of `SafeJIT.Jit.DblOps`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# JIT code for binary operators with the `S_DOUBLE` strategy

Both operands are converted to doubles (`loadDouble`), combined with an FP instruction, and the result
is either stored as a canonicalized double, boxed as a boolean, or fused with a conditional jump.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem fkeep_updF {f : Nat → BitVec 64} {r : Nat} (h : r = FT0 ∨ r = FT1) (v : BitVec 64) :
    FKeep f (updF f r v) := by
  intro j hj
  have : j ≠ r := by rcases h with rfl | rfl <;> simp only [FT0, FT1] <;> omega
  simp [updF, this]
/-- The part of `loadDouble fr k` after loading the slot into `T1`, given the static type `t` of the slot. -/
def ldRest (fr t : Nat) : JM Unit :=
  if t = AT_INT then SEXT_W T1 T1 >>= fun _ => FCVT_D_W fr T1
  else if t = AT_DOUBLE then FMV_D_X fr T1
  else SRLI T0 T1 48 >>= fun _ => branchFwd BNE T0 S4 >>= fun g =>
    (SEXT_W T1 T1 >>= fun _ => FCVT_D_W fr T1) >>= fun _ => jumpFwd >>= fun j => patchHere g >>= fun _ =>
    (deoptIf BGEU T0 S4 >>= fun _ => FMV_D_X fr T1) >>= fun _ => patchHere j
theorem exec_loadDouble (fr k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 40) :
    exec (loadDouble fr (k : Int)) i s =
      exec (ldRest fr (s.stype.getD k 0)) i { s with buf := s.buf ++ lsW i.fc.nlocals s T1 k } := by
  simp only [loadDouble, exec_bind, exec_loadStack (show T1 < 32 by decide) i
    (show SmallS i (k : Int) by unfold SmallS; omega), stypeAt, exec_get, Int.toNat_natCast, exec_pure]
  generalize s.stype.getD k 0 = t
  simp only [ldRest]
  by_cases hA : t = AT_INT
  · simp only [if_pos hA, exec_bind]
  by_cases hB : t = AT_DOUBLE
  · simp only [if_neg hA, if_pos hB, exec_bind]
  · simp only [if_neg hA, if_neg hB, exec_bind]
theorem pk_ldRest (fr t : Nat) : PK (ldRest fr t) := by
  unfold ldRest SEXT_W ADDIW FCVT_D_W FMV_D_X SRLI; pk_tac
theorem pk_loadDouble (fr : Nat) (k : Int) : PK (loadDouble fr k) := by
  unfold loadDouble stypeAt SEXT_W ADDIW FCVT_D_W FMV_D_X SRLI; pk_tac
section
variable [G : EngineGS]

open Std.Do in
/-- A single instruction with an arbitrary effect on the registers that keeps `RegsOk`/`FKeep`. -/
theorem ScrSeg.gen {m : JM Unit}
    (hsp : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄)
    (F : (Nat → BitVec 64) → (Nat → BitVec 64) → (Nat → BitVec 64) × (Nat → BitVec 64))
    (hF : ∀ {ε : JEnv} {x f : Nat → BitVec 64} {ls : List (BitVec 64)}, RegsOk ε x ls → RegsK ε x (F x f).1 ls ∧ FKeep f (F x f).2)
    (hw : ∀ {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP},
      StW s → CF i q s (exec m i s).2 →
      ⊢ codeAt B (compile i).buf -∗
        ▷ WP (AExpr.run ⟨ipc B (exec m i s).2.buf.length, (F x f).1, (F x f).2⟩) {{ Φ }} -∗
        WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }}) : ScrSeg m := by
  refine ⟨hsp, ?_⟩
  intro ε Φ q s x f ls hs hc hr
  iintro #Hc K
  iapply (hw hs hc) $$ Hc
  iintro !>
  icases K with ⟨-, K⟩
  iapply K $$ %_ %_ %(hF (f := f) hr)
open Std.Do in
theorem scr_fr {m : JM Unit} {rd : Nat} (hrd : rd = FT0 ∨ rd = FT1)
    (hsp : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) (g : (Nat → BitVec 64) → BitVec 64)
    (hw : ∀ {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP},
      StW s → CF i q s (exec m i s).2 →
      ⊢ codeAt B (compile i).buf -∗
        ▷ WP (AExpr.run ⟨ipc B (exec m i s).2.buf.length, x, updF f rd (g f)⟩) {{ Φ }} -∗
        WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }}) : ScrSeg m :=
  ScrSeg.gen hsp (fun x f => (x, updF f rd (g f))) (fun hr => ⟨RegsK.refl hr, fkeep_updF hrd _⟩) hw
spec_theorem scr_FCVT_D_W {rd a : Nat} (hrd : rd = FT0 ∨ rd = FT1) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (FCVT_D_W rd a)

spec_theorem scr_FMV_X_D {rd a : Nat} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (FMV_X_D rd a)

spec_theorem scr_SRLI {rd a : Nat} {sh : Int} (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32)
    (h : 0 ≤ sh ∧ sh < 64) : ScrSeg (SRLI rd a sh)

end

section
variable [G : EngineGS]

theorem not_isInt_of_lt {v : BitVec 64} (h : v < INT_BOX) : ¬Sep.Bc.IsInt v := by
  unfold Sep.Bc.IsInt INT_BOX at *; bv_decide
theorem isNum_of_lt {v : BitVec 64} (h : v < INT_BOX) : IsNum v := Or.inl h

/-- `canonNan A3` leaves a double (below `INT_BOX`) in `A3`, and keeps a value already below it. -/
spec_theorem wp_canonNan {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    (hS2 : x S2 = INT_BOX) (hs : StW s) (hc : CF i q s (exec (canonNan A3) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ (∀ v, Iris.BI.BIBase.pure (v < INT_BOX ∧ (x A3 < INT_BOX → v = x A3)) -∗
        WP (AExpr.run ⟨ipc B (exec (canonNan A3) i s).2.buf.length, updX x A3 v, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }}

end

section
variable [G : EngineGS] [HG : HeapGS]

open Std.Do in
/-- Like `ScrSeg`, but the code may also read the (virtual) frame `ls ++ st`; it leaves the
pending stack alone. -/
def ScrF (ls st : List (BitVec 64)) (m : JM Unit) : Prop :=
  (∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) ∧ PK m ∧
  ∀ {ε : JEnv} {Φ : Byte → IP} {q : Nat} {s : JS} {x f : Nat → BitVec 64},
    ls.length = ε.i.fc.nlocals → st.length ≤ ε.i.fc.maxStack → s.virt = true →
    StW s → CF ε.i q s (exec m ε.i s).2 → RegsOk ε x ls →
    ⊢ jCtx ε Φ -∗ jResP ε Φ s.pkind s.parg s.pb x ls st -∗
      ((∀ x' f', Iris.BI.BIBase.pure (RegsK ε x x' ls ∧ FKeep f f' ∧ (exec m ε.i s).2.guards ≠ []) -∗
          jResP ε Φ s.pkind s.parg s.pb x' ls st -∗ WP (AExpr.run ⟨ipc ε.B q, x', f'⟩) {{ Φ }}) ∧
       (∀ x' f', Iris.BI.BIBase.pure (RegsK ε x x' ls ∧ FKeep f f') -∗
          jResP ε Φ s.pkind s.parg s.pb x' ls st -∗
          WP (AExpr.run ⟨ipc ε.B (exec m ε.i s).2.buf.length, x', f'⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}
theorem ScrSeg.toF {m : JM Unit} (h : ScrSeg m) (hp : PK m) (ls st : List (BitVec 64)) : ScrF ls st m := by
  refine ⟨h.1, hp, ?_⟩
  intro ε Φ q s x f _ _ _ hs hc hr
  iintro #Hj R K
  ihave #Hc := jCtx_code $$ Hj
  iapply (h.2 (Φ := Φ) (f := f) hs hc hr) $$ Hc
  isplit
  · iintro %x' %f' %h
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %h
    iapply (jResP_agree (fun k _ _ => h.1.2 _ (preg_mem k))) $$ R
  · iintro %x' %f' %h
    icases K with ⟨-, K⟩
    iapply K $$ %x' %f' %h
    iapply (jResP_agree (fun k _ _ => h.1.2 _ (preg_mem k))) $$ R
theorem ScrF.bind {ls st : List (BitVec 64)} {m1 m2 : JM Unit} (h1 : ScrF ls st m1) (h2 : ScrF ls st m2) :
    ScrF ls st (m1 >>= fun _ => m2) := by
  refine ⟨fun σ => Std.Do.Triple.bind m1 (fun _ => m2) (h1.1 σ) (fun _ => h2.1 σ),
    h1.2.1.bind fun _ => h2.2.1, ?_⟩
  intro ε Φ q s x f hl hm hv hs hc hr
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => m2) h1.1 h2.1 hs hc
  have hs1 := (ext_exec h1.1 ε.i hs).sw
  obtain ⟨p1, p2, p3, p4⟩ := h1.2.1 ε.i s
  simp only [exec_bind] at c1 ⊢
  iintro #Hj R K
  iapply (h1.2.2 hl hm hv hs c0 hr) $$ Hj R
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩ R
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %⟨hr', hf', Ext.guards_ne (ext_exec h2.1 ε.i hs1) hg⟩ R
  · iintro %x' %f' %⟨hr', hf'⟩ R
    rw [← p1, ← p2, ← p3]
    iapply (h2.2.2 (f := f') hl hm (p4.trans hv) hs1 c1 hr'.1) $$ Hj R
    isplit
    · iintro %x'' %f'' %⟨a, b, c⟩ R
      icases K with ⟨K, -⟩
      iapply K $$ %x'' %f'' %⟨hr'.trans a, fkeep_trans hf' b, c⟩ R
    · iintro %x'' %f'' %⟨a, b⟩ R
      icases K with ⟨-, K⟩
      iapply K $$ %x'' %f'' %⟨hr'.trans a, fkeep_trans hf' b⟩ R
/-- `loadDouble fr k` for an operand-stack slot `k`. -/
spec_theorem scrF_ldD {fr k : Nat} {ls st : List (BitVec 64)} (hfr : fr = FT0 ∨ fr = FT1) (hk : k < st.length) :
    ScrF ls st (loadDouble fr (k : Int))

end

/-! ## The arithmetic path -/

def isDArith (op : Nat) : Prop := op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV
/-- What is fixed about the result `r` of the `S_DOUBLE` arithmetic `op` on `a` and `b`: given the
floating-point facts, int32 operands with an int32 result of `+`, `-` or `*` give that number. -/
def DQ (op : Nat) (a b r : BitVec 64) : Prop :=
  Bc.FpExact → Bc.IsInt a → Bc.IsInt b → ∀ v, Bc.arith op (Bc.lo32 a).toInt (Bc.lo32 b).toInt = some v →
    Bc.Exact53 v → Bc.NumIs r v
def dblT (k : Nat) : JM Unit := canonNan A3 >>= fun _ => storeStack A3 (k : Int) AT_DOUBLE
theorem tyK_ldRest (fr t : Nat) : TyK (ldRest fr t) := by
  intro i s
  unfold ldRest
  repeat' split
  all_goals simp only [exec_bind, SEXT_W, ADDIW, FCVT_D_W, FMV_D_X, SRLI, exec_put, exec_branchFwd,
    exec_jumpFwd, exec_patchHere, exec_patchTo, deoptIf_stype, deoptIf_ssrc, deoptIf_ltype]
  all_goals simp
theorem tyK_loadDouble (fr k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 40) :
    (exec (loadDouble fr (k : Int)) i s).2.stype = s.stype ∧ (exec (loadDouble fr (k : Int)) i s).2.ssrc = s.ssrc ∧
      (exec (loadDouble fr (k : Int)) i s).2.ltype = s.ltype := by
  rw [exec_loadDouble fr k i s hn]
  exact tyK_ldRest _ _ _ _
theorem tyK_canonNan (i : JIn) (s : JS) :
    (exec (canonNan A3) i s).2.stype = s.stype ∧ (exec (canonNan A3) i s).2.ssrc = s.ssrc ∧
      (exec (canonNan A3) i s).2.ltype = s.ltype := by
  simp [canonNan, exec_bind, LUI, SLLI, exec_branchFwd, exec_patchHere, exec_patchTo]
section
variable [G : EngineGS]

end

section
variable [G : EngineGS] [HG : HeapGS]

end

open Std.Do in
theorem dblT_spec (k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dblT k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ (canonNan A3) (storeStack A3 (k : Int) AT_DOUBLE) (@canonNan_spec A3)
    (@storeStack_spec A3 (k : Int) AT_DOUBLE) σ
/-! ## The comparison paths -/

section
variable [G : EngineGS]

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- An arithmetic binary operator with the `S_DOUBLE` strategy. -/
spec_theorem wp_BinDA {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_DOUBLE) (ha : isDArith op)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s) (hV : VOk ε.i s (st.length + 2))
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 s ls (st ++ [a, b]) -∗
      KFP ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 (st.length + 1) (RRes ls st (DQ op a b)) -∗
      tyOk s ls (st ++ [a, b]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

/-- A comparison with the `S_DOUBLE` strategy that is not fused with a following branch. -/
spec_theorem wp_BinDC {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_DOUBLE) (ha : ¬ isDArith op) (hn : ¬ binFused ε.i pc op)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s) (hV : VOk ε.i s (st.length + 2))
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 s ls (st ++ [a, b]) -∗
      KFP ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 (st.length + 1)
        (RRes ls st (fun r => Bc.IsBool r ∧ Bc.CmpRes op a b r)) -∗
      tyOk s ls (st ++ [a, b]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

/-- A comparison with the `S_DOUBLE` strategy, fused with the following conditional jump. -/
spec_theorem wp_BinDF {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (hu : binFused ε.i pc op) (h1 : strategy ε.i pc = S_DOUBLE)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hd : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 2)) = st.length) (hs : StW s)
    (hV : VOk ε.i s (st.length + 2)) (hpb : st.length ≤ s.pb)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 s ls (st ++ [a, b]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 st.length
        (RCmp op a b (!decide (ε.i.fc.byte (pc + 1) = Sep.Op.JMP_IF_TRUE)) ls st) -∗
      ▷ KJ ε Φ (ε.i.fc.u16 (pc + 2)) s.head (RCmp op a b (decide (ε.i.fc.byte (pc + 1) = Sep.Op.JMP_IF_TRUE)) ls st) -∗
      tyOk s ls (st ++ [a, b]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

end SafeJIT.Jit
