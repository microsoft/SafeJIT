import SafeJIT.Holds
import SafeJIT.Jit.Intf.IntOps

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
theorem exec_loadDouble (fr k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 59) :
    exec (loadDouble fr (k : Int)) i s =
      exec (ldRest fr (s.stype.getD k 0)) i
        { s with buf := s.buf ++ ldxCode T1 S1 (((i.fc.nlocals : Int) + k) * 8) } := by
  simp only [loadDouble, exec_bind, loadStack_exec,
    exec_LDX (show T1 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega)
      (by omega), stypeAt, exec_get, Int.toNat_natCast, exec_pure]
  generalize s.stype.getD k 0 = t
  simp only [ldRest]
  by_cases hA : t = AT_INT
  · simp only [if_pos hA, exec_bind]
  by_cases hB : t = AT_DOUBLE
  · simp only [if_neg hA, if_pos hB, exec_bind]
  · simp only [if_neg hA, if_neg hB, exec_bind]
section
variable [G : EngineGS]

open Std.Do in
/-- A single instruction with an arbitrary effect on the registers that keeps `RegsOk`/`FKeep`. -/
theorem ScrSeg.gen {m : JM Unit}
    (hsp : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄)
    (F : (Nat → BitVec 64) → (Nat → BitVec 64) → (Nat → BitVec 64) × (Nat → BitVec 64))
    (hF : ∀ {ε : JEnv} {x f : Nat → BitVec 64} {ls : List (BitVec 64)}, RegsOk ε x ls → RegsOk ε (F x f).1 ls ∧ FKeep f (F x f).2)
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
  ScrSeg.gen hsp (fun x f => (x, updF f rd (g f))) (fun hr => ⟨hr, fkeep_updF hrd _⟩) hw
spec_theorem scr_FCVT_D_W {rd a : Nat} (hrd : rd = FT0 ∨ rd = FT1) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (FCVT_D_W rd a)

spec_theorem scr_FMV_X_D {rd a : Nat} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (FMV_X_D rd a)

spec_theorem scr_SRLI {rd a : Nat} {sh : Int} (hrd : rd ∈ callerSaved) (h1 : rd < 32) (h2 : a < 32)
    (h : 0 ≤ sh ∧ sh < 64) : ScrSeg (SRLI rd a sh)

end

section
variable [G : EngineGS]

/-- `canonNan A3` leaves a number (in the sense of `IsNum`) in `A3`. -/
spec_theorem wp_canonNan {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    (hS2 : x S2 = INT_BOX) (hs : StW s) (hc : CF i q s (exec (canonNan A3) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ (∀ v, Iris.BI.BIBase.pure (IsNum v) -∗
        WP (AExpr.run ⟨ipc B (exec (canonNan A3) i s).2.buf.length, updX x A3 v, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }}

end

section
variable [G : EngineGS] [HG : HeapGS]

open Std.Do in
/-- Like `ScrSeg`, but the code may also read the frame `ls ++ st`. -/
def ScrR (ls st : List (BitVec 64)) (m : JM Unit) : Prop :=
  (∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) ∧
  ∀ {ε : JEnv} {Φ : Byte → IP} {q : Nat} {s : JS} {x f : Nat → BitVec 64},
    ls.length = ε.i.fc.nlocals → st.length ≤ ε.i.fc.maxStack →
    StW s → CF ε.i q s (exec m ε.i s).2 → RegsOk ε x ls →
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗
      ((∀ x' f', Iris.BI.BIBase.pure (RegsOk ε x' ls ∧ FKeep f f' ∧ (exec m ε.i s).2.guards ≠ []) -∗
          jRes ε Φ ls st -∗ WP (AExpr.run ⟨ipc ε.B q, x', f'⟩) {{ Φ }}) ∧
       (∀ x' f', Iris.BI.BIBase.pure (RegsOk ε x' ls ∧ FKeep f f') -∗
          jRes ε Φ ls st -∗ WP (AExpr.run ⟨ipc ε.B (exec m ε.i s).2.buf.length, x', f'⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}
theorem ScrSeg.toR {m : JM Unit} (h : ScrSeg m) (ls st : List (BitVec 64)) : ScrR ls st m := by
  refine ⟨h.1, ?_⟩
  intro ε Φ q s x f _ _ hs hc hr
  iintro #Hj R K
  ihave #Hc := jCtx_code $$ Hj
  iapply (h.2 (Φ := Φ) (f := f) hs hc hr) $$ Hc
  isplit
  · iintro %x' %f' %h
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %h R
  · iintro %x' %f' %h
    icases K with ⟨-, K⟩
    iapply K $$ %x' %f' %h R
theorem ScrR.bind {ls st : List (BitVec 64)} {m1 m2 : JM Unit} (h1 : ScrR ls st m1) (h2 : ScrR ls st m2) :
    ScrR ls st (m1 >>= fun _ => m2) := by
  refine ⟨fun σ => Std.Do.Triple.bind m1 (fun _ => m2) (h1.1 σ) (fun _ => h2.1 σ), ?_⟩
  intro ε Φ q s x f hl hm hs hc hr
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => m2) h1.1 h2.1 hs hc
  have hs1 := (ext_exec h1.1 ε.i hs).sw
  simp only [exec_bind] at c1 ⊢
  iintro #Hj R K
  iapply (h1.2 hl hm hs c0 hr) $$ Hj R
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩ R
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %⟨hr', hf', Ext.guards_ne (ext_exec h2.1 ε.i hs1) hg⟩ R
  · iintro %x' %f' %⟨hr', hf'⟩ R
    iapply (h2.2 (f := f') hl hm hs1 c1 hr') $$ Hj R
    isplit
    · iintro %x'' %f'' %⟨a, b, c⟩ R
      icases K with ⟨K, -⟩
      iapply K $$ %x'' %f'' %⟨a, fkeep_trans hf' b, c⟩ R
    · iintro %x'' %f'' %⟨a, b⟩ R
      icases K with ⟨-, K⟩
      iapply K $$ %x'' %f'' %⟨a, fkeep_trans hf' b⟩ R
/-- `loadDouble fr k` for an operand-stack slot `k`. -/
spec_theorem scrR_ldD {fr k : Nat} {ls st : List (BitVec 64)} (hfr : fr = FT0 ∨ fr = FT1) (hk : k < st.length) :
    ScrR ls st (loadDouble fr (k : Int))

end

/-! ## The arithmetic path -/

def isDArith (op : Nat) : Prop := op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV
def dblT (k : Nat) : JM Unit := canonNan A3 >>= fun _ => storeStack A3 (k : Int) AT_DOUBLE
theorem tyK_ldRest (fr t : Nat) : TyK (ldRest fr t) := by
  intro i s
  unfold ldRest
  repeat' split
  all_goals simp only [exec_bind, SEXT_W, ADDIW, FCVT_D_W, FMV_D_X, SRLI, exec_put, exec_branchFwd,
    exec_jumpFwd, exec_patchHere, exec_patchTo, deoptIf_stype, deoptIf_ssrc, deoptIf_ltype]
  all_goals simp
theorem tyK_loadDouble (fr k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 59) :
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
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 ls (st ++ [a, b]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 (st.length + 1) (RAny ls st) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

/-- A comparison with the `S_DOUBLE` strategy that is not fused with a following branch. -/
spec_theorem wp_BinDC {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_DOUBLE) (ha : ¬ isDArith op) (hn : ¬ binFused ε.i pc op)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 ls (st ++ [a, b]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 (st.length + 1) (RRes ls st Bc.IsBool) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

/-- A comparison with the `S_DOUBLE` strategy, fused with the following conditional jump. -/
spec_theorem wp_BinDF {pc op : Nat} {a b : BitVec 64} (hb : isBinop op) (hfb : fbAt ε.i pc ≠ 0)
    (hu : binFused ε.i pc op) (h1 : strategy ε.i pc = S_DOUBLE)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hd : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 2)) = st.length) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 ls (st ++ [a, b]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a, b]).length) ε.i s).2 st.length (RPush ls st []) -∗
      ▷ KJ ε Φ (ε.i.fc.u16 (pc + 2)) (RPush ls st []) -∗
      tyOk s ls (st ++ [a, b]) -∗ jRes ε Φ ls (st ++ [a, b]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

end SafeJIT.Jit
