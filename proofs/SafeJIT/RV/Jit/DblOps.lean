import SafeJIT.RV.Jit.Intf.DblOps
import SafeJIT.RV.Jit.Intf.IntOps

set_option linter.unusedSectionVars false

/-!
# JIT code for binary operators with the `S_DOUBLE` strategy

Both operands are converted to doubles (`loadDouble`), combined with an FP instruction, and the result
is either stored as a canonicalized double, boxed as a boolean, or fused with a conditional jump.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]

theorem scr_fx {X : Nat → Nat → Nat → JM Unit} {op : BitVec 64 → BitVec 64 → BitVec 64} {rd a b : Nat}
    (hR : FXRule (G := G) X op) (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32)
    {w : W} (he : X rd a b = put w) : ScrSeg (X rd a b) :=
  ScrSeg.gen (fun σ => by rw [he]; exact put_spec _ σ) (fun x f => (updX x rd (op (f a) (f b)), f))
    (fun hr => ⟨RegsK.upd hr hrd _, fun _ _ => rfl⟩) (fun hs hc => hR h1 h2 h3 hs hc)

spec_holds scr_FCVT_D_W :=
  ScrSeg.gen (fun σ => by rw [FCVT_D_W_eq h1 h2]; exact put_spec _ σ)
    (fun x f => (x, updF f rd (riscv_i32ToF64 0#3 ((x a).extractLsb' 0 32)).2))
    (fun hr => ⟨RegsK.refl hr, fkeep_updF hrd _⟩) (fun hs hc => wp_FCVT_D_W (E := ⊤) h1 h2 hs hc)

theorem scr_FMV_D_X {rd a : Nat} (hrd : rd = FT0 ∨ rd = FT1) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (FMV_D_X rd a) :=
  ScrSeg.gen (fun σ => by rw [FMV_D_X_eq h1 h2]; exact put_spec _ σ) (fun x f => (x, updF f rd (x a)))
    (fun hr => ⟨RegsK.refl hr, fkeep_updF hrd _⟩) (fun hs hc => wp_FMV_D_X (E := ⊤) h1 h2 hs hc)

spec_holds scr_FMV_X_D :=
  ScrSeg.gen (fun σ => by rw [FMV_X_D_eq h1 h2]; exact put_spec _ σ) (fun x f => (updX x rd (f a), f))
    (fun hr => ⟨RegsK.upd hr hrd _, fun _ _ => rfl⟩) (fun hs hc => wp_FMV_X_D (E := ⊤) h1 h2 hs hc)

spec_holds scr_SRLI :=
  ScrSeg.instr hrd (fun σ => by rw [SRLI_eq h1 h2 h]; exact put_spec _ σ)
    (fun x => x a >>> BitVec.ofInt 6 sh) (fun hs hc => wp_SRLI (E := ⊤) h1 h2 h hs hc)

theorem scr_ldRest {fr t : Nat} (hfr : fr = FT0 ∨ fr = FT1) : ScrSeg (ldRest fr t) := by
  have h1 : fr < 32 := by rcases hfr with rfl | rfl <;> decide
  have hS : ScrSeg (SEXT_W T1 T1 >>= fun _ => FCVT_D_W fr T1) :=
    (scr_SEXT_W (by decide) (by decide) (by decide)).bind (scr_FCVT_D_W hfr h1 (by decide))
  unfold ldRest
  split
  · exact hS
  split
  · exact scr_FMV_D_X hfr h1 (by decide)
  · exact (scr_SRLI (by decide) (by decide) (by decide) (by decide)).bind
      (ScrSeg.ite (by unfold BrF3; decide) (by decide) (by decide) hS
        ((ScrSeg.deoptIf (by unfold BrF3; decide) (by decide) (by decide)).bind (scr_FMV_D_X hfr h1 (by decide))))

end

/-! ## Scratch code with value tracking -/

section
variable [G : EngineGS]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]

open Std.Do in
/-- Like `ScrSeg`, but falling through also establishes `P x f x' f'` relating the registers `x'`,
`f'` at the end to the initial ones `x`, `f`. -/
def ScrSegW (P : (Nat → BitVec 64) → (Nat → BitVec 64) → (Nat → BitVec 64) → (Nat → BitVec 64) → Prop)
    (m : JM Unit) : Prop :=
  (∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) ∧
  ∀ {ε : JEnv} {Φ : Byte → IP} {q : Nat} {s : JS} {x f : Nat → BitVec 64} {ls : List (BitVec 64)},
    StW s → CF ε.i q s (exec m ε.i s).2 → RegsOk ε x ls →
    ⊢ codeAt ε.B (compile ε.i).buf -∗
      ((∀ x' f', Iris.BI.BIBase.pure (RegsK ε x x' ls ∧ FKeep f f' ∧ (exec m ε.i s).2.guards ≠ []) -∗
          WP (AExpr.run ⟨ipc ε.B q, x', f'⟩) {{ Φ }}) ∧
       (∀ x' f', Iris.BI.BIBase.pure (RegsK ε x x' ls ∧ FKeep f f' ∧ P x f x' f') -∗
          WP (AExpr.run ⟨ipc ε.B (exec m ε.i s).2.buf.length, x', f'⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

theorem ScrSegW.toScr {P} {m : JM Unit} (h : ScrSegW P m) : ScrSeg m := by
  refine ⟨h.1, ?_⟩
  intro ε Φ q s x f ls hs hc hr
  iintro #Hc K
  iapply (h.2 hs hc hr) $$ Hc
  isplit
  · iintro %x' %f' %hh
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %hh
  · iintro %x' %f' %⟨a, b, -⟩
    icases K with ⟨-, K⟩
    iapply K $$ %x' %f' %⟨a, b⟩

theorem ScrSegW.ofScr {m : JM Unit} (h : ScrSeg m) : ScrSegW (fun _ _ _ _ => True) m := by
  refine ⟨h.1, ?_⟩
  intro ε Φ q s x f ls hs hc hr
  iintro #Hc K
  iapply (h.2 (f := f) hs hc hr) $$ Hc
  isplit
  · iintro %x' %f' %hh
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %hh
  · iintro %x' %f' %⟨a, b⟩
    icases K with ⟨-, K⟩
    iapply K $$ %x' %f' %⟨a, b, trivial⟩

theorem ScrSegW.mono {P Q} {m : JM Unit} (h : ScrSegW P m)
    (hPQ : ∀ x f x' f', P x f x' f' → Q x f x' f') : ScrSegW Q m := by
  refine ⟨h.1, ?_⟩
  intro ε Φ q s x f ls hs hc hr
  iintro #Hc K
  iapply (h.2 hs hc hr) $$ Hc
  isplit
  · iintro %x' %f' %hh
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %hh
  · iintro %x' %f' %⟨a, b, c⟩
    icases K with ⟨-, K⟩
    iapply K $$ %x' %f' %⟨a, b, hPQ _ _ _ _ c⟩

theorem ScrSegW.bind {P Q R} {m1 m2 : JM Unit} (h1 : ScrSegW P m1) (h2 : ScrSegW Q m2)
    (hR : ∀ x f y g z h, P x f y g → Q y g z h → R x f z h) : ScrSegW R (m1 >>= fun _ => m2) := by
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
  · iintro %x' %f' %⟨hr', hf', hP⟩
    iapply (h2.2 (f := f') hs1 c1 hr'.1) $$ Hc
    isplit
    · iintro %x'' %f'' %⟨a, b, c⟩
      icases K with ⟨K, -⟩
      iapply K $$ %x'' %f'' %⟨hr'.trans a, fkeep_trans hf' b, c⟩
    · iintro %x'' %f'' %⟨a, b, hQ⟩
      icases K with ⟨-, K⟩
      iapply K $$ %x'' %f'' %⟨hr'.trans a, fkeep_trans hf' b, hR _ _ _ _ _ _ hP hQ⟩

open Std.Do in
/-- A single instruction with the effect `F` on the registers. -/
theorem ScrSegW.gen {m : JM Unit}
    (hsp : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄)
    (F : (Nat → BitVec 64) → (Nat → BitVec 64) → (Nat → BitVec 64) × (Nat → BitVec 64))
    (hF : ∀ {ε : JEnv} {x f : Nat → BitVec 64} {ls : List (BitVec 64)}, RegsOk ε x ls → RegsK ε x (F x f).1 ls ∧ FKeep f (F x f).2)
    (hw : ∀ {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP},
      StW s → CF i q s (exec m i s).2 →
      ⊢ codeAt B (compile i).buf -∗
        ▷ WP (AExpr.run ⟨ipc B (exec m i s).2.buf.length, (F x f).1, (F x f).2⟩) {{ Φ }} -∗
        WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }}) :
    ScrSegW (fun x f x' f' => x' = (F x f).1 ∧ f' = (F x f).2) m := by
  refine ⟨hsp, ?_⟩
  intro ε Φ q s x f ls hs hc hr
  iintro #Hc K
  iapply (hw hs hc) $$ Hc
  iintro !>
  icases K with ⟨-, K⟩
  iapply K $$ %_ %_ %⟨(hF (f := f) hr).1, (hF (f := f) hr).2, rfl, rfl⟩

/-- A guard leaves the registers alone. -/
theorem ScrSegW.deoptIf {f3 a b : Nat} (hf : BrF3 f3) (h1 : a < 32) (h2 : b < 32) :
    ScrSegW (fun x f x' f' => x' = x ∧ f' = f) (deoptIf f3 a b) := by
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
    iapply K $$ %x %f %⟨RegsK.refl hr, (fun _ _ => rfl), rfl, rfl⟩

open Std.Do in
/-- An if-then-else: `g ← branchFwd f3 a b; m1; j ← jumpFwd; patchHere g; m2; patchHere j`. -/
theorem ScrSegW.ite {f3 a b : Nat} {m1 m2 : JM Unit} {P1 P2} (hf : BrF3 f3) (h1 : a < 32) (h2 : b < 32)
    (hb1 : ScrSegW P1 m1) (hb2 : ScrSegW P2 m2) :
    ScrSegW (fun x f x' f' => (brCond f3 (x a) (x b) → P2 x f x' f') ∧ (¬brCond f3 (x a) (x b) → P1 x f x' f'))
      (branchFwd f3 a b >>= fun g => m1 >>= fun _ => jumpFwd >>= fun j => patchHere g >>= fun _ =>
        m2 >>= fun _ => patchHere j) := by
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
  iintro #Hc K
  iapply (wp_encB (x := x) (f := f) hCB h1 h2 hf hoB) $$ Hc
  iintro !>
  split
  · rename_i hbr
    rw [← l4]
    iapply (hb2.2 w4 (by rw [hs5]; exact c45') hr) $$ Hc
    rw [hs5]
    isplit
    · iintro %x' %f' %⟨hr', hf', hg⟩
      icases K with ⟨K, -⟩
      iapply K $$ %x' %f' %⟨hr', hf', by simpa using hg⟩
    · iintro %x' %f' %⟨hr', hf', hP⟩
      icases K with ⟨-, K⟩
      simp only [patchTo_len]
      iapply K $$ %x' %f' %⟨hr', hf', fun _ => hP, fun h => absurd hbr h⟩
  · rename_i hbr
    rw [show s.buf.length + 1 = s1.buf.length by omega, ← hs2]
    iapply (hb1.2 w1 (hs2 ▸ c12') hr) $$ Hc
    rw [hs2]
    isplit
    · iintro %x' %f' %⟨hr', hf', hg⟩
      icases K with ⟨K, -⟩
      iapply K $$ %x' %f' %⟨hr', hf', ?_⟩
      have h3 : s3.guards ≠ [] := e23.guards_ne hg
      rw [← gd4] at h3
      simpa using e45.guards_ne h3
    · iintro %x' %f' %⟨hr', hf', hP⟩
      icases K with ⟨-, K⟩
      iapply (wp_encJ (x := x') (f := f') hCJ hoJ) $$ Hc
      iintro !>
      simp only [patchTo_len]
      iapply K $$ %x' %f' %⟨hr', hf', fun h => absurd h hbr, fun _ => hP⟩

end

section
variable [G : EngineGS]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]

theorem ext32_sext (w : BitVec 64) : ((w.extractLsb' 0 32).signExtend 64).extractLsb' 0 32 = Sep.Bc.lo32 w := by
  unfold Sep.Bc.lo32; bv_decide

/-- The double of the int32 in the low half of `v`, as `FCVT.D.W` computes it. -/
noncomputable def cvtI (v : BitVec 64) : BitVec 64 := (riscv_i32ToF64 0#3 (Sep.Bc.lo32 v)).2

/-- What `ldRest fr t` does to `fr`: it changes no other FP register, converts an int in `T1` (unless the
static type says double), and moves a double in `T1` (unless the static type says int). -/
def LdP (fr t : Nat) (x f _x' f' : Nat → BitVec 64) : Prop :=
  (∀ j, j ≠ fr → f' j = f j) ∧
  (t ≠ AT_DOUBLE → x S4 = BitVec.ofInt 64 TAG_INT → Sep.Bc.IsInt (x T1) → f' fr = cvtI (x T1)) ∧
  (t ≠ AT_INT → x S4 = BitVec.ofInt 64 TAG_INT → x T1 < 0xFFF9000000000000#64 → f' fr = x T1)

theorem scrW_ldRest {fr t : Nat} (hfr : fr = FT0 ∨ fr = FT1) : ScrSegW (LdP fr t) (ldRest fr t) := by
  have h1 : fr < 32 := by rcases hfr with rfl | rfl <;> decide
  have hT1 : ScrR T1 := by decide
  have hT0 : ScrR T0 := by decide
  have wS := ScrSegW.gen (m := SEXT_W T1 T1)
    (fun σ => by rw [SEXT_W_eq (show T1 < 32 by decide) (show T1 < 32 by decide)]; exact put_spec _ σ)
    (fun x f => (updX x T1 ((x T1).extractLsb' 0 32 |>.signExtend 64), f))
    (fun hr => ⟨RegsK.upd hr hT1 _, fun _ _ => rfl⟩)
    (fun hs hc => wp_SEXT_W (E := ⊤) (show T1 < 32 by decide) (show T1 < 32 by decide) hs hc)
  have wC := ScrSegW.gen (m := FCVT_D_W fr T1)
    (fun σ => by rw [FCVT_D_W_eq h1 (show T1 < 32 by decide)]; exact put_spec _ σ)
    (fun x f => (x, updF f fr (riscv_i32ToF64 0#3 ((x T1).extractLsb' 0 32)).2))
    (fun hr => ⟨RegsK.refl hr, fkeep_updF hfr _⟩)
    (fun hs hc => wp_FCVT_D_W (E := ⊤) h1 (show T1 < 32 by decide) hs hc)
  have wM := ScrSegW.gen (m := FMV_D_X fr T1)
    (fun σ => by rw [FMV_D_X_eq h1 (show T1 < 32 by decide)]; exact put_spec _ σ)
    (fun x f => (x, updF f fr (x T1)))
    (fun hr => ⟨RegsK.refl hr, fkeep_updF hfr _⟩)
    (fun hs hc => wp_FMV_D_X (E := ⊤) h1 (show T1 < 32 by decide) hs hc)
  have hS : ScrSegW (fun x f _ f' => (∀ j, j ≠ fr → f' j = f j) ∧ f' fr = cvtI (x T1))
      (SEXT_W T1 T1 >>= fun _ => FCVT_D_W fr T1) :=
    wS.bind wC (fun x f y g z h ⟨hy, hg⟩ ⟨_, hh⟩ => by
      simp only at hy hg hh
      subst hy hg hh
      refine ⟨fun j hj => by simp [hj], ?_⟩
      simp [cvtI, updX_same _ _ _ (show T1 ≠ 0 by decide), ext32_sext])
  have hM : ScrSegW (fun x f _ f' => (∀ j, j ≠ fr → f' j = f j) ∧ f' fr = x T1) (FMV_D_X fr T1) :=
    wM.mono (fun x f x' f' ⟨_, hf⟩ => by
      simp only at hf; subst hf; exact ⟨fun j hj => by simp [hj], by simp [updF]⟩)
  unfold ldRest
  split
  · rename_i hi; exact hS.mono (fun x f x' f' ⟨a, b⟩ => ⟨a, fun _ _ _ => b, fun h => absurd hi h⟩)
  split
  · rename_i hd; exact hM.mono (fun x f x' f' ⟨a, b⟩ => ⟨a, fun h => absurd hd h, fun _ _ _ => b⟩)
  · have wR := ScrSegW.gen (m := SRLI T0 T1 48)
      (fun σ => by rw [SRLI_eq (show T0 < 32 by decide) (show T1 < 32 by decide) (by decide)]; exact put_spec _ σ)
      (fun x f => (updX x T0 (x T1 >>> BitVec.ofInt 6 (48 : Int)), f))
      (fun hr => ⟨RegsK.upd hr hT0 _, fun _ _ => rfl⟩)
      (fun hs hc => wp_SRLI (E := ⊤) (show T0 < 32 by decide) (show T1 < 32 by decide) (by decide) hs hc)
    have wI := ScrSegW.ite (f3 := BNE) (a := T0) (b := S4) (by unfold BrF3; decide) (by decide) (by decide) hS
      ((ScrSegW.deoptIf (f3 := BGEU) (a := T0) (b := S4) (by unfold BrF3; decide) (by decide) (by decide)).bind hM
        (R := fun x f _ f' => (∀ j, j ≠ fr → f' j = f j) ∧ f' fr = x T1)
        (fun x f y g z h ⟨hy, hg⟩ ⟨hh, hh2⟩ => ⟨fun j hj => by rw [hh j hj, hg], by rw [hh2, hy]⟩))
    refine wR.bind wI (fun x f y g z h ⟨hy, hg⟩ ⟨c2, c1⟩ => ?_)
    simp only at hy hg
    subst hy hg
    have eT1 : updX x T0 (x T1 >>> BitVec.ofInt 6 (48 : Int)) T1 = x T1 := updX_ne _ _ _ _ (by decide)
    have eS4 : updX x T0 (x T1 >>> BitVec.ofInt 6 (48 : Int)) S4 = x S4 := updX_ne _ _ _ _ (by decide)
    have eT0 : updX x T0 (x T1 >>> BitVec.ofInt 6 (48 : Int)) T0 = x T1 >>> BitVec.ofInt 6 (48 : Int) :=
      updX_same _ _ _ (by decide)
    by_cases hb : brCond BNE (updX x T0 (x T1 >>> BitVec.ofInt 6 (48 : Int)) T0)
        (updX x T0 (x T1 >>> BitVec.ofInt 6 (48 : Int)) S4) = true
    · refine ⟨(c2 hb).1, fun _ hS4 hI => ?_, fun _ _ _ => by rw [(c2 hb).2, eT1]⟩
      exfalso
      rw [eT0, eS4, hS4] at hb
      unfold Sep.Bc.IsInt at hI
      simp only [brCond, BNE, bne_iff_ne, ne_eq] at hb
      apply hb
      have : x T1 >>> BitVec.ofInt 6 (48 : Int) = x T1 >>> 48 := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [this, hI]; decide
    · obtain ⟨a, b⟩ := c1 hb
      refine ⟨a, fun _ _ _ => by rw [b, eT1], fun _ hS4 hl => ?_⟩
      exfalso
      rw [eT0, eS4, hS4] at hb
      simp only [brCond, BNE, bne_iff_ne, ne_eq, Decidable.not_not] at hb
      have : x T1 >>> BitVec.ofInt 6 (48 : Int) = x T1 >>> 48 := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [this, show BitVec.ofInt 64 TAG_INT = 0xFFF9#64 by rfl] at hb
      bv_decide

end

open Std.Do in
theorem canonNan_body_spec (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (LUI A3 0x7ff8 >>= fun _ => SLLI A3 A3 36) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ (LUI A3 0x7ff8) (SLLI A3 A3 36)
    (fun σ => by rw [LUI_eq 0x7ff8 (show A3 < 32 by decide)]; exact put_spec _ σ)
    (fun σ => by rw [SLLI_eq (show A3 < 32 by decide) (show A3 < 32 by decide) (by decide)]; exact put_spec _ σ) σ

theorem canonNan_eq : canonNan A3 =
    (branchFwd BLTU A3 S2 >>= fun g => (LUI A3 0x7ff8 >>= fun _ => SLLI A3 A3 36) >>= fun _ => patchHere g) := by
  simp only [canonNan, bind_assoc]

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]

spec_holds wp_canonNan := by
  rw [canonNan_eq] at hc ⊢
  generalize hb : (LUI A3 0x7ff8 >>= fun _ => SLLI A3 A3 36) = body at hc ⊢
  have hbs := hb ▸ canonNan_body_spec
  simp only [exec_bind, exec_branchFwd, exec_patchHere] at hc ⊢
  have w1 : StW { s with buf := s.buf ++ [encB 0 S2 A3 BLTU] } := StW.app hs (by simp) rfl rfl
  have hx := ext_exec hbs i w1
  have hF : BrF3 BLTU := by unfold BrF3; decide
  have hcf := CF.fwd hs hF (show A3 < 32 by decide) (show S2 < 32 by decide) hx hc
  iintro #Hc K
  iapply (wp_fwd (x := x) (f := f) hs hF (show A3 < 32 by decide) (show S2 < 32 by decide) hx hc) $$ Hc
  iintro !>
  split
  · rename_i hlt
    simp only [patchTo_len]
    have e : updX x A3 (x A3) = x := by funext j; simp only [updX]; split <;> simp_all
    have hv : x A3 < INT_BOX := by
      simp only [brCond, BLTU, decide_eq_true_eq] at hlt; rw [hS2] at hlt; exact hlt
    ispecialize K $$ %(x A3) %⟨hv, fun _ => rfl⟩
    rw [e]
    iexact K
  · subst hb
    simp only [patchTo_len, exec_bind]
    obtain ⟨c1, c2⟩ := CF.bindK (fun σ => by rw [LUI_eq 0x7ff8 (show A3 < 32 by decide)]; exact put_spec _ σ)
      (fun σ => by rw [SLLI_eq (show A3 < 32 by decide) (show A3 < 32 by decide) (show (0 : Int) ≤ 36 ∧ (36 : Int) < 64 by decide)]; exact put_spec _ σ) w1 hcf.1
    have w2 : StW (exec (LUI A3 0x7ff8) i { s with buf := s.buf ++ [encB 0 S2 A3 BLTU] }).2 := by
      rw [LUI_eq 0x7ff8 (show A3 < 32 by decide), exec_put]; exact StW.app w1 (by simp) rfl rfl
    rw [show s.buf.length + 1 = ({ s with buf := s.buf ++ [encB 0 S2 A3 BLTU] } : JS).buf.length by simp]
    iapply (wp_LUI (E := ⊤) (x := x) (f := f) (show A3 < 32 by decide) w1 c1) $$ Hc
    iintro !>
    iapply (wp_SLLI (E := ⊤) (show A3 < 32 by decide) (show A3 < 32 by decide)
      (show (0 : Int) ≤ 36 ∧ (36 : Int) < 64 by decide) w2 c2) $$ Hc
    iintro !>
    rw [updX_updX_same, show updX x A3 ((BitVec.ofInt 20 0x7ff8 ++ 0#12).signExtend 64) A3 =
      (BitVec.ofInt 20 0x7ff8 ++ 0#12).signExtend 64 by simp [updX, A3]]
    have hge : ¬ x A3 < INT_BOX := by
      rename_i hlt; simpa [brCond, BLTU, hS2] using hlt
    iapply K $$ %_ %⟨by decide, fun h => absurd h hge⟩

end

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]

spec_holds scrF_ldD := by
  refine ⟨fun σ => loadDouble_spec _ _ σ, pk_loadDouble _ _, ?_⟩
  intro ε Φ q s x f hl hm hv hs hc hr
  iintro #Hj R K
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨-, -, -, -, hnl, hmx⟩ := hp
  rw [exec_loadDouble fr k ε.i s (by omega)] at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ lsW ε.i.fc.nlocals s T1 k } := StW.app hs (by simp) rfl rfl
  have hR := scr_ldRest (t := s.stype.getD k 0) hfr
  obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec hR.1 ε.i hs1) hc
  have hC := CF.app hs rfl c0
  iapply (wp_fetch (s := s) (st := st) (k := k) (show T1 < 32 by decide) (by decide) (by decide) hC hr hl hk
    (by omega) (.inr hv)) $$ Hj R
  iintro !> %x1 %⟨-, h2⟩ R #-
  have hr1 : RegsK ε x x1 ls := ⟨hr.fetch (by decide) h2,
    fun j hj => h2 j (fun e => absurd (e ▸ hj) (by decide)) (fun e => absurd (e ▸ hj) (by decide))⟩
  ihave R := jResP_agree (y := x1) (fun k _ _ => hr1.2 _ (preg_mem k)) $$ R
  rw [show s.buf.length + (lsW ε.i.fc.nlocals s T1 k).length =
    ({ s with buf := s.buf ++ lsW ε.i.fc.nlocals s T1 k } : JS).buf.length by simp]
  iapply (hR.2 (Φ := Φ) (f := f) hs1 c1 hr1.1) $$ Hc
  isplit
  · iintro %x' %f' %h
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %⟨hr1.trans h.1, h.2⟩
    iapply (jResP_agree (fun k _ _ => h.1.2 _ (preg_mem k))) $$ R
  · iintro %x' %f' %h
    icases K with ⟨-, K⟩
    iapply K $$ %x' %f' %⟨hr1.trans h.1, h.2⟩
    iapply (jResP_agree (fun k _ _ => h.1.2 _ (preg_mem k))) $$ R

end

/-! ## The arithmetic path -/

def dOp (op : Nat) : JM Unit :=
  if op = Sep.Op.ADD then FADD_D FT0 FT0 FT1 else if op = Op.SUB then FSUB_D FT0 FT0 FT1
  else if op = Op.MUL then FMUL_D FT0 FT0 FT1 else FDIV_D FT0 FT0 FT1

def dblL (k : Nat) : JM Unit := loadDouble FT0 (k : Int) >>= fun _ => loadDouble FT1 ((k + 1 : Nat) : Int)

def dblX (op k : Nat) : JM Unit := dblL k >>= fun _ => (dOp op >>= fun _ => FMV_X_D A3 FT0)

def dblA (op k : Nat) : JM Unit := dblX op k >>= fun _ => dblT k

theorem exec_genBinopDA {pc op k : Nat} {d : Int} {br : Option (Nat × Nat)} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_DOUBLE) (ha : isDArith op) (hd : d = (k : Int) + 2) :
    exec (genBinop pc op d br) i s = exec (dblA op k) i s := by
  subst hd
  have e1 : (k : Int) + 2 - 2 = k := by omega
  have e2 : (k : Int) + 2 - 1 = ((k + 1 : Nat) : Int) := by omega
  have ha' : (op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV) = True := eq_true ha
  simp only [genBinop, exec_bind, exec_read, h1, show S_DOUBLE ≠ S_INT by decide, if_false, if_true, e1, e2,
    ha', dblA, dblX, dblL, dblT, dOp]
  by_cases hA : op = Sep.Op.ADD
  · simp only [if_pos hA, exec_bind]
  by_cases hB : op = Op.SUB
  · simp only [if_neg hA, if_pos hB, exec_bind]
  by_cases hC : op = Op.MUL
  · simp only [if_neg hA, if_neg hB, if_pos hC, exec_bind]
  · simp only [if_neg hA, if_neg hB, if_neg hC, exec_bind]

theorem tyK_dblX (op k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k + 1 < 2 ^ 40) :
    (exec (dblX op k) i s).2.stype = s.stype ∧ (exec (dblX op k) i s).2.ssrc = s.ssrc ∧
      (exec (dblX op k) i s).2.ltype = s.ltype := by
  simp only [dblX, dblL, exec_bind]
  obtain ⟨a1, a2, a3⟩ := tyK_loadDouble FT0 k i s (by omega)
  obtain ⟨b1, b2, b3⟩ := tyK_loadDouble FT1 (k + 1) i (exec (loadDouble FT0 (k : Int)) i s).2 (by omega)
  have hc : TyK (dOp op >>= fun _ => FMV_X_D A3 FT0) := by
    refine TyK.bind ?_ (fun _ => tyK_put _)
    unfold dOp; repeat' split
    all_goals exact tyK_put _
  obtain ⟨c1, c2, c3⟩ := hc i (exec (loadDouble FT1 ((k + 1 : Nat) : Int)) i (exec (loadDouble FT0 (k : Int)) i s).2).2
  simp only [exec_bind] at c1 c2 c3
  exact ⟨c1.trans (b1.trans a1), c2.trans (b2.trans a2), c3.trans (b3.trans a3)⟩

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
theorem scr_dOp (op : Nat) : ScrSeg (dOp op) := by
  have h0 : FT0 = FT0 ∨ FT0 = FT1 := Or.inl rfl
  unfold dOp
  split
  · exact scr_fr h0 (fun σ => by rw [FADD_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ) _
      (fun hs hc => wp_FADD_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
        (show FT1 < 32 by decide) hs hc)
  split
  · exact scr_fr h0 (fun σ => by rw [FSUB_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ) _
      (fun hs hc => wp_FSUB_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
        (show FT1 < 32 by decide) hs hc)
  split
  · exact scr_fr h0 (fun σ => by rw [FMUL_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ) _
      (fun hs hc => wp_FMUL_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
        (show FT1 < 32 by decide) hs hc)
  · exact scr_fr h0 (fun σ => by rw [FDIV_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ) _
      (fun hs hc => wp_FDIV_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
        (show FT1 < 32 by decide) hs hc)
end

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
theorem scrF_dblL {k : Nat} {ls st : List (BitVec 64)} (hk : k + 1 < st.length) : ScrF ls st (dblL k) :=
  (scrF_ldD (Or.inl rfl) (by omega)).bind (scrF_ldD (Or.inr rfl) hk)

theorem scrF_dblX {op k : Nat} {ls st : List (BitVec 64)} (hk : k + 1 < st.length) : ScrF ls st (dblX op k) :=
  (scrF_dblL hk).bind (((scr_dOp op).bind (scr_FMV_X_D (by decide) (by decide) (by decide))).toF
    (by unfold dOp FADD_D FSUB_D FMUL_D FDIV_D FMV_X_D; pk_tac) ls st)

/-! ## The arithmetic path, with value tracking -/

open Std.Do in
/-- Like `ScrF`, but falling through also establishes `P s x f x' f'`. -/
def ScrFW (ls st : List (BitVec 64))
    (P : JS → (Nat → BitVec 64) → (Nat → BitVec 64) → (Nat → BitVec 64) → (Nat → BitVec 64) → Prop)
    (m : JM Unit) : Prop :=
  (∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ m ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) ∧ PK m ∧
  ∀ {ε : JEnv} {Φ : Byte → IP} {q : Nat} {s : JS} {x f : Nat → BitVec 64},
    ls.length = ε.i.fc.nlocals → st.length ≤ ε.i.fc.maxStack → s.virt = true →
    StW s → CF ε.i q s (exec m ε.i s).2 → RegsOk ε x ls →
    ⊢ jCtx ε Φ -∗ jResP ε Φ s.pkind s.parg s.pb x ls st -∗
      ((∀ x' f', Iris.BI.BIBase.pure (RegsK ε x x' ls ∧ FKeep f f' ∧ (exec m ε.i s).2.guards ≠ []) -∗
          jResP ε Φ s.pkind s.parg s.pb x' ls st -∗ WP (AExpr.run ⟨ipc ε.B q, x', f'⟩) {{ Φ }}) ∧
       (∀ x' f', Iris.BI.BIBase.pure (RegsK ε x x' ls ∧ FKeep f f' ∧ P s x f x' f') -∗
          jResP ε Φ s.pkind s.parg s.pb x' ls st -∗
          WP (AExpr.run ⟨ipc ε.B (exec m ε.i s).2.buf.length, x', f'⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

theorem ScrFW.ofW {P} {m : JM Unit} (h : ScrSegW P m) (hp : PK m) (ls st : List (BitVec 64)) :
    ScrFW ls st (fun _ => P) m := by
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

theorem ScrFW.bind {ls st : List (BitVec 64)} {P Q R} {m1 m2 : JM Unit} (h1 : ScrFW ls st P m1)
    (h2 : ScrFW ls st Q m2)
    (hR : ∀ i s x f y g z h, i.fc.nlocals ≤ 65535 → st.length ≤ i.fc.maxStack → i.fc.maxStack ≤ 30001 →
      P s x f y g → Q (exec m1 i s).2 y g z h → R s x f z h) :
    ScrFW ls st R (m1 >>= fun _ => m2) := by
  refine ⟨fun σ => Std.Do.Triple.bind m1 (fun _ => m2) (h1.1 σ) (fun _ => h2.1 σ),
    h1.2.1.bind fun _ => h2.2.1, ?_⟩
  intro ε Φ q s x f hl hm hv hs hc hr
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => m2) h1.1 h2.1 hs hc
  have hs1 := (ext_exec h1.1 ε.i hs).sw
  obtain ⟨p1, p2, p3, p4⟩ := h1.2.1 ε.i s
  simp only [exec_bind] at c1 ⊢
  iintro #Hj R K
  ihave %hp := jCtx_frm $$ Hj
  iapply (h1.2.2 hl hm hv hs c0 hr) $$ Hj R
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩ R
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %⟨hr', hf', Ext.guards_ne (ext_exec h2.1 ε.i hs1) hg⟩ R
  · iintro %x' %f' %⟨hr', hf', hP⟩ R
    rw [← p1, ← p2, ← p3]
    iapply (h2.2.2 (f := f') hl hm (p4.trans hv) hs1 c1 hr'.1) $$ Hj R
    isplit
    · iintro %x'' %f'' %⟨a, b, c⟩ R
      icases K with ⟨K, -⟩
      iapply K $$ %x'' %f'' %⟨hr'.trans a, fkeep_trans hf' b, c⟩ R
    · iintro %x'' %f'' %⟨a, b, hQ⟩ R
      icases K with ⟨-, K⟩
      iapply K $$ %x'' %f'' %⟨hr'.trans a, fkeep_trans hf' b,
        hR ε.i s x f x' f' x'' f'' hp.2.2.2.2.1 hm hp.2.2.2.2.2 hP hQ⟩ R

/-- `loadDouble fr k` converts an int in slot `k` (unless the static type says double). -/
theorem scrFW_ldD {fr k : Nat} {ls st : List (BitVec 64)} (hfr : fr = FT0 ∨ fr = FT1) (hk : k < st.length) :
    ScrFW ls st (fun s _ f _ f' => (∀ j, j ≠ fr → f' j = f j) ∧
      (s.stype.getD k 0 ≠ AT_DOUBLE → Sep.Bc.IsInt st[k] → f' fr = cvtI st[k]) ∧
      (s.stype.getD k 0 ≠ AT_INT → st[k] < 0xFFF9000000000000#64 → f' fr = st[k]))
      (loadDouble fr (k : Int)) := by
  refine ⟨fun σ => loadDouble_spec _ _ σ, pk_loadDouble _ _, ?_⟩
  intro ε Φ q s x f hl hm hv hs hc hr
  iintro #Hj R K
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨-, -, -, -, hnl, hmx⟩ := hp
  rw [exec_loadDouble fr k ε.i s (by omega)] at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ lsW ε.i.fc.nlocals s T1 k } := StW.app hs (by simp) rfl rfl
  have hR := scrW_ldRest (t := s.stype.getD k 0) hfr
  obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec hR.1 ε.i hs1) hc
  have hC := CF.app hs rfl c0
  iapply (wp_fetch (s := s) (st := st) (k := k) (show T1 < 32 by decide) (by decide) (by decide) hC hr hl hk
    (by omega) (.inr hv)) $$ Hj R
  iintro !> %x1 %⟨h1, h2⟩ R #-
  have hr1 : RegsK ε x x1 ls := ⟨hr.fetch (by decide) h2,
    fun j hj => h2 j (fun e => absurd (e ▸ hj) (by decide)) (fun e => absurd (e ▸ hj) (by decide))⟩
  have hS4 : x1 S4 = BitVec.ofInt 64 TAG_INT := (h2 S4 (by decide) (by decide)).trans hr.2.2.2.2.2.1
  ihave R := jResP_agree (y := x1) (fun k _ _ => hr1.2 _ (preg_mem k)) $$ R
  rw [show s.buf.length + (lsW ε.i.fc.nlocals s T1 k).length =
    ({ s with buf := s.buf ++ lsW ε.i.fc.nlocals s T1 k } : JS).buf.length by simp]
  iapply (hR.2 (Φ := Φ) (f := f) hs1 c1 hr1.1) $$ Hc
  isplit
  · iintro %x' %f' %h
    icases K with ⟨K, -⟩
    iapply K $$ %x' %f' %⟨hr1.trans h.1, h.2⟩
    iapply (jResP_agree (fun k _ _ => h.1.2 _ (preg_mem k))) $$ R
  · iintro %x' %f' %⟨ha, hb, hc1, hc2, hc3⟩
    icases K with ⟨-, K⟩
    iapply K $$ %x' %f' %⟨hr1.trans ha, hb, hc1, fun ht hI => by
      have := hc2 ht hS4 (h1 ▸ hI); rwa [h1] at this, fun ht hl => by
      have := hc3 ht hS4 (h1 ▸ hl); rwa [h1] at this⟩
    iapply (jResP_agree (fun k _ _ => ha.2 _ (preg_mem k))) $$ R

/-- The FP operation `dOp op` computes. -/
noncomputable def dOpV (op : Nat) (u v : BitVec 64) : BitVec 64 :=
  if op = Sep.Op.ADD then (riscv_f64Add 0#3 u v).2 else if op = Op.SUB then (riscv_f64Sub 0#3 u v).2
  else if op = Op.MUL then (riscv_f64Mul 0#3 u v).2 else (riscv_f64Div 0#3 u v).2

theorem scrW_dOpX (op : Nat) :
    ScrSegW (fun _ f x' _ => x' A3 = dOpV op (f FT0) (f FT1)) (dOp op >>= fun _ => FMV_X_D A3 FT0) := by
  have hA : ScrR A3 := by decide
  have wX := ScrSegW.gen (m := FMV_X_D A3 FT0)
    (fun σ => by rw [FMV_X_D_eq (show A3 < 32 by decide) (show FT0 < 32 by decide)]; exact put_spec _ σ)
    (fun x f => (updX x A3 (f FT0), f)) (fun hr => ⟨RegsK.upd hr hA _, fun _ _ => rfl⟩)
    (fun hs hc => wp_FMV_X_D (E := ⊤) (show A3 < 32 by decide) (show FT0 < 32 by decide) hs hc)
  have h0 : FT0 = FT0 ∨ FT0 = FT1 := Or.inl rfl
  have wD : ScrSegW (fun _ f _ f' => f' FT0 = dOpV op (f FT0) (f FT1)) (dOp op) := by
    unfold dOp
    split
    · rename_i h
      refine (ScrSegW.gen (fun σ => by rw [FADD_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ)
        (fun x f => (x, updF f FT0 (riscv_f64Add 0#3 (f FT0) (f FT1)).2)) (fun hr => ⟨RegsK.refl hr, fkeep_updF h0 _⟩)
        (fun hs hc => wp_FADD_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
          (show FT1 < 32 by decide) hs hc)).mono fun x f x' f' ⟨_, e⟩ => by
        simp only at e; subst e; rw [dOpV, if_pos h]; simp
    split
    · rename_i h' h
      refine (ScrSegW.gen (fun σ => by rw [FSUB_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ)
        (fun x f => (x, updF f FT0 (riscv_f64Sub 0#3 (f FT0) (f FT1)).2)) (fun hr => ⟨RegsK.refl hr, fkeep_updF h0 _⟩)
        (fun hs hc => wp_FSUB_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
          (show FT1 < 32 by decide) hs hc)).mono fun x f x' f' ⟨_, e⟩ => by
        simp only at e; subst e; rw [dOpV, if_neg h', if_pos h]; simp
    split
    · rename_i h'' h' h
      refine (ScrSegW.gen (fun σ => by rw [FMUL_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ)
        (fun x f => (x, updF f FT0 (riscv_f64Mul 0#3 (f FT0) (f FT1)).2)) (fun hr => ⟨RegsK.refl hr, fkeep_updF h0 _⟩)
        (fun hs hc => wp_FMUL_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
          (show FT1 < 32 by decide) hs hc)).mono fun x f x' f' ⟨_, e⟩ => by
        simp only at e; subst e; rw [dOpV, if_neg h'', if_neg h', if_pos h]; simp
    · rename_i h'' h' h
      refine (ScrSegW.gen (fun σ => by rw [FDIV_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ)
        (fun x f => (x, updF f FT0 (riscv_f64Div 0#3 (f FT0) (f FT1)).2)) (fun hr => ⟨RegsK.refl hr, fkeep_updF h0 _⟩)
        (fun hs hc => wp_FDIV_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
          (show FT1 < 32 by decide) hs hc)).mono fun x f x' f' ⟨_, e⟩ => by
        simp only at e; subst e; rw [dOpV, if_neg h'', if_neg h', if_neg h]; simp
  exact wD.bind wX (fun x f y g z h hg ⟨hz, hh⟩ => by
    simp only at hz hh; subst hz hh; simp [updX_same _ _ _ (show A3 ≠ 0 by decide), hg])

/-- The double `u` that `loadDouble` makes of the operand `v` of static type `t`: an int (unless the
static type says double) converted, or a double (unless the static type says int) itself. -/
def LdV (t : Nat) (v u : BitVec 64) : Prop :=
  (t ≠ AT_DOUBLE ∧ Sep.Bc.IsInt v ∧ u = cvtI v) ∨ (t ≠ AT_INT ∧ v < 0xFFF9000000000000#64 ∧ u = v)

/-- What `dblX op k` computes from number operands (whose static types agree with them). -/
def DblXP (op k : Nat) (st : List (BitVec 64)) (s : JS) (x' : Nat → BitVec 64) : Prop :=
  ∀ (h : k + 1 < st.length) (u v : BitVec 64), LdV (s.stype.getD k 0) st[k] u →
    LdV (s.stype.getD (k + 1) 0) st[k + 1] v → x' A3 = dOpV op u v

/-- What `dblL k` loads from int operands (whose static types do not say double) and from double
operands (whose static types do not say int). -/
theorem scrFW_dblL {k : Nat} {ls st : List (BitVec 64)} (hk : k + 1 < st.length) :
    ScrFW ls st (fun s _ _ _ f' => (s.stype.getD k 0 ≠ AT_DOUBLE → Sep.Bc.IsInt st[k] → f' FT0 = cvtI st[k]) ∧
      (s.stype.getD (k + 1) 0 ≠ AT_DOUBLE → Sep.Bc.IsInt st[k + 1] → f' FT1 = cvtI st[k + 1]) ∧
      (s.stype.getD k 0 ≠ AT_INT → st[k] < 0xFFF9000000000000#64 → f' FT0 = st[k]) ∧
      (s.stype.getD (k + 1) 0 ≠ AT_INT → st[k + 1] < 0xFFF9000000000000#64 → f' FT1 = st[k + 1])) (dblL k) :=
  (scrFW_ldD (ls := ls) (fr := FT0) (Or.inl rfl) (show k < st.length by omega)).bind
    (scrFW_ldD (ls := ls) (fr := FT1) (Or.inr rfl) hk)
    (fun i s x f y g z h hn hm hmx ⟨_, g0, d0⟩ ⟨h1, h2, h3⟩ => by
      have ty := (tyK_loadDouble FT0 k i s (by omega)).1
      rw [ty] at h2 h3
      exact ⟨fun a b => (h1 FT0 (by decide)).trans (g0 a b), h2,
        fun a b => (h1 FT0 (by decide)).trans (d0 a b), h3⟩)

theorem scrFW_dblX {op k : Nat} {ls st : List (BitVec 64)} (hk : k + 1 < st.length) :
    ScrFW ls st (fun s _ _ x' _ => DblXP op k st s x') (dblX op k) :=
  (scrFW_dblL hk).bind (ScrFW.ofW (scrW_dOpX op) (by unfold dOp FADD_D FSUB_D FMUL_D FDIV_D FMV_X_D; pk_tac) ls st)
    (fun i s x f y g z h _ _ _ ⟨a, b, c, d⟩ hz _ u v hu hv => by
      have eu : g FT0 = u := by
        rcases hu with ⟨t, i, rfl⟩ | ⟨t, i, rfl⟩
        · exact a t i
        · exact c t i
      have ev : g FT1 = v := by
        rcases hv with ⟨t, i, rfl⟩ | ⟨t, i, rfl⟩
        · exact b t i
        · exact d t i
      rw [hz, eu, ev])

/-- `loadDouble` makes the double of the number `m` of the operand `a`, given the type state's facts. -/
theorem ldV_numOf {t : Nat} {a : BitVec 64} {m : Int} (hF : Bc.FpExact) (hm : Bc.NumOf a m)
    (hd : t = AT_DOUBLE → ¬ Bc.IsInt a) (hi : t = AT_INT → Bc.IsInt a) :
    LdV t a (Bc.dblOfInt m) ∧ Bc.Exact53 m := by
  by_cases hI : Bc.IsInt a
  · refine ⟨.inl ⟨fun e => hd e hI, hI, ?_⟩, ?_⟩
    · rw [hm.int hI, cvtI, hF.cvt]
    · rw [hm.int hI]; exact Bc.toInt_exact _
  · obtain ⟨he, rfl⟩ := hm.dbl hI
    have := Bc.lt_canon m he
    exact ⟨.inr ⟨fun e => hI (hi e), by generalize Bc.dblOfInt m = d at *; bv_decide, rfl⟩, he⟩

end

open Std.Do in
theorem dOp_spec (op : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dOp op ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold dOp; repeat' split
  all_goals exact put_spec _ σ

open Std.Do in
theorem dblX_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dblX op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold dblX dblL
  exact @jm_bind_spec _ _ _ _
    (@jm_bind_spec _ _ _ _ (@loadDouble_spec FT0 (k : Int)) (@loadDouble_spec FT1 ((k + 1 : Nat) : Int)))
    (@jm_bind_spec _ _ _ _ (@dOp_spec op) (fun σ => put_spec _ σ)) σ

theorem isDArith_nc {op : Nat} (h : isDArith op) : isCompare op = false := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-! ## The comparison paths -/

def fcmp (op : Nat) : JM Unit :=
  if op = Op.LT then FLT_D A3 FT0 FT1
  else if op = Op.GT then FLT_D A3 FT1 FT0
  else if op = Op.LE then FLE_D A3 FT0 FT1
  else if op = Op.GE then FLE_D A3 FT1 FT0
  else FEQ_D A3 FT0 FT1

def fneg (op : Nat) : JM Unit := if op = Op.NE ∨ op = Op.SNE then XORI A3 A3 1 else pure ()

def dnT (op k : Nat) : JM Unit :=
  fneg op >>= fun _ => boxBool A3 >>= fun _ => storeStack A3 (k : Int) AT_BOOL

def dcT (op k : Nat) : JM Unit := fcmp op >>= fun _ => dnT op k

def dblCN (op k : Nat) : JM Unit := dblL k >>= fun _ => dcT op k

def dcF (op F t : Nat) : JM Unit := fcmp op >>= fun _ => jumpToPcUnless F A3 ZERO t

def dblCF (op k F t : Nat) : JM Unit := dblL k >>= fun _ => dcF op F t

/-- The boolean that `fcmp op` computes. -/
noncomputable def fcmpV (op : Nat) (u v : BitVec 64) : Bool :=
  if op = Op.LT then (riscv_f64Lt u v).2 else if op = Op.GT then (riscv_f64Lt v u).2
  else if op = Op.LE then (riscv_f64Le u v).2 else if op = Op.GE then (riscv_f64Le v u).2
  else (riscv_f64Eq u v).2

/-- Given `FpExact`, `fcmpV` on the doubles of integers is `Bc.cmpZ` (negated for `!=`, `!==`). -/
theorem fcmpV_cmp (hF : Sep.Bc.FpExact) {op : Nat} {m n : Int} {c : Bool} (em : Sep.Bc.Exact53 m)
    (en : Sep.Bc.Exact53 n) (hc : Sep.Bc.cmpZ op m n = some c) :
    fcmpV op (Sep.Bc.dblOfInt m) (Sep.Bc.dblOfInt n) = if op = Op.NE ∨ op = Sep.Op.SNE then !c else c := by
  have h := Sep.Bc.cmpZ_range hc
  have : op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 24 ∨ op = 25 ∨ op = 26 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Sep.Bc.cmpZ] at hc <;> simp at hc <;>
    (first | subst hc | obtain rfl : c = !decide (m = n) := by rw [hc, Bool.not_not]) <;>
    simp [fcmpV, Op.LT, Op.GT, Op.LE, Op.GE, Op.NE, Sep.Op.SNE, hF.lt _ _ em en, hF.lt _ _ en em,
      hF.le _ _ em en, hF.le _ _ en em, hF.eq _ _ em en]

/-- The boxed result of the unfused double comparison is the boolean `Bc.cmpZ` of the operands' numbers. -/
theorem dcn_res {op : Nat} {a b u0 u1 v w : BitVec 64}
    (hv : v = if fcmpV op u0 u1 then 1#64 else 0#64)
    (hw : w = if op = Op.NE ∨ op = Sep.Op.SNE then v ^^^ 1#64 else v)
    (hu : Sep.Bc.FpExact → ∀ m n, Sep.Bc.NumOf a m → Sep.Bc.NumOf b n →
      u0 = Sep.Bc.dblOfInt m ∧ u1 = Sep.Bc.dblOfInt n ∧ Sep.Bc.Exact53 m ∧ Sep.Bc.Exact53 n) :
    Sep.Bc.CmpRes op a b (w ||| V_FALSE) := by
  intro hF m n ha hb c hc
  obtain ⟨rfl, rfl, em, en⟩ := hu hF m n ha hb
  rw [fcmpV_cmp hF em en hc] at hv
  subst hv hw
  by_cases hn : op = Op.NE ∨ op = Sep.Op.SNE <;> simp only [hn, if_true, if_false] <;> cases c <;> decide

/-- The fused double comparison branches the way of `Bc.cmpZ` on the operands' numbers. -/
theorem dcf_dir {op nop F : Nat} {a b u0 u1 v : BitVec 64}
    (hF : F = if (nop = Sep.Op.JMP_IF_TRUE) ≠ (op = Op.NE ∨ op = Sep.Op.SNE) then BEQ else BNE)
    (hv : v = if fcmpV op u0 u1 then 1#64 else 0#64)
    (hu : Sep.Bc.FpExact → ∀ m n, Sep.Bc.NumOf a m → Sep.Bc.NumOf b n →
      u0 = Sep.Bc.dblOfInt m ∧ u1 = Sep.Bc.dblOfInt n ∧ Sep.Bc.Exact53 m ∧ Sep.Bc.Exact53 n) :
    (brCond F v 0 = true → Sep.Bc.CmpDir op a b (!decide (nop = Sep.Op.JMP_IF_TRUE))) ∧
    (brCond F v 0 = false → Sep.Bc.CmpDir op a b (decide (nop = Sep.Op.JMP_IF_TRUE))) := by
  constructor <;> intro h hF' m n ha hb c hc <;> obtain ⟨rfl, rfl, em, en⟩ := hu hF' m n ha hb <;>
    rw [fcmpV_cmp hF' em en hc] at hv <;> subst hv hF <;>
    by_cases hn : op = Op.NE ∨ op = Sep.Op.SNE <;> by_cases hj : nop = Sep.Op.JMP_IF_TRUE <;>
    simp only [hn, hj, if_true, if_false, ne_eq] at h ⊢ <;> cases c <;> simp_all [brCond, BEQ, BNE]
theorem exec_genBinopDCN {pc op k : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_DOUBLE) (ha : ¬ isDArith op) (hd : d = (k : Int) + 2) :
    exec (genBinop pc op d none) i s = exec (dblCN op k) i s := by
  subst hd
  have e1 : (k : Int) + 2 - 2 = k := by omega
  have e2 : (k : Int) + 2 - 1 = ((k + 1 : Nat) : Int) := by omega
  simp only [isDArith] at ha
  simp only [genBinop, exec_bind, exec_read, h1, show S_DOUBLE ≠ S_INT by decide, if_false, if_true, e1, e2,
    if_neg ha, dblCN, dcT, dblL, fcmp, dnT, fneg]
  by_cases hn : op = Op.NE ∨ op = Op.SNE <;>
  · simp only [hn, if_true, if_false, exec_bind, exec_pure]
    by_cases a1 : op = Op.LT
    · simp only [if_pos a1, exec_bind]
    by_cases a2 : op = Op.GT
    · simp only [if_neg a1, if_pos a2, exec_bind]
    by_cases a3 : op = Op.LE
    · simp only [if_neg a1, if_neg a2, if_pos a3, exec_bind]
    by_cases a4 : op = Op.GE
    · simp only [if_neg a1, if_neg a2, if_neg a3, if_pos a4, exec_bind]
    · simp only [if_neg a1, if_neg a2, if_neg a3, if_neg a4, exec_bind]

theorem exec_genBinopDCF {pc op k nop t : Nat} {d : Int} {i : JIn}
    (h1 : strategy i pc = S_DOUBLE) (ha : ¬ isDArith op) (hd : d = (k : Int) + 2) :
    ∃ F, BrF3 F ∧ F = (if (nop = Sep.Op.JMP_IF_TRUE) ≠ (op = Op.NE ∨ op = Sep.Op.SNE) then BEQ else BNE) ∧
      ∀ s, exec (genBinop pc op d (some (nop, t))) i s = exec (dblCF op k F t) i s := by
  refine ⟨if (nop = Sep.Op.JMP_IF_TRUE) ≠ (op = Op.NE ∨ op = Op.SNE) then BEQ else BNE,
    by split <;> (unfold BrF3; decide), rfl, fun s => ?_⟩
  subst hd
  have e1 : (k : Int) + 2 - 2 = k := by omega
  have e2 : (k : Int) + 2 - 1 = ((k + 1 : Nat) : Int) := by omega
  simp only [isDArith] at ha
  simp only [genBinop, exec_bind, exec_read, h1, show S_DOUBLE ≠ S_INT by decide, if_false, if_true, e1, e2,
    if_neg ha, dblCF, dcF, dblL, fcmp, Option.map_some, Option.some.injEq]
  by_cases a1 : op = Op.LT
  · simp only [if_pos a1, exec_bind]
  by_cases a2 : op = Op.GT
  · simp only [if_neg a1, if_pos a2, exec_bind]
  by_cases a3 : op = Op.LE
  · simp only [if_neg a1, if_neg a2, if_pos a3, exec_bind]
  by_cases a4 : op = Op.GE
  · simp only [if_neg a1, if_neg a2, if_neg a3, if_pos a4, exec_bind]
  · simp only [if_neg a1, if_neg a2, if_neg a3, if_neg a4, exec_bind]

open Std.Do in
theorem fcmp_spec (op : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ fcmp op ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold fcmp; repeat' split
  all_goals first
    | (rw [FLT_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ)
    | (rw [FLE_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ)
    | (rw [FEQ_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ)

open Std.Do in
theorem fneg_spec (op : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ fneg op ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold fneg; split
  · rw [XORI_eq 1 (by decide) (by decide)]; exact put_spec _ σ
  · mvcgen

open Std.Do in
theorem dnT_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dnT op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold dnT
  exact @jm_bind_spec _ _ _ _ (@fneg_spec op)
    (@jm_bind_spec _ _ _ _ (@boxBool_spec A3) (@storeStack_spec A3 (k : Int) AT_BOOL)) σ

open Std.Do in
theorem dcT_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dcT op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ _ _ (@fcmp_spec op) (@dnT_spec op k) σ

open Std.Do in
theorem dcF_spec (op F t : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dcF op F t ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ _ _ (@fcmp_spec op) (@jumpToPcUnless_spec F A3 ZERO t) σ

open Std.Do in
theorem dblL_spec (k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dblL k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ _ _ (@loadDouble_spec FT0 (k : Int)) (@loadDouble_spec FT1 ((k + 1 : Nat) : Int)) σ

theorem tyK_fcmp (op : Nat) : TyK (fcmp op) := by
  unfold fcmp; repeat' split
  all_goals exact tyK_put _

theorem tyK_fneg (op : Nat) : TyK (fneg op) := by
  unfold fneg; split
  · exact tyK_put _
  · exact tyK_pure

theorem tyK_dblL (k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k + 1 < 2 ^ 40) :
    (exec (dblL k) i s).2.stype = s.stype ∧ (exec (dblL k) i s).2.ssrc = s.ssrc ∧
      (exec (dblL k) i s).2.ltype = s.ltype := by
  simp only [dblL, exec_bind]
  obtain ⟨a1, a2, a3⟩ := tyK_loadDouble FT0 k i s (by omega)
  obtain ⟨b1, b2, b3⟩ := tyK_loadDouble FT1 (k + 1) i (exec (loadDouble FT0 (k : Int)) i s).2 (by omega)
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
theorem wp_fcmp {op : Nat} {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}
    (hs : StW s) (hc : CF i q s (exec (fcmp op) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      (∀ v : BitVec 64, Iris.BI.BIBase.pure (v = if fcmpV op (f FT0) (f FT1) then 1#64 else 0#64) -∗
        WP (AExpr.run ⟨ipc B (exec (fcmp op) i s).2.buf.length, updX x A3 v, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold fcmp at hc ⊢
  by_cases a1 : op = Op.LT
  · rw [if_pos a1] at hc ⊢
    iintro #Hc K
    iapply (wp_FLT_D (E := ⊤) (show A3 < 32 by decide) (show FT0 < 32 by decide) (show FT1 < 32 by decide)
      hs hc) $$ Hc
    iintro !>
    iapply K $$ %_ %(by (try dsimp only); rw [fcmpV, if_pos a1])
  rw [if_neg a1] at hc ⊢
  by_cases a2 : op = Op.GT
  · rw [if_pos a2] at hc ⊢
    iintro #Hc K
    iapply (wp_FLT_D (E := ⊤) (show A3 < 32 by decide) (show FT1 < 32 by decide) (show FT0 < 32 by decide)
      hs hc) $$ Hc
    iintro !>
    iapply K $$ %_ %(by (try dsimp only); rw [fcmpV, if_neg a1, if_pos a2])
  rw [if_neg a2] at hc ⊢
  by_cases a3 : op = Op.LE
  · rw [if_pos a3] at hc ⊢
    iintro #Hc K
    iapply (wp_FLE_D (E := ⊤) (show A3 < 32 by decide) (show FT0 < 32 by decide) (show FT1 < 32 by decide)
      hs hc) $$ Hc
    iintro !>
    iapply K $$ %_ %(by (try dsimp only); rw [fcmpV, if_neg a1, if_neg a2, if_pos a3])
  rw [if_neg a3] at hc ⊢
  by_cases a4 : op = Op.GE
  · rw [if_pos a4] at hc ⊢
    iintro #Hc K
    iapply (wp_FLE_D (E := ⊤) (show A3 < 32 by decide) (show FT1 < 32 by decide) (show FT0 < 32 by decide)
      hs hc) $$ Hc
    iintro !>
    iapply K $$ %_ %(by (try dsimp only); rw [fcmpV, if_neg a1, if_neg a2, if_neg a3, if_pos a4])
  rw [if_neg a4] at hc ⊢
  iintro #Hc K
  iapply (wp_FEQ_D (E := ⊤) (show A3 < 32 by decide) (show FT0 < 32 by decide) (show FT1 < 32 by decide)
    hs hc) $$ Hc
  iintro !>
  iapply K $$ %_ %(by (try dsimp only); rw [fcmpV, if_neg a1, if_neg a2, if_neg a3, if_neg a4])

theorem wp_fneg {op : Nat} {v : BitVec 64} (hv : v = 0#64 ∨ v = 1#64) {i : JIn} {q : Nat} {s : JS} {B : Addr}
    {x f : Nat → BitVec 64} {Φ : Byte → IP} (hs : StW s) (hc : CF i q s (exec (fneg op) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      (∀ w : BitVec 64, Iris.BI.BIBase.pure ((w = 0#64 ∨ w = 1#64) ∧
        w = if op = Op.NE ∨ op = Sep.Op.SNE then v ^^^ 1#64 else v) -∗
        WP (AExpr.run ⟨ipc B (exec (fneg op) i s).2.buf.length, updX x A3 w, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, updX x A3 v, f⟩) {{ Φ }} := by
  unfold fneg at hc ⊢
  by_cases hn : op = Op.NE ∨ op = Op.SNE
  · simp only [if_pos hn] at hc ⊢
    iintro #Hc K
    iapply (wp_XORI (E := ⊤) (show A3 < 32 by decide) (show A3 < 32 by decide) hs hc) $$ Hc
    iintro !>
    rw [updX_updX_same]
    iapply K $$ %(updX x A3 v A3 ^^^ BitVec.signExtend 64 (BitVec.ofInt 12 1))
      %(by rcases hv with rfl | rfl <;> simp [updX, A3] <;> decide)
  · simp only [if_neg hn] at hc ⊢
    simp only [exec_pure]
    iintro #Hc K
    iapply K $$ %v %⟨hv, rfl⟩

end

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

theorem pk_canonNan : PK (canonNan A3) := by unfold canonNan LUI SLLI; pk_tac
theorem pk_fcmp (op : Nat) : PK (fcmp op) := by unfold fcmp FLT_D FLE_D FEQ_D; pk_tac
theorem pk_fneg (op : Nat) : PK (fneg op) := by unfold fneg XORI; pk_tac

spec_holds wp_BinDA := by
  have hn : ¬ binFused ε.i pc op := fun h => by have := h.1; simp [isDArith_nc ha] at this
  rw [exec_BinN hb hfb hn] at hc ⊢
  simp only [exec_genBinopDA (k := st.length) (d := (st ++ [a, b]).length) (br := none) (i := ε.i) (s := s)
    h1 ha (by simp <;> omega)] at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hX := scrFW_dblX (op := op) (ls := ls) (st := st ++ [a, b]) (k := st.length) (by simp)
  unfold dblA at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (@dblX_spec op st.length) (@dblT_spec st.length) hs hc
  have s1 := (ext_exec (@dblX_spec op st.length) ε.i hs).sw
  have eT := ext_exec (@dblT_spec st.length) ε.i s1
  have ty := tyK_dblX op st.length ε.i s (by omega)
  obtain ⟨p1, p2, p3, p4⟩ := hX.2.1 ε.i s
  have W := hX.2.2 (Φ := Φ) (q := q) (f := f) hls (by simp; omega) hV.virt hs c0 hr
  simp only [exec_bind] at c1 eT ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (dblX op st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 W ty eT p1 p2 p3 p4
  rw [hs2]
  iapply W $$ Hj R
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩ R
    unfold KDP
    iapply D $$ %(eT.guards_ne hg) %x' %f' %⟨hr'.1, hf.trans hf'⟩ R
  · iintro %x' %f' %⟨hr', hf', hP⟩ R
    replace hf := hf.trans hf'
    ihave %hta := tyOk_notD (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length) (v := a) (by simp) $$ Ht
    ihave %htb := tyOk_notD (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length + 1) (v := b) (by simp) $$ Ht
    ihave %hia := tyOk_isInt (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length) (v := a) (by simp) $$ Ht
    ihave %hib := tyOk_isInt (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length + 1) (v := b) (by simp) $$ Ht
    have hDQ : ∀ r, (x' A3 < INT_BOX → r = x' A3) → DQ op a b r := by
      intro r hrx hF m n hm hn w hw hi
      obtain ⟨la, em⟩ := ldV_numOf hF hm (fun e => hta e) (fun e => hia e)
      obtain ⟨lb, en⟩ := ldV_numOf hF hn (fun e => htb e) (fun e => hib e)
      have hx := hP (by simp) _ _ (by simpa using la) (by simpa using lb)
      have hE := hF.arith_eqZ em en hw hi
      have hx' : x' A3 = Bc.dblOfInt w := by
        rw [hx]
        rcases Bc.arith_some hw with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · rw [dOpV, if_pos (by rw [e]; rfl)]; exact hE.1 e
        · rw [dOpV, if_neg (by rw [e]; decide), if_pos (by rw [e]; rfl)]; exact hE.2.1 e
        · rw [dOpV, if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_pos (by rw [e]; rfl)]
          exact hE.2.2.1 e
        · rw [dOpV, if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), if_neg (by rw [e]; decide)]
          exact hE.2.2.2 e
        · exfalso; subst e; simp [isDArith, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV] at ha
      have hl := Bc.lt_canon w hi
      right
      rw [hrx (by rw [hx']; generalize Bc.dblOfInt w = d at hl; simp only [INT_BOX]; bv_omega), hx']
    unfold dblT at c1 ⊢
    obtain ⟨c2, c3⟩ := CF.bindK (@canonNan_spec A3) (@storeStack_spec A3 (st.length : Int) AT_DOUBLE) s1 c1
    have s3 := (ext_exec (@canonNan_spec A3) ε.i s1).sw
    have ty3 := tyK_canonNan ε.i s2
    obtain ⟨q1, q2, q3, q4⟩ := pk_canonNan ε.i s2
    simp only [exec_bind]
    obtain ⟨s4, hs4⟩ : ∃ s4, (exec (canonNan A3) ε.i s2).2 = s4 := ⟨_, rfl⟩
    rw [hs4] at c3 s3 ty3 q1 q2 q3 q4
    iapply (wp_canonNan (x := x') (f := f') hr'.1.2.2.2.1 s1 c2) $$ Hc
    iintro !> %v %hv
    have hQ := hDQ v hv.2
    rw [hs4]
    have hv4 : s4.virt = true := q4.trans (p4.trans hV.virt)
    rw [exec_storeStack (show A3 < 32 by decide) _ (by unfold SmallS; omega)] at c3 ⊢
    simp only [ssW, hv4, if_true, true_and, Int.toNat_natCast, ite_min, q1, q2, q3, p1, p2, p3] at c3 ⊢
    have hC := CF.app' s3 (ws := [wMV (preg st.length) A3]) (by simp) (by rfl) (by rfl) c3
    generalize hx1 : updX x' A3 v = x1
    have hv1 : x1 A3 = v := by rw [← hx1]; simp [updX, A3]
    have hr1 : RegsOk ε x1 ls := hx1 ▸ hr'.1.upd (show A3 ∈ callerSaved by decide) _
    rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
    ihave R := jResP_pop $$ R
    ihave R := jResP_pop $$ R
    ihave R := jResP_agree (y := x1) (fun k _ _ => by rw [← hx1, updX_ne _ _ _ _ (nA3 k)]) $$ R
    iapply (wp_pushV (pk := s.pkind) (pa := s.parg) (pb := s.pb) (st := st) (rs := A3) (show A3 < 32 by decide)
      hC (by have := hV.pb; simp only [NPOOL]; omega) (by have := hV.pk; omega) (by have := hV.pa; omega)) $$ Hj R []
    · imodintro; rw [hv1]; iapply (isNum_valOk (isNum_of_lt hv.1))
    iintro !> R
    unfold KFP
    simp only [List.length_append, List.length_cons, List.length_nil]
    iapply K $$ %_ %f' %ls %(st ++ [_]) %⟨hr1.upd (preg_cs _) _, hf, hls, by simp, rfl, _, hv1 ▸ hQ, rfl⟩ [] R HV
    iapply (tyOk_pushT (s := s4) (t := AT_DOUBLE) (by simp) (by simp) (by simp))
    isplit
    · iapply (tyOk_congr (s := s) (ty3.1.trans ty.1) (ty3.2.1.trans ty.2.1)
        (ty3.2.2.trans ty.2.2))
      iapply tyOk_pop
      iapply tyOk_pop $$ Ht
    · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)) (hd := fun _ => hv1 ▸ not_isInt_of_lt hv.1))

spec_holds wp_BinDC := by
  rw [exec_BinN hb hfb hn] at hc ⊢
  simp only [exec_genBinopDCN (k := st.length) (d := (st ++ [a, b]).length) (i := ε.i) (s := s)
    h1 ha (by simp <;> omega)] at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hX := scrFW_dblL (ls := ls) (st := st ++ [a, b]) (k := st.length) (by simp)
  unfold dblCN at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (@dblL_spec st.length) (@dcT_spec op st.length) hs hc
  have s1 := (ext_exec (@dblL_spec st.length) ε.i hs).sw
  have eT := ext_exec (@dcT_spec op st.length) ε.i s1
  have ty := tyK_dblL st.length ε.i s (by omega)
  obtain ⟨p1, p2, p3, p4⟩ := hX.2.1 ε.i s
  have W := hX.2.2 (Φ := Φ) (q := q) (f := f) hls (by simp; omega) hV.virt hs c0 hr
  simp only [exec_bind] at c1 eT ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (dblL st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 W ty eT p1 p2 p3 p4
  rw [hs2]
  iapply W $$ Hj R
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩ R
    unfold KDP
    iapply D $$ %(eT.guards_ne hg) %x' %f' %⟨hr'.1, hf.trans hf'⟩ R
  · iintro %x' %f' %⟨hr', hf', hP⟩ R
    replace hf := hf.trans hf'
    ihave %hta := tyOk_notD (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length) (v := a) (by simp) $$ Ht
    ihave %htb := tyOk_notD (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length + 1) (v := b) (by simp) $$ Ht
    ihave %hia := tyOk_isInt (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length) (v := a) (by simp) $$ Ht
    ihave %hib := tyOk_isInt (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length + 1) (v := b) (by simp) $$ Ht
    have hu : Sep.Bc.FpExact → ∀ m n, Sep.Bc.NumOf a m → Sep.Bc.NumOf b n →
        f' FT0 = Sep.Bc.dblOfInt m ∧ f' FT1 = Sep.Bc.dblOfInt n ∧ Sep.Bc.Exact53 m ∧ Sep.Bc.Exact53 n :=
      fun hF m n hm hn => by
        obtain ⟨la, em⟩ := ldV_numOf hF hm (fun e => hta e) (fun e => hia e)
        obtain ⟨lb, en⟩ := ldV_numOf hF hn (fun e => htb e) (fun e => hib e)
        refine ⟨?_, ?_, em, en⟩
        · rcases la with ⟨t, i, e⟩ | ⟨t, i, e⟩
          · rw [e]; simpa using hP.1 (by simpa using t) (by simpa using i)
          · rw [e]; simpa using hP.2.2.1 (by simpa using t) (by simpa using i)
        · rcases lb with ⟨t, i, e⟩ | ⟨t, i, e⟩
          · rw [e]; simpa using hP.2.1 (by simpa using t) (by simpa using i)
          · rw [e]; simpa using hP.2.2.2 (by simpa using t) (by simpa using i)
    unfold dcT at c1 ⊢
    obtain ⟨c2, c3⟩ := CF.bindK (@fcmp_spec op) (@dnT_spec op st.length) s1 c1
    have s3 := (ext_exec (@fcmp_spec op) ε.i s1).sw
    have ty3 := tyK_fcmp op ε.i s2
    obtain ⟨q1, q2, q3, q4⟩ := pk_fcmp op ε.i s2
    simp only [exec_bind]
    obtain ⟨s4, hs4⟩ : ∃ s4, (exec (fcmp op) ε.i s2).2 = s4 := ⟨_, rfl⟩
    rw [hs4] at c3 s3 ty3 q1 q2 q3 q4
    iapply (wp_fcmp (x := x') (f := f') s1 c2) $$ Hc
    iintro %v %hvv
    have hv : v = 0#64 ∨ v = 1#64 := by rw [hvv]; split <;> simp
    rw [hs4]
    unfold dnT at c3 ⊢
    obtain ⟨c4, c5⟩ := CF.bindK (@fneg_spec op)
      (fun σ => @jm_bind_spec _ _ (boxBool A3) (storeStack A3 (st.length : Int) AT_BOOL) (@boxBool_spec A3)
        (@storeStack_spec A3 (st.length : Int) AT_BOOL) σ) s3 c3
    have s5 := (ext_exec (@fneg_spec op) ε.i s3).sw
    have ty5 := tyK_fneg op ε.i s4
    obtain ⟨r1, r2, r3, r4⟩ := pk_fneg op ε.i s4
    simp only [exec_bind] at c5 ⊢
    obtain ⟨s6, hs6⟩ : ∃ s6, (exec (fneg op) ε.i s4).2 = s6 := ⟨_, rfl⟩
    rw [hs6] at c5 s5 ty5 r1 r2 r3 r4
    iapply (wp_fneg (x := x') (f := f') hv s3 c4) $$ Hc
    iintro %w %⟨hw, hw'⟩
    rw [hs6]
    have hv6 : s6.virt = true := r4.trans (q4.trans (p4.trans hV.virt))
    rw [exec_boxBool (show A3 < 32 by decide)] at c5 ⊢
    rw [exec_storeStack (show A3 < 32 by decide) _ (by unfold SmallS; simp; omega)] at c5 ⊢
    simp only [ssW, hv6, if_true, true_and, Int.toNat_natCast, ite_min, r1, r2, r3, q1, q2, q3, p1, p2, p3]
      at c5 ⊢
    have hC := CF.app' s5 (ws := [(Instr.or (rg A3) (rg A3) (rg S3)).encode] ++ [wMV (preg st.length) A3])
      (by simp) (by rfl) (by rfl) c5
    obtain ⟨cb, cs⟩ := Seg.append.1 hC
    iapply (wp_seg (fun s => by rw [OR_eq (show A3 < 32 by decide) (show A3 < 32 by decide)
      (show S3 < 32 by decide), exec_put])
      (fun s hs hc => wp_OR (show A3 < 32 by decide) (show A3 < 32 by decide) (show S3 < 32 by decide) hs hc)
      cb (Nat.le_of_lt (Seg.lt cb))) $$ Hc
    iintro !>
    have e : updX (updX x' A3 w) A3 (updX x' A3 w A3 ||| updX x' A3 w S3) = updX x' A3 (w ||| V_FALSE) := by
      rw [updX_updX_same, show updX x' A3 w S3 = x' S3 by simp [updX, A3, S3],
        show x' S3 = V_FALSE from hr'.1.2.2.2.2.1]
      simp [updX, A3]
    rw [e]
    generalize hx1 : updX x' A3 (w ||| V_FALSE) = x1
    have hv' : x1 A3 = w ||| V_FALSE := by rw [← hx1]; simp [updX, A3]
    have hr1 : RegsOk ε x1 ls := hx1 ▸ hr'.1.upd (show A3 ∈ callerSaved by decide) _
    rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
    ihave R := jResP_pop $$ R
    ihave R := jResP_pop $$ R
    ihave R := jResP_agree (y := x1) (fun k _ _ => by rw [← hx1, updX_ne _ _ _ _ (nA3 k)]) $$ R
    iapply (wp_pushV (pk := s.pkind) (pa := s.parg) (pb := s.pb) (st := st) (rs := A3) (show A3 < 32 by decide)
      cs (by have := hV.pb; simp only [NPOOL]; omega) (by have := hV.pk; omega) (by have := hV.pa; omega)) $$ Hj R []
    · imodintro; rw [hv']; iapply (special_valOk (boxBool_special hw))
    iintro !> R
    unfold KFP
    simp only [List.length_append, List.length_cons, List.length_nil]
    iapply K $$ %_ %f' %ls %(st ++ [_]) %⟨hr1.upd (preg_cs _) _, hf, hls, by simp, rfl, _,
      ⟨by rw [hv']; exact isBool_of (boxBool_tf hw), by rw [hv']; exact dcn_res hvv hw' hu⟩, rfl⟩ [] R HV
    iapply (tyOk_pushT (s := s6) (t := AT_BOOL) (by simp) (by simp) (by simp))
    isplit
    · iapply (tyOk_congr (s := s) (ty5.1.trans (ty3.1.trans ty.1)) (ty5.2.1.trans (ty3.2.1.trans ty.2.1))
        (ty5.2.2.trans (ty3.2.2.trans ty.2.2)))
      iapply tyOk_pop
      iapply tyOk_pop $$ Ht
    · rw [hv']
      iapply (tyV_triv (by decide) (fun _ => boxBool_tf hw))

spec_holds wp_BinDF := by
  have hcp : isCompare op = true := hu.1
  have ha : ¬ isDArith op := fun h => by simp [isDArith_nc h] at hcp
  rw [exec_BinF hb hfb hu] at hc ⊢
  rw [KF_pcMap, KDP_pcMap]
  replace hc : CF ε.i q s (exec (genBinop pc op (st ++ [a, b]).length
    (some (ε.i.fc.byte (pc + 1), ε.i.fc.u16 (pc + 2)))) ε.i s).2 := hc
  obtain ⟨F, hF3, hFe, e⟩ := exec_genBinopDCF (k := st.length) (d := (st ++ [a, b]).length) (i := ε.i) (pc := pc)
    (nop := ε.i.fc.byte (pc + 1)) (t := ε.i.fc.u16 (pc + 2)) h1 ha (by simp <;> omega)
  simp only [e] at hc ⊢
  iintro #Hj D K KJ #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hX := scrFW_dblL (ls := ls) (st := st ++ [a, b]) (k := st.length) (by simp)
  unfold dblCF at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (@dblL_spec st.length) (@dcF_spec op F (ε.i.fc.u16 (pc + 2))) hs hc
  have s1 := (ext_exec (@dblL_spec st.length) ε.i hs).sw
  have eT := ext_exec (@dcF_spec op F (ε.i.fc.u16 (pc + 2))) ε.i s1
  have ty := tyK_dblL st.length ε.i s (by omega)
  have W := hX.2.2 (Φ := Φ) (q := q) (f := f) hls (by simp; omega) hV.virt hs c0 hr
  have hh2 : (exec (dblL st.length) ε.i s).2.head = s.head := by
    simp only [dblL, exec_bind]
    rw [head_exec (fun hd => HK.loadDouble_spec hd _ _), head_exec (fun hd => HK.loadDouble_spec hd _ _)]
  simp only [exec_bind] at c1 eT ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (dblL st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 W ty eT hh2
  rw [hs2]
  iapply W $$ Hj R
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩ R
    unfold KDP
    iapply D $$ %(eT.guards_ne hg) %x' %f' %⟨hr'.1, hf.trans hf'⟩ R
  · iintro %x' %f' %⟨hr', hf', hP⟩ R
    replace hf := hf.trans hf'
    ihave %hta := tyOk_notD (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length) (v := a) (by simp) $$ Ht
    ihave %htb := tyOk_notD (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length + 1) (v := b) (by simp) $$ Ht
    ihave %hia := tyOk_isInt (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length) (v := a) (by simp) $$ Ht
    ihave %hib := tyOk_isInt (s := s) (ls := ls) (st := st ++ [a, b]) (k := st.length + 1) (v := b) (by simp) $$ Ht
    have hu : Sep.Bc.FpExact → ∀ m n, Sep.Bc.NumOf a m → Sep.Bc.NumOf b n →
        f' FT0 = Sep.Bc.dblOfInt m ∧ f' FT1 = Sep.Bc.dblOfInt n ∧ Sep.Bc.Exact53 m ∧ Sep.Bc.Exact53 n :=
      fun hF m n hm hn => by
        obtain ⟨la, em⟩ := ldV_numOf hF hm (fun e => hta e) (fun e => hia e)
        obtain ⟨lb, en⟩ := ldV_numOf hF hn (fun e => htb e) (fun e => hib e)
        refine ⟨?_, ?_, em, en⟩
        · rcases la with ⟨t, i, e⟩ | ⟨t, i, e⟩
          · rw [e]; simpa using hP.1 (by simpa using t) (by simpa using i)
          · rw [e]; simpa using hP.2.2.1 (by simpa using t) (by simpa using i)
        · rcases lb with ⟨t, i, e⟩ | ⟨t, i, e⟩
          · rw [e]; simpa using hP.2.1 (by simpa using t) (by simpa using i)
          · rw [e]; simpa using hP.2.2.2 (by simpa using t) (by simpa using i)
    unfold dcF at c1 ⊢
    obtain ⟨c2, c3⟩ := CF.bindK (@fcmp_spec op) (@jumpToPcUnless_spec F A3 ZERO (ε.i.fc.u16 (pc + 2))) s1 c1
    have s3 := (ext_exec (@fcmp_spec op) ε.i s1).sw
    have ty3 := tyK_fcmp op ε.i s2
    have hh4 : (exec (fcmp op) ε.i s2).2.head = s.head := by
      rw [← hh2]; unfold fcmp; repeat' split
      all_goals first
        | (rw [FLT_D_eq (by decide) (by decide) (by decide), exec_put])
        | (rw [FLE_D_eq (by decide) (by decide) (by decide), exec_put])
        | (rw [FEQ_D_eq (by decide) (by decide) (by decide), exec_put])
    simp only [exec_bind]
    obtain ⟨s4, hs4⟩ : ∃ s4, (exec (fcmp op) ε.i s2).2 = s4 := ⟨_, rfl⟩
    rw [hs4] at c3 s3 ty3 hh4
    iapply (wp_fcmp (x := x') (f := f') s1 c2) $$ Hc
    iintro %v %hvv
    have hD := dcf_dir hFe hvv hu
    have e1 : updX x' A3 v A3 = v := by simp [updX, A3]
    have e2 : updX x' A3 v ZERO = 0 := by simp only [updX, ZERO, A3]; simpa using hr'.1.1
    rw [hs4]
    rw [show st ++ [a, b] = (st ++ [a]) ++ [b] by simp] at *
    ihave R := jResP_pop $$ R
    ihave R := (jResP_pop (v := a)).trans (jResP_to hpb) $$ R
    iapply (wp_cjTail (show A3 < 32 by decide) (show ZERO < 32 by decide) hF3
      (hr'.1.upd (show A3 ∈ callerSaved by decide) _) hf hls hd s3 hh4 c3
      (fun h => ⟨⟨rfl, by simp⟩, hD.1 (by rwa [e1, e2] at h)⟩)
      (fun h => ⟨⟨rfl, by simp⟩, hD.2 (by rwa [e1, e2] at h)⟩)) $$ Hj K KJ [] R HV
    iapply (tyOk_congr (s := s) (ty3.1.trans ty.1) (ty3.2.1.trans ty.2.1) (ty3.2.2.trans ty.2.2))
    iapply tyOk_pop
    iapply tyOk_pop $$ Ht

end

end SafeJIT.Jit
