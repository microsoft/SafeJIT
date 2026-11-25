import SafeJIT.RV.Jit.Intf.Facts
import SafeJIT.RV.Jit.Ops
import SafeJIT.RV.Jit.ArrOps
import SafeJIT.RV.Jit.Cond

set_option linter.unusedSectionVars false

/-!
# The checks of the loop facts

`checkFacts f` loads each local with a fact, checks its tag (and for arrays the object kind), and
deoptimizes if the fact doesn't hold; afterwards the local types are the facts.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## The code of a check -/

/-- The check of an int or double tag. -/
def ckS (F : Nat) : JM Unit := SRLI T0 A0 48 >>= fun _ => deoptIf F T0 S4
/-- The check of a boolean. -/
def ckB : JM Unit :=
  SRLI T0 A0 48 >>= fun _ => XOR T0 A0 S3 >>= fun _ => SLTIU T0 T0 2 >>= fun _ => deoptIf BEQ T0 ZERO
/-- The check of the object kind of an array (`gaTy` without the refinement). -/
def gaTy0 (r : Nat) : JM Unit :=
  LWU T0 r AR_TYPE >>= fun _ => ADDI T1 ZERO OBJ_ARRAY >>= fun _ => deoptIf BNE T0 T1
/-- The check of an array. -/
def ckA : JM Unit := gaTag A0 >>= fun _ => gaMask A0 >>= fun _ => gaTy0 A0

/-- The check of fact `t`, after the local is loaded into `A0`. -/
def ckT (t : Nat) : JM Unit :=
  if t = AT_INT then ckS BNE else if t = AT_DOUBLE then ckS BGEU else if t = AT_BOOL then ckB else ckA

theorem exec_checkOne (l t : Nat) (i : JIn) (s : JS) :
    exec (checkOne l t) i s =
      ((), { (exec (ckT t) i (exec (loadLocal A0 l) i s).2).2 with
        ltype := (exec (ckT t) i (exec (loadLocal A0 l) i s).2).2.ltype.set l t }) := by
  unfold checkOne ckT
  by_cases h1 : t = AT_INT
  · simp only [if_pos h1]; rfl
  by_cases h2 : t = AT_DOUBLE
  · simp only [if_neg h1, if_pos h2]; rfl
  by_cases h3 : t = AT_BOOL
  · simp only [if_neg h1, if_neg h2, if_pos h3]; rfl
  · simp only [if_neg h1, if_neg h2, if_neg h3]; rfl

section
open Std.Do
theorem ckS_spec (F : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ ckS F ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold ckS; mvcgen
theorem ckB_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ ckB ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold ckB
  rw [XOR_eq (by decide) (by decide) (by decide), SLTIU_eq _ (by decide) (by decide)]
  mvcgen
theorem gaTy0_spec (r : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ gaTy0 r ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold gaTy0; mvcgen
theorem ckA_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ ckA ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold ckA
  exact jm_bind_spec _ _ (gaTag_spec A0) (fun σ => jm_bind_spec _ _ (gaMask_spec A0) (gaTy0_spec A0) σ) σ
theorem ckT_spec (t : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ ckT t ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold ckT
  split
  · exact ckS_spec _ σ
  split
  · exact ckS_spec _ σ
  split
  · exact ckB_spec σ
  · exact ckA_spec σ

theorem srli0_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ SRLI T0 A0 48 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen
theorem xorB_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ XOR T0 A0 S3 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  rw [XOR_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ
theorem sltiuB_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ SLTIU T0 T0 2 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  rw [SLTIU_eq _ (by decide) (by decide)]; exact put_spec _ σ
theorem ckB23_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ (SLTIU T0 T0 2 >>= fun _ => deoptIf BEQ T0 ZERO)
    ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := jm_bind_spec _ _ sltiuB_spec (fun σ => deoptIf_spec _ _ _ σ) σ
theorem ckB123_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ (XOR T0 A0 S3 >>= fun _ => SLTIU T0 T0 2 >>= fun _ =>
    deoptIf BEQ T0 ZERO) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := jm_bind_spec _ _ xorB_spec ckB23_spec σ
theorem lwuA_spec (r : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ LWU T0 r AR_TYPE ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen
theorem addiA_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ ADDI T1 ZERO OBJ_ARRAY ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen
theorem gaTy12_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ (ADDI T1 ZERO OBJ_ARRAY >>= fun _ => deoptIf BNE T0 T1)
    ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by mvcgen
theorem gaMT0_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ (gaMask A0 >>= fun _ => gaTy0 A0) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  jm_bind_spec _ _ (gaMask_spec A0) (gaTy0_spec A0) σ
end

/-! ## Facts about the values -/

section
variable [G : EngineGS] [HG : HeapGS]

theorem ltV_set {lt : List Nat} {ls : List (BitVec 64)} {l t : Nat} {v : BitVec 64} (hv : ls[l]? = some v) :
    ltV lt ls ⊢ □ tyV t v -∗ ltV (lt.set l t) ls := by
  unfold ltV
  iintro #H #Ht; iintro !> %j %w %hw
  by_cases hj : j = l
  · subst hj
    rw [hv] at hw; cases hw
    by_cases hl : j < lt.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hl, Option.getD_some]; iexact Ht
    · rw [List.set_eq_of_length_le (by omega)]
      iapply H $$ %j %v %hv
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj), ← List.getD_eq_getElem?_getD]
    iapply H $$ %j %w %hw

end

/-! ## The checks -/

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.wp_epi.Stmt]
variable [Holds SafeJIT.Jit.wp_boxWr.Stmt]
variable [Holds SafeJIT.Jit.wp_ld1.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_rtCall.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable [Holds SafeJIT.Sep.rt_get_length_spec.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

theorem wp_ckS {F t : Nat} (hF : BrF3 F) (ht1 : t ≠ AT_ARRAY) (ht2 : t ≠ AT_BOOL) (hti : t = AT_INT → F = BNE)
    (htd : t = AT_DOUBLE → F = BGEU) (hr : RegsOk ε x ls)
    (hs : StW s) (hc : CF ε.i q s (exec (ckS F) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗
      ((∀ x', ⌜RegsOk ε x' ls ∧ (exec (ckS F) ε.i s).2.guards ≠ []⌝ -∗ jRes ε Φ ls st -∗
          WP (AExpr.run ⟨ipc ε.B q, x', f⟩) {{ Φ }}) ∧
       (∀ x', ⌜RegsOk ε x' ls⌝ -∗ □ tyV t (x A0) -∗ jRes ε Φ ls st -∗
          WP (AExpr.run ⟨ipc ε.B (exec (ckS F) ε.i s).2.buf.length, x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold ckS at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK srli0_spec (fun σ => deoptIf_spec _ _ _ σ) hs hc
  have s1 := (ext_exec srli0_spec ε.i hs).sw
  simp only [exec_bind]
  iintro #Hj R K
  ihave #Hc := jCtx_code $$ Hj
  iapply (wp_SRLI (show T0 < 32 by decide) (show A0 < 32 by decide) (by decide) hs c0) $$ Hc
  iintro !>
  iapply (wp_deoptIf (show T0 < 32 by decide) (show S4 < 32 by decide) hF s1 c1) $$ Hc
  iintro !>
  have hr1 := hr.upd (show T0 ∈ callerSaved by decide) (x A0 >>> BitVec.ofInt 6 (48 : Int))
  split
  · icases K with ⟨K, -⟩
    iapply K $$ %_ %⟨hr1, deoptIf_guards' c1⟩ R
  · rename_i hb
    icases K with ⟨-, K⟩
    ihave #Ht : □ tyV t (x A0) $$ []
    · imodintro
      iapply (tyV_triv ht1 (fun h => absurd h ht2) (fun h => by
        have e4 := hr.2.2.2.2.2.1
        rw [hti h] at hb
        have hb' : x A0 >>> 48 = BitVec.ofInt 64 TAG_INT := by
          simpa [brCond, BNE, updX, e4, show S4 ≠ T0 by decide, show T0 ≠ 0 by decide] using hb
        unfold Sep.Bc.IsInt
        rw [hb']; decide) (fun h => by
        have e4 := hr.2.2.2.2.2.1
        rw [htd h] at hb
        have hb' : x A0 >>> 48 < BitVec.ofInt 64 TAG_INT := by
          simpa [brCond, BGEU, updX, e4, show S4 ≠ T0 by decide, show T0 ≠ 0 by decide] using hb
        unfold Sep.Bc.IsInt; intro h'; rw [h'] at hb'; exact absurd hb' (by decide)))
    iapply K $$ %_ %hr1 Ht R

theorem wp_ckB (hr : RegsOk ε x ls) (hs : StW s) (hc : CF ε.i q s (exec ckB ε.i s).2) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls st -∗
      ((∀ x', ⌜RegsOk ε x' ls ∧ (exec ckB ε.i s).2.guards ≠ []⌝ -∗ jRes ε Φ ls st -∗
          WP (AExpr.run ⟨ipc ε.B q, x', f⟩) {{ Φ }}) ∧
       (∀ x', ⌜RegsOk ε x' ls⌝ -∗ □ tyV AT_BOOL (x A0) -∗ jRes ε Φ ls st -∗
          WP (AExpr.run ⟨ipc ε.B (exec ckB ε.i s).2.buf.length, x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold ckB at hc ⊢
  have p0 := srli0_spec; have p1 := xorB_spec; have p2 := sltiuB_spec
  have p23 := ckB23_spec; have p123 := ckB123_spec
  obtain ⟨c0, c1⟩ := CF.bindK p0 p123 hs hc
  have s1 := (ext_exec p0 ε.i hs).sw
  obtain ⟨c1, c2⟩ := CF.bindK p1 p23 s1 c1
  have s2 := (ext_exec p1 ε.i s1).sw
  obtain ⟨c2, c3⟩ := CF.bindK p2 (fun σ => deoptIf_spec _ _ _ σ) s2 c2
  have s3 := (ext_exec p2 ε.i s2).sw
  simp only [exec_bind]
  iintro #Hj R K
  ihave #Hc := jCtx_code $$ Hj
  iapply (wp_SRLI (show T0 < 32 by decide) (show A0 < 32 by decide) (by decide) hs c0) $$ Hc
  iintro !>
  iapply (wp_XOR (show T0 < 32 by decide) (show A0 < 32 by decide) (show S3 < 32 by decide) s1 c1) $$ Hc
  iintro !>
  iapply (wp_SLTIU (show T0 < 32 by decide) (show T0 < 32 by decide) s2 c2) $$ Hc
  iintro !>
  iapply (wp_deoptIf (show T0 < 32 by decide) (show ZERO < 32 by decide) (by unfold BrF3; decide) s3 c3) $$ Hc
  iintro !>
  generalize hx1 : updX x T0 (x A0 >>> BitVec.ofInt 6 (48 : Int)) = x1
  have hr1 : RegsOk ε x1 ls := hx1 ▸ hr.upd (show T0 ∈ callerSaved by decide) _
  have eA : x1 A0 = x A0 := by rw [← hx1]; exact updX_ne _ _ _ _ (by decide)
  have e3 : x1 S3 = V_FALSE := by rw [← hx1, updX_ne _ _ _ _ (by decide)]; exact hr.2.2.2.2.1
  have e0 : ∀ c : BitVec 64, updX x1 T0 c ZERO = 0 := fun c => by
    rw [updX_ne _ _ _ _ (by decide)]; exact hr1.1
  have hr2 : ∀ c, RegsOk ε (updX x1 T0 c) ls := fun c => hr1.upd (show T0 ∈ callerSaved by decide) _
  simp only [updX_updX_same, updX_same _ T0 _ (show T0 ≠ 0 by decide), e0, eA, e3]
  by_cases hv : x A0 = V_TRUE ∨ x A0 = V_FALSE
  · rw [if_pos ((bool_iff _).2 hv)]
    simp only [brCond, BEQ, ZERO]; rw [if_neg (by decide)]
    icases K with ⟨-, K⟩
    ihave #Ht : □ tyV AT_BOOL (x A0) $$ []
    · imodintro; iapply (tyV_triv (by decide) (fun _ => hv))
    iapply K $$ %_ %(hr2 _) Ht R
  · rw [if_neg (fun h => hv ((bool_iff _).1 h))]
    simp only [brCond, BEQ, ZERO]; rw [if_pos (by decide)]
    icases K with ⟨K, -⟩
    iapply K $$ %_ %⟨hr2 _, deoptIf_guards' c3⟩ R

theorem wp_gaTy0 {r : Nat} {p : Addr} {kd : Kind} {dq : DFrac} {B : Addr} {i : JIn} (h1 : r < 32)
    (hx0 : x 0 = 0) (hp : x r = p) (hs : StW s) (hc : CF i q s (exec (gaTy0 r) i s).2) :
    ⊢ codeAt B (compile i).buf -∗ objAt p kd -∗ ptsN p dq rwPerm 4 kd.code -∗
      (ptsN p dq rwPerm 4 kd.code -∗ ▷ (if kd = .arr then
          WP (AExpr.run ⟨ipc B (exec (gaTy0 r) i s).2.buf.length, gaTyX x kd, f⟩) {{ Φ }}
         else WP (AExpr.run ⟨ipc B q, gaTyX x kd, f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold gaTy0 at hc ⊢
  have p0 := lwuA_spec r; have p1 := addiA_spec; have p12 := gaTy12_spec
  obtain ⟨c0, c1⟩ := CF.bindK p0 p12 hs hc
  have s1 := (ext_exec p0 i hs).sw
  obtain ⟨c1, c2⟩ := CF.bindK p1 (fun σ => deoptIf_spec BNE T0 T1 σ) s1 c1
  have s2 := (ext_exec p1 i s1).sw
  simp only [exec_bind]
  iintro #Hc #Ho Hp K
  ihave %hpa := objAt_pure $$ Ho
  iapply (wp_LWU (show T0 < 32 by decide) h1 hs c0 (by rw [hp]; simp [AR_TYPE]) (by omega) rfl) $$ Hc Hp
  iintro !> Hp
  ihave K := K $$ Hp
  iapply (wp_ADDI (by decide) (by decide) s1 c1) $$ Hc
  iintro !>
  iapply (wp_deoptIf (show T0 < 32 by decide) (show T1 < 32 by decide) (by unfold BrF3; decide) s2 c2) $$ Hc
  iintro !>
  simp only []
  rw [updX_ne _ _ _ _ (by decide), updX_same _ _ _ (by decide), updX_same _ _ _ (by decide),
    updX_ne _ _ _ _ (by decide), show x ZERO = 0 from hx0]
  have e1 : (0 : BitVec 64) + (BitVec.ofInt 12 OBJ_ARRAY).signExtend 64 = 1#64 := by decide
  rw [e1]
  unfold gaTyX
  by_cases ht : kd = .arr
  · rw [if_pos ht]
    simp only [brCond, BNE]
    rw [if_neg (by rw [code_arr.2 ht]; decide)]
    iexact K
  · rw [if_neg ht]
    simp only [brCond, BNE]
    rw [if_pos (by simpa using mt code_arr.1 ht)]
    iexact K

theorem wp_ckA (hr : RegsOk ε x ls) (hs : StW s) (hc : CF ε.i q s (exec ckA ε.i s).2) :
    ⊢ jCtx ε Φ -∗ □ valOk (x A0) -∗ jRes ε Φ ls st -∗
      ((∀ x', ⌜RegsOk ε x' ls ∧ (exec ckA ε.i s).2.guards ≠ []⌝ -∗ jRes ε Φ ls st -∗
          WP (AExpr.run ⟨ipc ε.B q, x', f⟩) {{ Φ }}) ∧
       (∀ x', ⌜RegsOk ε x' ls⌝ -∗ □ tyV AT_ARRAY (x A0) -∗ jRes ε Φ ls st -∗
          WP (AExpr.run ⟨ipc ε.B (exec ckA ε.i s).2.buf.length, x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold ckA at hc ⊢
  have pMT := gaMT0_spec
  obtain ⟨c0, c1⟩ := CF.bindK (gaTag_spec A0) pMT hs hc
  have s1 := (ext_exec (gaTag_spec A0) ε.i hs).sw
  obtain ⟨c1, c2⟩ := CF.bindK (gaMask_spec A0) (gaTy0_spec A0) s1 c1
  have s2 := (ext_exec (gaMask_spec A0) ε.i s1).sw
  simp only [exec_bind]
  have hr1 : RegsOk ε (gaTagX x A0) ls :=
    (hr.upd (show T0 ∈ callerSaved by decide) _).upd (show T1 ∈ callerSaved by decide) _
  have e1 : gaTagX x A0 A0 = x A0 := by
    unfold gaTagX; rw [updX_ne _ _ _ _ (by decide), updX_ne _ _ _ _ (by decide)]
  iintro #Hj #Hv R K
  ihave #Hc := jCtx_code $$ Hj
  iapply (wp_gaTag (f := f) (Φ := Φ) (show A0 < 32 by decide) hr.2.2.2.2.2.1 hs c0) $$ Hc
  iintro !>
  by_cases htg : x A0 >>> 48 = 0xFFFC#64
  · rw [if_pos htg]
    iapply (wp_gaMask (x := gaTagX x A0) (f := f) (show A0 < 32 by decide) (by decide) s1 c1) $$ Hc
    iintro !>
    rw [e1]
    ihave Hv' := valOk_open (x A0) $$ Hv
    icases Hv' with (%hn | %hsp | ⟨%kd, -, #Hob⟩)
    · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
    · exfalso; obtain ⟨h, -⟩ := hsp; rw [htg] at h; exact absurd h (by decide)
    generalize hx2 : updX (gaTagX x A0) A0 (x A0 &&& ptrMask) = x2
    have hr2 : RegsOk ε x2 ls := hx2 ▸ hr1.upd (show A0 ∈ callerSaved by decide) _
    have e2 : x2 A0 = x A0 &&& ptrMask := by rw [← hx2]; exact updX_same _ _ _ (by decide)
    ihave ⟨HW, Hret⟩ := jRes_world $$ R
    ihave ⟨%dq, Hp, Hret2⟩ := rtWorld_ty $$ HW Hob
    iapply (wp_gaTy0 (x := x2) (f := f) (show A0 < 32 by decide) hr2.1 e2 s2 c2) $$ Hc Hob Hp
    iintro Hp
    ihave HW := Hret2 $$ Hp
    ihave R := Hret $$ HW
    iintro !>
    have hr3 : RegsOk ε (gaTyX x2 kd) ls :=
      (hr2.upd (show T0 ∈ callerSaved by decide) _).upd (show T1 ∈ callerSaved by decide) _
    by_cases hk : kd = .arr
    · rw [if_pos hk]
      icases K with ⟨-, K⟩
      ihave #Ha : □ arrV (x A0) $$ [Hob]
      · imodintro; iapply (arrV_of htg hk) $$ Hob
      ihave #Ht : □ tyV AT_ARRAY (x A0) $$ []
      · imodintro; iapply tyV_arr $$ Ha
      iapply K $$ %_ %hr3 Ht R
    · rw [if_neg hk]
      icases K with ⟨K, -⟩
      have hg : (exec (gaTy0 A0) ε.i (exec (gaMask A0) ε.i (exec (gaTag A0) ε.i s).2).2).2.guards ≠ [] := by
        unfold gaTy0 at c2 ⊢
        have p0 := lwuA_spec A0; have p1 := addiA_spec; have p12 := gaTy12_spec
        obtain ⟨-, c3⟩ := CF.bindK p0 p12 s2 c2
        obtain ⟨-, c4⟩ := CF.bindK p1 (fun σ => deoptIf_spec BNE T0 T1 σ) (ext_exec p0 ε.i s2).sw c3
        simp only [exec_bind]
        exact deoptIf_guards' c4
      iapply K $$ %_ %⟨hr3, hg⟩ R
  · rw [if_neg htg]
    icases K with ⟨K, -⟩
    iapply K $$ %_ %⟨hr1, Ext.guards_ne (ext_exec pMT ε.i s1) (gaTag_guards hs c0)⟩ R

theorem wp_ckT {t : Nat} (ht : t ≠ AT_UNKNOWN ∧ t ≤ AT_ARRAY) (hr : RegsOk ε x ls) (hs : StW s)
    (hc : CF ε.i q s (exec (ckT t) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ □ valOk (x A0) -∗ jRes ε Φ ls st -∗
      ((∀ x', ⌜RegsOk ε x' ls ∧ (exec (ckT t) ε.i s).2.guards ≠ []⌝ -∗ jRes ε Φ ls st -∗
          WP (AExpr.run ⟨ipc ε.B q, x', f⟩) {{ Φ }}) ∧
       (∀ x', ⌜RegsOk ε x' ls⌝ -∗ □ tyV t (x A0) -∗ jRes ε Φ ls st -∗
          WP (AExpr.run ⟨ipc ε.B (exec (ckT t) ε.i s).2.buf.length, x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold ckT at hc ⊢
  iintro #Hj #Hv R K
  by_cases h1 : t = AT_INT
  · simp only [if_pos h1] at hc ⊢
    iapply (wp_ckS (t := t) (by unfold BrF3; decide) (by rw [h1]; decide) (by rw [h1]; decide) (fun _ => rfl) (fun h => absurd (h1.symm.trans h) (by decide)) hr hs hc)
      $$ Hj R K
  by_cases h2 : t = AT_DOUBLE
  · simp only [if_neg h1, if_pos h2] at hc ⊢
    iapply (wp_ckS (t := t) (by unfold BrF3; decide) (by rw [h2]; decide) (by rw [h2]; decide) (fun h => absurd (h2.symm.trans h) (by decide)) (fun _ => rfl) hr hs hc)
      $$ Hj R K
  by_cases h3 : t = AT_BOOL
  · simp only [if_neg h1, if_neg h2, if_pos h3] at hc ⊢
    subst h3
    iapply (wp_ckB hr hs hc) $$ Hj R K
  · simp only [if_neg h1, if_neg h2, if_neg h3] at hc ⊢
    have h4 : t = AT_ARRAY := by
      unfold AT_UNKNOWN AT_ARRAY at ht; unfold AT_INT at h1; unfold AT_DOUBLE at h2; unfold AT_BOOL at h3
      unfold AT_ARRAY; omega
    subst h4
    iapply (wp_ckA hr hs hc) $$ Hj Hv R K

theorem wp_checkOne {l t : Nat} (ht : t ≠ AT_UNKNOWN ∧ t ≤ AT_ARRAY) (hr : RegsOk ε x ls)
    (hls : ls.length = ε.i.fc.nlocals) (hl : l < ls.length) (hs : StW s)
    (hc : CF ε.i q s (exec (checkOne l t) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ ltV s.ltype ls -∗ jRes ε Φ ls st -∗
      ((∀ x', ⌜RegsOk ε x' ls ∧ (exec (checkOne l t) ε.i s).2.guards ≠ []⌝ -∗ jRes ε Φ ls st -∗
          WP (AExpr.run ⟨ipc ε.B q, x', f⟩) {{ Φ }}) ∧
       (∀ x', ⌜RegsOk ε x' ls⌝ -∗ ltV (exec (checkOne l t) ε.i s).2.ltype ls -∗ jRes ε Φ ls st -∗
          WP (AExpr.run ⟨ipc ε.B (exec (checkOne l t) ε.i s).2.buf.length, x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj
  ihave %hp := jCtx_frm $$ Hj
  have hL : SmallL (l : Int) := by unfold SmallL; omega
  rw [checkOne_ltype]
  rw [exec_checkOne] at hc ⊢
  rw [exec_loadLocal (show A0 < 32 by decide) hL] at hc ⊢
  have pL := loadLocal_spec A0 l
  have eL := exec_loadLocal (show A0 < 32 by decide) hL ε.i s
  have s1 : StW { s with buf := s.buf ++ lLocW A0 l } := by
    have := (ext_exec pL ε.i hs).sw; rw [eL] at this; exact this
  have eT := ext_exec (ckT_spec t) ε.i s1
  obtain ⟨c0, c1⟩ := CF.split (s1 := { s with buf := s.buf ++ lLocW A0 l }) (by simp) eT hc
  have hC : Seg (compile ε.i).buf s.buf.length (lLocW A0 l) := CF.app' (s' := { s with buf := s.buf ++ lLocW A0 l }) hs rfl rfl rfl c0
  iintro #Hl R K
  ihave ⟨R, #Hvs⟩ := jRes_valL $$ R
  iapply (wp_lLoc (show A0 < 32 by decide) (by decide) hC hr hls hl) $$ Hj R
  iintro !> %x1 %⟨hx1, hx⟩ R
  have hr1 : RegsOk ε x1 ls := hr.agree (fun j hj => hx j (fun e => hj (e ▸ by decide))
    (fun e => hj (e ▸ by decide)))
  have hv : ls[l]? = some ls[l] := List.getElem?_eq_getElem hl
  ihave #Hv := Hvs $$ %l %(ls[l]) %hv
  rw [← hx1]
  rw [show s.buf.length + (lLocW A0 l).length = (s.buf ++ lLocW A0 l).length by simp]
  iapply (wp_ckT ht hr1 s1 c1) $$ Hj Hv R
  isplit
  · icases K with ⟨K, -⟩
    iintro %x' %⟨h1, h2⟩ R
    iapply K $$ %x' %⟨h1, h2⟩ R
  · icases K with ⟨-, K⟩
    iintro %x' %h1 #Ht R
    rw [hx1]
    ihave #Hl' := ltV_set (t := t) hv $$ Hl Ht
    iapply K $$ %x' %h1 Hl' R

theorem wp_checkN {fa : BitVec 64} (n : Nat) {l : Nat} {x : Nat → BitVec 64} {s : JS}
    (hn : l + n ≤ ls.length) (hr : RegsOk ε x ls)
    (hls : ls.length = ε.i.fc.nlocals) (hs : StW s) (hc : CF ε.i q s (exec (checkN fa l n) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ ltV s.ltype ls -∗ jRes ε Φ ls st -∗
      ((∀ x', ⌜RegsOk ε x' ls ∧ (exec (checkN fa l n) ε.i s).2.guards ≠ []⌝ -∗ jRes ε Φ ls st -∗
          WP (AExpr.run ⟨ipc ε.B q, x', f⟩) {{ Φ }}) ∧
       (∀ x', ⌜RegsOk ε x' ls⌝ -∗ ltV (exec (checkN fa l n) ε.i s).2.ltype ls -∗ jRes ε Φ ls st -∗
          WP (AExpr.run ⟨ipc ε.B (exec (checkN fa l n) ε.i s).2.buf.length, x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  induction n generalizing l x s with
  | zero =>
    have e : exec (checkN fa l 0) ε.i s = ((), s) := rfl
    rw [e]
    iintro #Hj #Hl R K
    icases K with ⟨-, K⟩
    iapply K $$ %x %hr Hl R
  | succ n ih =>
    simp only [checkN] at hc ⊢
    split
    · rename_i hcnd
      rw [if_pos hcnd] at hc
      exact ih (by omega) hr hs hc
    · rename_i hcnd
      rw [if_neg hcnd] at hc
      have ht : factOf fa l ≠ AT_UNKNOWN ∧ factOf fa l ≤ AT_ARRAY := by
        constructor
        · exact fun h => hcnd (Or.inl h)
        · exact Nat.le_of_not_lt (fun h => hcnd (Or.inr h))
      obtain ⟨c0, c1⟩ := CF.bindK (fun σ => checkOne_spec l (factOf fa l) σ)
        (fun σ => checkN_spec fa (l + 1) n σ) hs hc
      have s1 := (ext_exec (fun σ => checkOne_spec l (factOf fa l) σ) ε.i hs).sw
      have eN := ext_exec (fun σ => checkN_spec fa (l + 1) n σ) ε.i s1
      simp only [exec_bind]
      iintro #Hj #Hl R K
      iapply (wp_checkOne ht hr hls (by omega) hs c0) $$ Hj Hl R
      isplit
      · icases K with ⟨K, -⟩
        iintro %x' %⟨h1, h2⟩ R
        iapply K $$ %x' %⟨h1, eN.guards_ne h2⟩ R
      · iintro %x' %h1 #Hl' R
        iapply (ih (by omega) h1 s1 c1) $$ Hj Hl' R K

spec_holds wp_checkFacts := by
  have e : exec (checkFacts fa) ε.i s = exec (checkN fa 0 (nfact ε.i)) ε.i s := rfl
  rw [e] at hc ⊢
  exact wp_checkN (nfact ε.i) (by unfold nfact; omega) hr hls hs hc

end

end SafeJIT.Jit
