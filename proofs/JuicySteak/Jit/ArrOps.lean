import JuicySteak.Jit.UnOps

/-!
# JIT code for the array operations

`GET_ELEM`, `SET_ELEM` and `GET_LENGTH`, with the `S_ARRAY` strategy (guarded inline accesses) or
calls of the runtime.
-/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## `guardArray` -/

def gaTag (r : Nat) : JM Unit :=
  SRLI T0 r 48 >>= fun _ => ADDI T1 S4 (TAG_OBJ - TAG_INT) >>= fun _ => deoptIf BNE T0 T1

def gaMask (r : Nat) : JM Unit := SLLI r r 16 >>= fun _ => SRLI r r 16

def gaTy (r : Nat) (k : Int) : JM Unit :=
  LWU T0 r AR_TYPE >>= fun _ => ADDI T1 ZERO OBJ_ARRAY >>= fun _ => deoptIf BNE T0 T1 >>= fun _ =>
    refine k AT_ARRAY

theorem stype_SLLI (a b : Nat) (c : Int) (i : JIn) (s : JS) : (exec (SLLI a b c) i s).2.stype = s.stype := by
  simp [SLLI, exec_put]
theorem stype_SRLI (a b : Nat) (c : Int) (i : JIn) (s : JS) : (exec (SRLI a b c) i s).2.stype = s.stype := by
  simp [SRLI, exec_put]
theorem stype_ADDI (a b : Nat) (c : Int) (i : JIn) (s : JS) : (exec (ADDI a b c) i s).2.stype = s.stype := by
  simp [ADDI, exec_put]
theorem stype_deoptIf (F a b : Nat) (i : JIn) (s : JS) : (exec (deoptIf F a b) i s).2.stype = s.stype :=
  (deoptIf_types F a b i s).1

theorem guardArray_eq {r : Nat} {k : Int} {i : JIn} {s : JS} :
    exec (guardArray r k) i s = if s.stype.getD k.toNat 0 = AT_ARRAY then exec (gaMask r) i s
      else exec (gaTag r >>= fun _ => gaMask r >>= fun _ => gaTy r k) i s := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : s.stype[k.toNat]?.getD 0 = AT_ARRAY
  · simp [guardArray, gaMask, exec_bind, exec_get, stypeAt, h, SLLI, SRLI, exec_put]
  · simp [guardArray, gaTag, gaMask, gaTy, exec_bind, exec_get, stypeAt, h, stype_SLLI, stype_SRLI,
      stype_ADDI, stype_deoptIf]

theorem ty_SLLI (a b : Nat) (c : Int) (i : JIn) (s : JS) :
    (exec (SLLI a b c) i s).2.ssrc = s.ssrc ∧ (exec (SLLI a b c) i s).2.ltype = s.ltype := by
  simp [SLLI, exec_put]
theorem ty_SRLI (a b : Nat) (c : Int) (i : JIn) (s : JS) :
    (exec (SRLI a b c) i s).2.ssrc = s.ssrc ∧ (exec (SRLI a b c) i s).2.ltype = s.ltype := by
  simp [SRLI, exec_put]
theorem ty_ADDI (a b : Nat) (c : Int) (i : JIn) (s : JS) :
    (exec (ADDI a b c) i s).2.ssrc = s.ssrc ∧ (exec (ADDI a b c) i s).2.ltype = s.ltype := by
  simp [ADDI, exec_put]
theorem ty_LWU (a b : Nat) (c : Int) (i : JIn) (s : JS) :
    (exec (LWU a b c) i s).2.stype = s.stype ∧
    (exec (LWU a b c) i s).2.ssrc = s.ssrc ∧ (exec (LWU a b c) i s).2.ltype = s.ltype := by
  simp [LWU, exec_put]

theorem guardArray_types {r : Nat} {k : Nat} {i : JIn} {s : JS} (h : s.stype.getD k 0 ≠ AT_ARRAY) :
    Refined s (exec (guardArray r (k : Int)) i s).2 k AT_ARRAY := by
  rw [guardArray_eq, if_neg (by simpa using h)]
  simp only [gaTag, gaMask, gaTy, exec_bind, exec_refine, Int.toNat_natCast, stype_SLLI, stype_SRLI,
    stype_ADDI, stype_deoptIf, (ty_SLLI _ _ _ _ _).1, (ty_SLLI _ _ _ _ _).2, (ty_SRLI _ _ _ _ _).1,
    (ty_SRLI _ _ _ _ _).2, (ty_ADDI _ _ _ _ _).1, (ty_ADDI _ _ _ _ _).2, (ty_LWU _ _ _ _ _).1,
    (ty_LWU _ _ _ _ _).2.1, (ty_LWU _ _ _ _ _).2.2, (deoptIf_types _ _ _ _ _).2.1,
    (deoptIf_types _ _ _ _ _).2.2]
  exact ⟨rfl, rfl, rfl⟩

theorem guardArray_types_triv {r : Nat} {k : Nat} {i : JIn} {s : JS} (h : s.stype.getD k 0 = AT_ARRAY) :
    (exec (guardArray r (k : Int)) i s).2.stype = s.stype ∧ (exec (guardArray r (k : Int)) i s).2.ssrc = s.ssrc ∧
    (exec (guardArray r (k : Int)) i s).2.ltype = s.ltype := by
  rw [guardArray_eq, if_pos (by simpa using h)]
  simp [gaMask, SLLI, SRLI, exec_bind, exec_put]

section
open Std.Do

theorem gaTag_spec (r : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ gaTag r ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold gaTag; mvcgen
theorem gaMask_spec (r : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ gaMask r ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold gaMask; mvcgen
theorem gaTy_spec (r : Nat) (k : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ gaTy r k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold gaTy; mvcgen
theorem gaMT_spec (r : Nat) (k : Int) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ (gaMask r >>= fun _ => gaTy r k) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ :=
  @jm_bind_spec _ _ (gaMask r) (gaTy r k) (gaMask_spec r) (gaTy_spec r k) σ

end

section
variable [G : JuicyGS]
variable {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}

open Std.Do in
theorem wp_gaMask {r : Nat} (h1 : r < 32) (hr0 : r ≠ 0) (hs : StW s) (hc : CF i q s (exec (gaMask r) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ WP (AExpr.run ⟨ipc B (exec (gaMask r) i s).2.buf.length, updX x r (x r &&& ptrMask), f⟩) {{ Φ }} -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold gaMask at hc ⊢
  have p0 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ SLLI r r 16 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  have p1 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ SRLI r r 16 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  obtain ⟨c0, c1⟩ := CF.bindK p0 p1 hs hc
  have s1 := (ext_exec p0 i hs).sw
  simp only [exec_bind]
  iintro #Hc K
  iapply (wp_SLLI h1 h1 (by decide) hs c0) $$ Hc
  iintro !>
  iapply (wp_SRLI h1 h1 (by decide) s1 c1) $$ Hc
  iintro !>
  rw [updX_updX_same, updX_same _ _ _ hr0]
  simp only []
  rw [show (x r <<< BitVec.ofInt 6 (16 : Int)) >>> BitVec.ofInt 6 (16 : Int) = x r &&& ptrMask by
    unfold ptrMask; bv_decide]
  iexact K

/-- The registers after `gaTag r`. -/
def gaTagX (x : Nat → BitVec 64) (r : Nat) : Nat → BitVec 64 :=
  updX (updX x T0 (x r >>> BitVec.ofInt 6 (48 : Int))) T1
    (x S4 + (BitVec.ofInt 12 (TAG_OBJ - TAG_INT)).signExtend 64)

open Std.Do in
theorem wp_gaTag {r : Nat} (h1 : r < 32) (h4 : x S4 = BitVec.ofInt 64 TAG_INT) (hs : StW s)
    (hc : CF i q s (exec (gaTag r) i s).2) :
    ⊢ codeAt B (compile i).buf -∗
      ▷ (if x r >>> 48 = 0xFFFC#64 then
          WP (AExpr.run ⟨ipc B (exec (gaTag r) i s).2.buf.length, gaTagX x r, f⟩) {{ Φ }}
         else WP (AExpr.run ⟨ipc B q, gaTagX x r, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold gaTag at hc ⊢
  have p0 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ SRLI T0 r 48 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  have p1 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ ADDI T1 S4 (TAG_OBJ - TAG_INT) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  have p12 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (ADDI T1 S4 (TAG_OBJ - TAG_INT) >>= fun _ => deoptIf BNE T0 T1)
      ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  obtain ⟨c0, c1⟩ := CF.bindK p0 p12 hs hc
  have s1 := (ext_exec p0 i hs).sw
  obtain ⟨c1, c2⟩ := CF.bindK p1 (fun σ => deoptIf_spec _ _ _ σ) s1 c1
  have s2 := (ext_exec p1 i s1).sw
  simp only [exec_bind]
  iintro #Hc K
  iapply (wp_SRLI (by decide) h1 (by decide) hs c0) $$ Hc
  iintro !>
  iapply (wp_ADDI (by decide) (by decide) s1 c1) $$ Hc
  iintro !>
  iapply (wp_deoptIf (show T0 < 32 by decide) (show T1 < 32 by decide) (by unfold BrF3; decide) s2 c2) $$ Hc
  iintro !>
  simp only []
  rw [updX_ne _ _ _ _ (by decide), updX_same _ _ _ (by decide), updX_same _ _ _ (by decide)]
  rw [updX_ne _ _ _ _ (by decide)]
  have e4 : x S4 + (BitVec.ofInt 12 (TAG_OBJ - TAG_INT)).signExtend 64 = 0xFFFC#64 := by
    rw [h4]; decide
  rw [e4]
  unfold gaTagX
  rw [e4]
  by_cases ht : x r >>> 48 = 0xFFFC#64
  · rw [if_pos ht]
    simp only [brCond, BNE]
    rw [if_neg (by rw [show x r >>> BitVec.ofInt 6 (48 : Int) = x r >>> 48 by bv_decide, ht]; decide)]
    iexact K
  · rw [if_neg ht]
    simp only [brCond, BNE]
    rw [if_pos (by rw [show x r >>> BitVec.ofInt 6 (48 : Int) = x r >>> 48 by bv_decide]; simpa using ht)]
    iexact K

end

section
variable [G : JuicyGS] [HG : HeapGS]
variable {i : JIn} {q : Nat} {s : JS} {B : Addr} {x f : Nat → BitVec 64} {Φ : Byte → IP}

/-- The registers after `gaTy r k` on an object of kind `kd`. -/
def gaTyX (x : Nat → BitVec 64) (kd : Kind) : Nat → BitVec 64 :=
  updX (updX x T0 (kd.code.setWidth 64)) T1 1

theorem objAt_ty {p : Addr} {kd : Kind} :
    objAt p kd ⊢ ⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 38⌝ ∗ ptsN p .discard rwPerm 4 kd.code := by
  unfold objAt objRo
  iintro ⟨%h, -, H, -⟩
  iframe H; ipureintro; exact h

omit G HG in
theorem code_arr {kd : Kind} : kd.code.setWidth 64 = 1#64 ↔ kd = .arr := by
  cases kd <;> simp [Kind.code] <;> decide

open Std.Do in
theorem wp_gaTy {r : Nat} {k : Int} {p : Addr} {kd : Kind} (h1 : r < 32) (hx0 : x 0 = 0) (hp : x r = p)
    (hs : StW s) (hc : CF i q s (exec (gaTy r k) i s).2) :
    ⊢ codeAt B (compile i).buf -∗ objAt p kd -∗
      ▷ (if kd = .arr then
          WP (AExpr.run ⟨ipc B (exec (gaTy r k) i s).2.buf.length, gaTyX x kd, f⟩) {{ Φ }}
         else WP (AExpr.run ⟨ipc B q, gaTyX x kd, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold gaTy at hc ⊢
  have p0 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ LWU T0 r AR_TYPE ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  have p1 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ ADDI T1 ZERO OBJ_ARRAY ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  have p2 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (deoptIf BNE T0 T1 >>= fun _ => refine k AT_ARRAY)
      ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  have p12 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (ADDI T1 ZERO OBJ_ARRAY >>= fun _ => deoptIf BNE T0 T1 >>= fun _ =>
      refine k AT_ARRAY) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  obtain ⟨c0, c1⟩ := CF.bindK p0 p12 hs hc
  have s1 := (ext_exec p0 i hs).sw
  obtain ⟨c1, c2⟩ := CF.bindK p1 p2 s1 c1
  have s2 := (ext_exec p1 i s1).sw
  obtain ⟨c2, -⟩ := CF.bindK (fun σ => deoptIf_spec BNE T0 T1 σ) (fun σ => refine_spec k AT_ARRAY σ) s2 c2
  simp only [exec_bind, refine_buf]
  iintro #Hc #Ho K
  ihave ⟨%hpa, #Hp⟩ := objAt_ty $$ Ho
  iapply (wp_LWU (show T0 < 32 by decide) h1 hs c0 (by rw [hp]; simp [AR_TYPE]) (by omega) rfl) $$ Hc Hp
  iintro !> -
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

end

theorem deoptIf_guards' {F a b : Nat} {i : JIn} {q : Nat} {s : JS}
    (hc : CF i q s (exec (deoptIf F a b) i s).2) : (exec (deoptIf F a b) i s).2.guards ≠ [] := by
  by_cases hg : s.guards.length = 64
  · exfalso; have := hc.1; simp [JuicySteak.Jit.deoptIf, exec_bind, hg, fail] at this
  · rw [exec_deoptIf _ _ _ _ _ hg]; simp

open Std.Do in
theorem gaTag_guards {r : Nat} {i : JIn} {q : Nat} {s : JS} (hs : StW s)
    (hc : CF i q s (exec (gaTag r) i s).2) : (exec (gaTag r) i s).2.guards ≠ [] := by
  unfold gaTag at hc ⊢
  have p0 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ SRLI T0 r 48 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  have p1 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ ADDI T1 S4 (TAG_OBJ - TAG_INT) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  have p12 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (ADDI T1 S4 (TAG_OBJ - TAG_INT) >>= fun _ => deoptIf BNE T0 T1)
      ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  obtain ⟨-, c1⟩ := CF.bindK p0 p12 hs hc
  have s1 := (ext_exec p0 i hs).sw
  obtain ⟨-, c2⟩ := CF.bindK p1 (fun σ => deoptIf_spec _ _ _ σ) s1 c1
  simp only [exec_bind]
  exact deoptIf_guards' c2

open Std.Do in
theorem gaTy_guards {r : Nat} {k : Int} {i : JIn} {q : Nat} {s : JS} (hs : StW s)
    (hc : CF i q s (exec (gaTy r k) i s).2) : (exec (gaTy r k) i s).2.guards ≠ [] := by
  unfold gaTy at hc ⊢
  have p0 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ LWU T0 r AR_TYPE ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  have p1 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ ADDI T1 ZERO OBJ_ARRAY ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  have p2 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (deoptIf BNE T0 T1 >>= fun _ => refine k AT_ARRAY)
      ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  have p12 : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ (ADDI T1 ZERO OBJ_ARRAY >>= fun _ => deoptIf BNE T0 T1 >>= fun _ =>
      refine k AT_ARRAY) ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := fun σ => by mvcgen
  obtain ⟨-, c1⟩ := CF.bindK p0 p12 hs hc
  have s1 := (ext_exec p0 i hs).sw
  obtain ⟨-, c2⟩ := CF.bindK p1 p2 s1 c1
  have s2 := (ext_exec p1 i s1).sw
  obtain ⟨c2, -⟩ := CF.bindK (fun σ => deoptIf_spec BNE T0 T1 σ) (fun σ => refine_spec k AT_ARRAY σ) s2 c2
  simp only [exec_bind, exec_refine]
  exact deoptIf_guards' c2

section
variable [G : JuicyGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {q : Nat} {s : JS}

theorem arrV_of {v : BitVec 64} {kd : Kind} (ht : v >>> 48 = 0xFFFC#64) (hk : kd = .arr) :
    objAt (v &&& ptrMask) kd ⊢ arrV (G := G) (HG := HG) v := by
  subst hk; unfold arrV; iintro #H; isplitr; · ipureintro; exact ht
  iexact H

/-- `guardArray r k`: deoptimize unless `x r` is an array (when not statically known), and strip
its tag. -/
theorem wp_guardArray {r : Nat} {k : Int} (h1 : r < 32) (hrc : r ∈ callerSaved) (hr0 : r ≠ 0)
    (hT0 : r ≠ T0) (hT1 : r ≠ T1) (hr : RegsOk ε x) (hs : StW s)
    (hc : CF ε.i q s (exec (guardArray r k) ε.i s).2) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ □ valOk (x r) -∗ □ tyV (s.stype.getD k.toNat 0) (x r) -∗
      ((∀ x', ⌜RegsOk ε x' ∧ (exec (guardArray r k) ε.i s).2.guards ≠ []⌝ -∗
          WP (AExpr.run ⟨ipc ε.B q, x', f⟩) {{ Φ }}) ∧
       (∀ x', ⌜RegsOk ε x' ∧ x' r = x r &&& ptrMask ∧ ∀ j, j ≠ r → j ≠ T0 → j ≠ T1 → x' j = x j⌝ -∗
          □ arrV (x r) -∗
          WP (AExpr.run ⟨ipc ε.B (exec (guardArray r k) ε.i s).2.buf.length, x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  rw [guardArray_eq] at hc ⊢
  iintro #Hc #Hv #Ht K
  by_cases ha : s.stype.getD k.toNat 0 = AT_ARRAY
  · rw [if_pos ha] at hc ⊢
    rw [ha]
    unfold tyV; simp only [if_true]
    icases Ht with ⟨#Ha, -⟩
    iapply (wp_gaMask (x := x) (f := f) h1 hr0 hs hc) $$ Hc
    iintro !>
    icases K with ⟨-, K⟩
    iapply K $$ %_ %⟨hr.upd hrc _, updX_same _ _ _ hr0, fun j h _ _ => updX_ne _ _ _ _ h⟩ Ha
  rw [if_neg ha] at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (gaTag_spec r) (gaMT_spec r k) hs hc
  have s1 := (ext_exec (gaTag_spec r) ε.i hs).sw
  obtain ⟨c1, c2⟩ := CF.bindK (gaMask_spec r) (gaTy_spec r k) s1 c1
  have s2 := (ext_exec (gaMask_spec r) ε.i s1).sw
  simp only [exec_bind]
  have hr1 : RegsOk ε (gaTagX x r) := (hr.upd (show T0 ∈ callerSaved by decide) _).upd (show T1 ∈ callerSaved by decide) _
  have e1 : gaTagX x r r = x r := by unfold gaTagX; rw [updX_ne _ _ _ _ hT1, updX_ne _ _ _ _ hT0]
  iapply (wp_gaTag (f := f) (Φ := Φ) h1 hr.2.2.2.2.2.1 hs c0) $$ Hc
  iintro !>
  by_cases htg : x r >>> 48 = 0xFFFC#64
  · rw [if_pos htg]
    iapply (wp_gaMask (x := gaTagX x r) (f := f) h1 hr0 s1 c1) $$ Hc
    iintro !>
    rw [e1]
    ihave Hv' := valOk_open (x r) $$ Hv
    icases Hv' with (%hn | %hsp | ⟨%kd, -, #Hob⟩)
    · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
    · exfalso; obtain ⟨h, -⟩ := hsp; rw [htg] at h; exact absurd h (by decide)
    generalize hx2 : updX (gaTagX x r) r (x r &&& ptrMask) = x2
    have hr2 : RegsOk ε x2 := hx2 ▸ hr1.upd hrc _
    have e2 : x2 r = x r &&& ptrMask := by rw [← hx2]; exact updX_same _ _ _ hr0
    iapply (wp_gaTy (x := x2) (f := f) (k := k) h1 hr2.1 e2 s2 c2) $$ Hc Hob
    iintro !>
    have hr3 : RegsOk ε (gaTyX x2 kd) :=
      (hr2.upd (show T0 ∈ callerSaved by decide) _).upd (show T1 ∈ callerSaved by decide) _
    by_cases hk : kd = .arr
    · rw [if_pos hk]
      have f1 : gaTyX x2 kd r = x r &&& ptrMask := by
        unfold gaTyX; rw [updX_ne _ _ _ _ hT1, updX_ne _ _ _ _ hT0, e2]
      have f2 : ∀ j, j ≠ r → j ≠ T0 → j ≠ T1 → gaTyX x2 kd j = x j := by
        intro j h0 h1' h2'
        unfold gaTyX; rw [updX_ne _ _ _ _ h2', updX_ne _ _ _ _ h1', ← hx2,
          updX_ne _ _ _ _ h0]
        unfold gaTagX; rw [updX_ne _ _ _ _ h2', updX_ne _ _ _ _ h1']
      icases K with ⟨-, K⟩
      ihave Ha : □ arrV (x r) $$ [Hob]
      · imodintro; iapply (arrV_of htg hk) $$ Hob
      iapply K $$ %_ %⟨hr3, f1, f2⟩ Ha
    · rw [if_neg hk]
      icases K with ⟨K, -⟩
      iapply K $$ %_ %⟨hr3, gaTy_guards s2 c2⟩
  · rw [if_neg htg]
    icases K with ⟨K, -⟩
    iapply K $$ %_ %⟨hr1, Ext.guards_ne (ext_exec (gaMT_spec r k) ε.i s1) (gaTag_guards hs c0)⟩

end

/-! ## `GET_LENGTH` -/

def glG (k : Int) : JM Unit := callHelper H_GET_LENGTH >>= fun _ => storeStack A0 k AT_UNKNOWN
def glB (k : Int) : JM Unit := boxInt A3 >>= fun _ => storeStack A3 k AT_INT
def glT (k : Int) : JM Unit := LWU A3 A0 AR_LEN >>= fun _ => glB k
def glA (k : Int) : JM Unit := guardArray A0 k >>= fun _ => glT k

theorem exec_GL {pc : Nat} {d : Int} {i : JIn} {s : JS} (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc Sep.Op.GET_LENGTH d) i s = (0, (exec (genGetLength pc d) i s).2) := by
  simp_all +decide [genInsn, exec_bind, exec_read, exec_map]

theorem exec_genGetLength {pc k : Nat} {d : Int} {i : JIn} {s : JS} (hd : d = (k : Int) + 1)
    (hn : i.fc.nlocals + k + 1 < 2 ^ 59) :
    exec (genGetLength pc d) i s = exec (if strategy i pc = S_ARRAY then glA k else glG k) i
      { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) } := by
  subst hd
  have e1 : (k : Int) + 1 - 1 = k := by omega
  simp only [genGetLength, exec_bind, exec_read, e1, loadStack_exec,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega) (by omega)]
  by_cases h : strategy i pc = S_ARRAY
  · simp [h, glA, glT, glB, exec_bind]
  · simp [h, glG, exec_bind]

section
open Std.Do
theorem glG_spec (k : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ glG k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold glG; mvcgen
end

section
variable [G : JuicyGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

omit G HG in
theorem glW_le : 172 ≤ jeW - 8 + vcW ε.nj (ε.d + 1) := by
  unfold vcW vcR; omega

/-- `rt_get_length(a0)`. -/
theorem wp_getLengthH (hr : RegsOk ε x) (hs : StW s) (hc : CF ε.i q s (exec (callHelper H_GET_LENGTH) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ □ valOk (x A0) -∗ jRes ε Φ ls st -∗
      ▷ (∀ x' f', ⌜RegsOk ε x' ∧ FKeep f f' ∧ True⌝ -∗ □ valOk (x' A0) -∗ jRes ε Φ ls st -∗
        WP (AExpr.run ⟨ipc ε.B (exec (callHelper H_GET_LENGTH) ε.i s).2.buf.length, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj #Ha R K
  iapply (wp_rtCall (Q := iprop(□ valOk (x A0))) (P := fun _ => True) (show H_GET_LENGTH < 8 by decide) glW_le
    (fun y g h0 h3 h16 hsl h10 _ _ _ => by
      iintro #HC #HΦ #Ha Hl HW HJ K
      rw [show helperFn H_GET_LENGTH = &rt_get_length#64 by decide]
      iapply (rt_get_length_spec (pm := ε.pm) (f := g) h0 h3 h16 (by omega)) $$ HC [] Hl HW HΦ
      · rw [h10, show x 10 = x A0 from rfl]; imodintro; iexact Ha
      iintro %x' %hcl #Hv Hl HW
      iapply K $$ %x' %g %⟨hcl, fun _ _ => rfl⟩ Hv %trivial Hl HW HJ)
    hr hs hc) $$ Hj Ha R K

/-- The generic path of `GET_LENGTH` after loading the operand into `A0`. -/
theorem wp_glG {a : BitVec 64} (hr : RegsOk ε x) (hv : x A0 = a) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (glG (st.length : Int)) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KF ε Φ (exec (glG (st.length : Int)) ε.i s).2 (st.length + 1) -∗ □ valOk a -∗
      tyOk s ls (st ++ [a]) -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold glG at hc ⊢
  iintro #Hj K #Ha #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  obtain ⟨c2, c3⟩ := CF.bind (f := fun _ => storeStack A0 (st.length : Int) AT_UNKNOWN)
    (fun σ => callHelper_spec _ σ) (fun σ => storeStack_spec _ _ _ σ) hs hc
  have s2w := (ext_exec (fun σ => callHelper_spec H_GET_LENGTH σ) ε.i hs).sw
  obtain ⟨e1, e2, e3⟩ := callHelper_types H_GET_LENGTH ε.i s
  simp only [exec_bind] at c3 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (callHelper H_GET_LENGTH) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c3 s2w e1 e2 e3
  rw [exec_storeStack (show A0 < 32 by decide) _ _ (by omega) (by omega)] at c3 ⊢
  have hC2 := CF.app' s2w (ws := sdxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)) (by simp) (by rfl) (by rfl) c3
  iapply (wp_getLengthH (x := x) (ls := ls) (st := st ++ [a]) hr hs c2) $$ Hj [] R
  · rw [hv]; iexact Ha
  iintro !> %x' %f' %⟨hr', hfk, -⟩ #Hr R
  rw [hs2]
  iapply (wp_stF (ls := ls) (st := st ++ [a]) (j := ε.i.fc.nlocals + st.length) (show A0 < 32 by decide)
    (by decide) hC2 hr' (by push_cast; rfl) (by simp; omega) (by omega) (ls' := ls) (st' := st ++ [x' A0])
    ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R Hr
  iintro !> R
  unfold KF
  simp only [List.length_append]
  iapply K $$ %_ %(f') %ls %(st ++ [x' A0]) %⟨hr'.scr _ _, hf.trans hfk, hls, by simp⟩ [] R HV
  iapply (tyOk_pushT (s := s2) (t := AT_UNKNOWN) (by simp) (by simp) (by simp))
  isplit
  · iapply (tyOk_congr e1 e2 e3)
    iapply tyOk_pop $$ Ht
  · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))

end

section
open Std.Do
theorem glB_spec (k : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ glB k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold glB; mvcgen
theorem glT_spec (k : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ glT k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold glT glB; mvcgen
theorem lwu_spec (rd b : Nat) (o : Int) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ LWU rd b o ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen
end

theorem glT_ext (k : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (glT k) i s).2 := ext_exec (glT_spec k) i h
theorem glT_cf {k : Int} {i : JIn} {q : Nat} {s : JS} (hs : StW s) (hc : CF i q s (exec (glT k) i s).2) :
    CF i q s (exec (LWU A3 A0 AR_LEN) i s).2 ∧
      CF i q (exec (LWU A3 A0 AR_LEN) i s).2 (exec (glB k) i (exec (LWU A3 A0 AR_LEN) i s).2).2 :=
  CF.bindK (lwu_spec A3 A0 AR_LEN) (glB_spec k) hs hc

section
variable [G : JuicyGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

theorem jRes_world : jRes ε Φ ls st ⊢ rtWorld ∗ (rtWorld -∗ jRes ε Φ ls st) := by
  unfold jRes
  iintro ⟨%hN, Hw, Hs, F0, F8, F16, F24, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩
  isplitl [HW]; · iexact HW
  iintro HW
  isplitl []; · ipureintro; exact hN
  iframe
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  isplitl [HJ]; · iexact HJ
  iexact HD

/-- `tyV AT_ARRAY` of an array. -/
theorem tyV_arr {v : BitVec 64} : arrV v ⊢ tyV (G := G) (HG := HG) AT_ARRAY v := by
  unfold tyV; simp only [if_true]; iintro #H; isplitl; · iexact H
  ipureintro; intro h; exact absurd h (by decide)

/-- The type facts after `guardArray` on the top of the stack, which holds the array `v`. -/
theorem tyOk_guardArray {r : Nat} {i : JIn} {v : BitVec 64} :
    tyOk (G := G) (HG := HG) s ls (st ++ [v]) ∗ arrV v ⊢ tyOk (exec (guardArray r (st.length : Int)) i s).2 ls st := by
  iintro ⟨#Ht, #Ha⟩
  by_cases h : s.stype.getD st.length 0 = AT_ARRAY
  · obtain ⟨e1, e2, e3⟩ := guardArray_types_triv (r := r) (i := i) h
    iapply (tyOk_congr e1 e2 e3)
    iapply tyOk_pop $$ Ht
  · iapply (tyOk_refined (guardArray_types (r := r) (i := i) h))
    isplitl []; · iexact Ht
    iapply tyV_arr $$ Ha

/-- The `S_ARRAY` path of `GET_LENGTH` after loading the operand into `A0`. -/
theorem wp_glA (hr : RegsOk ε x) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (glA (st.length : Int)) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (glA (st.length : Int)) ε.i s).2 ls (st ++ [x A0]) -∗
      KF ε Φ (exec (glA (st.length : Int)) ε.i s).2 (st.length + 1) -∗ □ valOk (x A0) -∗
      tyOk s ls (st ++ [x A0]) -∗ jRes ε Φ ls (st ++ [x A0]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  unfold glA at hc ⊢
  iintro #Hj D K #Ha #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  ihave #Hc := jCtx_code $$ Hj
  obtain ⟨c0, c1⟩ := CF.bindK (fun σ => guardArray_spec A0 (st.length : Int) σ) (glT_spec _) hs hc
  have s1 := (ext_exec (fun σ => guardArray_spec A0 (st.length : Int) σ) ε.i hs).sw
  simp only [exec_bind]
  generalize hS1 : (exec (guardArray A0 (st.length : Int)) ε.i s).2 = SA at s1 c1 ⊢
  have hgd : Ext SA (exec (glT (st.length : Int)) ε.i SA).2 := glT_ext _ ε.i s1
  obtain ⟨c1, c2⟩ := glT_cf s1 c1
  unfold glT at hgd ⊢
  have s2 : StW (exec (LWU A3 A0 AR_LEN) ε.i SA).2 := (ext_exec (lwu_spec A3 A0 AR_LEN) ε.i s1).sw
  simp only [exec_bind] at hgd c2 ⊢
  unfold glB at c2 hgd ⊢
  simp only [exec_bind] at hgd c2 ⊢
  ihave #Hty : □ tyV (s.stype.getD ((st.length : Int)).toNat 0) (x A0) $$ [Ht]
  · rw [Int.toNat_natCast]; imodintro; iapply (tyOk_getS (by simp)) $$ Ht
  iapply (wp_guardArray (x := x) (f := f) (r := A0) (k := st.length) (by decide) (by decide) (by decide)
    (by decide) (by decide) hr hs c0) $$ Hc Ha Hty
  rw [hS1]
  isplit
  · iintro %x' %⟨hr', hg⟩
    unfold KD
    iapply D $$ %(hgd.guards_ne hg) %x' %f %⟨hr', hf⟩ R
  iintro %x' %⟨hr', hx', -⟩ #Hav
  ihave #Ht1 : tyOk SA ls st $$ [Ht Hav]
  · rw [← hS1]; iapply tyOk_guardArray; isplitl []; · iexact Ht
    iexact Hav
  unfold arrV
  icases Hav with ⟨%htg, #Hob⟩
  ihave ⟨%hal, -⟩ := objAt_ty $$ Hob
  ihave ⟨HW, Hcl⟩ := jRes_world $$ R
  ihave ⟨%n, %hn, Hl, Hcl2⟩ := rtWorld_arrLen $$ Hob HW
  have hal4 : ((x A0 &&& ptrMask) + 4#64).toNat % 4 = 0 := by
    generalize x A0 &&& ptrMask = p at hal; obtain ⟨h1, -, h3⟩ := hal
    rw [show (p + 4#64).toNat = p.toNat + 4 by bv_omega]; omega
  iapply (wp_LWU (x := x') (rd := A3) (base := A0) (off := AR_LEN) (ad := (x A0 &&& ptrMask) + 4#64)
    (by decide) (by decide) s1 c1 (by rw [hx']; rfl) hal4 rfl) $$ Hc Hl
  iintro !> Hl
  ihave HW := Hcl2 $$ Hl
  ihave R := Hcl $$ HW
  obtain ⟨t1, t2, t3⟩ := ty_LWU A3 A0 AR_LEN ε.i SA
  generalize hS2 : (exec (LWU A3 A0 AR_LEN) ε.i SA).2 = SB at s2 c2 t1 t2 t3 ⊢
  rw [exec_boxInt (show A3 < 32 by decide)] at c2 ⊢
  rw [exec_storeStack (show A3 < 32 by decide) _ _ (by omega) (by omega)] at c2 ⊢
  have hC := CF.app' s2 (ws := boxWr A3 ++ sdxCode A3 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8))
    (by simp) (by rfl) (by rfl) c2
  obtain ⟨cb, cs⟩ := Seg.append.1 hC
  rw [show (boxWr A3).length = 3 from rfl] at cs
  have hr2 := hr'.upd (show A3 ∈ callerSaved by decide) ((BitVec.ofNat 32 n).setWidth 64)
  generalize updX x' A3 ((BitVec.ofNat 32 n).setWidth 64) = x2 at hr2 ⊢
  iapply (wp_boxWr (show A3 < 32 by decide) (by decide) (by decide) cb) $$ Hc
  iintro !>
  have hv : IsNum (updX x2 A3 (((x2 A3 <<< 32) >>> 32) ||| x2 S2) A3) := by
    rw [show x2 S2 = INT_BOX from hr2.2.2.2.1]; simp only [updX, A3]; simp; exact boxInt_isNum _
  iapply (wp_stF (ls := ls) (st := st ++ [x A0]) (j := ε.i.fc.nlocals + st.length) (show A3 < 32 by decide)
    (by decide) cs (hr2.upd (show A3 ∈ callerSaved by decide) _) (by push_cast; rfl) (by simp; omega) (by omega)
    (ls' := ls) (st' := st ++ [updX x2 A3 (((x2 A3 <<< 32) >>> 32) ||| x2 S2) A3])
    ⟨by rw [← hls, List.set_append_right _ _ (by omega)]; simp, rfl⟩) $$ Hj R []
  · imodintro; iapply (isNum_valOk hv)
  iintro !> R
  unfold KF
  simp only [List.length_append, boxWr, List.length_cons, List.length_nil]
  iapply K $$ %_ %f %ls %(st ++ [_]) %⟨((hr2.upd (show A3 ∈ callerSaved by decide) _).scr _ _), hf, hls, by simp⟩ [] R HV
  iapply (tyOk_pushT (s := SB) (t := AT_INT) (by simp) (by simp) (by simp))
  isplit
  · iapply (tyOk_congr t1 t2 t3) $$ Ht1
  · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)))

end

section
variable [G : JuicyGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

omit G HG in
theorem glA_ext (k : Int) (i : JIn) {s : JS} (h : StW s) : Ext s (exec (glA k) i s).2 :=
  ext_exec (fun σ => @jm_bind_spec _ _ (guardArray A0 k) (glT k) (fun σ => guardArray_spec A0 k σ) (glT_spec k) σ) i h

/-- `GET_LENGTH`, whatever the strategy. -/
theorem wp_GL {pc : Nat} {a : BitVec 64} (hfb : fbAt ε.i pc ≠ 0)
    (hr : RegsOk ε x) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc Sep.Op.GET_LENGTH (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc Sep.Op.GET_LENGTH (st ++ [a]).length) ε.i s).2 ls (st ++ [a]) -∗
      KF ε Φ (exec (genInsn pc Sep.Op.GET_LENGTH (st ++ [a]).length) ε.i s).2 (st.length + 1) -∗
      tyOk s ls (st ++ [a]) -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj D K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have e := exec_genGetLength (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a]).length) (pc := pc)
    (by simp) (by omega)
  rw [exec_GL hfb, e] at hc ⊢
  simp only at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) } :=
    StW.app hs (by simp) rfl rfl
  have hl : ({ s with buf := s.buf ++ ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8) } : JS).buf.length =
      s.buf.length + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length := by simp
  by_cases hA : strategy ε.i pc = S_ARRAY
  · simp only [if_pos hA] at hc ⊢
    obtain ⟨c0, c1⟩ := CF.split (by simp) (glA_ext _ ε.i hs1) hc
    have hC := CF.app hs rfl c0
    iapply (wp_ld1 (a := a) hr hls (by omega) hC) $$ Hj R
    iintro !> %x' %⟨hr', hx'⟩ R #Ha
    rw [← hl]
    subst hx'
    iapply (wp_glA hr' hf hls hms hs1 c1) $$ Hj D K Ha [] R HV
    iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
    iexact Ht
  · simp only [if_neg hA] at hc ⊢
    obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => glG_spec _ σ) ε.i hs1) hc
    have hC := CF.app hs rfl c0
    iapply (wp_ld1 (a := a) hr hls (by omega) hC) $$ Hj R
    iintro !> %x' %⟨hr', hx'⟩ R #Ha
    rw [← hl]
    iapply (wp_glG hr' hx' hf hls hms hs1 c1) $$ Hj K Ha [] R HV
    iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
    iexact Ht

end

end JuicySteak.Jit
