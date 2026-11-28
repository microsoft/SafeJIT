import SafeJIT.RV.Jit.Intf.UnOps
import SafeJIT.RV.Jit.Intf.DblOps
import SafeJIT.RV.Jit.DblOps

set_option linter.unusedSectionVars false

/-!
# JIT code for unary operators with a feedback-based strategy

`genUnop` with the strategies `S_INT` (guarded inline integer code), `S_BOOL` (logical negation of a
guarded boolean) and `S_DOUBLE` (FP code, or a mere number check for `TONUM`).
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## `S_INT` -/

theorem tyK_unIArith (op : Nat) : TyK (unIArith op) := by
  intro i s
  unfold unIArith
  repeat' split
  all_goals simp only [exec_bind, SafeJIT.Jit.SUB, SEXT_W, ADDIW, ADDI, XORI, exec_put,
    deoptIf_stype, deoptIf_ssrc, deoptIf_ltype, exec_pure]
  all_goals simp

theorem guardInt_int1 {ls st : List (BitVec 64)} {a : BitVec 64} {x : Nat → BitVec 64} (i : JIn) (s : JS)
    (hsrc : SrcOk s ls (st ++ [a])) (hP : GIntOk A0 (st.length : Int) s x) (ha : x A0 = a) :
    IntRef ls (st ++ [a]) s (exec (guardInt A0 (st.length : Int)) i s).2 := by
  unfold GIntOk at hP
  rw [Int.toNat_natCast, ha] at hP
  exact guardInt_int A0 st.length i s hsrc (by simp) hP

theorem intRef_unIG {ls st : List (BitVec 64)} {a : BitVec 64} {x : Nat → BitVec 64} (op : Nat) (i : JIn)
    (s : JS) (hsrc : SrcOk s ls (st ++ [a])) (hP : GIntOk A0 (st.length : Int) s x) (ha : x A0 = a) :
    IntRef ls (st ++ [a]) s (exec (unIG op st.length) i s).2 := by
  simp only [unIG, exec_bind]
  obtain ⟨t1, t2, t3⟩ := tyK_unIArith op i (exec (guardInt A0 (st.length : Int)) i s).2
  exact (guardInt_int1 i s hsrc hP ha).trans (IntRef.ofEq t1 t2 t3)

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSegV.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSegV.deoptIfC.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.scrF_ldD.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
variable [Holds SafeJIT.Jit.scr_FCVT_D_W.Stmt]
variable [Holds SafeJIT.Jit.scr_FMV_X_D.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.scr_SRLI.Stmt]
variable [Holds SafeJIT.Jit.scr_SUB.Stmt]
variable [Holds SafeJIT.Jit.scr_guardInt.Stmt]
variable [Holds SafeJIT.Jit.scrP_guardInt.Stmt]
variable [Holds SafeJIT.Jit.scrV_guardInt.Stmt]
variable [Holds SafeJIT.Jit.wp_boxWr.Stmt]
variable [Holds SafeJIT.Jit.wp_canonNan.Stmt]
variable [Holds SafeJIT.Jit.wp_guardBool.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
theorem scr_ADDI {rd a : Nat} (imm : Int) (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (ADDI rd a imm) :=
  ScrSeg.ir (op := fun u v => u + (BitVec.ofInt 12 v).signExtend 64) wp_ADDI hrd h1 h2 (ADDI_eq imm h1 h2)

theorem scr_ADDIW {rd a : Nat} (imm : Int) (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (ADDIW rd a imm) :=
  ScrSeg.ir (op := fun u v => ((u + (BitVec.ofInt 12 v).signExtend 64).extractLsb' 0 32).signExtend 64)
    wp_ADDIW hrd h1 h2 (ADDIW_eq imm h1 h2)

theorem scr_XORI {rd a : Nat} (imm : Int) (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (XORI rd a imm) :=
  ScrSeg.ir (op := fun u v => u ^^^ (BitVec.ofInt 12 v).signExtend 64) wp_XORI hrd h1 h2 (XORI_eq imm h1 h2)

theorem scr_SLTIU {rd a : Nat} (imm : Int) (hrd : ScrR rd) (h1 : rd < 32) (h2 : a < 32) :
    ScrSeg (SLTIU rd a imm) :=
  ScrSeg.ir (op := fun u v => if u < (BitVec.ofInt 12 v).signExtend 64 then 1 else 0) wp_SLTIU hrd h1 h2
    (SLTIU_eq imm h1 h2)

theorem scr_unIArith (op : Nat) : ScrSeg (unIArith op) := by
  have bne : BrF3 BNE := by unfold BrF3; decide
  have beq : BrF3 BEQ := by unfold BrF3; decide
  have cA2 : ScrR A2 := by decide
  have cA3 : ScrR A3 := by decide
  unfold unIArith
  split
  · exact (ScrSeg.deoptIf beq (by decide) (by decide)).bind ((scr_SUB cA2 (by decide) (by decide) (by decide)).bind
      ((scr_SEXT_W cA3 (by decide) (by decide)).bind (ScrSeg.deoptIf bne (by decide) (by decide))))
  split
  · exact (scr_ADDI _ cA2 (by decide) (by decide)).bind ((scr_ADDIW _ cA3 (by decide) (by decide)).bind
      (ScrSeg.deoptIf bne (by decide) (by decide)))
  split
  · exact scr_XORI _ cA3 (by decide) (by decide)
  split
  · exact scr_ADDI _ cA3 (by decide) (by decide)
  · exact scr_pure

theorem scr_unIG (op k : Nat) : ScrSeg (unIG op k) :=
  (scr_guardInt (by decide) (by decide) (by decide)).bind (scr_unIArith op)

theorem scrP_unIG (op k : Nat) : ScrSegP (GIntOk A0 (k : Int)) (unIG op k) :=
  (scrP_guardInt (by decide) (by decide) (by decide)).bind (scr_unIArith op)

theorem ofInt_toInt_neg (x : BitVec 32) : BitVec.ofInt 32 (-x.toInt) = -x := by
  apply BitVec.eq_of_toInt_eq; simp [BitVec.toInt_neg]
theorem ofInt_toInt_inc (x : BitVec 32) : BitVec.ofInt 32 (x.toInt + 1) = x + 1 := by
  simpa using Sep.Bc.ofInt_add x 1#32
theorem ofInt_toInt_dec (x : BitVec 32) : BitVec.ofInt 32 (x.toInt - 1) = x - 1 := by
  simpa using Sep.Bc.ofInt_sub x 1#32

/-- The values `unIArith op` computes in `A3` from `A0`: `BNOT`, and the exact `NEG`, `TONUM`,
`INC`, `DEC` (with `x 0 = 0`), whose results passing the overflow guards are int32s. -/
def UnIV (op : Nat) (y z : Nat → BitVec 64) : Prop :=
  (op = 29 → boxV (z A3) = Sep.Bc.mkInt (~~~ Sep.Bc.lo32 (y A0))) ∧
  (y 0 = 0 → ∀ v, Sep.Bc.unArith op (Sep.Bc.lo32 (y A0)).toInt = some v →
    Sep.Bc.IsI32 v ∧ boxV (z A3) = Sep.Bc.mkInt (BitVec.ofInt 32 v))

/-- `UnIV` given a sign-extended operand. -/
def UnIVs (op : Nat) (y z : Nat → BitVec 64) : Prop :=
  (op = 29 → boxV (z A3) = Sep.Bc.mkInt (~~~ Sep.Bc.lo32 (y A0))) ∧
  (y 0 = 0 → y A0 = ((y A0).extractLsb' 0 32).signExtend 64 →
    ∀ v, Sep.Bc.unArith op (Sep.Bc.lo32 (y A0)).toInt = some v →
    Sep.Bc.IsI32 v ∧ boxV (z A3) = Sep.Bc.mkInt (BitVec.ofInt 32 v))

theorem sext_lo1 {u : BitVec 64} (hu : u = (u.extractLsb' 0 32).signExtend 64) :
    ∃ a : BitVec 32, u = a.signExtend 64 ∧ Sep.Bc.lo32 u = a :=
  ⟨_, hu, by unfold Sep.Bc.lo32; bv_decide⟩

/-! The overflow guards of `NEG`, `INC` and `DEC` leave int32 results only. -/
theorem neg_i32 {u w z : BitVec 64} (h0 : w = 0) (hu : u = (u.extractLsb' 0 32).signExtend 64)
    (h1 : z = ((w - u).extractLsb' 0 32).signExtend 64) (h2 : w - u = z) :
    Sep.Bc.IsI32 (-(Sep.Bc.lo32 u).toInt) := by
  obtain ⟨a, rfl, ea⟩ := sext_lo1 hu
  subst h0 h2
  rw [ea]; simpa using Sep.Bc.i32_sub 0#32 a (by bv_decide)
theorem inc_i32 {u k z : BitVec 64} (hk : k = 1#64) (hu : u = (u.extractLsb' 0 32).signExtend 64)
    (h1 : z = ((u + k).extractLsb' 0 32).signExtend 64) (h2 : u + k = z) :
    Sep.Bc.IsI32 ((Sep.Bc.lo32 u).toInt + 1) := by
  obtain ⟨a, rfl, ea⟩ := sext_lo1 hu
  subst hk h2
  rw [ea]; simpa using Sep.Bc.i32_add a 1#32 (by bv_decide)
theorem dec_i32 {u k z : BitVec 64} (hk : k = 0xFFFFFFFFFFFFFFFF#64) (hu : u = (u.extractLsb' 0 32).signExtend 64)
    (h1 : z = ((u + k).extractLsb' 0 32).signExtend 64) (h2 : u + k = z) :
    Sep.Bc.IsI32 ((Sep.Bc.lo32 u).toInt - 1) := by
  obtain ⟨a, rfl, ea⟩ := sext_lo1 hu
  subst hk h2
  rw [ea]; simpa using Sep.Bc.i32_sub a 1#32 (by bv_decide)

/-- `INC`/`DEC`: the value of `ADDIW` lands in `A3`. -/
theorem scrV_addPair (imm : Int) :
    ScrSegV (fun _ x z => z A3 = ((x A0 + (BitVec.ofInt 12 imm).signExtend 64).extractLsb' 0 32).signExtend 64 ∧
      x A0 + (BitVec.ofInt 12 imm).signExtend 64 = z A3)
      (do ADDI A2 A0 imm; ADDIW A3 A0 imm; deoptIf BNE A2 A3) := by
  have hA0 : A0 < 32 := by decide
  have hA2 : A2 < 32 := by decide
  have hA3 : A3 < 32 := by decide
  have bne : BrF3 BNE := by unfold BrF3; decide
  exact ScrSegV.bind (ScrSegV.instrF (show ScrR A2 by decide) (by decide)
      (fun σ => by rw [ADDI_eq imm hA2 hA0]; exact put_spec _ σ)
      (fun x => x A0 + (BitVec.ofInt 12 imm).signExtend 64)
      (fun hs hc => wp_ADDI (E := ⊤) hA2 hA0 hs hc))
    (ScrSegV.bind (ScrSegV.instrF (show ScrR A3 by decide) (by decide)
        (fun σ => by rw [ADDIW_eq imm hA3 hA0]; exact put_spec _ σ)
        (fun x => ((x A0 + (BitVec.ofInt 12 imm).signExtend 64).extractLsb' 0 32).signExtend 64)
        (fun hs hc => wp_ADDIW (E := ⊤) hA3 hA0 hs hc))
      (ScrSegV.deoptIfC bne hA2 hA3)
      (R := fun _ y z => z A3 = ((y A0 + (BitVec.ofInt 12 imm).signExtend 64).extractLsb' 0 32).signExtend 64 ∧
        y A2 = z A3)
      (fun _ _ _ _ _ h1 h2 => by
        obtain ⟨rfl, hb, -⟩ := h2
        exact ⟨h1.1, by rw [← h1.2 A2 (by decide)]; simpa [brCond, BNE] using hb⟩))
    (fun _ _ _ _ _ h1 h2 => by
      have e := h1.2 A0 (by decide)
      exact ⟨by rw [h2.1, e], by rw [← h1.1, h2.2]⟩)

set_option maxHeartbeats 4000000 in
theorem scrV_unIArith (op : Nat) : ScrSegV (fun _ y z => UnIVs op y z) (unIArith op) := by
  have cA2 : ScrR A2 := by decide
  have cA3 : ScrR A3 := by decide
  have hA0 : A0 < 32 := by decide
  have hA2 : A2 < 32 := by decide
  have hA3 : A3 < 32 := by decide
  have hZ : ZERO < 32 := by decide
  have bne : BrF3 BNE := by unfold BrF3; decide
  have beq : BrF3 BEQ := by unfold BrF3; decide
  by_cases ho : op = 27 ∨ op = 29 ∨ op = 30 ∨ op = 31 ∨ op = 32
  · rcases ho with rfl | rfl | rfl | rfl | rfl
    · rw [show unIArith 27 = (do
          deoptIf BEQ A0 ZERO; SafeJIT.Jit.SUB A2 ZERO A0; SEXT_W A3 A2; deoptIf BNE A2 A3) from rfl]
      refine (ScrSegV.bind (ScrSegV.deoptIf beq hA0 hZ)
        (ScrSegV.bind (ScrSegV.instrF cA2 (by decide)
            (fun σ => by rw [SUB_eq hA2 hZ hA0]; exact put_spec _ σ) (fun x => x ZERO - x A0)
            (fun hs hc => wp_SUB (E := ⊤) hA2 hZ hA0 hs hc))
          (ScrSegV.bind (ScrSegV.instrF cA3 (by decide)
              (fun σ => by rw [SEXT_W_eq hA3 hA2]; exact put_spec _ σ)
              (fun x => ((x A2).extractLsb' 0 32).signExtend 64)
              (fun hs hc => wp_SEXT_W (E := ⊤) hA3 hA2 hs hc))
            (ScrSegV.deoptIfC bne hA2 hA3)
            (R := fun _ y z => z A3 = ((y A2).extractLsb' 0 32).signExtend 64 ∧ y A2 = z A3)
            (fun _ _ _ _ _ h1 h2 => by
              obtain ⟨rfl, hb, -⟩ := h2
              exact ⟨h1.1, by rw [← h1.2 A2 (by decide)]; simpa [brCond, BNE] using hb⟩))
          (R := fun _ x z => z A3 = ((x ZERO - x A0).extractLsb' 0 32).signExtend 64 ∧ x ZERO - x A0 = z A3)
          (fun _ _ _ _ _ h1 h2 => ⟨by rw [h2.1, h1.1], by rw [← h1.1, h2.2]⟩))
        (R := fun _ x z => z A3 = ((x ZERO - x A0).extractLsb' 0 32).signExtend 64 ∧ x ZERO - x A0 = z A3)
        (fun _ _ _ _ _ h1 h2 => by subst h1; exact h2)).mono ?_
      intro _ y z h
      refine ⟨nofun, fun h0 hs v hv => ?_⟩
      rcases Sep.Bc.unArith_some hv with ⟨-, -, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · refine ⟨neg_i32 h0 hs h.1 h.2, ?_⟩
        rw [ofInt_toInt_neg, h.1, show ZERO = 0 from rfl, h0]
        unfold boxV Sep.Bc.mkInt Sep.Bc.lo32 INT_BOX; bv_decide
      all_goals exact absurd h' (by decide)
    · rw [show unIArith 29 = XORI A3 A0 (-1) from rfl]
      refine (ScrSegV.instr cA3 (by decide)
        (fun σ => by rw [XORI_eq (-1) hA3 hA0]; exact put_spec _ σ)
        (fun x => x A0 ^^^ (BitVec.ofInt 12 (-1)).signExtend 64)
        (fun hs hc => wp_XORI hA3 hA0 hs hc)).mono ?_
      intro _ y z hz
      refine ⟨fun _ => ?_, fun _ _ v hv => ?_⟩
      · rw [hz]; unfold boxV Sep.Bc.mkInt Sep.Bc.lo32 INT_BOX; bv_decide
      · rcases Sep.Bc.unArith_some hv with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;>
          exact absurd h' (by decide)
    · rw [show unIArith 30 = ADDI A3 A0 0 from rfl]
      refine (ScrSegV.instr cA3 (by decide)
        (fun σ => by rw [ADDI_eq 0 hA3 hA0]; exact put_spec _ σ)
        (fun x => x A0 + (BitVec.ofInt 12 0).signExtend 64)
        (fun hs hc => wp_ADDI hA3 hA0 hs hc)).mono ?_
      intro _ y z hz
      refine ⟨nofun, fun _ _ v hv => ?_⟩
      rcases Sep.Bc.unArith_some hv with ⟨h', -⟩ | ⟨-, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩
      all_goals try exact absurd h' (by decide)
      refine ⟨Sep.Bc.i32_toInt _, ?_⟩
      rw [BitVec.ofInt_toInt, hz]; unfold boxV Sep.Bc.mkInt Sep.Bc.lo32 INT_BOX; bv_decide
    · rw [show unIArith 31 = (do ADDI A2 A0 1; ADDIW A3 A0 1; deoptIf BNE A2 A3) from rfl]
      refine (scrV_addPair 1).mono fun _ y z h => ⟨nofun, fun _ hs v hv => ?_⟩
      rcases Sep.Bc.unArith_some hv with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, rfl⟩ | ⟨h', -⟩
      all_goals try exact absurd h' (by decide)
      refine ⟨inc_i32 (by decide) hs h.1 h.2, ?_⟩
      rw [ofInt_toInt_inc, h.1]; unfold boxV Sep.Bc.mkInt Sep.Bc.lo32 INT_BOX; bv_decide
    · rw [show unIArith 32 = (do ADDI A2 A0 (-1); ADDIW A3 A0 (-1); deoptIf BNE A2 A3) from rfl]
      refine (scrV_addPair (-1)).mono fun _ y z h => ⟨nofun, fun _ hs v hv => ?_⟩
      rcases Sep.Bc.unArith_some hv with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, rfl⟩
      all_goals try exact absurd h' (by decide)
      refine ⟨dec_i32 (by decide) hs h.1 h.2, ?_⟩
      rw [ofInt_toInt_dec, h.1]; unfold boxV Sep.Bc.mkInt Sep.Bc.lo32 INT_BOX; bv_decide
  · exact (ScrSegV.ofScr (scr_unIArith op)).mono fun _ y z _ => ⟨fun h => absurd (.inr (.inl h)) ho,
      fun _ _ v hv => by
        rcases Sep.Bc.unArith_some hv with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;> omega⟩

/-- `unIG` with the values of `unIArith`. -/
theorem scrV_unIG (op k : Nat) :
    ScrSegV (fun s x x' => GIntOk A0 (k : Int) s x ∧ UnIV op x x') (unIG op k) := by
  unfold unIG
  refine ScrSegV.bind (scrV_guardInt (r := A0) (k := (k : Int)) (by decide) (by decide) (by decide))
    (scrV_unIArith op) ?_
  intro i s x y z ⟨hg, h1, h2⟩ ⟨q1, q2⟩
  refine ⟨hg, fun h => ?_, fun h0 v hv => ?_⟩
  · rw [q1 h, h1, lo32_sext]
  · rw [h1, lo32_sext] at q2
    exact q2 (by rw [h2 0 (by decide) (by decide)]; exact h0) (by bv_decide) v hv

end

theorem pk_unIArith (op : Nat) : PK (unIArith op) := by
  unfold unIArith SafeJIT.Jit.SUB SEXT_W ADDIW ADDI XORI; pk_tac
theorem pk_unIG (op k : Nat) : PK (unIG op k) := (pk_guardInt _ _).bind fun _ => pk_unIArith op
theorem pk_guardBool (r : Nat) (k : Int) : PK (guardBool r k) := by
  unfold guardBool stypeAt XOR SLTIU; pk_tac

open Std.Do in
theorem unIG_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ unIG op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  mvcgen [unIG, unIArith] <;> simp_all

open Std.Do in
theorem unIA_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ unIA op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold unIA
  exact @jm_bind_spec _ _ _ _ (@unIG_spec op k) (@intT_spec k) σ

open Std.Do in
theorem unIN_spec (k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ unIN k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold unIN
  exact @jm_bind_spec _ _ _ _ (fun σ => guardInt_spec A0 (k : Int) σ)
    (fun σ => @jm_bind_spec _ _ (SLTIU A3 A0 1) _ (fun σ => by
      rw [SLTIU_eq 1 (show A3 < 32 by decide) (show A0 < 32 by decide)]; exact put_spec _ σ)
      (fun σ => @jm_bind_spec _ _ (boxBool A3) (storeStack A3 k AT_BOOL) (@boxBool_spec A3)
        (@storeStack_spec A3 k AT_BOOL) σ) σ) σ

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSegV.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSegV.deoptIfC.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.scrF_ldD.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
variable [Holds SafeJIT.Jit.scr_FCVT_D_W.Stmt]
variable [Holds SafeJIT.Jit.scr_FMV_X_D.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.scr_SRLI.Stmt]
variable [Holds SafeJIT.Jit.scr_SUB.Stmt]
variable [Holds SafeJIT.Jit.scr_guardInt.Stmt]
variable [Holds SafeJIT.Jit.scrP_guardInt.Stmt]
variable [Holds SafeJIT.Jit.scrV_guardInt.Stmt]
variable [Holds SafeJIT.Jit.wp_boxWr.Stmt]
variable [Holds SafeJIT.Jit.wp_canonNan.Stmt]
variable [Holds SafeJIT.Jit.wp_guardBool.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- The `S_INT` arithmetic path after loading the operand. -/
theorem wp_unIA {op : Nat} {a : BitVec 64} (hN : op ≠ 28) (hr : RegsOk ε x ls) (hva : x A0 = a) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hV : VOk ε.i s (st.length + 1)) {p : JS} (hpk : p.pkind = s.pkind) (hpa : p.parg = s.parg) (hpp : p.pb = s.pb)
    (hc : CF ε.i q s (exec (unIA op st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (unIA op st.length) ε.i s).2 p ls (st ++ [a]) -∗
      KFP ε Φ (exec (unIA op st.length) ε.i s).2 (st.length + 1)
        (RRes ls st (Bc.UnRes op a)) -∗
      tyOk s ls (st ++ [a]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  rw [show ∀ X st', KDP ε Φ q X p ls st' = KDP ε Φ q X s ls st' from fun _ _ => by unfold KDP; rw [hpk, hpa, hpp]]
  unfold unIA at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  generalize hk : ((st.length : Nat) : Int) = k at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (unIG_spec op st.length) (intT_spec k) hs hc
  subst hk
  have s1 := (ext_exec (unIG_spec op st.length) ε.i hs).sw
  ihave %hsrc := tyOk_src $$ Ht
  have ir := fun hP => (intRef_unIG op ε.i s hsrc hP hva).prefix
  obtain ⟨p1, p2, p3, p4⟩ := pk_unIG op st.length ε.i s
  have W := (scrV_unIG op st.length).2 (Φ := Φ) (f := f) hs c0 hr
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (unIG op st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 ir W p1 p2 p3 p4
  rw [hs2]
  have hv2 : s2.virt = true := p4.trans hV.virt
  rw [exec_boxInt (show A3 < 32 by decide)] at c1 ⊢
  rw [exec_storeStack (show A3 < 32 by decide) _ (by unfold SmallS; omega)] at c1 ⊢
  simp only [ssW, hv2, if_true, _root_.true_and, Int.toNat_natCast, ite_min, p1, p2, p3] at c1 ⊢
  have hC := CF.app' s1 (ws := boxWr A3 ++ [wMV (preg st.length) A3]) (by simp) (by rfl) (by rfl) c1
  obtain ⟨cb, cs⟩ := Seg.append.1 hC
  rw [show (boxWr A3).length = 3 from rfl] at cs
  iapply W $$ Hc
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩
    unfold KDP
    iapply D $$ %(by simpa using hg) %x' %f' %⟨hr'.1, hf.trans hf'⟩
    iapply (jResP_agree (fun k _ _ => hr'.2 _ (preg_mem k))) $$ R
  · iintro %x' %f' %⟨hr', hf', hP, hVal⟩
    replace hf := hf.trans hf'
    replace ir := ir hP
    iapply (wp_boxWr (show A3 < 32 by decide) (by decide) (by decide) cb) $$ Hc
    iintro !>
    generalize hx1 : updX x' A3 (((x' A3 <<< 32) >>> 32) ||| x' S2) = x1
    have hv : IsNum (x1 A3) := by
      rw [← hx1, show x' S2 = INT_BOX from hr'.1.2.2.2.1]; simp only [updX, A3]; simp; exact boxInt_isNum _
    have hr1 : RegsOk ε x1 ls := hx1 ▸ hr'.1.upd (show A3 ∈ callerSaved by decide) _
    ihave R := jResP_pop $$ R
    ihave R := jResP_agree (y := x1)
      (fun k _ _ => by rw [← hx1, updX_ne _ _ _ _ (nA3 k)]; exact hr'.2 _ (preg_mem k)) $$ R
    iapply (wp_pushV (pk := s.pkind) (pa := s.parg) (pb := s.pb) (st := st) (rs := A3) (show A3 < 32 by decide) cs
      (by have := hV.pb; simp only [NPOOL]; omega) (by have := hV.pk; omega) (by have := hV.pa; omega)) $$ Hj R []
    · imodintro; iapply (isNum_valOk hv)
    iintro !> R
    unfold KFP
    simp only [List.length_append, boxWr, List.length_cons, List.length_nil]
    iapply K $$ %_ %f' %ls %(st ++ [_]) %⟨hr1.upd (preg_cs _) _, hf, hls, by simp, rfl, _,
      ⟨fun h28 => absurd h28 hN, fun h29 _ => by
        rw [← hx1, updX_same _ _ _ (by decide), show x' S2 = INT_BOX from hr'.1.2.2.2.1, ← hva]
        exact hVal.1 h29, fun _ _ v hv _ => .inl ⟨(hVal.2 hr.1 v (by rw [hva]; exact hv)).1, by
        rw [← hx1, updX_same _ _ _ (by decide), show x' S2 = INT_BOX from hr'.1.2.2.2.1]
        exact (hVal.2 hr.1 v (by rw [hva]; exact hv)).2⟩⟩, rfl⟩ [] R HV
    iapply (tyOk_pushT (s := s2) (t := AT_INT) (by simp) (by simp) (by simp))
    isplit
    · iapply (tyOk_int ir)
      iapply tyOk_pop $$ Ht
    · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)) (fun _ => by
        rw [← hx1, show x' S2 = INT_BOX from hr'.1.2.2.2.1]; simp only [updX, A3]; simp; exact boxInt_isInt _))

/-- The `S_INT` logical negation after loading the operand. -/
theorem wp_unIN {a : BitVec 64} (hr : RegsOk ε x ls) (hva : x A0 = a) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hV : VOk ε.i s (st.length + 1)) {p : JS} (hpk : p.pkind = s.pkind) (hpa : p.parg = s.parg) (hpp : p.pb = s.pb)
    (hc : CF ε.i q s (exec (unIN st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (unIN st.length) ε.i s).2 p ls (st ++ [a]) -∗
      KFP ε Φ (exec (unIN st.length) ε.i s).2 (st.length + 1) (RRes ls st (Bc.NotRes a)) -∗
      tyOk s ls (st ++ [a]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  rw [show ∀ X st', KDP ε Φ q X p ls st' = KDP ε Φ q X s ls st' from fun _ _ => by unfold KDP; rw [hpk, hpa, hpp]]
  unfold unIN at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  generalize hk : ((st.length : Nat) : Int) = k at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (fun σ => guardInt_spec A0 k σ)
    (fun σ => @jm_bind_spec _ _ (SLTIU A3 A0 1) _ (fun σ => by
      rw [SLTIU_eq 1 (show A3 < 32 by decide) (show A0 < 32 by decide)]; exact put_spec _ σ)
      (fun σ => @jm_bind_spec _ _ (boxBool A3) (storeStack A3 k AT_BOOL) (@boxBool_spec A3)
        (@storeStack_spec A3 k AT_BOOL) σ) σ) hs hc
  subst hk
  have s1 := (ext_exec (fun σ => guardInt_spec A0 (st.length : Int) σ) ε.i hs).sw
  ihave %hsrc := tyOk_src $$ Ht
  have ir := fun hP => (guardInt_int1 ε.i s hsrc hP hva).prefix
  ihave %htI := tyOk_topInt $$ Ht
  obtain ⟨p1, p2, p3, p4⟩ := pk_guardInt A0 (st.length : Int) ε.i s
  have W := (scrV_guardInt (k := (st.length : Int)) (show ScrR A0 by decide) (by decide) (by decide)).2
    (Φ := Φ) (f := f) hs c0 hr
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (guardInt A0 (st.length : Int)) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 ir W p1 p2 p3 p4
  rw [hs2]
  have hv2 : s2.virt = true := p4.trans hV.virt
  rw [SLTIU_eq 1 (show A3 < 32 by decide) (show A0 < 32 by decide), exec_put] at c1 ⊢
  rw [exec_boxBool (show A3 < 32 by decide)] at c1 ⊢
  rw [exec_storeStack (show A3 < 32 by decide) _ (by unfold SmallS; omega)] at c1 ⊢
  simp only [ssW, hv2, if_true, _root_.true_and, Int.toNat_natCast, ite_min, p1, p2, p3] at c1 ⊢
  have hC := CF.app' s1 (ws := [(Instr.sltiu (rg A3) (rg A0) (BitVec.ofInt 12 1)).encode] ++
    ([(Instr.or (rg A3) (rg A3) (rg S3)).encode] ++ [wMV (preg st.length) A3])) (by simp) (by rfl) (by rfl) c1
  obtain ⟨ca, hC⟩ := Seg.append.1 hC
  obtain ⟨cb, cs⟩ := Seg.append.1 hC
  iapply W $$ Hc
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩
    unfold KDP
    iapply D $$ %(by simpa using hg) %x' %f' %⟨hr'.1, hf.trans hf'⟩
    iapply (jResP_agree (fun k _ _ => hr'.2 _ (preg_mem k))) $$ R
  · iintro %x' %f' %⟨hr', hf', hP, hA0, -⟩
    replace hf := hf.trans hf'
    have hI : Bc.IsInt a := by
      rcases hP with h | h
      · exact htI (by simpa using h)
      · exact hva ▸ h
    replace ir := ir hP
    iapply (wp_seg (fun s => by rw [SLTIU_eq 1 (show A3 < 32 by decide) (show A0 < 32 by decide), exec_put])
      (fun s hs hc => wp_SLTIU (show A3 < 32 by decide) (show A0 < 32 by decide) hs hc)
      ca (Nat.le_of_lt (Seg.lt ca))) $$ Hc
    iintro !>
    simp only [List.length_cons, List.length_nil]
    iapply (wp_seg (fun s => by rw [OR_eq (show A3 < 32 by decide) (show A3 < 32 by decide)
      (show S3 < 32 by decide), exec_put])
      (fun s hs hc => wp_OR (show A3 < 32 by decide) (show A3 < 32 by decide) (show S3 < 32 by decide) hs hc)
      cb (Nat.le_of_lt (Seg.lt cb))) $$ Hc
    iintro !>
    simp only []
    generalize hvd : (if x' A0 < BitVec.signExtend 64 (BitVec.ofInt 12 1) then (1 : BitVec 64) else 0) = v
    have hv : v = 0#64 ∨ v = 1#64 := by subst hvd; split <;> simp
    have hn : Bc.NotRes a (v ||| V_FALSE) := by
      have e : v ||| V_FALSE = if Bc.lo32 a = 0 then Bc.vTrue else Bc.vFalse := by
        subst hvd; rw [hA0, hva]; unfold Bc.lo32 Bc.vTrue Bc.vFalse V_FALSE; bv_decide
      rw [e]; exact Bc.NotRes.int hI
    have e : updX (updX x' A3 v) A3 (updX x' A3 v A3 ||| updX x' A3 v S3) = updX x' A3 (v ||| V_FALSE) := by
      rw [updX_updX_same, show updX x' A3 v S3 = x' S3 by simp [updX, A3, S3],
        show x' S3 = V_FALSE from hr'.1.2.2.2.2.1]
      simp [updX, A3]
    rw [e]
    generalize hx1 : updX x' A3 (v ||| V_FALSE) = x1
    have hv' : x1 A3 = v ||| V_FALSE := by rw [← hx1]; simp [updX, A3]
    have hr1 : RegsOk ε x1 ls := hx1 ▸ hr'.1.upd (show A3 ∈ callerSaved by decide) _
    ihave R := jResP_pop $$ R
    ihave R := jResP_agree (y := x1)
      (fun k _ _ => by rw [← hx1, updX_ne _ _ _ _ (nA3 k)]; exact hr'.2 _ (preg_mem k)) $$ R
    iapply (wp_pushV (pk := s.pkind) (pa := s.parg) (pb := s.pb) (st := st) (rs := A3) (show A3 < 32 by decide) cs
      (by have := hV.pb; simp only [NPOOL]; omega) (by have := hV.pk; omega) (by have := hV.pa; omega)) $$ Hj R []
    · imodintro; rw [hv']; iapply (special_valOk (boxBool_special hv))
    iintro !> R
    unfold KFP
    simp only [List.length_append, List.length_cons, List.length_nil]
    iapply K $$ %_ %f' %ls %(st ++ [_]) %⟨hr1.upd (preg_cs _) _, hf, hls, by simp, rfl, _,
      by rw [hv']; exact hn, rfl⟩ [] R HV
    iapply (tyOk_pushT (s := s2) (t := AT_BOOL) (by simp) (by simp) (by simp))
    isplit
    · iapply (tyOk_int ir)
      iapply tyOk_pop $$ Ht
    · rw [hv']
      iapply (tyV_triv (by decide) (fun _ => boxBool_tf hv))

spec_holds wp_ld1 := by
  iintro #Hj R K
  have ga : ∀ h, (st ++ [a])[st.length]'h = a := by simp
  iapply (wp_fetch (s := s) (st := st ++ [a]) (k := st.length) (show A0 < 32 by decide) (by decide) (by decide)
    hC hr hls (by simp) (by omega) (.inr hv)) $$ Hj R
  simp only [ga]
  iintro !> %x1 %⟨h1, h2⟩ R #Ha
  ihave R := jResP_agree (y := x1) (fun k _ _ => h2 _ (preg_nA0 k) (preg_nT6 k)) $$ R
  iapply K $$ %x1 %⟨⟨hr.fetch (by decide) h2, fun j hj => h2 j (fun e => absurd (e ▸ hj) (by decide))
    (fun e => absurd (e ▸ hj) (by decide))⟩, h1⟩ R Ha

theorem lsW_len1 (s : JS) (k : Nat) :
    ({ s with buf := s.buf ++ lsW ε.i.fc.nlocals s A0 k } : JS).buf.length =
      s.buf.length + (lsW ε.i.fc.nlocals s A0 k).length := by simp

/-- A unary operator with the `S_INT` strategy. -/
theorem wp_UnI {pc op : Nat} {a : BitVec 64} (ho1 : 27 ≤ op) (ho2 : op ≤ 32) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_INT)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s) (hV : VOk ε.i s (st.length + 1))
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 s ls (st ++ [a]) -∗
      KFP ε Φ (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 (st.length + 1) (RRes ls st (Bc.UnRes op a)) -∗
      tyOk s ls (st ++ [a]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj D K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have e := exec_genUnopI (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a]).length) (pc := pc) (op := op)
    h1 (by simp) (by omega)
  rw [exec_Un ho1 ho2 hfb, e] at hc ⊢
  simp only at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ lsW ε.i.fc.nlocals s A0 st.length } := StW.app hs (by simp) rfl rfl
  by_cases hN : op = Op.NOT
  · simp only [if_pos hN] at hc ⊢
    obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => @unIN_spec st.length σ) ε.i hs1) hc
    have hC := CF.app hs rfl c0
    iapply (wp_ld1 (a := a) hr hV.virt hls (by omega) hC) $$ Hj R
    iintro !> %x' %⟨hr', hva⟩ R #Ha
    rw [← lsW_len1]
    ihave K := KFP_res (P := Bc.NotRes a) (Q := Bc.UnRes op a)
      (fun _ h => ⟨fun _ => h, fun h29 => absurd (hN.symm.trans h29) (by decide),
        fun _ _ v hv _ => absurd hv (by rw [hN]; nofun)⟩) $$ K
    iapply (wp_unIN hr'.1 hva hf hls hms hs1 ⟨hV.1, hV.2, hV.3, hV.4⟩ (p := s) rfl rfl rfl c1) $$ Hj D K [] R HV
    iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
    iexact Ht
  · simp only [if_neg hN] at hc ⊢
    obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => @unIA_spec op st.length σ) ε.i hs1) hc
    have hC := CF.app hs rfl c0
    iapply (wp_ld1 (a := a) hr hV.virt hls (by omega) hC) $$ Hj R
    iintro !> %x' %⟨hr', hva⟩ R #Ha
    rw [← lsW_len1]
    iapply (wp_unIA (by simpa [Op.NOT] using hN) hr'.1 hva hf hls hms hs1 ⟨hV.1, hV.2, hV.3, hV.4⟩ (p := s) rfl rfl rfl c1) $$ Hj D K [] R HV
    iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
    iexact Ht

end

/-! ## `S_BOOL` -/

open Std.Do in
theorem xoriB_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ XORI A3 A0 1 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  rw [XORI_eq 1 (show A3 < 32 by decide) (show A0 < 32 by decide)]; exact put_spec _ σ

open Std.Do in
theorem unBT_spec (k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ unBT k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold unBT
  exact @jm_bind_spec _ _ _ _ (@xoriB_spec) (@storeStack_spec A3 k AT_BOOL) σ

open Std.Do in
theorem unB_spec (k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ unB k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold unB
  exact @jm_bind_spec _ _ _ _ (fun σ => guardBool_spec A0 (k : Int) σ) (@unBT_spec k) σ

theorem notB {v : BitVec 64} (h : v = V_TRUE ∨ v = V_FALSE) :
    (v ^^^ (BitVec.ofInt 12 (1 : Int)).signExtend 64 = V_TRUE ∨
      v ^^^ (BitVec.ofInt 12 (1 : Int)).signExtend 64 = V_FALSE) ∧
    IsSpecial (v ^^^ (BitVec.ofInt 12 (1 : Int)).signExtend 64) := by
  rcases h with rfl | rfl <;> (unfold IsSpecial V_TRUE V_FALSE ptrMask; decide)

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSegV.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSegV.deoptIfC.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.scrF_ldD.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
variable [Holds SafeJIT.Jit.scr_FCVT_D_W.Stmt]
variable [Holds SafeJIT.Jit.scr_FMV_X_D.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.scr_SRLI.Stmt]
variable [Holds SafeJIT.Jit.scr_SUB.Stmt]
variable [Holds SafeJIT.Jit.scr_guardInt.Stmt]
variable [Holds SafeJIT.Jit.scrP_guardInt.Stmt]
variable [Holds SafeJIT.Jit.scrV_guardInt.Stmt]
variable [Holds SafeJIT.Jit.wp_boxWr.Stmt]
variable [Holds SafeJIT.Jit.wp_canonNan.Stmt]
variable [Holds SafeJIT.Jit.wp_guardBool.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

theorem tyV_bool {v : BitVec 64} : tyV (G := G) (HG := HG) AT_BOOL v ⊢ ⌜v = V_TRUE ∨ v = V_FALSE⌝ := by
  unfold tyV; iintro ⟨-, %h⟩; ipureintro; exact h.1 rfl

theorem nT0 (k : Nat) : preg k ≠ T0 := fun h => absurd (h ▸ preg_mem k) (by decide)

/-- `XORI A3 A0 1; storeStack A3 k AT_BOOL` for a boolean in `A0`. -/
theorem wp_unBT {a : BitVec 64} {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat}
    (hr : RegsOk ε x ls) (hv : x A0 = a) (hb : a = V_TRUE ∨ a = V_FALSE)
    (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hV : VOk ε.i s (st.length + 1)) (e1 : s.pkind = pk) (e2 : s.parg = pa) (e3 : s.pb = pb)
    (hc : CF ε.i q s (exec (unBT st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KFP ε Φ (exec (unBT st.length) ε.i s).2 (st.length + 1) (RRes ls st (Bc.NotRes a)) -∗
      tyOk s ls st -∗ jResP ε Φ pk pa pb x ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  subst e1 e2 e3
  unfold unBT at hc ⊢
  iintro #Hj K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  obtain ⟨c0, c1⟩ := CF.bind (f := fun _ => storeStack A3 (st.length : Int) AT_BOOL) (@xoriB_spec)
    (fun σ => storeStack_spec _ _ _ σ) hs hc
  have s1 := (ext_exec (@xoriB_spec) ε.i hs).sw
  simp only [exec_bind] at c1 ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (XORI A3 A0 1) ε.i s).2 = s2 := ⟨_, rfl⟩
  have eT : s2.stype = s.stype ∧ s2.ssrc = s.ssrc ∧ s2.ltype = s.ltype ∧ s2.pkind = s.pkind ∧
      s2.parg = s.parg ∧ s2.pb = s.pb ∧ s2.virt = s.virt := by
    subst hs2; rw [XORI_eq 1 (show A3 < 32 by decide) (show A0 < 32 by decide), exec_put]; simp
  rw [exec_storeStack (show A3 < 32 by decide) _ (by unfold SmallS; omega)] at c1 ⊢
  rw [hs2] at c1 s1 ⊢
  simp only [ssW, eT.2.2.2.2.2.2, hV.virt, if_true, _root_.true_and, Int.toNat_natCast, ite_min, eT.2.2.2.1,
    eT.2.2.2.2.1, eT.2.2.2.2.2.1] at c1 ⊢
  have hC := CF.app' s1 (ws := [wMV (preg st.length) A3]) (by simp) (by rfl) (by rfl) c1
  iapply (wp_XORI (show A3 < 32 by decide) (show A0 < 32 by decide) hs c0) $$ Hc
  iintro !>
  rw [hs2, hv]
  simp only []
  obtain ⟨hb', hsp⟩ := notB hb
  have hn : Bc.NotRes a (a ^^^ (BitVec.ofInt 12 (1 : Int)).signExtend 64) := by
    rcases hb with rfl | rfl
    · rw [show V_TRUE ^^^ (BitVec.ofInt 12 (1 : Int)).signExtend 64 = Bc.vFalse by decide]
      exact Bc.NotRes.true_
    · rw [show V_FALSE ^^^ (BitVec.ofInt 12 (1 : Int)).signExtend 64 = Bc.vTrue by decide]
      exact Bc.NotRes.false_
  generalize a ^^^ (BitVec.ofInt 12 (1 : Int)).signExtend 64 = w at hb' hsp hn
  generalize hx1 : updX x A3 w = x1
  have hw : x1 A3 = w := by rw [← hx1]; simp [updX, A3]
  have hr1 : RegsOk ε x1 ls := hx1 ▸ hr.upd (show A3 ∈ callerSaved by decide) _
  ihave R := jResP_pop $$ R
  ihave R := jResP_agree (y := x1) (fun k _ _ => by rw [← hx1, updX_ne _ _ _ _ (nA3 k)]) $$ R
  iapply (wp_pushV (pk := s.pkind) (pa := s.parg) (pb := s.pb) (st := st) (rs := A3) (show A3 < 32 by decide) hC
    (by have := hV.pb; simp only [NPOOL]; omega) (by have := hV.pk; omega) (by have := hV.pa; omega)) $$ Hj R []
  · imodintro; rw [hw]; iapply (special_valOk hsp)
  iintro !> R
  unfold KFP
  simp only [List.length_append, List.length_cons, List.length_nil]
  iapply K $$ %_ %f %ls %(st ++ [_]) %⟨hr1.upd (preg_cs _) _, hf, hls, by simp, rfl, _,
      by rw [hw]; exact hn, rfl⟩ [] R HV
  iapply (tyOk_pushT (s := s) (t := AT_BOOL) (by simp [eT.1]) (by simp [eT.2.1]) (by simp [eT.2.2.1]))
  isplit
  · iexact Ht
  · rw [hw]; iapply (tyV_triv (by decide) (fun _ => hb'))

/-- The `S_BOOL` negation after loading the operand into `A0`. -/
theorem wp_unB {a : BitVec 64} (hr : RegsOk ε x ls) (hv : x A0 = a) (hf : FKeep ε.f0 f)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hV : VOk ε.i s (st.length + 1)) {p : JS} (hpk : p.pkind = s.pkind) (hpa : p.parg = s.parg) (hpp : p.pb = s.pb)
    (hc : CF ε.i q s (exec (unB st.length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (unB st.length) ε.i s).2 p ls (st ++ [a]) -∗
      KFP ε Φ (exec (unB st.length) ε.i s).2 (st.length + 1) (RRes ls st (Bc.NotRes a)) -∗
      tyOk s ls (st ++ [a]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  rw [show ∀ X st', KDP ε Φ q X p ls st' = KDP ε Φ q X s ls st' from fun _ _ => by unfold KDP; rw [hpk, hpa, hpp]]
  unfold unB at hc ⊢
  obtain ⟨cg, cj⟩ := CF.bind (f := fun _ => unBT st.length)
    (fun σ => guardBool_spec A0 (st.length : Int) σ) (fun σ => @unBT_spec st.length σ) hs hc
  have hsg := (ext_exec (fun σ => guardBool_spec A0 (st.length : Int) σ) ε.i hs).sw
  obtain ⟨p1, p2, p3, p4⟩ := pk_guardBool A0 (st.length : Int) ε.i s
  simp only [exec_bind] at cj ⊢
  iintro #Hj D K #Ht R #HV
  ihave #Hc := jCtx_code $$ Hj
  by_cases hb : s.stype.getD st.length 0 = AT_BOOL
  · have e := exec_guardBool_triv (r := A0) (i := ε.i) (s := s) (k := (st.length : Int)) (by simpa using hb)
    simp only [e] at cj ⊢
    ihave #Ha := tyOk_getS (s := s) (ls := ls) (st := st ++ [a]) (k := st.length) (v := a) (by simp) $$ Ht
    rw [hb]
    ihave %hab := tyV_bool $$ Ha
    iapply (wp_unBT hr hv hab hf hls hms hs hV rfl rfl rfl cj) $$ Hj K [] R HV
    iapply tyOk_pop $$ Ht
  · iapply (wp_guardBool (x := x) (f := f) (show A0 < 32 by decide) (by simpa using hb) hr.1
      hr.2.2.2.2.1 hs cg) $$ Hc
    iintro !>
    rw [hv]
    split
    · rename_i hbv
      ihave R := jResP_agree (y := updX x T0 1) (fun k _ _ => updX_ne _ _ _ _ (nT0 k)) $$ R
      iapply (wp_unBT (hr.upd (show T0 ∈ callerSaved by decide) 1) (by rw [updX_ne _ _ _ _ (by decide)]; exact hv)
        hbv hf hls hms hsg ⟨p4.trans hV.virt, by rw [p3]; exact hV.pb, by rw [p1]; exact hV.pk,
          by rw [p2]; exact hV.pa⟩ p1 p2 p3 cj) $$ Hj K [] R HV
      iapply (tyOk_refined (guardBool_types hb))
      isplitl []
      · iexact Ht
      · iapply (tyV_triv (by decide) (fun _ => hbv))
    · unfold KDP
      iapply D $$ %(Ext.guards_ne (ext_exec (fun σ => @unBT_spec st.length σ) ε.i hsg)
        (guardBool_guards (by simpa using hb) cg)) %_ %f %⟨hr.upd (show T0 ∈ callerSaved by decide) 0, hf⟩
      iapply (jResP_agree (fun k _ _ => updX_ne _ _ _ _ (nT0 k))) $$ R

/-- A unary operator with the `S_BOOL` strategy. -/
theorem wp_UnB {pc op : Nat} {a : BitVec 64} (ho1 : 27 ≤ op) (ho2 : op ≤ 32) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_BOOL) (h28 : op = 28)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s) (hV : VOk ε.i s (st.length + 1))
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 s ls (st ++ [a]) -∗
      KFP ε Φ (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 (st.length + 1) (RRes ls st (Bc.UnRes op a)) -∗
      tyOk s ls (st ++ [a]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj D K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have e := exec_genUnopB (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a]).length) (pc := pc) (op := op)
    h1 (by simp) (by omega)
  rw [exec_Un ho1 ho2 hfb, e] at hc ⊢
  simp only at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ lsW ε.i.fc.nlocals s A0 st.length } := StW.app hs (by simp) rfl rfl
  obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => @unB_spec st.length σ) ε.i hs1) hc
  have hC := CF.app hs rfl c0
  iapply (wp_ld1 (a := a) hr hV.virt hls (by omega) hC) $$ Hj R
  iintro !> %x' %⟨hr', hv⟩ R #Ha
  rw [← lsW_len1]
  ihave K := KFP_res (P := Bc.NotRes a) (Q := Bc.UnRes op a)
    (fun _ h => ⟨fun _ => h, fun h29 => absurd (h28.symm.trans h29) (by decide),
      fun _ _ v hv _ => absurd hv (by rw [h28]; nofun)⟩) $$ K
  iapply (wp_unB hr'.1 hv hf hls hms hs1 ⟨hV.1, hV.2, hV.3, hV.4⟩ (p := s) rfl rfl rfl c1) $$ Hj D K [] R HV
  iapply (tyOk_congr (s := s) (by rfl) (by rfl) (by rfl))
  iexact Ht

end

/-! ## `S_DOUBLE` -/

open Std.Do in
theorem dUOp_spec (op : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dUOp op ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold dUOp; split
  · exact put_spec _ σ
  · refine @jm_bind_spec _ _ _ _ (fun σ => by
      rw [ADDI_eq 1 (show T0 < 32 by decide) (show ZERO < 32 by decide)]; exact put_spec _ σ)
      (@jm_bind_spec _ _ _ _ (fun σ => put_spec _ σ) (fun σ => ?_)) σ
    split <;> exact put_spec _ σ

open Std.Do in
theorem dUX_spec (op k : Nat) (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dUX op k ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold dUX
  exact @jm_bind_spec _ _ _ _ (@loadDouble_spec FT0 (k : Int))
    (@jm_bind_spec _ _ _ _ (@dUOp_spec op) (fun σ => put_spec _ σ)) σ

open Std.Do in
theorem dNC_spec (σ : Snap) : ⦃fun _ s => ⌜Pre σ s⌝⦄ dNC ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  unfold dNC
  exact @jm_bind_spec _ _ _ _ (fun σ => by
    rw [SRLI_eq (show T0 < 32 by decide) (show A0 < 32 by decide) (by decide)]; exact put_spec _ σ)
    (fun σ => deoptIf_spec _ _ _ σ) σ

theorem tyK_dUX (op k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 40) :
    (exec (dUX op k) i s).2.stype = s.stype ∧ (exec (dUX op k) i s).2.ssrc = s.ssrc ∧
      (exec (dUX op k) i s).2.ltype = s.ltype := by
  simp only [dUX, exec_bind]
  obtain ⟨a1, a2, a3⟩ := tyK_loadDouble FT0 k i s hn
  have hc : TyK (dUOp op >>= fun _ => FMV_X_D A3 FT0) := by
    refine TyK.bind ?_ (fun _ => tyK_put _)
    unfold dUOp; split
    · exact tyK_put _
    · refine TyK.bind (tyK_put _) (fun _ => TyK.bind (tyK_put _) (fun _ => ?_))
      split <;> exact tyK_put _
  obtain ⟨c1, c2, c3⟩ := hc i (exec (loadDouble FT0 (k : Int)) i s).2
  simp only [exec_bind] at c1 c2 c3
  exact ⟨c1.trans a1, c2.trans a2, c3.trans a3⟩

theorem tyK_dNC (i : JIn) (s : JS) :
    (exec dNC i s).2.stype = s.stype ∧ (exec dNC i s).2.ssrc = s.ssrc ∧ (exec dNC i s).2.ltype = s.ltype := by
  simp only [dNC, exec_bind, SRLI, exec_put, deoptIf_stype, deoptIf_ssrc, deoptIf_ltype]
  simp

section
variable [G : EngineGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSegV.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSegV.deoptIfC.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.scrF_ldD.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
variable [Holds SafeJIT.Jit.scr_FCVT_D_W.Stmt]
variable [Holds SafeJIT.Jit.scr_FMV_X_D.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.scr_SRLI.Stmt]
variable [Holds SafeJIT.Jit.scr_SUB.Stmt]
variable [Holds SafeJIT.Jit.scr_guardInt.Stmt]
variable [Holds SafeJIT.Jit.scrP_guardInt.Stmt]
variable [Holds SafeJIT.Jit.scrV_guardInt.Stmt]
variable [Holds SafeJIT.Jit.wp_boxWr.Stmt]
variable [Holds SafeJIT.Jit.wp_canonNan.Stmt]
variable [Holds SafeJIT.Jit.wp_guardBool.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
theorem scr_dUOp (op : Nat) : ScrSeg (dUOp op) := by
  have h0 : FT0 = FT0 ∨ FT0 = FT1 := Or.inl rfl
  unfold dUOp
  split
  · exact scr_fr h0 (fun σ => by rw [FNEG_D_eq (by decide) (by decide)]; exact put_spec _ σ) _
      (fun hs hc => wp_FNEG_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide) hs hc)
  · refine (scr_ADDI 1 (show ScrR T0 by decide) (by decide) (by decide)).bind
      ((scr_FCVT_D_W (Or.inr rfl) (by decide) (by decide)).bind ?_)
    split
    · exact scr_fr h0 (fun σ => by rw [FADD_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ) _
        (fun hs hc => wp_FADD_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
          (show FT1 < 32 by decide) hs hc)
    · exact scr_fr h0 (fun σ => by rw [FSUB_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ) _
        (fun hs hc => wp_FSUB_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
          (show FT1 < 32 by decide) hs hc)

theorem scr_dNC : ScrSeg dNC :=
  (scr_SRLI (show ScrR T0 by decide) (by decide) (by decide) (by decide)).bind
    (ScrSeg.deoptIf (by unfold BrF3; decide) (by decide) (by decide))

end

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSegV.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSegV.deoptIfC.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.scrF_ldD.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
variable [Holds SafeJIT.Jit.scr_FCVT_D_W.Stmt]
variable [Holds SafeJIT.Jit.scr_FMV_X_D.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.scr_SRLI.Stmt]
variable [Holds SafeJIT.Jit.scr_SUB.Stmt]
variable [Holds SafeJIT.Jit.scr_guardInt.Stmt]
variable [Holds SafeJIT.Jit.scrP_guardInt.Stmt]
variable [Holds SafeJIT.Jit.scrV_guardInt.Stmt]
variable [Holds SafeJIT.Jit.wp_boxWr.Stmt]
variable [Holds SafeJIT.Jit.wp_canonNan.Stmt]
variable [Holds SafeJIT.Jit.wp_guardBool.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
theorem pk_dUOp (op : Nat) : PK (dUOp op) := by
  unfold dUOp FNEG_D ADDI FCVT_D_W FADD_D FSUB_D; pk_tac

theorem scrF_dUX {op k : Nat} {ls st : List (BitVec 64)} (hk : k < st.length) : ScrF ls st (dUX op k) :=
  (scrF_ldD (Or.inl rfl) hk).bind (((scr_dUOp op).bind (scr_FMV_X_D (by decide) (by decide) (by decide))).toF
    ((pk_dUOp op).bind fun _ => by unfold FMV_X_D; pk_tac) ls st)

/-- The double `1.0` that `FCVT_D_W FT1 T0` makes of `T0 = 1`. -/
noncomputable def dOne : BitVec 64 := (riscv_i32ToF64 0#3 1#32).2

/-- The FP operation `dUOp op` computes from `FT0`. -/
noncomputable def dUOpV (op : Nat) (u : BitVec 64) : BitVec 64 :=
  if op = 27 then Sep.Bc.fnegV u
  else if op = 31 then (riscv_f64Add 0#3 u dOne).2 else (riscv_f64Sub 0#3 u dOne).2

theorem scrW_dUOp (op : Nat) :
    ScrSegW (fun x f x' f' => x' 0 = x 0 ∧ (x 0 = 0 → f' FT0 = dUOpV op (f FT0))) (dUOp op) := by
  have h0 : FT0 = FT0 ∨ FT0 = FT1 := Or.inl rfl
  unfold dUOp
  split
  · rename_i h
    refine (ScrSegW.gen (fun σ => by rw [FNEG_D_eq (by decide) (by decide)]; exact put_spec _ σ)
      (fun x f => (x, updF f FT0 (~~~(f FT0) &&& 0x8000000000000000#64 ||| (f FT0) &&& 0x7FFFFFFFFFFFFFFF#64)))
      (fun hr => ⟨RegsK.refl hr, fkeep_updF h0 _⟩)
      (fun hs hc => wp_FNEG_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide) hs hc)).mono
      fun x f x' f' ⟨ex, e⟩ => by
        simp only at ex e; subst ex e
        refine ⟨rfl, fun _ => ?_⟩
        rw [dUOpV, if_pos (show op = 27 from h)]; simp [updF, Sep.Bc.fnegV]
  · rename_i hN
    have wA := ScrSegW.gen (m := ADDI T0 ZERO 1)
      (fun σ => by rw [ADDI_eq 1 (show T0 < 32 by decide) (show ZERO < 32 by decide)]; exact put_spec _ σ)
      (fun x f => (updX x T0 (x ZERO + (BitVec.ofInt 12 1).signExtend 64), f))
      (fun hr => ⟨RegsK.upd hr (show ScrR T0 by decide) _, fun _ _ => rfl⟩)
      (fun hs hc => wp_ADDI (E := ⊤) (show T0 < 32 by decide) (show ZERO < 32 by decide) hs hc)
    have wC := ScrSegW.gen (m := FCVT_D_W FT1 T0)
      (fun σ => by rw [FCVT_D_W_eq (show FT1 < 32 by decide) (show T0 < 32 by decide)]; exact put_spec _ σ)
      (fun x f => (x, updF f FT1 (riscv_i32ToF64 0#3 ((x T0).extractLsb' 0 32)).2))
      (fun hr => ⟨RegsK.refl hr, fkeep_updF (Or.inr rfl) _⟩)
      (fun hs hc => wp_FCVT_D_W (E := ⊤) (show FT1 < 32 by decide) (show T0 < 32 by decide) hs hc)
    have wAC : ScrSegW (fun x f x' f' => x' 0 = x 0 ∧ f' FT0 = f FT0 ∧ (x 0 = 0 → f' FT1 = dOne))
        (ADDI T0 ZERO 1 >>= fun _ => FCVT_D_W FT1 T0) :=
      wA.bind wC (fun x f y g z h ⟨hy, hg⟩ ⟨hz, hh⟩ => by
        simp only at hy hg hh hz; subst hy hg hh hz
        refine ⟨updX_ne _ _ _ _ (by decide), by simp [updF, FT0, FT1], fun h0 => ?_⟩
        simp only [updF, if_true, updX_same _ _ _ (show T0 ≠ 0 by decide)]
        rw [show ZERO = 0 from rfl, h0,
          show ((0 : BitVec 64) + (BitVec.ofInt 12 1).signExtend 64).extractLsb' 0 32 = 1#32 from by decide]
        rfl)
    rw [← bind_assoc]
    by_cases hI : op = Op.INC
    · rw [if_pos hI]
      refine (wAC.bind (ScrSegW.gen
        (fun σ => by rw [FADD_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ)
        (fun x f => (x, updF f FT0 (riscv_f64Add 0#3 (f FT0) (f FT1)).2)) (fun hr => ⟨RegsK.refl hr, fkeep_updF h0 _⟩)
        (fun hs hc => wp_FADD_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
          (show FT1 < 32 by decide) hs hc)) ?_)
      intro x f y g z h ⟨e0, e1, e2⟩ ⟨hz, hh⟩
      simp only at hz hh; subst hz hh
      refine ⟨e0, fun hx => ?_⟩
      rw [dUOpV, if_neg (show ¬ op = 27 from hN), if_pos (show op = 31 from hI)]
      simp [updF, e1, e2 hx]
    · rw [if_neg hI]
      refine (wAC.bind (ScrSegW.gen
        (fun σ => by rw [FSUB_D_eq (by decide) (by decide) (by decide)]; exact put_spec _ σ)
        (fun x f => (x, updF f FT0 (riscv_f64Sub 0#3 (f FT0) (f FT1)).2)) (fun hr => ⟨RegsK.refl hr, fkeep_updF h0 _⟩)
        (fun hs hc => wp_FSUB_D (E := ⊤) (show FT0 < 32 by decide) (show FT0 < 32 by decide)
          (show FT1 < 32 by decide) hs hc)) ?_)
      intro x f y g z h ⟨e0, e1, e2⟩ ⟨hz, hh⟩
      simp only at hz hh; subst hz hh
      refine ⟨e0, fun hx => ?_⟩
      rw [dUOpV, if_neg (show ¬ op = 27 from hN), if_neg (show ¬ op = 31 from hI)]
      simp [updF, e1, e2 hx]

theorem scrW_dUOpX (op : Nat) :
    ScrSegW (fun _ f x' _ => x' 0 = 0 → x' A3 = dUOpV op (f FT0)) (dUOp op >>= fun _ => FMV_X_D A3 FT0) :=
  (scrW_dUOp op).bind (ScrSegW.gen (m := FMV_X_D A3 FT0)
    (fun σ => by rw [FMV_X_D_eq (show A3 < 32 by decide) (show FT0 < 32 by decide)]; exact put_spec _ σ)
    (fun x f => (updX x A3 (f FT0), f)) (fun hr => ⟨RegsK.upd hr (show ScrR A3 by decide) _, fun _ _ => rfl⟩)
    (fun hs hc => wp_FMV_X_D (E := ⊤) (show A3 < 32 by decide) (show FT0 < 32 by decide) hs hc))
    (fun x f y g z h ⟨e0, e1⟩ ⟨hz, hh⟩ hz0 => by
      simp only at hz hh; subst hz hh
      rw [updX_ne _ _ _ _ (by decide)] at hz0
      rw [updX_same _ _ _ (show A3 ≠ 0 by decide), e1 (e0 ▸ hz0)])

/-- What `dUX op k` computes from an int operand (whose static type does not say double). -/
theorem scrFW_dUX {op k : Nat} {ls st : List (BitVec 64)} (hk : k < st.length) :
    ScrFW ls st (fun s _ _ x' _ => s.stype.getD k 0 ≠ AT_DOUBLE → Sep.Bc.IsInt st[k] → x' 0 = 0 →
      x' A3 = dUOpV op (cvtI st[k])) (dUX op k) :=
  (scrFW_ldD (ls := ls) (fr := FT0) (Or.inl rfl) hk).bind
    (ScrFW.ofW (scrW_dUOpX op) ((pk_dUOp op).bind fun _ => by unfold FMV_X_D; pk_tac) ls st)
    (fun _ _ _ _ _ _ _ _ _ _ _ ⟨_, a, _⟩ hz t0 i0 z0 => by rw [hz z0, a t0 i0])

theorem pk_dNC : PK dNC := by unfold dNC SRLI; pk_tac
theorem pk_canonNan' : PK (canonNan A3) := by unfold canonNan LUI SLLI; pk_tac

end

section
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSegV.deoptIf.Stmt]
variable [Holds SafeJIT.Jit.ScrSegV.deoptIfC.Stmt]
variable [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
variable [Holds SafeJIT.Jit.wp_cjTail.Stmt]
variable [Holds SafeJIT.Jit.scrF_ldD.Stmt]
variable [Holds SafeJIT.Jit.wp_fetch.Stmt]
variable [Holds SafeJIT.Jit.wp_pushV.Stmt]
variable [Holds SafeJIT.Jit.scr_FCVT_D_W.Stmt]
variable [Holds SafeJIT.Jit.scr_FMV_X_D.Stmt]
variable [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
variable [Holds SafeJIT.Jit.scr_SRLI.Stmt]
variable [Holds SafeJIT.Jit.scr_SUB.Stmt]
variable [Holds SafeJIT.Jit.scr_guardInt.Stmt]
variable [Holds SafeJIT.Jit.scrP_guardInt.Stmt]
variable [Holds SafeJIT.Jit.scrV_guardInt.Stmt]
variable [Holds SafeJIT.Jit.wp_boxWr.Stmt]
variable [Holds SafeJIT.Jit.wp_canonNan.Stmt]
variable [Holds SafeJIT.Jit.wp_guardBool.Stmt]
variable [Holds SafeJIT.Jit.wp_ldF.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_stF.Stmt]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

theorem jResP_eq {pk pk' : List Nat} {pa pa' : List (BitVec 64)} {pb pb' : Nat} (e1 : pk = pk') (e2 : pa = pa')
    (e3 : pb = pb') : jResP ε Φ pk pa pb x ls st ⊢ jResP ε Φ pk' pa' pb' x ls st := by
  subst e1 e2 e3; exact .rfl

/-- A unary arithmetic operator (not `TONUM`) with the `S_DOUBLE` strategy. -/
theorem wp_UnDA {pc op : Nat} {a : BitVec 64} (ho1 : 27 ≤ op) (ho2 : op ≤ 32) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_DOUBLE) (hT : op ≠ Op.TONUM) (hn : op ≠ 28) (hn29 : op ≠ 29)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s) (hV : VOk ε.i s (st.length + 1))
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 s ls (st ++ [a]) -∗
      KFP ε Φ (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 (st.length + 1) (RRes ls st (Bc.UnRes op a)) -∗
      tyOk s ls (st ++ [a]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  rw [exec_Un ho1 ho2 hfb] at hc ⊢
  simp only [exec_genUnopDA (k := st.length) (d := (st ++ [a]).length) (i := ε.i) (s := s) h1 hT (by simp)]
    at hc ⊢
  iintro #Hj D K #Ht R HV
  ihave #Hc := jCtx_code $$ Hj
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hX := scrFW_dUX (op := op) (ls := ls) (st := st ++ [a]) (k := st.length) (by simp)
  unfold dUA at hc ⊢
  obtain ⟨c0, c1⟩ := CF.bindK (@dUX_spec op st.length) (@dblT_spec st.length) hs hc
  have s1 := (ext_exec (@dUX_spec op st.length) ε.i hs).sw
  have eT := ext_exec (@dblT_spec st.length) ε.i s1
  have ty := tyK_dUX op st.length ε.i s (by omega)
  obtain ⟨p1, p2, p3, p4⟩ := hX.2.1 ε.i s
  have W := hX.2.2 (Φ := Φ) (q := q) (f := f) hls (by simp; omega) hV.virt hs c0 hr
  simp only [exec_bind] at c1 eT ⊢
  obtain ⟨s2, hs2⟩ : ∃ s2, (exec (dUX op st.length) ε.i s).2 = s2 := ⟨_, rfl⟩
  rw [hs2] at c1 s1 W ty eT p1 p2 p3 p4
  rw [hs2]
  iapply W $$ Hj R
  isplit
  · iintro %x' %f' %⟨hr', hf', hg⟩ R
    unfold KDP
    iapply D $$ %(eT.guards_ne hg) %x' %f' %⟨hr'.1, hf.trans hf'⟩ R
  · iintro %x' %f' %⟨hr', hf', hP⟩ R
    replace hf := hf.trans hf'
    ihave %hta := tyOk_notD (s := s) (ls := ls) (st := st ++ [a]) (k := st.length) (v := a) (by simp) $$ Ht
    have hQ : ∀ r, (x' A3 < INT_BOX → r = x' A3) → Bc.UnRes op a r := by
      intro r hrx
      refine ⟨fun h => absurd h hn, fun h => absurd h hn29, fun hF ha w hw _ => ?_⟩
      have hx := hP (fun e => hta e ha) (by simpa using ha) hr'.1.1
      simp only [List.getElem_append_right, Nat.sub_self, List.getElem_cons_zero, Nat.le_refl] at hx
      unfold cvtI at hx; rw [hF.cvt] at hx
      have hE := hF.un_eq hw
      have hone : dOne = Bc.dblOfInt 1 := by unfold dOne; rw [hF.cvt]; rfl
      have hx' : x' A3 = Bc.dblOfInt w := by
        rw [hx]
        rcases Bc.unArith_some hw with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · rw [dUOpV, if_pos e]; exact hE.1 e
        · exact absurd e hT
        · rw [dUOpV, if_neg (by rw [e]; decide), if_pos e, hone]; exact hE.2.2.1 e
        · rw [dUOpV, if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), hone]; exact hE.2.2.2 e
      have hl := Bc.lt_canon w (Bc.unArith_exact hw)
      right
      rw [hrx (by rw [hx']; generalize Bc.dblOfInt w = d at hl; simp only [INT_BOX]; bv_omega), hx']
    unfold dblT at c1 ⊢
    obtain ⟨c2, c3⟩ := CF.bindK (@canonNan_spec A3) (@storeStack_spec A3 (st.length : Int) AT_DOUBLE) s1 c1
    have s3 := (ext_exec (@canonNan_spec A3) ε.i s1).sw
    have ty3 := tyK_canonNan ε.i s2
    obtain ⟨q1, q2, q3, q4⟩ := pk_canonNan' ε.i s2
    simp only [exec_bind]
    obtain ⟨s4, hs4⟩ : ∃ s4, (exec (canonNan A3) ε.i s2).2 = s4 := ⟨_, rfl⟩
    rw [hs4] at c3 s3 ty3 q1 q2 q3 q4
    iapply (wp_canonNan (x := x') (f := f') hr'.1.2.2.2.1 s1 c2) $$ Hc
    iintro !> %v %hv
    rw [hs4]
    have hv4 : s4.virt = true := q4.trans (p4.trans hV.virt)
    rw [exec_storeStack (show A3 < 32 by decide) _ (by unfold SmallS; omega)] at c3 ⊢
    simp only [ssW, hv4, if_true, _root_.true_and, Int.toNat_natCast, ite_min, q1, q2, q3, p1, p2, p3] at c3 ⊢
    have hC := CF.app' s3 (ws := [wMV (preg st.length) A3]) (by simp) (by rfl) (by rfl) c3
    generalize hx1 : updX x' A3 v = x1
    have hv1 : x1 A3 = v := by rw [← hx1]; simp [updX, A3]
    have hr1 : RegsOk ε x1 ls := hx1 ▸ hr'.1.upd (show A3 ∈ callerSaved by decide) _
    ihave R := jResP_pop $$ R
    ihave R := jResP_agree (y := x1) (fun k _ _ => by rw [← hx1, updX_ne _ _ _ _ (nA3 k)]) $$ R
    iapply (wp_pushV (pk := s.pkind) (pa := s.parg) (pb := s.pb) (st := st) (rs := A3) (show A3 < 32 by decide)
      hC (by have := hV.pb; simp only [NPOOL]; omega) (by have := hV.pk; omega) (by have := hV.pa; omega)) $$ Hj R []
    · imodintro; rw [hv1]; iapply (isNum_valOk (isNum_of_lt hv.1))
    iintro !> R
    unfold KFP
    simp only [List.length_append, List.length_cons, List.length_nil]
    iapply K $$ %_ %f' %ls %(st ++ [_]) %⟨hr1.upd (preg_cs _) _, hf, hls, by simp, rfl, _, hv1 ▸ hQ v hv.2,
      rfl⟩ [] R HV
    iapply (tyOk_pushT (s := s4) (t := AT_DOUBLE) (by simp) (by simp) (by simp))
    isplit
    · iapply (tyOk_congr (s := s) (ty3.1.trans ty.1) (ty3.2.1.trans ty.2.1)
        (ty3.2.2.trans ty.2.2))
      iapply tyOk_pop $$ Ht
    · iapply (tyV_triv (by decide) (fun h => absurd h (by decide)) (hd := fun _ => hv1 ▸ not_isInt_of_lt hv.1))

/-- `TONUM` with the `S_DOUBLE` strategy: at most a check that the operand is a number. -/
theorem wp_UnDN {pc op : Nat} {a : BitVec 64} (ho1 : 27 ≤ op) (ho2 : op ≤ 32) (hfb : fbAt ε.i pc ≠ 0)
    (h1 : strategy ε.i pc = S_DOUBLE) (hT : op = Op.TONUM)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s) (hV : VOk ε.i s (st.length + 1))
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KDP ε Φ q (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 s ls (st ++ [a]) -∗
      KFP ε Φ (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 (st.length + 1) (RRes ls st (Bc.UnRes op a)) -∗
      tyOk s ls (st ++ [a]) -∗ jResP ε Φ s.pkind s.parg s.pb x ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }} := by
  iintro #Hj D K #Ht R HV
  ihave %hp := jCtx_frm $$ Hj
  obtain ⟨hNm, ha8, haE, -, hnl, hmx⟩ := hp
  have hU : Bc.UnRes op a a := ⟨fun h => absurd (hT.symm.trans h) (by decide),
    fun h => absurd (hT.symm.trans h) (by decide), fun _ _ w hw hc => .inl ⟨by
      rcases Bc.unArith_some hw with ⟨h', -⟩ | ⟨-, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩
      all_goals try exact absurd (hT.symm.trans h') (by decide)
      exact Bc.i32_toInt _, by
      rcases Bc.unArith_some hw with ⟨h', -⟩ | ⟨-, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩
      all_goals try exact absurd (hT.symm.trans h') (by decide)
      rw [BitVec.ofInt_toInt]; exact hc hT⟩⟩
  have e := exec_genUnopDN (i := ε.i) (s := s) (k := st.length) (d := (st ++ [a]).length) (pc := pc) (op := op)
    h1 hT (by simp) (by omega)
  rw [exec_Un ho1 ho2 hfb, e] at hc ⊢
  simp only at hc ⊢
  by_cases hb : s.stype.getD st.length 0 = AT_INT ∨ s.stype.getD st.length 0 = AT_DOUBLE
  · simp only [if_pos hb]
    unfold KFP
    iapply K $$ %x %f %ls %(st ++ [a]) %⟨hr, hf, hls, by simp, rfl, _, hU, rfl⟩ Ht R HV
  simp only [if_neg hb] at hc ⊢
  have hs1 : StW { s with buf := s.buf ++ lsW ε.i.fc.nlocals s A0 st.length } := StW.app hs (by simp) rfl rfl
  obtain ⟨c0, c1⟩ := CF.split (by simp) (ext_exec (fun σ => @dNC_spec σ) ε.i hs1) hc
  have hC := CF.app hs rfl c0
  have ty := tyK_dNC ε.i { s with buf := s.buf ++ lsW ε.i.fc.nlocals s A0 st.length }
  obtain ⟨p1, p2, p3, -⟩ := pk_dNC ε.i { s with buf := s.buf ++ lsW ε.i.fc.nlocals s A0 st.length }
  ihave #Hc := jCtx_code $$ Hj
  iapply (wp_ld1 (a := a) hr hV.virt hls (by omega) hC) $$ Hj R
  iintro !> %x' %⟨hr', -⟩ R #-
  rw [← lsW_len1]
  iapply (scr_dNC.2 (Φ := Φ) (f := f) hs1 c1 hr'.1) $$ Hc
  isplit
  · iintro %x'' %f'' %⟨hr'', hf'', hg⟩
    unfold KDP
    iapply D $$ %hg %x'' %f'' %⟨hr''.1, hf.trans hf''⟩
    iapply (jResP_agree (fun k _ _ => hr''.2 _ (preg_mem k))) $$ R
  · iintro %x'' %f'' %⟨hr'', hf''⟩
    unfold KFP
    iapply K $$ %x'' %f'' %ls %(st ++ [a]) %⟨hr''.1, hf.trans hf'', hls, by simp, rfl, _, hU, rfl⟩ [] [R] HV
    · iapply (tyOk_congr (s := s) ty.1 ty.2.1 ty.2.2)
      iexact Ht
    · iapply (jResP_eq p1.symm p2.symm p3.symm)
      iapply (jResP_agree (fun k _ _ => hr''.2 _ (preg_mem k))) $$ R

spec_holds wp_Un := by
  iintro #Hj D K #Ht R HV
  rcases hS with h1 | h2 | h3
  · iapply (wp_UnI ho1 ho2 hfb h1 hr hf hls hms hs hV hc) $$ Hj D K Ht R HV
  · have h28 : op = 28 := by
      simp only [strategy, hop] at h2
      repeat' split at h2
      all_goals simp_all [S_DOUBLE, S_BOOL, S_INT, S_GENERIC, S_ARRAY, S_NO_FEEDBACK, Op.NOT, Sep.Op.GET_ELEM,
        Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE]
      all_goals omega
    iapply (wp_UnB ho1 ho2 hfb h2 h28 hr hf hls hms hs hV hc) $$ Hj D K Ht R HV
  · have hn : op ≠ 28 := by
      rintro rfl
      simp only [strategy, hop] at h3
      repeat' split at h3
      all_goals simp_all [S_DOUBLE, S_BOOL, S_INT, S_GENERIC, S_ARRAY, S_NO_FEEDBACK, Op.NOT, Sep.Op.GET_ELEM,
        Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE]
    have hn29 : op ≠ 29 := by
      rintro rfl
      have hd : doubleOk 29 = false := by decide
      simp only [strategy, hop] at h3
      repeat' split at h3
      all_goals simp_all [S_DOUBLE, S_BOOL, S_INT, S_GENERIC, S_ARRAY, S_NO_FEEDBACK, Op.NOT, Sep.Op.GET_ELEM,
        Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, hd]
    by_cases hT : op = Op.TONUM
    · iapply (wp_UnDN ho1 ho2 hfb h3 hT hr hf hls hms hs hV hc) $$ Hj D K Ht R HV
    · iapply (wp_UnDA ho1 ho2 hfb h3 hT hn hn29 hr hf hls hms hs hV hc) $$ Hj D K Ht R HV

end

end SafeJIT.Jit
