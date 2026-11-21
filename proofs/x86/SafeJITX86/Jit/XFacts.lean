import SafeJITX86.Jit.XOpArrGuard

set_option linter.unusedSectionVars false

/-!
# x86 JIT: the checks of the loop facts

At the entry of a loop head, `checkFacts` checks the facts about the types of the locals that the
code from the head on assumes, and deoptimizes if they don't hold (as RV64's
`SafeJIT.Jit.Facts`). `xwp_checkFacts`: the checks either deoptimize or fall through with the
local types of the state after them.
-/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The code of `checkOne l t`, without the update of the local type. -/
def xfChk (l t : Nat) : JM Unit := do
  LOAD T1 R_SLOTS (localOff l)
  if t = AT_BOOL then
    MOV T0 T1
    ALU ALU_XOR 1 T0 R_FALSE
    ALUI ALU_CMP 1 T0 2
    deoptIf (some CC_AE)
  else
    tagOf T1
    ALUI ALU_CMP 0 T0 (if t = AT_ARRAY then TAG_OBJ else TAG_INT)
    deoptIf (some (if t = AT_DOUBLE then CC_AE else CC_NE))
    if t = AT_ARRAY then
      SHIFTI SH_SHL 1 T1 16
      SHIFTI SH_SHR 1 T1 16
      LOAD32 T0 T1 AR_TYPE
      ALUI ALU_CMP 0 T0 OBJ_ARRAY
      deoptIf (some CC_NE)

def xfSetL (l t : Nat) : JM Unit := modify fun s => { s with ltype := s.ltype.set l t }

theorem checkOne_eq (l t : Nat) : checkOne l t = (xfChk l t >>= fun _ => xfSetL l t) := by
  unfold checkOne xfChk xfSetL
  by_cases h1 : t = AT_BOOL
  · simp [h1, bind_assoc]
  · by_cases h2 : t = AT_ARRAY
    · subst h2; simp [bind_assoc, AT_ARRAY, AT_BOOL, AT_DOUBLE]
    · simp [h1, h2, bind_assoc]

theorem xtk_xfChk (l t : Nat) : XTk (xfChk l t) := by
  unfold xfChk LOAD LOAD32; xtk

theorem xap_xfChk [EngineGS] (l t : Nat) : XAp (xfChk l t) := by
  unfold xfChk LOAD LOAD32; xap

theorem xap_xfSetL (l t : Nat) : XAp (xfSetL l t) := fun i s => by
  simp only [xfSetL, jexec_modify]; exact XExt.refl s

theorem xjexec_xfSetL (l t : Nat) (i : JIn) (s : JS) :
    (jexec (xfSetL l t) i s).2 = { s with ltype := s.ltype.set l t } := by
  simp [xfSetL, jexec_modify]

theorem xcheckOne_tys (l t : Nat) (i : JIn) (s : JS) :
    (jexec (checkOne l t) i s).2.stype = s.stype ∧ (jexec (checkOne l t) i s).2.ssrc = s.ssrc ∧
      (jexec (checkOne l t) i s).2.ltype = s.ltype.set l t := by
  have h := xtk_xfChk l t i s
  simp only [xbTys, Prod.mk.injEq] at h
  rw [checkOne_eq, jexec_bind, xjexec_xfSetL]
  exact ⟨h.1, h.2.1, by rw [h.2.2]⟩

/-- The local types after `checkN f l n`: those of the checked locals are their facts. -/
theorem xcheckN_ltype (f : BitVec 64) (n l : Nat) (i : JIn) (s : JS) (j : Nat) :
    (jexec (checkN f l n) i s).2.ltype.getD j 0 = s.ltype.getD j 0 ∨
      (l ≤ j ∧ j < l + n ∧ (jexec (checkN f l n) i s).2.ltype.getD j 0 = factOf f j) := by
  induction n generalizing l s with
  | zero => left; rfl
  | succ n ih =>
    simp only [checkN]
    split
    · try rw [jexec_bind]
      rcases ih (l + 1) s with h | ⟨a, b, c⟩
      · left; exact h
      · right; exact ⟨by omega, by omega, c⟩
    rw [jexec_bind]
    generalize e : jexec (checkOne l (factOf f l)) i s = r
    have h1 : r.2.ltype.getD j 0 = s.ltype.getD j 0 ∨ (j = l ∧ r.2.ltype.getD j 0 = factOf f j) := by
      rw [← e, (xcheckOne_tys _ _ _ _).2.2]
      by_cases hj : j = l
      · subst hj
        by_cases hl : j < s.ltype.length
        · right; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hl]
        · left; simp [List.getD_eq_getElem?_getD, List.getElem?_set, hl]
      · left; simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
    rcases ih (l + 1) r.2 with h | ⟨a, b, c⟩
    · rw [h]; rcases h1 with h1 | ⟨rfl, h1⟩
      · left; exact h1
      · right; exact ⟨Nat.le_refl _, by omega, h1⟩
    · right; exact ⟨by omega, by omega, c⟩

theorem xcheckFacts_ltype (f : BitVec 64) (i : JIn) (s : JS) (j : Nat) :
    (jexec (checkFacts f) i s).2.ltype.getD j 0 = s.ltype.getD j 0 ∨
      (j < nfact i ∧ (jexec (checkFacts f) i s).2.ltype.getD j 0 = factOf f j) := by
  have := xcheckN_ltype f (nfact i) 0 i s j
  simp only [checkFacts, jexec_bind, jexec_read] at this ⊢
  rcases this with h | ⟨-, h1, h2⟩
  · left; exact h
  · right; exact ⟨by omega, h2⟩

theorem xcheckN_tys (f : BitVec 64) (n l : Nat) (i : JIn) (s : JS) :
    (jexec (checkN f l n) i s).2.stype = s.stype ∧ (jexec (checkN f l n) i s).2.ssrc = s.ssrc := by
  induction n generalizing l s with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [checkN]
    split
    · try rw [jexec_bind]
      exact ih (l + 1) _
    · rw [jexec_bind]
      obtain ⟨a, b⟩ := ih (l + 1) (jexec (checkOne l (factOf f l)) i s).2
      obtain ⟨c, d, -⟩ := xcheckOne_tys l (factOf f l) i s
      exact ⟨a.trans c, b.trans d⟩

theorem xcheckFacts_tys (f : BitVec 64) (i : JIn) (s : JS) :
    (jexec (checkFacts f) i s).2.stype = s.stype ∧ (jexec (checkFacts f) i s).2.ssrc = s.ssrc := by
  simp only [checkFacts, jexec_bind, jexec_read]; exact xcheckN_tys _ _ _ _ _

section
variable [G : EngineGS] [HG : HeapGS]

theorem xf_tr_load {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {A : Regs → Prop} {l : Nat} (hA : XFr [T1] A) (hl : l < ls.length) (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε q s (LOAD T1 R_SLOTS (localOff l)) (xjRes ε Φ0 ls st) A
      (fun g => A g ∧ (g .GPR)[T1]! = ls[l]) := by
  refine XTr.plain (bs := ldB T1 R_SLOTS (localOff l)) (by simp) (by simp [ldB, emitB])
    fun E Φ f n hj hfit hr hrip hAf => ?_
  iintro #Hc HR HK
  ihave ⟨%hN', Hv, Hcl⟩ := xb_res_vstk $$ HR
  have hi : l < (ls ++ st).length := by simp; omega
  ihave ⟨Hp, -, Hvc⟩ := vstk_read (ls ++ st) l hi $$ Hv
  have hl2 : l < 2 ^ 28 := by omega
  have L := wp_jload (E := E) (Φ := Φ) (r := T1) (base := R_SLOTS) (off := localOff l) (dq := .own 1)
    (p := rwPerm) (w := (ls ++ st)[l]) (by decide) (by decide) (by decide)
    (by unfold localOff; omega) (by unfold localOff; omega) hj hfit hr.1 hrip
    (by rw [hr.2.2.1, show localOff (l : Int) = ((8 * l : Nat) : Int) by unfold localOff; omega,
      BitVec.ofInt_natCast]) rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  have hv : (ls ++ st)[l] = ls[l] := List.getElem_append_left _
  iapply HK $$ %f1 %⟨xb_regs_set hr hcfg1 hg1 (by decide), hrip1, hA _ _ (xb_fr_set (by simp) hg1) hAf, by
    rw [hg1, vector_set!_getElem!_self _ _ _ (by decide), hv]⟩
  iapply Hcl; iapply Hvc; iexact Hp

theorem xf_tr_boolcmp {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop}
    (hA : XFr [T0] A) :
    XTr ε q s (do MOV T0 T1; ALU ALU_XOR 1 T0 R_FALSE; ALUI ALU_CMP 1 T0 2 : JM Unit) R A
      (fun g => A g ∧ (g .CF = 1#1 ↔ ((g .GPR)[T1]! ^^^ V_FALSE).toNat < 2)) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  have h15 := hr.2.2.2.2.2.2.2
  simp only [R_FALSE, R15] at h15
  simp only [hcf, hgpr]; xjget
  rw [h15]
  rw [show ∀ b : Bool, (BitVec.ofBool b = 1#1 ↔ b = true) from by decide]
  simp [BitVec.usubOverflow]

theorem xf_tag48 (x : BitVec 64) :
    BitVec.ofBool (BitVec.setWidth 32 (x >>> (48#8 &&& 63#8)) - 65532#32 == 0) = 1#1 →
      x >>> 48 = 65532#64 := by
  have h8 : (48#8 &&& 63#8) = 48#8 := by decide
  rw [h8]
  intro h
  have h2 : BitVec.setWidth 32 (x >>> 48#8) - 65532#32 = 0 := by
    revert h; cases hb : (BitVec.setWidth 32 (x >>> 48#8) - 65532#32 == 0#32)
    · simp
    · intro; simpa using hb
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h2
  have hx := x.isLt
  simp [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight] at this ⊢
  omega

theorem xf_untag_eq (v : BitVec 64) :
    v <<< (16#8 &&& 63#8) >>> (16#8 &&& 63#8) = v &&& 281474976710655#64 := by
  have h8 : (16#8 &&& 63#8) = 16#8 := by decide
  rw [h8]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_and]
  rw [show (281474976710655 : Nat) = 2^48 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [show (18446744073709551616:Nat) = 2^48 * 2^16 from rfl, Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (by decide)]

theorem xf_tr_tagObj {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} (hA : XFr [T0] A) :
    XTr ε q s (do tagOf T1; ALUI ALU_CMP 0 T0 TAG_OBJ : JM Unit) R A
      (fun g => A g ∧ (g .ZF = 1#1 → (g .GPR)[T1]! >>> 48 = 0xFFFC#64)) := by
  change XTr ε q s (do tagOf T1; ALUI ALU_CMP 0 T0 0xFFFC : JM Unit) R A _
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  expose_names
  simp only [hzf, gpr32, hgpr_2, hgpr]; xjget
  generalize (f_1 .GPR)[10]! = x; intro h; revert h; exact xf_tag48 x

theorem xf_tr_untag {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} {v : BitVec 64}
    (hA : XFr [T1] A) :
    XTr ε q s (do SHIFTI SH_SHL 1 T1 16; SHIFTI SH_SHR 1 T1 16 : JM Unit) R
      (fun g => A g ∧ (g .GPR)[T1]! = v) (fun g => A g ∧ (g .GPR)[T1]! = v &&& ptrMask) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [T1]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf.1, ?_⟩ HR
  simp only [hgpr]; xjget
  rw [show (10:Nat) = T1 from rfl, hAf.2]; unfold ptrMask; exact xf_untag_eq v

theorem xf_ptr_ldTy {ε : XJEnv} {s : JS} {R0 : IP} {A : Regs → Prop} {v : BitVec 64} {kd : Kind}
    (hR : R0 ⊢ rtWorld ∗ (rtWorld -∗ R0)) (hA : XFr [T0] A) :
    XPTr ε s (LOAD32 T0 T1 AR_TYPE) iprop(R0 ∗ □ (⌜v >>> 48 = 0xFFFC#64⌝ -∗ objAt (v &&& ptrMask) kd))
      (fun g => A g ∧ (g .GPR)[T1]! = v &&& ptrMask ∧ v >>> 48 = 0xFFFC#64)
      (fun g => A g ∧ (g .GPR)[T0]! = kd.code.setWidth 64) := by
  refine ⟨[0x45, 0x8b, 0x1a], by simp (config := { decide := true }) [LOAD32, jexec_emit, emitB, memB, modOf, rexOf, T0, R11, T1, R10, AR_TYPE],
    by simp, fun E Φ f n hj hfit hr hrip hP => ?_⟩
  have hcfg := hr.1
  iintro #Hc ⟨HR, #HO⟩ HK
  ihave #Ho := HO $$ %hP.2.2
  ihave ⟨HW, Hcl⟩ := hR $$ HR
  ihave ⟨%dq, Hp, Hret⟩ := rtWorld_ty $$ HW Ho
  rw [ptsN_eq_bytes 4]
  have h7 : (f .GPR)[10]! = v &&& ptrMask := hP.2.1
  xjstep Hc hj with Hp (v := kd.code)
  case hea => rw [h7]; exact xo_canon huser (by simp)
  case h1 => rw [h7]; exact hdat.load4 hfit'
  case h2 => rw [h7]; simpa using hdat.readable hfit' rfl (off := 0) (by simp)
  rw [← ptsN_eq_bytes 4]
  ihave HW := Hret $$ Hp
  ihave HR := Hcl $$ HW
  obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
  have hT : (f .GPR)[T0]! = kd.code.setWidth 64 := by simp only [hgpr]; xjget
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hP.1, hT⟩ [HR]
  isplitl [HR]
  · iexact HR
  · iexact HO

/-- The array check of a local loaded into `T1`. -/
def xfArr : JM Unit :=
  (do tagOf T1; ALUI ALU_CMP 0 T0 TAG_OBJ : JM Unit) >>= fun _ =>
  deoptIf (some CC_NE) >>= fun _ =>
  (do SHIFTI SH_SHL 1 T1 16; SHIFTI SH_SHR 1 T1 16 : JM Unit) >>= fun _ =>
  LOAD32 T0 T1 AR_TYPE >>= fun _ => ALUI ALU_CMP 0 T0 OBJ_ARRAY >>= fun _ =>
  deoptIf (some CC_NE)

theorem xf_tr_arr {ε : XJEnv} {q : Nat} {s : JS} {R0 : IP} {A : Regs → Prop} {v : BitVec 64} {kd : Kind}
    (hR : R0 ⊢ rtWorld ∗ (rtWorld -∗ R0)) (hA : XFr [T0, T1] A) :
    XTr ε q s xfArr iprop(R0 ∗ □ (⌜v >>> 48 = 0xFFFC#64⌝ -∗ objAt (v &&& ptrMask) kd))
      (fun g => A g ∧ (g .GPR)[T1]! = v)
      (fun g => A g ∧ v >>> 48 = 0xFFFC#64 ∧ kd = .arr) := by
  have xa : XAp (LOAD32 T0 T1 AR_TYPE) := by unfold LOAD32; xap
  unfold xfArr
  have hA1 : XFr [T0] (fun g => A g ∧ (g .GPR)[T1]! = v) :=
    XFr.and_reg (r := T1) (p := fun w => w = v) (hA.mono (by simp)) (by decide) (by decide)
  refine XTr.bind (by xap) (fun _ => by (try unfold LOAD32); xap) (XTr.conseq (xf_tr_tagObj hA1) (fun g hg => hg)
    (fun g hg => hg)) ?_
  refine XTr.bind (xap_deoptIf _) (fun _ => by (try unfold LOAD32); xap) (xtr_deoptIf (by decide) ?_) ?_
  · exact fun f g hg hz hs hp hc ho hm ⟨h1, h2⟩ =>
      ⟨hA1.stab f g hg hz hs hp hc ho hm h1, by rw [hz, hg]; exact h2⟩
  have hvt : ∀ g : Regs, ((A g ∧ (g .GPR)[T1]! = v) ∧ (g .ZF = 1#1 → (g .GPR)[T1]! >>> 48 = 0xFFFC#64)) ∧
      ¬ ccHolds g ((128#8 ||| BitVec.ofNat 8 CC_NE).extractLsb' 0 4) → v >>> 48 = 0xFFFC#64 := by
    rintro g ⟨⟨⟨_, hv⟩, hz⟩, hn⟩
    rw [show (128#8 ||| BitVec.ofNat 8 CC_NE).extractLsb' 0 4 = 5#4 by decide, ccHolds_ne] at hn
    rw [← hv]; apply hz; revert hn; generalize g .ZF = c; bv_omega
  refine XTr.bind (by xap) (fun _ => by (try unfold LOAD32); xap) (XTr.conseq (xf_tr_untag (v := v)
    (A := fun g => A g ∧ v >>> 48 = 0xFFFC#64) (XFr.and_const (hA.mono (by simp)))) (fun g hg =>
      ⟨⟨hg.1.1.1, hvt g hg⟩, hg.1.1.2⟩) (fun g hg => hg)) ?_
  have hA2 : XFr [T0] (fun g => (A g ∧ v >>> 48 = 0xFFFC#64) ∧ (g .GPR)[T1]! = v &&& ptrMask) :=
    XFr.and_reg (r := T1) (p := fun w => w = v &&& ptrMask) (XFr.and_const (hA.mono (by simp)))
      (by decide) (by decide)
  refine XTr.bind xa (fun _ => by xap) (XTr.conseq (XPTr.tr (xf_ptr_ldTy (kd := kd) hR hA2))
    (fun g hg => ⟨hg, hg.2, hg.1.2⟩) (fun g hg => hg)) ?_
  have hA3 : XFr [] (fun g => ((A g ∧ v >>> 48 = 0xFFFC#64) ∧ (g .GPR)[T1]! = v &&& ptrMask) ∧
      (g .GPR)[T0]! = BitVec.setWidth 64 kd.code) :=
    fun f g hfg ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨⟨hA f g (fun r hr _ => hfg r hr (by simp)) h1, h2⟩,
      (hfg T1 (by decide) (by simp)).trans h3⟩, (hfg T0 (by decide) (by simp)).trans h4⟩
  refine XTr.bind (by xap) (fun _ => by xap) (xo_tr_cmpArr hA3) ?_
  refine XTr.conseq (xtr_deoptIf (by decide) ?_) (fun _ h => h) ?_
  · exact fun f g hg hz hs hp hc ho hm ⟨h1, h2⟩ =>
      ⟨hA3.stab f g hg hz hs hp hc ho hm h1, by rw [hz, hg]; exact h2⟩
  rintro g ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hz⟩, hn⟩
  rw [show (128#8 ||| BitVec.ofNat 8 CC_NE).extractLsb' 0 4 = 5#4 by decide, ccHolds_ne] at hn
  refine ⟨h1, h2, xo_kind_arr ?_⟩
  rw [← h4]; apply hz; revert hn; generalize g .ZF = c; bv_omega

theorem xf_tr_chk {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {A : Regs → Prop} {l t : Nat} {kd : Kind} (hA : XFr [T0, T1] A) (hl : l < ls.length)
    (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε q s (xfChk l t)
      iprop(xjRes ε Φ0 ls st ∗ □ (⌜ls[l] >>> 48 = 0xFFFC#64⌝ -∗ objAt (ls[l] &&& ptrMask) kd)) A
      (fun g => A g ∧ (t = AT_BOOL → xbBool ls[l]) ∧
        (t = AT_ARRAY → ls[l] >>> 48 = 0xFFFC#64 ∧ kd = .arr)) := by
  have hA1 : XFr [T0] (fun g => A g ∧ (g .GPR)[T1]! = ls[l]) :=
    XFr.and_reg (r := T1) (p := fun w => w = ls[l]) (hA.mono (by simp)) (by decide) (by decide)
  unfold xfChk
  refine XTr.bind (by unfold LOAD; xap) (fun _ => by split <;> (try split) <;> (try unfold LOAD32) <;> xap)
    (xo_tr_frameP (xf_tr_load (A := A) (hA.mono (by simp)) hl hN)) ?_
  by_cases hb : t = AT_BOOL
  · subst hb
    refine XTr.of_eq (m' := (do MOV T0 T1; ALU ALU_XOR 1 T0 R_FALSE; ALUI ALU_CMP 1 T0 2 : JM Unit) >>= fun _ =>
      deoptIf (some CC_AE)) (by simp [jexec_bind]) ?_
    refine XTr.bind (by xap) (fun _ => by xap) (xf_tr_boolcmp hA1) ?_
    refine XTr.conseq (xtr_deoptIf (by decide) ?_) (fun _ h => h) ?_
    · exact fun f g hg hz hs hp hc ho hm ⟨h1, h2⟩ =>
        ⟨hA1.stab f g hg hz hs hp hc ho hm h1, by rw [hc, hg]; exact h2⟩
    rintro g ⟨⟨⟨hAg, hv⟩, hc⟩, hn⟩
    refine ⟨hAg, fun _ => ?_, fun h => absurd h (by decide)⟩
    rw [← hv]; exact xb_bool_of_xor (hc.1 (xb_cf_one hn))
  by_cases ha : t = AT_ARRAY
  · subst ha
    refine XTr.of_eq (m' := xfArr) (by simp [jexec_bind, xfArr, AT_ARRAY, AT_DOUBLE, AT_BOOL]) ?_
    refine XTr.conseq (xf_tr_arr (R0 := xjRes ε Φ0 ls st) xo_res_rt hA) (fun g h => h) ?_
    rintro g ⟨hAg, h1, h2⟩
    exact ⟨hAg, fun h => absurd h (by decide), fun _ => ⟨h1, h2⟩⟩
  refine XTr.of_eq (m' := (do tagOf T1; ALUI ALU_CMP 0 T0 TAG_INT : JM Unit) >>= fun _ =>
      deoptIf (some (if t = AT_DOUBLE then CC_AE else CC_NE))) (by simp [jexec_bind, hb, ha]) ?_
  refine XTr.bind (by xap) (fun _ => by xap) (xtr_tagcmp (Or.inr (Or.inr rfl)) hA1) ?_
  refine XTr.conseq (xtr_deoptIf (by split <;> decide) hA1.stab) (fun _ h => h) ?_
  rintro g ⟨⟨hAg, -⟩, -⟩
  exact ⟨hAg, fun h => absurd h hb, fun h => absurd h ha⟩

theorem xf_res_val {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {l : Nat} (hl : l < ls.length) :
    xjRes ε Φ ls st ⊢ □ valOk ls[l] ∗ xjRes ε Φ ls st := by
  have hi : l < (ls ++ st).length := by simp; omega
  have e : (ls ++ st)[l] = ls[l] := List.getElem_append_left _
  rw [← e]
  iintro HR
  ihave ⟨-, Hv, Hcl⟩ := xb_res_vstk $$ HR
  ihave ⟨Hp, #Hok, Hvc⟩ := vstk_read (ls ++ st) l hi $$ Hv
  isplitr
  · iexact Hok
  · iapply Hcl; iapply Hvc; iexact Hp

theorem xf_kd {v : BitVec 64} :
    □ valOk v ⊢ ∃ kd, □ (⌜v >>> 48 = 0xFFFC#64⌝ -∗ objAt (v &&& ptrMask) kd) := by
  iintro #Hv
  ihave Hv2 := (show valOk v ⊢ iprop(⌜IsNum v⌝ ∨ ⌜IsSpecial v⌝ ∨
      ∃ k, ⌜v >>> 48 = 0xFFFC#64⌝ ∗ objAt (v &&& ptrMask) k) from .rfl) $$ Hv
  icases Hv2 with (%hn | %hn | ⟨%kd, %hp, #Ho⟩)
  · iexists .arr; imodintro; iintro %hp; exfalso; unfold IsNum at hn
    rcases hn with hn | hn <;> revert hp hn <;> bv_omega
  · iexists .arr; imodintro; iintro %hp; exfalso; exact absurd (hn.1.symm.trans hp) (by decide)
  · iexists kd; imodintro; iintro -; iexact Ho

theorem xf_tyV {t : Nat} {v : BitVec 64} {kd : Kind} (hb : t = AT_BOOL → xbBool v)
    (ha : t = AT_ARRAY → v >>> 48 = 0xFFFC#64 ∧ kd = .arr) :
    □ (⌜v >>> 48 = 0xFFFC#64⌝ -∗ objAt (v &&& ptrMask) kd) ⊢ xtyV t v := by
  iintro #H
  unfold xtyV
  split
  · rename_i h
    obtain ⟨h1, rfl⟩ := ha h
    isplitr
    · unfold xarrV; isplitr
      · ipureintro; exact h1
      · iapply H; ipureintro; exact h1
    · ipureintro; exact hb
  · isplitr
    · iempintro
    · ipureintro; exact hb

theorem xf_ltV_set {lt : List Nat} {ls : List (BitVec 64)} {l t : Nat} (hl : l < ls.length) :
    xltV lt ls ∗ □ xtyV t ls[l] ⊢ xltV (lt.set l t) ls := by
  unfold xltV
  iintro ⟨#H, #Ht⟩
  imodintro; iintro %j %v %hv
  rw [xb_getD_set]; split
  · rename_i h; obtain ⟨rfl, -⟩ := h
    rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hv; subst hv
    iexact Ht
  · iapply H; ipureintro; exact hv

theorem xap_checkOne [EngineGS] (l t : Nat) : XAp (checkOne l t) := by
  rw [checkOne_eq]; exact XAp.bind (xap_xfChk l t) (fun _ => xap_xfSetL l t)

theorem xap_checkN [EngineGS] (f : BitVec 64) (n : Nat) : ∀ l, XAp (checkN f l n) := by
  induction n with
  | zero => intro l; exact XAp.pure ()
  | succ n ih =>
    intro l
    rw [checkN]
    split
    · exact ih _
    · exact XAp.bind (xap_checkOne _ _) (fun _ => ih _)

theorem xap_checkFacts [EngineGS] (f : BitVec 64) : XAp (checkFacts f) := fun i s => by
  simp only [checkFacts, jexec_bind, jexec_read]; exact xap_checkN f _ 0 i s

theorem xwp_checkOne {E : CoPset} {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {q : Nat}
    {s : JS} {f : Regs} {l t : Nat} (hl : l < ls.length) (hr : XRegsOk ε f)
    (hrip : f .RIP = jpc ε.B s.buf.length) (hs : XStB s) (hc : XCF ε.i q s (jexec (checkOne l t) ε.i s).2)
    (hq : q < 2 ^ 31) (hfit : x86JitFits ε.B (compile ε.i).buf.length) (hlen : (compile ε.i).buf.length < 2 ^ 31)
    (hN : 8 * ε.N ≤ 0x800000) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ xltV s.ltype ls -∗ xjRes ε Φ ls st -∗
      ((⌜(jexec (checkOne l t) ε.i s).2.guards ≠ []⌝ -∗ ∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B q⌝ -∗
          xjRes ε Φ ls st -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (jexec (checkOne l t) ε.i s).2.buf.length⌝ -∗
          xltV (jexec (checkOne l t) ε.i s).2.ltype ls -∗ xjRes ε Φ ls st -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [checkOne_eq] at hc ⊢
  obtain ⟨c1, -⟩ := XCF.bind (xap_xfChk l t) (fun _ => xap_xfSetL l t) hc
  have tk := xtk_xfChk l t ε.i s
  simp only [xbTys, Prod.mk.injEq] at tk
  simp only [jexec_bind, xjexec_xfSetL]
  rw [tk.2.2]
  iintro #Hc #Hl HR HK
  ihave ⟨#Hok, HR⟩ := xf_res_val hl $$ HR
  ihave ⟨%kd, #Hkd⟩ := xf_kd $$ Hok
  have T := xf_tr_chk (Φ0 := Φ) (st := st) (q := q) (s := s) (A := fun _ => True) (t := t) (kd := kd)
    (fun _ _ _ h => h) hl hN E Φ f c1 hs hfit hlen hq hr hrip trivial
  iapply T $$ Hc [HR]
  · isplitl [HR]
    · iexact HR
    · imodintro; iexact Hkd
  isplit
  · icases HK with ⟨HD, -⟩
    iintro %hg %g %hgq ⟨HR, -⟩
    iapply HD $$ %hg %g %hgq HR
  · icases HK with ⟨-, HK⟩
    iintro %g %⟨hrg, hripg, -, hb, ha⟩ ⟨HR, -⟩
    iapply HK $$ %g %⟨hrg, hripg⟩ [] HR
    iapply xf_ltV_set hl
    isplitl []
    · iexact Hl
    · imodintro; iapply (xf_tyV hb ha); imodintro; iexact Hkd

theorem xf_checkN_succ (fa : BitVec 64) (l n : Nat) :
    checkN fa l (n + 1) = if factOf fa l = AT_UNKNOWN ∨ AT_ARRAY < factOf fa l then checkN fa (l + 1) n
      else (checkOne l (factOf fa l) >>= fun _ => checkN fa (l + 1) n) := by
  rw [checkN]

theorem xwp_checkN {E : CoPset} {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {q : Nat}
    (fa : BitVec 64) (hq : q < 2 ^ 31) (hfit : x86JitFits ε.B (compile ε.i).buf.length)
    (hlen : (compile ε.i).buf.length < 2 ^ 31) (hN : 8 * ε.N ≤ 0x800000) (n : Nat) :
    ∀ (l : Nat) (s : JS) (f : Regs), l + n ≤ ls.length → XRegsOk ε f → f .RIP = jpc ε.B s.buf.length →
      XStB s → XCF ε.i q s (jexec (checkN fa l n) ε.i s).2 →
    ⊢ codeAt ε.B (compile ε.i).buf -∗ xltV s.ltype ls -∗ xjRes ε Φ ls st -∗
      ((⌜(jexec (checkN fa l n) ε.i s).2.guards ≠ []⌝ -∗ ∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B q⌝ -∗
          xjRes ε Φ ls st -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (jexec (checkN fa l n) ε.i s).2.buf.length⌝ -∗
          xltV (jexec (checkN fa l n) ε.i s).2.ltype ls -∗ xjRes ε Φ ls st -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  induction n with
  | zero =>
    intro l s f _ hr hrip _ _
    have e : jexec (checkN fa l 0) ε.i s = ((), s) := rfl
    rw [e]
    iintro #Hc #Hl HR HK
    icases HK with ⟨-, HK⟩
    iapply HK $$ %f %⟨hr, hrip⟩ [] HR
    iexact Hl
  | succ n ih =>
    intro l s f hln hr hrip hs hc
    rw [xf_checkN_succ] at hc ⊢
    by_cases h : factOf fa l = AT_UNKNOWN ∨ AT_ARRAY < factOf fa l
    · rw [if_pos h] at hc ⊢
      exact ih (l + 1) s f (by omega) hr hrip hs hc
    rw [if_neg h] at hc ⊢
    obtain ⟨c1, c2⟩ := XCF.bind (xap_checkOne l (factOf fa l)) (fun _ => xap_checkN fa n (l + 1)) hc
    have x2 := xap_checkN fa n (l + 1) ε.i (jexec (checkOne l (factOf fa l)) ε.i s).2
    simp only [jexec_bind]
    iintro #Hc #Hl HR HK
    iapply (xwp_checkOne (E := E) (st := st) (by omega) hr hrip hs c1 hq hfit hlen hN) $$ Hc Hl HR
    isplit
    · icases HK with ⟨HD, -⟩
      iintro %hg
      iapply HD; ipureintro
      obtain ⟨-, -, ⟨gs, eg, -⟩, -⟩ := x2
      rw [eg]; simp only [ne_eq, List.append_eq_nil_iff, not_and]; exact fun h => absurd h hg
    · iintro %g %⟨hrg, hripg⟩ #Hl2 HR
      iapply (ih (l + 1) _ g (by omega) hrg hripg ((xap_checkOne _ _ ε.i s).stB hs) c2) $$ Hc Hl2 HR HK

theorem xf_checkFacts_eq (fa : BitVec 64) (i : JIn) (s : JS) :
    jexec (checkFacts fa) i s = jexec (checkN fa 0 (nfact i)) i s := by
  simp [checkFacts, jexec_bind, jexec_read]

/-- **The checks of the loop facts** either deoptimize (to the stub `q`, with a guard) or fall
through with the local types after them. -/
theorem xwp_checkFacts {E : CoPset} {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {q : Nat}
    {s : JS} {f : Regs} (fa : BitVec 64) (hls : ls.length = ε.i.fc.nlocals) (hr : XRegsOk ε f)
    (hrip : f .RIP = jpc ε.B s.buf.length) (hs : XStB s)
    (hc : XCF ε.i q s (jexec (checkFacts fa) ε.i s).2) (hq : q < 2 ^ 31) :
    ⊢ xjCtx ε Φ -∗ xltV s.ltype ls -∗ xjRes ε Φ ls st -∗
      ((⌜(jexec (checkFacts fa) ε.i s).2.guards ≠ []⌝ -∗ ∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B q⌝ -∗
          xjRes ε Φ ls st -∗ WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) ∧
       (∀ g, ⌜XRegsOk ε g ∧ g .RIP = jpc ε.B (jexec (checkFacts fa) ε.i s).2.buf.length⌝ -∗
          xltV (jexec (checkFacts fa) ε.i s).2.ltype ls -∗ xjRes ε Φ ls st -∗
          WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  rw [xf_checkFacts_eq] at hc ⊢
  iintro #Hx #Hl HR HK
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, -, hEe⟩ := hx
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  have hn : 0 + nfact ε.i ≤ ls.length := by unfold nfact; omega
  iapply (xwp_checkN (E := E) (st := st) fa hq hfit hin.2.2.2.2.2.2.2 hN (nfact ε.i) 0 s f hn hr hrip hs hc)
    $$ Hc Hl HR HK

end

end SafeJIT.X86.Jit
