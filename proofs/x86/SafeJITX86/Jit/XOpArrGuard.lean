import SafeJITX86.Jit.XOpElemGen
import SafeJITX86.Jit.XOpNewArr
import SafeJITX86.Sep.PropLemmas
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Sep.GetElemBase

set_option linter.unusedSectionVars false

/-! `GET_LENGTH` in x86 JIT code, and the `S_ARRAY` guard (`guardArray`) shared with the element
fast paths: the type tests, the type-state refinement and a two-phase chain lemma
(`xo_wp_arr2`) for code that opens the array in the middle. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS]

theorem xo_tr_tagObj {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} (hA : XFr [T0] A) :
    XTr ε q s (do tagOf RDI; ALUI ALU_CMP 0 T0 TAG_OBJ : JM Unit) R A
      (fun g => A g ∧ (g .ZF = 1#1 → (g .GPR)[RDI]! >>> 48 = 0xFFFC#64)) := by
  change XTr ε q s (do tagOf RDI; ALUI ALU_CMP 0 T0 0xFFFC : JM Unit) R A _
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  expose_names
  simp only [hzf, gpr32, hgpr_2, hgpr]; xjget
  generalize (f_1 .GPR)[7]! = x; intro h; revert h; bv_decide

theorem xo_tr_untag {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} {v : BitVec 64}
    (hA : XFr [RDI] A) :
    XTr ε q s (do SHIFTI SH_SHL 1 RDI 16; SHIFTI SH_SHR 1 RDI 16 : JM Unit) R
      (fun g => A g ∧ (g .GPR)[RDI]! = v) (fun g => A g ∧ (g .GPR)[RDI]! = v &&& ptrMask) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [RDI]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf.1, ?_⟩ HR
  simp only [hgpr]; xjget
  rw [show (7:Nat) = RDI from rfl, hAf.2]; unfold ptrMask; bv_decide

theorem xo_tr_cmpArr {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} (hA : XFr [] A) :
    XTr ε q s (ALUI ALU_CMP 0 T0 OBJ_ARRAY) R A
      (fun g => A g ∧ (g .ZF = 1#1 → ((g .GPR)[T0]!).setWidth 32 = 1#32)) := by
  change XTr ε q s (ALUI ALU_CMP 0 T0 1) R A _
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := []) hr hcfg hgpr (fun _ _ _ => rfl) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  expose_names
  simp only [hzf, hgpr, gpr32]; xjget
  generalize (f_1 .GPR)[11]! = x; intro h; revert h; bv_decide
end

section
variable [G : EngineGS] [HG : HeapGS]

theorem xo_ptr_ldTy {ε : XJEnv} {s : JS} {R0 : IP} {A : Regs → Prop} {v : BitVec 64} {kd : Kind}
    (hR : R0 ⊢ rtWorld ∗ (rtWorld -∗ R0)) (hA : XFr [T0] A) :
    XPTr ε s (LOAD32 T0 RDI AR_TYPE) iprop(R0 ∗ □ (⌜v >>> 48 = 0xFFFC#64⌝ -∗ objAt (v &&& ptrMask) kd))
      (fun g => A g ∧ (g .GPR)[RDI]! = v &&& ptrMask ∧ v >>> 48 = 0xFFFC#64)
      (fun g => A g ∧ (g .GPR)[T0]! = kd.code.setWidth 64) := by
  refine ⟨[0x44, 0x8b, 0x1f], by simp (config := { decide := true }) [LOAD32, jexec_emit, emitB, memB, modOf, rexOf, T0, R11, RDI, AR_TYPE],
    by simp, fun E Φ f n hj hfit hr hrip hP => ?_⟩
  have hcfg := hr.1
  iintro #Hc ⟨HR, #HO⟩ HK
  ihave #Ho := HO $$ %hP.2.2
  ihave ⟨HW, Hcl⟩ := hR $$ HR
  ihave ⟨%dq, Hp, Hret⟩ := rtWorld_ty $$ HW Ho
  rw [ptsN_eq_bytes 4]
  have h7 : (f .GPR)[7]! = v &&& ptrMask := hP.2.1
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

omit HG in
theorem xo_tk_st {α} {m : JM α} (h : XTk m) (i : JIn) (s : JS) : (jexec m i s).2.stype = s.stype :=
  congrArg Prod.fst (h i s)

theorem xo_kind_arr {kd : Kind} (h : (kd.code.setWidth 64).setWidth 32 = 1#32) : kd = .arr := by
  cases kd <;> simp_all [Kind.code]

theorem xo_tr_guardArr {ε : XJEnv} {q : Nat} {s : JS} {R0 : IP} {A : Regs → Prop} {v : BitVec 64} {kd : Kind}
    {k : Int} (hR : R0 ⊢ rtWorld ∗ (rtWorld -∗ R0)) (hA : XFr [T0, RDI] A) :
    XTr ε q s (guardArray RDI k) iprop(R0 ∗ □ (⌜v >>> 48 = 0xFFFC#64⌝ -∗ objAt (v &&& ptrMask) kd))
      (fun g => A g ∧ (g .GPR)[RDI]! = v ∧
        (s.stype.getD k.toNat 0 = AT_ARRAY → v >>> 48 = 0xFFFC#64 ∧ kd = .arr))
      (fun g => A g ∧ (g .GPR)[RDI]! = v &&& ptrMask ∧ v >>> 48 = 0xFFFC#64 ∧ kd = .arr) := by
  have t1 : ∀ a b c d, XTk (SHIFTI a b c d) := fun _ _ _ _ => by xtk
  have t2 : ∀ c, XTk (deoptIf (some c)) := fun c => xtk_deoptIf c
  have t3 : ∀ a b c d, XTk (ALUI a b c d) := fun _ _ _ _ => by xtk
  have t4 : XTk (tagOf RDI) := by xtk
  have t5 : XTk (LOAD32 T0 RDI AR_TYPE) := by unfold LOAD32; xtk
  have xa : XAp (LOAD32 T0 RDI AR_TYPE) := by unfold LOAD32; xap
  by_cases h : s.stype.getD k.toNat 0 = AT_ARRAY
  all_goals have h' := h; rw [List.getD_eq_getElem?_getD] at h'
  · refine XTr.of_eq (m' := (do SHIFTI SH_SHL 1 RDI 16; SHIFTI SH_SHR 1 RDI 16 : JM Unit))
      (by simp [guardArray, stypeAt, jexec_bind, h', xo_tk_st (t1 _ _ _ _)]) ?_
    refine XTr.conseq (xo_tr_untag (A := fun g => A g ∧ (v >>> 48 = 0xFFFC#64 ∧ kd = .arr))
      (XFr.and_const (hA.mono (by simp)))) (fun g hg => ⟨⟨hg.1, hg.2.2 h⟩, hg.2.1⟩) ?_
    exact fun g hg => ⟨hg.1.1, hg.2, hg.1.2⟩
  refine XTr.of_eq (m' := (do tagOf RDI; ALUI ALU_CMP 0 T0 TAG_OBJ : JM Unit) >>= fun _ =>
      deoptIf (some CC_NE) >>= fun _ =>
      (do SHIFTI SH_SHL 1 RDI 16; SHIFTI SH_SHR 1 RDI 16 : JM Unit) >>= fun _ =>
      LOAD32 T0 RDI AR_TYPE >>= fun _ => ALUI ALU_CMP 0 T0 OBJ_ARRAY >>= fun _ =>
      deoptIf (some CC_NE) >>= fun _ => refine k AT_ARRAY)
    (by simp [guardArray, stypeAt, jexec_bind, h', xo_tk_st (t1 _ _ _ _), xo_tk_st (t2 _),
      xo_tk_st (t3 _ _ _ _), xo_tk_st t4]) ?_
  have hA1 : XFr [T0] (fun g => A g ∧ (g .GPR)[RDI]! = v) :=
    XFr.and_reg (r := RDI) (p := fun w => w = v) (hA.mono (by simp)) (by decide) (by decide)
  refine XTr.bind (by xap) (fun _ => by (try unfold LOAD32); xap) (XTr.conseq (xo_tr_tagObj hA1) (fun g hg => ⟨hg.1, hg.2.1⟩)
    (fun g hg => hg)) ?_
  refine XTr.bind (xap_deoptIf _) (fun _ => by (try unfold LOAD32); xap) (xtr_deoptIf (by decide) ?_) ?_
  · exact fun f g hg hz hs hp hc ho hm ⟨h1, h2⟩ =>
      ⟨hA1.stab f g hg hz hs hp hc ho hm h1, by rw [hz, hg]; exact h2⟩
  have hvt : ∀ g : Regs, ((A g ∧ (g .GPR)[RDI]! = v) ∧ (g .ZF = 1#1 → (g .GPR)[RDI]! >>> 48 = 0xFFFC#64)) ∧
      ¬ ccHolds g ((128#8 ||| BitVec.ofNat 8 CC_NE).extractLsb' 0 4) → v >>> 48 = 0xFFFC#64 := by
    rintro g ⟨⟨⟨_, hv⟩, hz⟩, hn⟩
    rw [show (128#8 ||| BitVec.ofNat 8 CC_NE).extractLsb' 0 4 = 5#4 by decide, ccHolds_ne] at hn
    rw [← hv]; apply hz; revert hn; generalize g .ZF = c; bv_decide
  refine XTr.bind (by xap) (fun _ => by (try unfold LOAD32); xap) (XTr.conseq (xo_tr_untag (v := v)
    (A := fun g => A g ∧ v >>> 48 = 0xFFFC#64) (XFr.and_const (hA.mono (by simp)))) (fun g hg =>
      ⟨⟨hg.1.1.1, hvt g hg⟩, hg.1.1.2⟩) (fun g hg => hg)) ?_
  have hA2 : XFr [T0] (fun g => (A g ∧ v >>> 48 = 0xFFFC#64) ∧ (g .GPR)[RDI]! = v &&& ptrMask) :=
    XFr.and_reg (r := RDI) (p := fun w => w = v &&& ptrMask) (XFr.and_const (hA.mono (by simp)))
      (by decide) (by decide)
  refine XTr.bind xa (fun _ => by (try unfold LOAD32); xap) (XTr.conseq (XPTr.tr (xo_ptr_ldTy (kd := kd) hR hA2))
    (fun g hg => ⟨hg, hg.2, hg.1.2⟩) (fun g hg => hg)) ?_
  have hA3 : XFr [] (fun g => ((A g ∧ v >>> 48 = 0xFFFC#64) ∧ (g .GPR)[RDI]! = v &&& ptrMask) ∧
      (g .GPR)[T0]! = BitVec.setWidth 64 kd.code) :=
    fun f g hfg ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨⟨hA f g (fun r hr _ => hfg r hr (by simp)) h1, h2⟩,
      (hfg RDI (by decide) (by simp)).trans h3⟩, (hfg T0 (by decide) (by simp)).trans h4⟩
  refine XTr.bind (by xap) (fun _ => by xap) (xo_tr_cmpArr hA3) ?_
  refine XTr.bind (xap_deoptIf _) (fun _ => by xap) (xtr_deoptIf (by decide) ?_) ?_
  · exact fun f g hg hz hs hp hc ho hm ⟨h1, h2⟩ =>
      ⟨hA3.stab f g hg hz hs hp hc ho hm h1, by rw [hz, hg]; exact h2⟩
  refine XTr.conseq (XTr.nocode (jexec_refine_buf ..)) (fun _ h => h) ?_
  rintro g ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hz⟩, hn⟩
  rw [show (128#8 ||| BitVec.ofNat 8 CC_NE).extractLsb' 0 4 = 5#4 by decide, ccHolds_ne] at hn
  refine ⟨h1, h3, h2, xo_kind_arr ?_⟩
  rw [← h4]; apply hz; revert hn; generalize g .ZF = c; bv_decide

/-- Refining stack entry `k` (and its local) to `AT_ARRAY`, for an array value. -/
theorem xo_ty_refineArr {s s2 : JS} {i : JIn} {ls st : List (BitVec 64)} {k : Int}
    (hs : xbTys s2 = xbTys s) (hk : k.toNat < st.length) :
    xtyOk s ls st ∗ xarrV st[k.toNat] ⊢ xtyOk (jexec (refine k AT_ARRAY) i s2).2 ls st := by
  simp only [xbTys, Prod.mk.injEq] at hs
  obtain ⟨e1, e2, e3⟩ := hs
  simp only [refine, jexec_bind, jexec_modify, jexec_get]
  unfold xtyOk
  iintro ⟨⟨%ha, #Hs, #Hl⟩, #Ha⟩
  have hst : ∀ j v, st[j]? = some v → ⊢ iprop(□ (∀ k v, ⌜st[k]? = some v⌝ → xtyV (s.stype.getD k 0) v) -∗
      xarrV st[k.toNat] -∗ xtyV ((s.stype.set k.toNat AT_ARRAY).getD j 0) v) := by
    intro j v hv
    iintro #Hs #Ha
    rw [xb_getD_set]; split
    · rename_i h; obtain ⟨rfl, -⟩ := h
      rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hv; subst hv
      unfold xtyV; rw [if_pos rfl]; isplitr
      · iexact Ha
      · ipureintro; intro h; cases h
    · iapply Hs; ipureintro; exact hv
  split
  · rename_i h0
    simp only [jexec_modify]
    rw [e1, e2, e3]; rw [e2] at h0
    isplitr
    · ipureintro; exact ha
    isplitr
    · imodintro; iintro %j %v %hv; iapply (hst j v hv) $$ Hs Ha
    · imodintro; iintro %j %v %hv
      rw [xb_getD_set]; split
      · rename_i h; obtain ⟨rfl, -⟩ := h
        have e := ha k.toNat hk h0
        rw [List.getElem?_eq_getElem hk, hv, Option.some.injEq] at e; subst e
        unfold xtyV; rw [if_pos rfl]; isplitr
        · iexact Ha
        · ipureintro; intro h; cases h
      · iapply Hl; ipureintro; exact hv
  · simp only [jexec_pure]
    rw [e1, e2, e3]
    isplitr
    · ipureintro; exact ha
    isplitr
    · imodintro; iintro %j %v %hv; iapply (hst j v hv) $$ Hs Ha
    · iexact Hl

theorem xo_tr_frameP {ε : XJEnv} {q : Nat} {s : JS} {α} {m : JM α} {R F : IP} {P Q : Regs → Prop}
    (t : XTr ε q s m R P Q) : XTr ε q s m iprop(R ∗ □ F) P Q := by
  intro E Φ f hc hs hfit hlen hq hr hrip hP
  iintro #Hc ⟨HR, #HF⟩ HK
  iapply (t E Φ f hc hs hfit hlen hq hr hrip hP) $$ Hc HR
  isplit
  · icases HK with ⟨HD, -⟩
    iintro %h %g %hg HR
    iapply HD $$ %h %g %hg [HR]
    isplitl [HR]; · iexact HR
    iexact HF
  · icases HK with ⟨-, HK⟩
    iintro %g %hg HR
    iapply HK $$ %g %hg [HR]
    isplitl [HR]; · iexact HR
    iexact HF

theorem xo_res_rt {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} :
    xjRes ε Φ ls st ⊢ rtWorld ∗ (rtWorld -∗ xjRes ε Φ ls st) := by
  unfold xjRes xjRes0
  iintro ⟨⟨%hN, Hra, Hsv, Hpad, Hs, F0, F8, F16, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩, F24⟩
  iframe HW
  iintro HW
  isplitr [F24]
  · isplitl []; · ipureintro; exact hN
    iframe Hra Hsv Hpad Hs F0 F8 F16 Hv Hsl HK
    simp only [vmWorld]
    iframe HW HG HJ HD
  · iexact F24

/-- **Two-phase array code with a stored result**: `m1` (with a persistent fact `F` about the
operand) ends where a resource `Rx b` can be split off the residue; `m2` runs on `Rx b`; the
result in `r` is stored to entry `k` with type `t`. -/
theorem xo_wp_arr2 {α β} {B : Type} {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)}
    {q : Nat} {s : JS} {m1 : JM α} {m2 : JM β} {F : IP} {Rx : B → IP} {P Q1 : Regs → Prop}
    {Q2 : B → Regs → Prop} {r : Nat} {k : Int} {t : Nat}
    (hm1 : 8 * ε.N ≤ 0x800000 → XTr ε q s m1 iprop(xjRes ε Φ ls st ∗ □ F) P Q1) (ha1 : XAp m1)
    (hopen : ∀ g, Q1 g → iprop(xjRes ε Φ ls st ∗ □ F) ⊢ ∃ b, Rx b)
    (hclose : ∀ b, Rx b ⊢ xjRes ε Φ ls st)
    (hm2 : ∀ b, 8 * ε.N ≤ 0x800000 → XTr ε q (jexec m1 ε.i s).2 m2 (Rx b) Q1 (Q2 b)) (ha2 : XAp m2)
    (htk2 : XTk m2)
    (hv : ∀ b g, Q2 b g → Rx b ⊢ □ valOk (g .GPR)[r]! ∗ Rx b)
    (hty : ∀ g, Q1 g → xtyOk s ls st ∗ □ F ⊢ xtyOk (jexec m1 ε.i s).2 ls st)
    (hT : ∀ b g, Q2 b g → xtyOk s ls st ∗ □ F ⊢ xtyV t (g .GPR)[r]!)
    (hP : P f) (hrr : r < 16) (hk0 : 0 ≤ k) (hk : k.toNat < st.length)
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s)
    (hc : XCF ε.i q s (jexec (m1 >>= fun _ => m2 >>= fun _ => storeStack r k t) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKF ε Φ (jexec (m1 >>= fun _ => m2 >>= fun _ => storeStack r k t) ε.i s).2 (k.toNat + 1) -∗
      xjKD ε Φ q (jexec (m1 >>= fun _ => m2 >>= fun _ => storeStack r k t) ε.i s).2 ls st -∗ xtyOk s ls st -∗
      □ F -∗ xjRes ε Φ ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  obtain ⟨c1, c23⟩ := XCF.bind ha1 (fun _ => XAp.bind ha2 fun _ => xap_storeStack _ _ _) hc
  obtain ⟨c2, c3⟩ := XCF.bind ha2 (fun _ => xap_storeStack _ _ _) c23
  rw [jexec_bind, jexec_bind]
  have x1 := ha1 ε.i s
  generalize hs1 : (jexec m1 ε.i s).2 = s1 at c1 c2 c3 x1 hty hm2 ⊢
  have x2 := ha2 ε.i s1
  have k2 := htk2 ε.i s1
  have x3 := xap_storeStack r k t ε.i (jexec m2 ε.i s1).2
  generalize hs2 : (jexec m2 ε.i s1).2 = s2 at c2 c3 x2 x3 k2 ⊢
  have hs1B : XStB s1 := x1.stB hs.stB
  have hs2B : XStB s2 := x2.stB hs1B
  iintro #Hx HKF HKD #Hty #HF HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  have T := hm1 hN ε.msk Φ f (by rw [hs1]; exact c1) hs.stB hfit hlen hq hr hrip hP
  rw [hs1] at T
  iapply T $$ Hc [HR]
  · isplitl [HR]; · iexact HR
    iexact HF
  isplit
  · iintro %h %g %hg ⟨HR, -⟩
    iapply (xb_kd rfl (x2.trans x3)) $$ HKD %h %g %hg HR
  iintro %g1 %⟨hr1, hrip1, hq1⟩ HR
  ihave ⟨%b, HX⟩ := hopen g1 hq1 $$ HR
  have T2 := hm2 b hN ε.msk Φ g1 (by rw [hs2]; exact c2) hs1B hfit hlen hq hr1 hrip1 hq1
  rw [hs2] at T2
  iapply T2 $$ Hc HX
  isplit
  · iintro %h %g %hg HX
    ihave HR := hclose b $$ HX
    iapply (xb_kd rfl x3) $$ HKD %h %g %hg HR
  iintro %g2 %⟨hr2, hrip2, hq2⟩ HX
  ihave ⟨#Hv, HX⟩ := hv b g2 hq2 $$ HX
  ihave HR := hclose b $$ HX
  iapply (xwp_storeStack (r := r) (k := k) (t := t) hrr hk0 hk hls hN c3 hs2B hfit hr2 hrip2) $$ Hc Hv HR
  iintro %g' %⟨hrg', hripg'⟩ HR
  have hst' : (jexec (storeStack r k t) ε.i s2).2 = { s2 with
      buf := (jexec (storeStack r k t) ε.i s2).2.buf,
      stype := s2.stype.set k.toNat t, ssrc := s2.ssrc.set k.toNat (-1) } := by
    simp [storeStack, stackOff, jexec_bind]
  ihave #Ht := hT b g2 hq2 $$ [Hty HF]
  · isplitl []; · iexact Hty
    iexact HF
  ihave #Hty1 := hty g1 hq1 $$ [Hty HF]
  · isplitl []; · iexact Hty
    iexact HF
  ihave #Hty2 := xb_ty_W (XTyW.of_tys k2) $$ Hty1
  ihave Hty3 := xo_ty_store (s' := (jexec (storeStack r k t) ε.i s2).2) (k := k.toNat)
    (t := t) (v := (g2 .GPR)[r]!) hk (by rw [hst']) (by rw [hst']) (by rw [hst']) $$ [Hty2 Ht]
  · isplitl []; · iexact Hty2
    iexact Ht
  unfold xjKF
  iapply HKF $$ %g' %ls %_ %⟨hrg', hripg', hls, by simp; omega⟩ Hty3 HR
  iexact HVC

theorem xo_arr_kd {s : JS} {ls st : List (BitVec 64)} {k : Nat} {v : BitVec 64} (hv : st[k]? = some v) :
    xtyOk s ls st ∗ □ valOk v ⊢ ∃ kd, □ (⌜v >>> 48 = 0xFFFC#64⌝ -∗ objAt (v &&& ptrMask) kd) ∗
      ⌜s.stype.getD k 0 = AT_ARRAY → v >>> 48 = 0xFFFC#64 ∧ kd = .arr⌝ := by
  unfold xtyOk
  iintro ⟨⟨-, #Hs, -⟩, #Hv⟩
  by_cases h : s.stype.getD k 0 = AT_ARRAY
  · ihave Ht := Hs $$ %k %v %hv
    rw [h]; unfold xtyV xarrV; rw [if_pos rfl]
    icases Ht with ⟨⟨%hp, #Ho⟩, -⟩
    iexists .arr
    isplitl
    · imodintro; iintro -; iexact Ho
    · ipureintro; intro _; exact ⟨hp, rfl⟩
  · ihave Hv2 := (show valOk v ⊢ iprop(⌜IsNum v⌝ ∨ ⌜IsSpecial v⌝ ∨
      ∃ k, ⌜v >>> 48 = 0xFFFC#64⌝ ∗ objAt (v &&& ptrMask) k) from .rfl) $$ Hv
    icases Hv2 with (%hn | %hn | ⟨%kd, %hp, #Ho⟩)
    · iexists .arr; isplitl
      · imodintro; iintro %hp; exfalso; unfold IsNum at hn; rcases hn with hn | hn <;> revert hp hn <;> bv_omega
      · ipureintro; intro e; exact absurd e h
    · iexists .arr; isplitl
      · imodintro; iintro %hp; exfalso; exact absurd (hn.1.symm.trans hp) (by decide)
      · ipureintro; intro e; exact absurd e h
    · iexists kd; isplitl
      · imodintro; iintro -; iexact Ho
      · ipureintro; intro e; exact absurd e h

theorem xo_ga_eqA {r : Nat} {k : Int} {i : JIn} {s : JS} (h : s.stype.getD k.toNat 0 = AT_ARRAY) :
    (jexec (guardArray r k) i s).2 = (jexec (SHIFTI SH_SHL 1 r 16 >>= fun _ => SHIFTI SH_SHR 1 r 16) i s).2 := by
  have t1 : ∀ a b c d, XTk (SHIFTI a b c d) := fun _ _ _ _ => by xtk
  rw [List.getD_eq_getElem?_getD] at h
  simp [guardArray, stypeAt, jexec_bind, h, xo_tk_st (t1 _ _ _ _)]

def xoGaPre (r : Nat) : JM Unit :=
  tagOf r >>= fun _ => ALUI ALU_CMP 0 T0 TAG_OBJ >>= fun _ => deoptIf (some CC_NE) >>= fun _ =>
  SHIFTI SH_SHL 1 r 16 >>= fun _ => SHIFTI SH_SHR 1 r 16 >>= fun _ => LOAD32 T0 r AR_TYPE >>= fun _ =>
  ALUI ALU_CMP 0 T0 OBJ_ARRAY >>= fun _ => deoptIf (some CC_NE)

theorem xo_ga_eqN {r : Nat} {k : Int} {i : JIn} {s : JS} (h : ¬ s.stype.getD k.toNat 0 = AT_ARRAY) :
    (jexec (guardArray r k) i s).2 = (jexec (refine k AT_ARRAY) i (jexec (xoGaPre r) i s).2).2 := by
  have t1 : ∀ a b c d, XTk (SHIFTI a b c d) := fun _ _ _ _ => by xtk
  have t2 : ∀ c, XTk (deoptIf (some c)) := fun c => xtk_deoptIf c
  have t3 : ∀ a b c d, XTk (ALUI a b c d) := fun _ _ _ _ => by xtk
  have t4 : XTk (tagOf r) := by xtk
  rw [List.getD_eq_getElem?_getD] at h
  simp [guardArray, stypeAt, jexec_bind, h, xo_tk_st (t1 _ _ _ _), xo_tk_st (t2 _),
    xo_tk_st (t3 _ _ _ _), xo_tk_st t4, xoGaPre]

theorem xo_ty_guardArr {s s2 : JS} {i : JIn} {ls st : List (BitVec 64)} {r : Nat} {k : Int}
    (hs : xbTys s2 = xbTys s) (hk : k.toNat < st.length) :
    xtyOk s ls st ∗ xarrV st[k.toNat] ⊢ xtyOk (jexec (guardArray r k) i s2).2 ls st := by
  have e2 : s2.stype = s.stype := by simp only [xbTys, Prod.mk.injEq] at hs; exact hs.1
  by_cases h : s2.stype.getD k.toNat 0 = AT_ARRAY
  · rw [xo_ga_eqA h]
    have tk : XTk (SHIFTI SH_SHL 1 r 16 >>= fun _ => SHIFTI SH_SHR 1 r 16) := by xtk
    iintro ⟨#Hty, -⟩
    iapply (xb_ty_W (XTyW.of_tys ((tk i s2).trans hs))) $$ Hty
  · rw [xo_ga_eqN h]
    have tk : XTk (xoGaPre r) := by unfold xoGaPre LOAD32; xtk
    exact xo_ty_refineArr ((tk i s2).trans hs) hk

theorem xo_ptr_ldLen {ε : XJEnv} {s : JS} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {A : Regs → Prop}
    {v : BitVec 64} {kd : Kind} (hA : XFr [RAX] A) :
    XPTr ε s (LOAD32 RAX RDI AR_LEN)
      iprop(xjRes ε Φ0 ls st ∗ □ (⌜v >>> 48 = 0xFFFC#64⌝ -∗ objAt (v &&& ptrMask) kd))
      (fun g => A g ∧ (g .GPR)[RDI]! = v &&& ptrMask ∧ v >>> 48 = 0xFFFC#64 ∧ kd = .arr) A := by
  refine ⟨[0x8b, 0x47, 0x04], by simp (config := { decide := true }) [LOAD32, jexec_emit, emitB, memB,
    modOf, RAX, RDI, AR_LEN], by simp, fun E Φ f n hj hfit hr hrip hP => ?_⟩
  have hcfg := hr.1
  obtain ⟨hA0, h7, hv, hkd⟩ := hP
  replace h7 : (f .GPR)[7]! = v &&& ptrMask := h7
  subst hkd
  iintro #Hc ⟨HR, #HO⟩ HK
  ihave #Ho := HO $$ %hv
  ihave ⟨HW, Hcl⟩ := xo_res_rt $$ HR
  ihave ⟨%vs, Hraw, #Hvs, Hwc⟩ := rtWorld_arrX $$ Ho HW
  unfold arrRaw
  icases Hraw with ⟨%acap, %d, %rest, %hac, Hal, Hacap, Hpad, Hd, Hdm⟩
  rw [ptsN_eq_bytes 4 ((v &&& ptrMask) + 4#64)]
  xjstep Hc hj with Hal (v := BitVec.ofNat 32 vs.length)
  case hea => rw [h7]; exact xo_canon huser (by simp)
  case h1 => rw [h7]; exact hdat.load4 hfit'
  case h2 => rw [h7]; simpa using hdat.readable hfit' rfl (off := 0) (by simp)
  rw [← ptsN_eq_bytes 4 ((v &&& ptrMask) + 4#64)]
  ihave HW := Hwc $$ [Hal Hacap Hpad Hd Hdm]
  · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, d, rest
    isplitr; · ipureintro; exact hac
    iframe
  ihave HR := Hcl $$ HW
  obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hA0⟩ [HR]
  isplitl [HR]; · iexact HR
  iexact HO

theorem xo_ex_GL_arr {pc : Nat} {d : Int} {i : JIn} {s : JS} (h : strategy i pc = S_ARRAY) :
    (jexec (genGetLength pc d) i s).2 = (jexec ((loadStack RDI (d - 1) >>= fun _ => guardArray RDI (d - 1)) >>=
      fun _ => (LOAD32 RAX RDI AR_LEN >>= fun _ => boxInt RAX) >>= fun _ => storeStack RAX (d - 1) AT_INT) i s).2 := by
  have hrd : ∀ s, jexec (read : JM JIn) i s = (i, s) := fun _ => rfl
  simp only [genGetLength, jexec_bind, hrd]
  rw [if_neg (by simpa using h)]
  simp only [jexec_bind]

set_option maxHeartbeats 4000000 in
theorem xo_GL_arr {ε : XJEnv} {Φ : Byte → IP} {f : Regs}
    {ls st : List (BitVec 64)} {pc q : Nat} {s : JS} {a : BitVec 64} (hst : strategy ε.i pc = S_ARRAY)
    (hfb : fbAt ε.i pc ≠ 0) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hq : q < 2 ^ 31) (hs : XStW s)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.GET_LENGTH ((st ++ [a]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKD ε Φ q (jexec (genInsn pc Sep.Op.GET_LENGTH ((st ++ [a]).length : Int)) ε.i s).2 ls (st ++ [a]) -∗
      xjKF ε Φ (jexec (genInsn pc Sep.Op.GET_LENGTH ((st ++ [a]).length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls (st ++ [a]) -∗ xjRes ε Φ ls (st ++ [a]) -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  rw [xo_ex_GL hfb, xo_ex_GL_arr hst] at hc ⊢
  have e1 : (((st ++ [a]).length : Nat) : Int) - 1 = ((st.length : Nat) : Int) := by simp
  rw [e1] at hc ⊢
  rw [show st.length + 1 = ((st.length : Nat) : Int).toNat + 1 by simp]
  have hga : (st ++ [a])[st.length]? = some a := by simp
  have hsa : (st ++ [a])[((st.length : Nat) : Int).toNat]'(by simp) = a := by simp
  iintro #Hx HKD HKF #Hty HR HVC
  ihave ⟨#Va, HR⟩ := xb_res_val (k := st.length) (by simp) $$ HR
  rw [show (st ++ [a])[st.length]'(by simp) = a by simp]
  ihave ⟨%kd, #HF, %hk⟩ := xo_arr_kd (k := st.length) hga $$ [Hty Va]
  · isplitl []; · iexact Hty
    iexact Va
  have tl : XTk (loadStack RDI ((st.length : Nat) : Int)) := xtk_loadStack _ _
  have hk' : (jexec (loadStack RDI ((st.length : Nat) : Int)) ε.i s).2.stype.getD
      ((st.length : Nat) : Int).toNat 0 = AT_ARRAY → a >>> 48 = 0xFFFC#64 ∧ kd = .arr := by
    rw [xo_tk_st tl]; simpa using hk
  iapply (xo_wp_arr2 (B := Unit) (F := iprop(⌜a >>> 48 = 0xFFFC#64⌝ -∗ objAt (a &&& ptrMask) kd))
    (Rx := fun _ => iprop(xjRes ε Φ ls (st ++ [a]) ∗ □ (⌜a >>> 48 = 0xFFFC#64⌝ -∗ objAt (a &&& ptrMask) kd)))
    (P := fun _ => True)
    (Q1 := fun g => True ∧ (g .GPR)[RDI]! = a &&& ptrMask ∧ a >>> 48 = 0xFFFC#64 ∧ kd = .arr)
    (Q2 := fun _ g => True ∧ IsNum (g .GPR)[RAX]!)
    (fun hN => XTr.bind (xap_loadStack _ _) (fun _ => by unfold guardArray LOAD32; xap)
      (xo_tr_frameP (xtr_loadStack (A := fun _ => True) (by simp) (fun _ _ _ h => h) hls (by omega) (by simp) hN))
      (XTr.conseq (xo_tr_guardArr (v := a) (kd := kd) (A := fun _ => True) xo_res_rt (fun _ _ _ h => h))
        (fun g hg => ⟨trivial, by rw [hg.2]; simp, hk'⟩) (fun g hg => hg)))
    (XAp.bind (xap_loadStack _ _) (fun _ => by unfold guardArray LOAD32; xap))
    (fun g _ => by iintro H; iexists (); iexact H)
    (fun _ => by iintro ⟨H, -⟩; iexact H)
    (fun _ _ => XTr.bind (by unfold LOAD32; xap) (fun _ => by unfold boxInt; xap)
      (XPTr.tr (xo_ptr_ldLen (A := fun _ => True) (fun _ _ _ h => h)))
      (xtr_boxInt (A := fun _ => True) (fun _ _ _ h => h)))
    (XAp.bind (by unfold LOAD32; xap) (fun _ => by unfold boxInt; xap)) (by unfold LOAD32; xtk)
    (fun _ g hq => by
      iintro HX
      ihave #V := xb_valOk_num hq.2
      isplitl []; · imodintro; iexact V
      iexact HX)
    (fun g hq1 => by
      obtain ⟨-, -, hp, hkd⟩ := hq1
      subst hkd
      rw [jexec_bind]
      iintro ⟨#Hty, #HF⟩
      ihave #Ho := HF $$ %hp
      iapply (xo_ty_guardArr (tl ε.i s) (by simp)) $$ [Hty Ho]
      isplitl []; · iexact Hty
      rw [hsa]; unfold xarrV
      isplitl []; · ipureintro; exact hp
      iexact Ho)
    (fun _ _ _ => by
      iintro -; unfold xtyV; rw [if_neg (by decide)]; isplitr
      · iempintro
      ipureintro; intro h; cases h)
    trivial (by decide) (by omega) (by simp) hq hr hrip hls hs hc) $$ Hx HKF HKD Hty HF HR HVC
end

section
variable [G : EngineGS] [HG : HeapGS] [SafeJIT.Holds rt_get_length_spec.Stmt]
set_option maxRecDepth 100000
spec_holds xwp_GET_LENGTH := by
  by_cases hst : strategy ε.i pc = S_ARRAY
  · exact xo_GL_arr hst hfb hr hrip hls hq hs hc
  · exact xo_GL_gen hst hfb hr hrip hls hq hs hc
end
end SafeJIT.X86.Jit
