import SafeJIT.X86.Jit.XOpElemGen
import SafeJIT.X86.Jit.XOpNewArr
import SafeJIT.X86.Jit.XFacts
import SafeJIT.X86.Jit.XBinOps
import SafeJIT.X86.Sep.PropLemmas
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.GetElemBase

set_option linter.unusedSectionVars false

/-! `GET_LENGTH` in x86 JIT code, and the `S_ARRAY` guard (`guardArray RAX`) shared with the
element fast paths: the type tests, the type-state refinement and a two-phase chain lemma
(`vsm2_wp_arr2`) for code that opens the array in the middle, with pending operands. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

theorem xo_tr_tagObj {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} (hA : XFr [T0] A) :
    XTr ε I q s (do tagOf RAX; ALUI ALU_CMP 0 T0 TAG_OBJ : JM Unit) R A
      (fun g => A g ∧ (g .ZF = 1#1 → (g .GPR)[RAX]! >>> 48 = 0xFFFC#64)) := by
  change XTr ε I q s (do tagOf RAX; ALUI ALU_CMP 0 T0 0xFFFC : JM Unit) R A _
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  expose_names
  simp only [hzf, gpr32, hgpr_2, hgpr]; xjget
  generalize (f_1 .GPR)[0]! = x; intro h; revert h; exact xf_tag48 x

theorem xo_tr_untag {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {v : BitVec 64}
    (hA : XFr [RAX] A) :
    XTr ε I q s (do SHIFTI SH_SHL 1 RAX 16; SHIFTI SH_SHR 1 RAX 16 : JM Unit) R
      (fun g => A g ∧ (g .GPR)[RAX]! = v) (fun g => A g ∧ (g .GPR)[RAX]! = v &&& ptrMask) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf.1, ?_⟩ HR
  simp only [hgpr]; xjget
  rw [show (0:Nat) = RAX from rfl, hAf.2]; unfold ptrMask; exact xf_untag_eq v

theorem xo_ptr_ldTy {ε : XJEnv} {I : Regs → Prop} {s : JS} {R0 : IP} {A : Regs → Prop} {v : BitVec 64}
    {kd : Kind} (hR : R0 ⊢ rtWorld ∗ (rtWorld -∗ R0)) (hA : XFr [T0] A) :
    XPTr ε I s (LOAD32 T0 RAX AR_TYPE) iprop(R0 ∗ □ (⌜v >>> 48 = 0xFFFC#64⌝ -∗ objAt (v &&& ptrMask) kd))
      (fun g => A g ∧ (g .GPR)[RAX]! = v &&& ptrMask ∧ v >>> 48 = 0xFFFC#64)
      (fun g => A g ∧ (g .GPR)[T0]! = kd.code.setWidth 64) := by
  refine ⟨[0x44, 0x8b, 0x18], by simp (config := { decide := true }) [LOAD32, jexec_emit, emitB, memB, modOf,
    rexOf, T0, R11, RAX, AR_TYPE], by simp, fun E Φ f n hj hfit hr hrip hP => ?_⟩
  have hcfg := hr.1.1
  iintro #Hc ⟨HR, #HO⟩ HK
  ihave #Ho := HO $$ %hP.2.2
  ihave ⟨HW, Hcl⟩ := hR $$ HR
  ihave ⟨%dq, Hp, Hret⟩ := rtWorld_ty $$ HW Ho
  rw [ptsN_eq_bytes 4]
  have h7 : (f .GPR)[0]! = v &&& ptrMask := hP.2.1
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

theorem xo_tr_guardArr {ε : XJEnv} {q : Nat} {s : JS} {R0 : IP} {I A : Regs → Prop} {v : BitVec 64}
    {kd : Kind} {k : Int} (hR : R0 ⊢ rtWorld ∗ (rtWorld -∗ R0)) (hA : XFr [T0, RAX] A) :
    XTr ε I q s (guardArray RAX k) iprop(R0 ∗ □ (⌜v >>> 48 = 0xFFFC#64⌝ -∗ objAt (v &&& ptrMask) kd))
      (fun g => A g ∧ (g .GPR)[RAX]! = v ∧
        (s.stype.getD k.toNat 0 = AT_ARRAY → v >>> 48 = 0xFFFC#64 ∧ kd = .arr))
      (fun g => A g ∧ (g .GPR)[RAX]! = v &&& ptrMask ∧ v >>> 48 = 0xFFFC#64 ∧ kd = .arr) := by
  have t1 : ∀ a b c d, XTk (SHIFTI a b c d) := fun _ _ _ _ => by xtk
  have t2 : ∀ c, XTk (deoptIf (some c)) := fun c => xtk_deoptIf c
  have t3 : ∀ a b c d, XTk (ALUI a b c d) := fun _ _ _ _ => by xtk
  have t4 : XTk (tagOf RAX) := by xtk
  have xa : XAp (LOAD32 T0 RAX AR_TYPE) := by unfold LOAD32; xap
  by_cases h : s.stype.getD k.toNat 0 = AT_ARRAY
  all_goals have h' := h; rw [List.getD_eq_getElem?_getD] at h'
  · refine XTr.of_eq (m' := (do SHIFTI SH_SHL 1 RAX 16; SHIFTI SH_SHR 1 RAX 16 : JM Unit))
      (by simp [guardArray, stypeAt, jexec_bind, h', xo_tk_st (t1 _ _ _ _)]) ?_
    refine XTr.conseq (xo_tr_untag (A := fun g => A g ∧ (v >>> 48 = 0xFFFC#64 ∧ kd = .arr))
      (XFr.and_const (hA.mono (by simp)))) (fun g hg => ⟨⟨hg.1, hg.2.2 h⟩, hg.2.1⟩) ?_
    exact fun g hg => ⟨hg.1.1, hg.2, hg.1.2⟩
  refine XTr.of_eq (m' := (do tagOf RAX; ALUI ALU_CMP 0 T0 TAG_OBJ : JM Unit) >>= fun _ =>
      deoptIf (some CC_NE) >>= fun _ =>
      (do SHIFTI SH_SHL 1 RAX 16; SHIFTI SH_SHR 1 RAX 16 : JM Unit) >>= fun _ =>
      LOAD32 T0 RAX AR_TYPE >>= fun _ => ALUI ALU_CMP 0 T0 OBJ_ARRAY >>= fun _ =>
      deoptIf (some CC_NE) >>= fun _ => refine k AT_ARRAY)
    (by simp [guardArray, stypeAt, jexec_bind, h', xo_tk_st (t1 _ _ _ _), xo_tk_st (t2 _),
      xo_tk_st (t3 _ _ _ _), xo_tk_st t4]) ?_
  have hA1 : XFr [T0] (fun g => A g ∧ (g .GPR)[RAX]! = v) :=
    XFr.and_reg (r := RAX) (p := fun w => w = v) (hA.mono (by simp)) (by decide) (by decide)
  refine XTr.bind (by xap) (fun _ => by (try unfold LOAD32); xap) (XTr.conseq (xo_tr_tagObj hA1)
    (fun g hg => ⟨hg.1, hg.2.1⟩) (fun g hg => hg)) ?_
  refine XTr.bind (xap_deoptIf _) (fun _ => by (try unfold LOAD32); xap) (xtr_deoptIf (by decide) ?_) ?_
  · exact fun f g hg hz hs hp hc ho hm ⟨h1, h2⟩ =>
      ⟨hA1.stab f g hg hz hs hp hc ho hm h1, by rw [hz, hg]; exact h2⟩
  have hvt : ∀ g : Regs, ((A g ∧ (g .GPR)[RAX]! = v) ∧ (g .ZF = 1#1 → (g .GPR)[RAX]! >>> 48 = 0xFFFC#64)) ∧
      ¬ ccHolds g ((128#8 ||| BitVec.ofNat 8 CC_NE).extractLsb' 0 4) → v >>> 48 = 0xFFFC#64 := by
    rintro g ⟨⟨⟨_, hv⟩, hz⟩, hn⟩
    rw [show (128#8 ||| BitVec.ofNat 8 CC_NE).extractLsb' 0 4 = 5#4 by decide, ccHolds_ne] at hn
    rw [← hv]; apply hz; revert hn; generalize g .ZF = c; bv_omega
  refine XTr.bind (by xap) (fun _ => by (try unfold LOAD32); xap) (XTr.conseq (xo_tr_untag (v := v)
    (A := fun g => A g ∧ v >>> 48 = 0xFFFC#64) (XFr.and_const (hA.mono (by simp)))) (fun g hg =>
      ⟨⟨hg.1.1.1, hvt g hg⟩, hg.1.1.2⟩) (fun g hg => hg)) ?_
  have hA2 : XFr [T0] (fun g => (A g ∧ v >>> 48 = 0xFFFC#64) ∧ (g .GPR)[RAX]! = v &&& ptrMask) :=
    XFr.and_reg (r := RAX) (p := fun w => w = v &&& ptrMask) (XFr.and_const (hA.mono (by simp)))
      (by decide) (by decide)
  refine XTr.bind xa (fun _ => by (try unfold LOAD32); xap) (XTr.conseq (XPTr.tr (xo_ptr_ldTy (kd := kd) hR hA2))
    (fun g hg => ⟨hg, hg.2, hg.1.2⟩) (fun g hg => hg)) ?_
  have hA3 : XFr [] (fun g => ((A g ∧ v >>> 48 = 0xFFFC#64) ∧ (g .GPR)[RAX]! = v &&& ptrMask) ∧
      (g .GPR)[T0]! = BitVec.setWidth 64 kd.code) :=
    fun f g hfg ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨⟨⟨hA f g (fun r hr _ => hfg r hr (by simp)) h1, h2⟩,
      (hfg RAX (by decide) (by simp)).trans h3⟩, (hfg T0 (by decide) (by simp)).trans h4⟩
  refine XTr.bind (by xap) (fun _ => by xap) (xf_tr_cmpArr hA3) ?_
  refine XTr.bind (xap_deoptIf _) (fun _ => by xap) (xtr_deoptIf (by decide) ?_) ?_
  · exact fun f g hg hz hs hp hc ho hm ⟨h1, h2⟩ =>
      ⟨hA3.stab f g hg hz hs hp hc ho hm h1, by rw [hz, hg]; exact h2⟩
  refine XTr.conseq (XTr.nocode (jexec_refine_buf ..)) (fun _ h => h) ?_
  rintro g ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hz⟩, hn⟩
  rw [show (128#8 ||| BitVec.ofNat 8 CC_NE).extractLsb' 0 4 = 5#4 by decide, ccHolds_ne] at hn
  refine ⟨h1, h3, h2, xf_kind_arr ?_⟩
  rw [← h4]; apply hz; revert hn; generalize g .ZF = c; bv_omega

/-- A frame `□ F` with an extra persistent part `F2`. -/
theorem vsm2_tr_frameP2 {ε : XJEnv} {I : Regs → Prop} {q : Nat} {s : JS} {α} {m : JM α} {R F F2 : IP}
    {P Q : Regs → Prop} (t : XTr ε I q s m iprop(R ∗ □ F) P Q) : XTr ε I q s m iprop(R ∗ □ (F ∗ F2)) P Q := by
  intro E Φ f hc hs hfit hlen hq hr hrip hP
  iintro #Hc ⟨HR, #HF, #HF2⟩ HK
  iapply (t E Φ f hc hs hfit hlen hq hr hrip hP) $$ Hc [HR]
  · isplitl [HR]; · iexact HR
    iexact HF
  isplit
  · icases HK with ⟨HD, -⟩
    iintro %h %g %hg ⟨HR, -⟩
    iapply HD $$ %h %g %hg [HR]
    isplitl [HR]; · iexact HR
    imodintro; isplitl []; · iexact HF
    iexact HF2
  · icases HK with ⟨-, HK⟩
    iintro %g %hg ⟨HR, -⟩
    iapply HK $$ %g %hg [HR]
    isplitl [HR]; · iexact HR
    imodintro; isplitl []; · iexact HF
    iexact HF2

/-- Refining stack entry `k` (and its local) to `AT_ARRAY`, for an array value. -/
theorem xo_ty_refineArr {s s2 : JS} {i : JIn} {ls st : List (BitVec 64)} {k : Int}
    (hs : xbTys s2 = xbTys s) (hk : k.toNat < st.length) :
    xtyOk s ls st ∗ xarrV st[k.toNat] ⊢ xtyOk (jexec (refine k AT_ARRAY) i s2).2 ls st := by
  simp only [xbTys, Prod.mk.injEq] at hs
  obtain ⟨e1, e2, e3, -⟩ := hs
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

/-- A valid value of the stack, pending or not. -/
theorem vsm2_resP_val {ε : XJEnv} {Φ : Byte → IP} {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat}
    {f : Regs} {ls st : List (BitVec 64)} {k : Nat} (hk : k < st.length) :
    xjResP ε Φ pk pa pb f ls st ⊢ □ valOk st[k] ∗ xjResP ε Φ pk pa pb f ls st := by
  unfold xjResP
  iintro ⟨%hp, HR, #HPV⟩
  by_cases h : k < pb
  · have e : (st.take pb)[k]'(by simp; omega) = st[k] := List.getElem_take ..
    ihave ⟨#V, HR⟩ := xb_res_val (st := st.take pb) (k := k) (by simp; omega) $$ HR
    rw [e]
    isplitl []; · iexact V
    isplitl []; · ipureintro; exact hp
    iframe HR; iexact HPV
  · isplitl []
    · imodintro; iapply HPV; ipureintro; exact ⟨(by omega : pb ≤ k), List.getElem?_eq_getElem hk⟩
    isplitl []; · ipureintro; exact hp
    iframe HR; iexact HPV

/-- **Two-phase array code with a stored result** (pending operands): `m1` (with a persistent fact
`F`) ends where a resource `Rx b` can be split off the residue; `m2` runs on `Rx b`; the result in
`r` is stored to entry `k` with type `t`. -/
theorem vsm2_wp_arr2 {α β} {B : Type} {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)}
    {q : Nat} {s : JS} {m1 : JM α} {m2 : JM β} {F : IP} {Rx : B → IP} {P Q1 : Regs → Prop}
    {Q2 : B → Regs → Prop} {r : Nat} {k : Int} {t : Nat}
    (hm1 : 8 * ε.N ≤ 0x800000 → XTr ε (xbI s ls st) q s m1 iprop(xjRes ε Φ ls (st.take s.pb) ∗ □ F) P Q1)
    (ha1 : XAp m1)
    (hopen : ∀ g, Q1 g → iprop(xjRes ε Φ ls (st.take s.pb) ∗ □ F) ⊢ ∃ b, Rx b)
    (hclose : ∀ b, Rx b ⊢ xjRes ε Φ ls (st.take s.pb))
    (hm2 : ∀ b, 8 * ε.N ≤ 0x800000 → XTr ε (xbI s ls st) q (jexec m1 ε.i s).2 m2 (Rx b) Q1 (Q2 b))
    (ha2 : XAp m2) (htk2 : XTk m2) (hpe1 : xbPend (jexec m1 ε.i s).2 = xbPend s)
    (hv : ∀ b g, Q2 b g → Rx b ⊢ □ valOk (g .GPR)[r]! ∗ Rx b)
    (hty : ∀ g, Q1 g → xtyOk s ls st ∗ □ F ⊢ xtyOk (jexec m1 ε.i s).2 ls st)
    (hT : ∀ b g, Q2 b g → xtyOk s ls st ∗ □ F ⊢ xtyV t (g .GPR)[r]!)
    (hP : P f) (hrr : r = RAX ∨ r = RDX ∨ r = T0) (hk0 : 0 ≤ k) (hk : k.toNat < st.length)
    (hpk : k.toNat < s.pkind.length) (hnv : s.virt = false → st.length ≤ s.pb)
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s)
    (hc : XCF ε.i q s (jexec (m1 >>= fun _ => m2 >>= fun _ => storeStack r k t) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (m1 >>= fun _ => m2 >>= fun _ => storeStack r k t) ε.i s).2 (k.toNat + 1) -∗
      xjKDP ε Φ q (jexec (m1 >>= fun _ => m2 >>= fun _ => storeStack r k t) ε.i s).2 s ls st -∗
      xtyOk s ls st -∗ □ F -∗ xjResP ε Φ s.pkind s.parg s.pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  obtain ⟨c1, c23⟩ := XCF.bind ha1 (fun _ => XAp.bind ha2 fun _ => xap_storeStack _ _ _) hc
  obtain ⟨c2, c3⟩ := XCF.bind ha2 (fun _ => xap_storeStack _ _ _) c23
  rw [jexec_bind, jexec_bind]
  have x1 := ha1 ε.i s
  generalize hs1 : (jexec m1 ε.i s).2 = s1 at c1 c2 c3 x1 hty hm2 hpe1 ⊢
  have x2 := ha2 ε.i s1
  have k2 := htk2 ε.i s1
  have p2 := htk2.pend ε.i s1
  have x3 := xap_storeStack r k t ε.i (jexec m2 ε.i s1).2
  generalize hs2 : (jexec m2 ε.i s1).2 = s2 at c2 c3 x2 x3 k2 p2 ⊢
  have hpe := p2.trans hpe1
  simp only [xbPend, Prod.mk.injEq] at hpe
  obtain ⟨e1, e2, e3, e4⟩ := hpe
  have hs1B : XStB s1 := x1.stB hs.stB
  have hs2B : XStB s2 := x2.stB hs1B
  iintro #Hx HKF HKD #Hty #HF HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  ihave ⟨%hpend, HR, #HPV⟩ := xb_resP $$ HR
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  have T := hm1 hN ε.msk Φ f (by rw [hs1]; exact c1) hs.stB hfit hlen hq (XRk.of_pend hr hpend) hrip hP
  rw [hs1] at T
  iapply T $$ Hc [HR]
  · isplitl [HR]; · iexact HR
    iexact HF
  isplit
  · iintro %h %g %hg ⟨HR, -⟩
    iapply (xb_kdp rfl (x2.trans x3)) $$ HKD HPV %h %g %hg HR
  iintro %g1 %⟨hr1, hrip1, hq1⟩ HR
  ihave ⟨%b, HX⟩ := hopen g1 hq1 $$ HR
  have T2 := hm2 b hN ε.msk Φ g1 (by rw [hs2]; exact c2) hs1B hfit hlen hq hr1 hrip1 hq1
  rw [hs2] at T2
  iapply T2 $$ Hc HX
  isplit
  · iintro %h %g %hg HX
    ihave HR := hclose b $$ HX
    iapply (xb_kdp rfl x3) $$ HKD HPV %h %g %hg HR
  iintro %g2 %⟨hr2, hrip2, hq2⟩ HX
  ihave ⟨#Hv, HX⟩ := hv b g2 hq2 $$ HX
  ihave HR := hclose b $$ HX
  iapply (xwp_storeStackP (s := s2) (r := r) (k := k) (t := t) hrr hk0 hk (by rw [e1]; exact hpk) hls hN
    (by rw [e4, e3]; exact hnv) c3 hs2B hfit hr2.pend_regs hrip2) $$ Hc Hv [HR]
  · unfold xjResP; rw [e1, e2, e3]
    isplitl []; · ipureintro; exact hr2.2.1.2
    iframe; iexact HPV
  iintro %g' %⟨hrg', hripg'⟩ HR
  obtain ⟨t1, t2, t3⟩ := jexec_storeStack_tys r k t ε.i s2
  ihave #Ht := hT b g2 hq2 $$ [Hty HF]
  · isplitl []; · iexact Hty
    iexact HF
  ihave #Hty1 := hty g1 hq1 $$ [Hty HF]
  · isplitl []; · iexact Hty
    iexact HF
  ihave #Hty2 := xb_ty_W (XTyW.of_tys k2) $$ Hty1
  ihave Hty3 := xo_ty_store (s' := (jexec (storeStack r k t) ε.i s2).2) (k := k.toNat)
    (t := t) (v := (g2 .GPR)[r]!) (Nat.le_of_lt hk) t1 t2 t3 $$ [Hty2 Ht]
  · isplitl []; · iexact Hty2
    iexact Ht
  unfold xjKFP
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

theorem xpk_guardArray (r : Nat) (k : Int) : XPk (guardArray r k) := fun i s => by
  by_cases h : s.stype.getD k.toNat 0 = AT_ARRAY
  · rw [xo_ga_eqA h]
    have tk : XTk (SHIFTI SH_SHL 1 r 16 >>= fun _ => SHIFTI SH_SHR 1 r 16) := by xtk
    exact tk.pend i s
  · rw [xo_ga_eqN h, xpk_refine k AT_ARRAY i _]
    have tk : XTk (xoGaPre r) := by unfold xoGaPre LOAD32; xtk
    exact tk.pend i s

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

theorem xo_ptr_ldLen {ε : XJEnv} {I : Regs → Prop} {s : JS} {Φ0 : Byte → IP} {ls st : List (BitVec 64)}
    {A : Regs → Prop} {v : BitVec 64} {kd : Kind} (hA : XFr [RAX] A) :
    XPTr ε I s (LOAD32 RAX RAX AR_LEN)
      iprop(xjRes ε Φ0 ls st ∗ □ (⌜v >>> 48 = 0xFFFC#64⌝ -∗ objAt (v &&& ptrMask) kd))
      (fun g => A g ∧ (g .GPR)[RAX]! = v &&& ptrMask ∧ v >>> 48 = 0xFFFC#64 ∧ kd = .arr) A := by
  refine ⟨[0x8b, 0x40, 0x04], by simp (config := { decide := true }) [LOAD32, jexec_emit, emitB, memB,
    modOf, rexOf, RAX, AR_LEN], by simp, fun E Φ f n hj hfit hr hrip hP => ?_⟩
  have hcfg := hr.1.1
  obtain ⟨hA0, h7, hv, hkd⟩ := hP
  replace h7 : (f .GPR)[0]! = v &&& ptrMask := h7
  subst hkd
  iintro #Hc ⟨HR, #HO⟩ HK
  ihave #Ho := HO $$ %hv
  ihave ⟨HW, Hcl⟩ := xf_res_rt $$ HR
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
    (jexec (genGetLength pc d) i s).2 = (jexec ((loadStack RAX (d - 1) >>= fun _ => guardArray RAX (d - 1)) >>=
      fun _ => (LOAD32 RAX RAX AR_LEN >>= fun _ => boxInt RAX) >>= fun _ => storeStack RAX (d - 1) AT_INT) i s).2 := by
  have hrd : ∀ s, jexec (read : JM JIn) i s = (i, s) := fun _ => rfl
  simp only [genGetLength, jexec_bind, hrd]
  rw [if_neg (by simpa using h)]
  simp only [jexec_bind]

set_option maxHeartbeats 4000000 in
theorem xo_GL_arr {ε : XJEnv} {Φ : Byte → IP} {f : Regs}
    {ls st : List (BitVec 64)} {pc q : Nat} {s : JS} {a : BitVec 64} (hst : strategy ε.i pc = S_ARRAY)
    (hfb : fbAt ε.i pc ≠ 0) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hq : q < 2 ^ 31)
    (hs : XStW s) (hV : XVOk ε.i s (st.length + 1))
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.GET_LENGTH ((st ++ [a]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKDP ε Φ q (jexec (genInsn pc Sep.Op.GET_LENGTH ((st ++ [a]).length : Int)) ε.i s).2 s ls (st ++ [a]) -∗
      xjKFP ε Φ (jexec (genInsn pc Sep.Op.GET_LENGTH ((st ++ [a]).length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls (st ++ [a]) -∗ xjResP ε Φ s.pkind s.parg s.pb f ls (st ++ [a]) -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  rw [xo_ex_GL hfb, xo_ex_GL_arr hst] at hc ⊢
  have e1 : (((st ++ [a]).length : Nat) : Int) - 1 = ((st.length : Nat) : Int) := by simp
  rw [e1] at hc ⊢
  rw [show st.length + 1 = ((st.length : Nat) : Int).toNat + 1 by simp]
  have hga : (st ++ [a])[st.length]? = some a := by simp
  have hsa : (st ++ [a])[((st.length : Nat) : Int).toNat]'(by simp) = a := by simp
  have hnv : s.virt = false → (st ++ [a]).length ≤ s.pb := fun h => by simpa using hV.nv h
  have hpk : ((st.length : Nat) : Int).toNat < s.pkind.length := by have := hV.pk; simp; omega
  iintro #Hx HKD HKF #Hty HR HVC
  ihave ⟨#Va, HR⟩ := vsm2_resP_val (k := st.length) (by simp) $$ HR
  rw [show (st ++ [a])[st.length]'(by simp) = a by simp]
  ihave ⟨%kd, #HF, %hk⟩ := xo_arr_kd (k := st.length) hga $$ [Hty Va]
  · isplitl []; · iexact Hty
    iexact Va
  have tl : XTk (loadStack RAX ((st.length : Nat) : Int)) := xtk_loadStack _ _
  have hk' : (jexec (loadStack RAX ((st.length : Nat) : Int)) ε.i s).2.stype.getD
      ((st.length : Nat) : Int).toNat 0 = AT_ARRAY → a >>> 48 = 0xFFFC#64 ∧ kd = .arr := by
    rw [xo_tk_st tl]; simpa using hk
  have T : ∀ {rs}, XFr rs (fun _ => True) := fun _ _ _ h => h
  have hsa' : ∀ g : Regs, (g .GPR)[RAX]! = (st ++ [a])[((st.length : Nat) : Int).toNat]'(by simp) →
      (g .GPR)[RAX]! = a := fun g h => h.trans hsa
  let F : IP := iprop(⌜a >>> 48 = 0xFFFC#64⌝ -∗ objAt (a &&& ptrMask) kd)
  let R0 : IP := xjRes ε Φ ls ((st ++ [a]).take s.pb)
  let m1 : JM Unit := loadStack RAX ((st.length : Nat) : Int) >>= fun _ => guardArray RAX ((st.length : Nat) : Int)
  let m2 : JM Unit := LOAD32 RAX RAX AR_LEN >>= fun _ => boxInt RAX
  let Q1 : Regs → Prop := fun g => True ∧ (g .GPR)[RAX]! = a &&& ptrMask ∧ a >>> 48 = 0xFFFC#64 ∧ kd = .arr
  have ha1 : XAp m1 := XAp.bind (xap_loadStack _ _) (fun _ => by unfold guardArray LOAD32; xap)
  have ha2 : XAp m2 := XAp.bind (by unfold LOAD32; xap) (fun _ => by unfold boxInt; xap)
  have htk2 : XTk m2 := by simp only [m2]; unfold LOAD32; xtk
  have hm1 : 8 * ε.N ≤ 0x800000 → XTr ε (xbI s ls (st ++ [a])) q s m1 iprop(R0 ∗ □ F)
      (fun _ => True) Q1 := fun hN =>
    XTr.bind (xap_loadStack _ _) (fun _ => by unfold guardArray LOAD32; xap)
      (xf_tr_frameP (F := F) (xtr_loadStackP (s1 := s) rfl (rd := RAX) (by simp) T hnv hls (by omega) (by simp) hN))
      (XTr.conseq (xo_tr_guardArr (v := a) (kd := kd) (A := fun _ => True) xf_res_rt T)
        (fun g hg => ⟨trivial, hsa' g hg.2, hk'⟩) (fun g hg => hg))
  have hm2 : ∀ _b : Unit, 8 * ε.N ≤ 0x800000 → XTr ε (xbI s ls (st ++ [a])) q (jexec m1 ε.i s).2 m2
      iprop(R0 ∗ □ F) Q1 (fun g => True ∧ IsNum (g .GPR)[RAX]!) := fun _ _ =>
    XTr.bind (by unfold LOAD32; xap) (fun _ => by unfold boxInt; xap)
      (XPTr.tr (xo_ptr_ldLen (A := fun _ => True) T))
      (xtr_boxInt (A := fun _ => True) T)
  have hpe1 : xbPend (jexec m1 ε.i s).2 = xbPend s :=
    XPk.bind (XPk.of_tk tl) (fun _ => xpk_guardArray _ _) ε.i s
  have hty : ∀ g, Q1 g → xtyOk s ls (st ++ [a]) ∗ □ F ⊢ xtyOk (jexec m1 ε.i s).2 ls (st ++ [a]) := by
    intro g hq1
    obtain ⟨-, -, hp, hkd⟩ := hq1
    subst hkd
    simp only [m1, jexec_bind]
    iintro ⟨#Hty, #HF⟩
    ihave #Ho := HF $$ %hp
    iapply (xo_ty_guardArr (tl ε.i s) (by simp)) $$ [Hty Ho]
    isplitl []; · iexact Hty
    rw [hsa]; unfold xarrV
    isplitl []; · ipureintro; exact hp
    iexact Ho
  have W := vsm2_wp_arr2 (B := Unit) (F := F) (Rx := fun _ => iprop(R0 ∗ □ F)) (P := fun _ => True)
    (Q1 := Q1) (Q2 := fun _ g => True ∧ IsNum (g .GPR)[RAX]!) (r := RAX) (t := AT_INT)
    hm1 ha1 (fun g _ => by iintro H; iexists (); iexact H) (fun _ => by iintro ⟨H, -⟩; iexact H)
    hm2 ha2 htk2 hpe1
    (fun _ g hq => by
      iintro HX
      ihave #V := xb_valOk_num hq.2
      isplitl []; · imodintro; iexact V
      iexact HX)
    hty
    (fun _ _ _ => by
      iintro -; unfold xtyV; rw [if_neg (by decide)]; isplitr
      · iempintro
      ipureintro; intro h; cases h)
    trivial (Or.inl rfl) (by omega) (by simp) hpk hnv hq hr hrip hls hs hc
  iapply W $$ Hx HKF HKD Hty HF HR HVC

omit HG in
theorem vsm2_storeStack_pb_nv (r : Nat) (k : Int) (t : Nat) (i : JIn) (s : JS) (h : s.virt = false) :
    (jexec (storeStack r k t) i s).2.pb = s.pb := by
  simp [storeStack, stackOff, jexec_bind, h, STORE, jexec_emit]

omit HG in
theorem vsm2_GL_gen_pb {pc : Nat} {d : Int} {i : JIn} {s : JS} (hfb : fbAt i pc ≠ 0)
    (hst : strategy i pc ≠ S_ARRAY) (hv : s.virt = false) :
    (jexec (genInsn pc Sep.Op.GET_LENGTH d) i s).2.pb = s.pb := by
  rw [xo_ex_GL hfb, xo_ex_GL_gen hst]
  simp only [jexec_bind]
  rw [vsm2_storeStack_pb_nv _ _ _ _ _ (by
      rw [(xtk_callHelper _).virt, (xtk_loadStack _ _).virt, hv]),
    (xtk_callHelper _).pb, (xtk_loadStack _ _).pb]
end

section
variable [G : EngineGS] [HG : HeapGS] [SafeJIT.Holds rt_get_length_spec.Stmt]
set_option maxRecDepth 100000
spec_holds xwp_GET_LENGTH := by
  by_cases hst : strategy ε.i pc = S_ARRAY
  · exact xo_GL_arr hst hfb hr hrip hls hms hq hs hV hc
  · have hv : s.virt = false := by
      cases h : s.virt
      · rfl
      · exact absurd (hvs h) hst
    have hpb : (st ++ [a]).length ≤ s.pb := by simpa using hV.nv hv
    have T := xo_GL_gen (Φ := Φ) hst hfb hr hrip hls hq hs hv hpb hc
    have hpb' := vsm2_GL_gen_pb (d := ((st ++ [a]).length : Int)) hfb hst hv
    iintro #Hx HKD HKF Hty HR HVC
    ihave HKF := xb_kfp_kf (by rw [hpb']; simp at hpb; omega) $$ HKF
    ihave HKD := xb_kdp_kd hpb $$ HKD
    ihave HR := xb_resP_res hpb $$ HR
    iapply T $$ Hx HKD HKF Hty HR HVC
end
end SafeJIT.X86.Jit
