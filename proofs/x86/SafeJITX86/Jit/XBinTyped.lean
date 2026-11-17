import SafeJITX86.Jit.XBinGen

/-! # x86 JIT: typed operator code (shared tools)

The bool guard, valid results (`int`/`double`/`bool` values) and the generic "typed prefix,
then store" theorem `xwp_tyStore`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xb_bool_of_xor {v : BitVec 64} (h : (v ^^^ V_FALSE).toNat < 2) : xbBool v := by
  have h' : (v ^^^ V_FALSE) < 2#64 := by rw [BitVec.lt_def]; simpa using h
  unfold xbBool V_TRUE V_FALSE at *
  bv_decide

theorem xb_cf_one {g : Regs} (h : ¬ ccHolds g ((128#8 ||| BitVec.ofNat 8 CC_AE).extractLsb' 0 4)) :
    g .CF = 1#1 := by
  rw [show (128#8 ||| BitVec.ofNat 8 CC_AE).extractLsb' 0 4 = 3#4 by decide, ccHolds_ae] at h
  revert h; generalize g .CF = c; bv_decide

section
variable [G : EngineGS]

theorem xap_guardBool (r : Nat) (k : Int) : XAp (guardBool r k) := by
  unfold guardBool
  refine XAp.bind (xap_stypeAt k) fun t => ?_
  split
  · exact XAp.pure _
  · xap


theorem xtr_boolcmp {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop}
    (hA : XFr [T0] A) :
    XTr ε q s (do MOV T0 RAX; ALU ALU_XOR 1 T0 R_FALSE; ALUI ALU_CMP 1 T0 2 : JM Unit) R A
      (fun g => A g ∧ (g .CF = 1#1 ↔ ((g .GPR)[RAX]! ^^^ V_FALSE).toNat < 2)) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  have h15 := hr.2.2.2.2.2.2.2
  simp only [R_FALSE, R15] at h15
  simp only [hcf, hgpr]; xjget
  rw [h15]
  rw [show ∀ b : Bool, (BitVec.ofBool b = 1#1 ↔ b = true) from by decide]
  simp [BitVec.usubOverflow]

/-- **The bool guard** on `rax`: no code if the compiler knows it's a bool. -/
theorem xtr_guardBool {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} {k : Int}
    (hA : XFr [T0] A) :
    XTr ε q s (guardBool RAX k) R
      (fun g => A g ∧ (s.stype.getD k.toNat 0 = AT_BOOL → xbBool (g .GPR)[RAX]!))
      (fun g => A g ∧ xbBool (g .GPR)[RAX]!) := by
  have hA' : XFr [T0] (fun g => A g ∧ (s.stype.getD k.toNat 0 = AT_BOOL → xbBool (g .GPR)[RAX]!)) :=
    XFr.and_reg (r := RAX) (p := fun v => s.stype.getD k.toNat 0 = AT_BOOL → xbBool v) hA
      (by decide) (by decide)
  by_cases h : s.stype.getD k.toNat 0 = AT_BOOL
  all_goals have h' := h; rw [List.getD_eq_getElem?_getD] at h'
  · exact XTr.of_eq (m' := (pure () : JM Unit)) (by simp [guardBool, stypeAt, jexec_bind, h'])
      (XTr.conseq (XTr.nocode (by simp)) (fun _ h => h) (fun _ hg => ⟨hg.1, hg.2 h⟩))
  refine XTr.of_eq (m' := (do MOV T0 RAX; ALU ALU_XOR 1 T0 R_FALSE; ALUI ALU_CMP 1 T0 2 : JM Unit) >>= fun _ =>
      deoptIf (some CC_AE) >>= fun _ => refine k AT_BOOL)
    (by simp [guardBool, stypeAt, jexec_bind, h']) ?_
  refine XTr.bind (by xap) (fun _ => by xap) (xtr_boolcmp (A := fun g => A g ∧ _) hA') ?_
  refine XTr.bind (xap_deoptIf _) (fun _ => by xap) (xtr_deoptIf (by decide) ?_) ?_
  · exact fun f g hg hz hs hp hc ho hm ⟨h1, h2⟩ =>
      ⟨hA'.stab f g hg hz hs hp hc ho hm h1, by rw [hc, hg]; exact h2⟩
  refine XTr.conseq (XTr.nocode (jexec_refine_buf ..)) (fun _ h => h) ?_
  rintro g ⟨⟨hAg, hc⟩, hn⟩
  exact ⟨hAg.1, xb_bool_of_xor (hc.1 (xb_cf_one hn))⟩

theorem xtym_guardBoolT {ls st : List (BitVec 64)} {k : Int} (hk : k.toNat < st.length) (hb : xbBool st[k.toNat]) :
    XTyM ls st (guardBool RAX k) :=
  xtym_guardBool RAX hk fun v hv => by
    rw [List.getElem?_eq_getElem hk] at hv; cases hv; exact hb

/-- Code on `rax` that only clobbers `rax` (and the flags). -/
theorem xtr_raxop {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} {m : JM Unit}
    (hm : m = TEST 0 RAX RAX ∨ m = NEG 0 RAX ∨ m = NOT 0 RAX ∨ m = ALUI ALU_ADD 0 RAX 1 ∨
      m = ALUI ALU_SUB 0 RAX 1)
    (hA : XFr [RAX] A) : XTr ε q s m R A A := by
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals
    xjplain
    obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr <;> rfl) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

theorem xtr_boxInt {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop}
    (hA : XFr [RAX] A) : XTr ε q s (boxInt RAX) R A (fun g => A g ∧ IsNum (g .GPR)[RAX]!) := by
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  have h14 := hr.2.2.2.2.2.2.1
  simp only [R_INTBOX, R14] at h14
  simp only [hgpr]; xjget
  rw [h14]; unfold IsNum INT_BOX; right; bv_decide

set_option maxHeartbeats 1000000 in
/-- `setBool c`: a boolean in `rax`. -/
theorem xtr_setBool {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} {c : Nat}
    (hc : c = CC_E ∨ c = CC_NE ∨ c = CC_L ∨ c = CC_GE ∨ c = CC_LE ∨ c = CC_G)
    (hA : XFr [RAX] A) : XTr ε q s (setBool c) R A (fun g => A g ∧ xbBool (g .GPR)[RAX]!) := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [CC_E, CC_NE, CC_L, CC_GE, CC_LE, CC_G]
  all_goals
  xjplain
  obtain ⟨hr', F⟩ := xb_fin (rs := [RAX]) hr hcfg hgpr (by xjfr) (by decide)
  iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
  have h15 := hr.2.2.2.2.2.2.2
  simp only [R_FALSE, R15] at h15
  simp only [hgpr]; xjget
  rw [h15]
  unfold xbBool V_TRUE V_FALSE
  generalize gprAt _ 0 = x
  split <;> bv_decide

theorem xtr_deoptT {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {c : Nat} (hc : c < 16) :
    XTr ε q s (deoptIf (some c)) R (fun _ => True) (fun _ => True) :=
  XTr.conseq (xtr_deoptIf hc (fun _ _ _ _ _ _ _ _ _ h => h)) (fun _ h => h) (fun _ _ => trivial)

section
variable [HG : HeapGS]

theorem xb_valOk_bool {v : BitVec 64} (h : xbBool v) : ⊢ valOk v := by
  unfold valOk; iright; ileft; ipureintro
  unfold IsSpecial ptrMask
  rcases h with rfl | rfl <;> decide

theorem xb_valOk_num {v : BitVec 64} (h : IsNum v) : ⊢ valOk v := by
  unfold valOk; ileft; ipureintro; exact h

theorem xb_ty_boolAt {s : JS} {ls st : List (BitVec 64)} {kb : Nat} :
    xtyOk s ls st ⊢ ⌜∀ v, st[kb]? = some v → s.stype.getD kb 0 = AT_BOOL → xbBool v⌝ := by
  cases h : st[kb]? with
  | none => iintro -; ipureintro; intro v hv; cases hv
  | some v =>
    iintro #Hty
    ihave %h2 := xb_ty_bool h $$ Hty
    ipureintro; intro v' hv'; cases hv'; exact h2

/-- **A typed operator's code**: a prefix `m` (loads, guards, arithmetic) leaving a valid result
in `r`, stored to entry `k` with type `t`. -/
theorem xwp_tyStore {α} {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {m : JM α} {P Q : Regs → Prop} {r : Nat} {k : Int} {t : Nat}
    (hm : 8 * ε.N ≤ 0x800000 → XTr ε q s m (xjRes ε Φ ls st) P Q) (ha : XAp m)
    (hty : ∀ g, Q g → xbAl ls st s → XTyW ls st s (jexec m ε.i s).2)
    (hv : ∀ g, Q g → ⊢ valOk (g .GPR)[r]!) (hb : ∀ g, Q g → t = AT_BOOL → xbBool (g .GPR)[r]!)
    (htA : t ≠ AT_ARRAY) {kb : Nat}
    (hP : (∀ v, st[kb]? = some v → s.stype.getD kb 0 = AT_BOOL → xbBool v) → P f)
    (hrr : r < 16) (hk0 : 0 ≤ k) (hk : k.toNat < st.length)
    (hq : q < 2 ^ 31) (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hs : XStW s)
    (hc : XCF ε.i q s (jexec (m >>= fun _ => storeStack r k t) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKF ε Φ (jexec (m >>= fun _ => storeStack r k t) ε.i s).2 (k.toNat + 1) -∗
      xjKD ε Φ q (jexec (m >>= fun _ => storeStack r k t) ε.i s).2 ls st -∗ xtyOk s ls st -∗
      xjRes ε Φ ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  obtain ⟨c1, c2⟩ := XCF.bind ha (fun _ => xap_storeStack _ _ _) hc
  rw [jexec_bind]
  have x2 := xap_storeStack r k t ε.i (jexec m ε.i s).2
  have x1 := ha ε.i s
  generalize hs1 : (jexec m ε.i s).2 = s1 at c1 c2 x1 x2 hty ⊢
  have hs1B : XStB s1 := x1.stB hs.stB
  iintro #Hx HKF HKD Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, hEe, hnj⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  ihave %hal := xb_ty_al $$ Hty
  ihave %hB := xb_ty_boolAt (kb := kb) $$ Hty
  have hPf : P f := hP hB
  have T := hm hN ε.msk Φ f (by rw [hs1]; exact c1) hs.stB hfit hlen hq hr hrip hPf
  rw [hs1] at T
  iapply T $$ Hc HR
  isplit
  · iapply (xb_kd rfl x2) $$ HKD
  iintro %g %⟨hrg, hripg, hQ⟩ HR
  ihave #Hv := hv g hQ
  iapply (xwp_storeStack (r := r) (k := k) (t := t) hrr hk0 hk hls hN c2 hs1B hfit hrg hripg) $$ Hc Hv HR
  iintro %g' %⟨hrg', hripg'⟩ HR
  have hst' : (jexec (storeStack r k t) ε.i s1).2 = { s1 with
      buf := (jexec (storeStack r k t) ε.i s1).2.buf,
      stype := s1.stype.set k.toNat t, ssrc := s1.ssrc.set k.toNat (-1) } := by
    simp [storeStack, stackOff, jexec_bind]
  ihave Hty := xb_ty_W (hty g hQ hal) $$ Hty
  ihave Hty := xb_ty_store (s' := (jexec (storeStack r k t) ε.i s1).2) (k := k.toNat)
    (t := t) (v := (g .GPR)[r]!) hk htA (hb g hQ)
    (by rw [hst']) (by rw [hst']) (by rw [hst']) $$ Hty
  unfold xjKF
  iapply HKF $$ %g' %ls %_ %⟨hrg', hripg', hls, by simp; omega⟩ Hty HR
  iexact HVC

end
end

end SafeJIT.X86.Jit
