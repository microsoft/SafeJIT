import SafeJIT.X86.Jit.XOpMem
import SafeJIT.X86.Jit.XBinIns

set_option linter.unusedSectionVars false

/-! # x86 JIT: plain emitters without a deopt stub (VSMOD2)

Composition and use of `XPTr` (plain emitters, independent of the deopt stub `q`), for the
instructions whose specifications take no `xjKD` and no bound on `q`. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem vsm2_LIB_RSI (v : Int) (i : JIn) (s : JS) :
    (0 ≤ v ∧ v ≤ 0xffffffff ∧ (jexec (LI RSI v) i s).2 = { s with buf := s.buf ++ [0xbe,
      (BitVec.ofInt 32 v).extractLsb' 0 8, (BitVec.ofInt 32 v).extractLsb' 8 8,
      (BitVec.ofInt 32 v).extractLsb' 16 8, (BitVec.ofInt 32 v).extractLsb' 24 8] }) ∨
    (-2 ^ 31 ≤ v ∧ v < 0 ∧ (jexec (LI RSI v) i s).2 = { s with buf := s.buf ++ [0x48, 0xc7, 0xc6,
      (BitVec.ofInt 32 v).extractLsb' 0 8, (BitVec.ofInt 32 v).extractLsb' 8 8,
      (BitVec.ofInt 32 v).extractLsb' 16 8, (BitVec.ofInt 32 v).extractLsb' 24 8] }) ∨
    (¬ (-2 ^ 31 ≤ v ∧ v ≤ 0xffffffff) ∧ (jexec (LI RSI v) i s).2 = { s with buf := s.buf ++ [0x48, 0xbe,
      (BitVec.ofInt 64 v).extractLsb' 0 8, (BitVec.ofInt 64 v).extractLsb' 8 8,
      (BitVec.ofInt 64 v).extractLsb' 16 8, (BitVec.ofInt 64 v).extractLsb' 24 8,
      (BitVec.ofInt 64 v).extractLsb' 32 8, (BitVec.ofInt 64 v).extractLsb' 40 8,
      (BitVec.ofInt 64 v).extractLsb' 48 8, (BitVec.ofInt 64 v).extractLsb' 56 8] }) := by
  by_cases h1 : 0 ≤ v ∧ v ≤ 0xffffffff
  · left; refine ⟨h1.1, h1.2, ?_⟩
    simp [LI, h1, RSI, jexec_bind, le32]
  by_cases h2 : -2 ^ 31 ≤ v ∧ v < 2 ^ 31
  · right; left; refine ⟨h2.1, by omega, ?_⟩
    simp only [LI]; rw [if_neg h1, if_pos (by omega)]
    simp [RSI, jexec_bind, jexec_emit, emitB, rexOf, le32]
  · right; right; refine ⟨by omega, ?_⟩
    simp only [LI]; rw [if_neg h1, if_neg (by omega)]
    simp [RSI, jexec_bind, put64, le32]
    and_intros <;> bv_decide

section
variable [G : EngineGS]

theorem vsm2_ptr_bind {ε : XJEnv} {I : Regs → Prop} {s : JS} {α β} {m : JM α} {k : α → JM β} {R : IP}
    {P Q Q' : Regs → Prop} (h1 : XPTr ε I s m R P Q)
    (h2 : XPTr ε I (jexec m ε.i s).2 (k (jexec m ε.i s).1) R Q Q') : XPTr ε I s (m >>= k) R P Q' := by
  obtain ⟨b1, e1, n1, t1⟩ := h1
  obtain ⟨b2, e2, -, t2⟩ := h2
  refine ⟨b1 ++ b2, by rw [jexec_bind, e2, e1]; simp, by simp [n1], fun E Φ f n hj hfit hr hrip hP => ?_⟩
  iintro #Hc HR HK
  iapply (t1 E Φ f n hj.left hfit hr hrip hP) $$ Hc HR
  iintro %g %⟨hg, hripg, hQ⟩ HR
  iapply (t2 E Φ g (n + b1.length) hj.right hfit hg hripg hQ) $$ Hc HR
  iintro %g' %⟨hg', hripg', hQ'⟩ HR
  iapply HK $$ %g' %⟨hg', by rw [hripg']; simp [Nat.add_assoc], hQ'⟩ HR

theorem vsm2_ptr_conseq {ε : XJEnv} {I : Regs → Prop} {s : JS} {α} {m : JM α} {R : IP}
    {P P' Q Q' : Regs → Prop} (h : XPTr ε I s m R P' Q') (hp : ∀ f, P f → P' f) (hq : ∀ f, Q' f → Q f) :
    XPTr ε I s m R P Q := by
  obtain ⟨b, e, n, t⟩ := h
  refine ⟨b, e, n, fun E Φ f k hj hfit hr hrip hP => ?_⟩
  iintro #Hc HR HK
  iapply (t E Φ f k hj hfit hr hrip (hp f hP)) $$ Hc HR
  iintro %g %⟨hg, hripg, hQ⟩
  iapply HK; ipureintro; exact ⟨hg, hripg, hq g hQ⟩

/-- Run a plain emitter (no bound on the deopt stub is needed). -/
theorem vsm2_ptr_run {ε : XJEnv} {I : Regs → Prop} {q : Nat} {s : JS} {α} {m : JM α} {R : IP}
    {P Q : Regs → Prop} {E : CoPset} {Φ : Byte → IP} {f : Regs} (h : XPTr ε I s m R P Q)
    (hc : XCF ε.i q s (jexec m ε.i s).2) (hs : XStB s) (hfit : x86JitFits ε.B (compile ε.i).buf.length)
    (hr : XRk ε I f) (hrip : f .RIP = jpc ε.B s.buf.length) (hP : P f) :
    ⊢ codeAt ε.B (compile ε.i).buf -∗ R -∗
      (∀ g, ⌜XRk ε I g ∧ g .RIP = jpc ε.B (jexec m ε.i s).2.buf.length ∧ Q g⌝ -∗ R -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨bs, he, hne, hst⟩ := h
  have hj := hc.seg (by rw [he]) (by rw [he]) (by rw [he]) hs hne
  rw [he]; simp only [List.length_append]
  exact hst E Φ f _ hj hfit hr hrip hP

theorem vsm2_ptr_LI_RSI {ε : XJEnv} {I : Regs → Prop} {s : JS} {R : IP} {A : Regs → Prop} {v : Int}
    (hv : -2 ^ 63 ≤ v ∧ v < 2 ^ 64) (hI : XFr [RSI] I) (hA : XFr [RSI] A) :
    XPTr ε I s (LI RSI v) R A (fun g => A g ∧ (g .GPR)[RSI]! = BitVec.ofInt 64 v) := by
  rcases vsm2_LIB_RSI v ε.i s with ⟨h0, h1, he⟩ | ⟨h0, h1, he⟩ | ⟨h0, he⟩
  · refine ⟨_, he, by simp, fun E Φ f n hj hfit hr hrip hAf => ?_⟩
    have hcfg := hr.1.1
    iintro #Hc HR HK
    xjstep Hc hj
    obtain ⟨hr', F⟩ := xb_finI hr hcfg hgpr (by xjfr) hI (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
    simp only [hgpr]; xjget
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    omega
  · refine ⟨_, he, by simp, fun E Φ f n hj hfit hr hrip hAf => ?_⟩
    have hcfg := hr.1.1
    iintro #Hc HR HK
    xjstep Hc hj
    obtain ⟨hr', F⟩ := xb_finI hr hcfg hgpr (by xjfr) hI (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
    simp only [hgpr]; xjget
    apply BitVec.eq_of_toInt_eq
    simp [BitVec.toInt_signExtend, BitVec.toInt_ofInt, Int.bmod_def]
    repeat' split
    all_goals omega
  · refine ⟨_, he, by simp, fun E Φ f n hj hfit hr hrip hAf => ?_⟩
    have hcfg := hr.1.1
    iintro #Hc HR HK
    generalize BitVec.ofInt 64 v = w at hj ⊢
    iapply (wp_step (Post := fun g => Cfg g ∧ g .RIP = jpc ε.B n + 10 ∧ g .GPR = (f .GPR).set! 6 w) ?hS) $$ Hc
    case hS =>
      intro μ os hcode
      refine stepS_cycle (not_atSyscall_of hrip (xj_ld0 hcode hfit hj 1 (w := 0x48#8) (by simp) ((xj_leBytes1 _).trans rfl))
        (by decide)) (fun orc => cycle_mov_r64_imm f _ orc hcfg hrip (xj_textPC hfit hj) 0x48#8 (by decide)
          0xbe#8 (by decide) w) ?_
      rintro f' evs ⟨hc', hrip', hg', -, -, -, -, -, -, rfl⟩
      refine ⟨μ, ?_, rfl, hc', hrip', hg'⟩
      refine serves_cons_ifetch (xj_ld0 hcode hfit hj 1 (by simp) (xj_leBytes1 _))
        (xj_ex0 hcode hfit hj 1 (by simp)) ?_
      refine serves_cons_ifetch (xj_ldk hcode hfit hj 1 1 (by simp) (xj_leBytes1 _))
        (xj_exk hcode hfit hj 1 1 (by simp)) ?_
      refine serves_cons_ifetch (xj_ldk hcode hfit hj 2 8 (by simp) (xo_leBytes8 _ _ rfl rfl rfl rfl rfl rfl rfl rfl))
        (xj_exk hcode hfit hj 2 8 (by simp)) ?_
      exact serves_nil_self _
    iintro !> %g %⟨hcfg', hrip', hgpr⟩
    obtain ⟨hr', F⟩ := xb_finI hr hcfg' hgpr (by xjfr) hI (by decide)
    iapply HK $$ %g %⟨hr', by rw [hrip', xj_jpc_10]; rfl, hA _ _ F hAf, ?_⟩ HR
    simp only [hgpr]; xjget


end

section
variable [G : EngineGS] [HG : HeapGS]

/-- `loadStack` of a slot in memory, as a plain emitter. -/
theorem vsm2_ptr_loadStackM {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {s : JS}
    {I A : Regs → Prop} {rd : Nat} {k : Int}
    (hrd : rd = RAX ∨ rd = RCX ∨ rd = RDX ∨ rd = RSI ∨ rd = RDI ∨ rd = T0 ∨ rd = T1)
    (hIr : (∀ x ∈ [rd], x ∈ xScr) ∨ XFr [rd] I) (hA : XFr [rd] A) (hm : k < s.pb ∨ s.virt = false)
    (hls : ls.length = ε.i.fc.nlocals) (hk0 : 0 ≤ k) (hk : k.toNat < st.length) (hN : 8 * ε.N ≤ 0x800000) :
    XPTr ε I s (loadStack rd k) (xjRes ε Φ0 ls st) A (fun g => A g ∧ (g .GPR)[rd]! = st[k.toNat]) := by
  have hrd' : rd < 16 ∧ rd ≠ 3 ∧ rd ≠ 4 ∧ rd ≠ 5 := by
    rcases hrd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have ex : (jexec (loadStack rd k) ε.i s).2 = (jexec (LOAD rd R_SLOTS ((ε.i.fc.nlocals + k) * 8)) ε.i s).2 := by
    simp only [loadStack, stackOff, jexec_bind, jexec_get, jexec_read, if_pos hm]; rfl
  refine ⟨ldB rd R_SLOTS ((ε.i.fc.nlocals + k) * 8), by rw [ex]; simp, by simp [ldB, emitB],
    fun E Φ f n hjs hfit hr hrip hAf => ?_⟩
  iintro #Hc HR HK
  ihave ⟨%lm, %hlm, Hv, Hcl⟩ := xb_res_vstk $$ HR
  have hi : ε.i.fc.nlocals + k.toNat < (lm ++ st).length := by have := hlm.1; simp; omega
  have hlN := hlm.2.2
  have hl1 := hlm.1
  have hj8 : ((ε.i.fc.nlocals : Int) + k) * 8 < 2 ^ 31 := by simp at hi; omega
  ihave ⟨Hp, -, Hvc⟩ := vstk_read (lm ++ st) (ε.i.fc.nlocals + k.toNat) hi $$ Hv
  have L := wp_jload (E := E) (Φ := Φ) (r := rd) (base := R_SLOTS) (dq := .own 1) (p := rwPerm)
    (w := (lm ++ st)[ε.i.fc.nlocals + k.toNat]) (by omega) (by decide) (by decide) (by omega)
    hj8 hjs hfit hr.1.1 hrip (xb_slot_addr (j := ε.i.fc.nlocals + k.toNat) hr (by omega)) rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  have hv' : (lm ++ st)[ε.i.fc.nlocals + k.toNat] = st[k.toNat] := by
    rw [List.getElem_append_right (by omega)]; congr 1; omega
  iapply HK $$ %f1 %⟨(xb_finI hr hcfg1 hg1 (fun x _ hn => vector_set!_getElem!_ne _ _ _ _ (fun h => hn (by simp [h]))) (xb_frI hr hIr)
      (by simp; omega)).1, hrip1, hA _ _ (xb_fr_set (by simp) hg1) hAf, by
    rw [hg1, vector_set!_getElem!_self _ _ _ hrd'.1, hv']⟩
  iapply Hcl; iapply Hvc; iexact Hp

end
end SafeJIT.X86.Jit
