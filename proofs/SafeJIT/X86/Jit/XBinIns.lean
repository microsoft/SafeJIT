import SafeJIT.X86.Jit.XBinSeq
import SafeJIT.X86.Jit.OpDup

/-! # x86 JIT: instruction groups of the binop/unop code

`XTr` rules for the pieces of `genBinop`/`genUnop`: stack loads, guards, the integer/double
operations, boxing. Each takes a frame predicate `A` (`XFr rs A`: only depending on the general
registers outside the clobbered `rs`). -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem XFr.stab {rs : List Nat} {A : Regs → Prop} (h : XFr rs A) : XStab A :=
  fun f g hg _ _ _ _ _ _ hA => h f g (fun r _ _ => by rw [hg]) hA

theorem xb_fr_set {f g : Regs} {rs : List Nat} {r : Nat} {w : BitVec 64} (hm : r ∈ rs)
    (hg : g .GPR = (f .GPR).set! r w) : ∀ x, x < 16 → x ∉ rs → (g .GPR)[x]! = (f .GPR)[x]! :=
  fun x _ hx => by rw [hg]; exact vector_set!_getElem!_ne _ _ _ _ (fun h => hx (h ▸ hm))

theorem xb_fr_same {f g : Regs} {rs : List Nat} (hg : g .GPR = f .GPR) :
    ∀ x, x < 16 → x ∉ rs → (g .GPR)[x]! = (f .GPR)[x]! := fun x _ _ => by rw [hg]

theorem xb_fr_trans {f g h : Regs} {rs : List Nat}
    (h1 : ∀ x, x < 16 → x ∉ rs → (g .GPR)[x]! = (f .GPR)[x]!)
    (h2 : ∀ x, x < 16 → x ∉ rs → (h .GPR)[x]! = (g .GPR)[x]!) :
    ∀ x, x < 16 → x ∉ rs → (h .GPR)[x]! = (f .GPR)[x]! := fun x a b => (h2 x a b).trans (h1 x a b)

variable [G : EngineGS]

theorem xb_fr_refl (f : Regs) (rs : List Nat) : ∀ x, x < 16 → x ∉ rs → (f .GPR)[x]! = (f .GPR)[x]! :=
  fun _ _ _ => rfl

theorem xb_regs_frI {ε : XJEnv} {I : Regs → Prop} {f0 f : Regs} {rs : List Nat} (hr : XRk ε I f0)
    (hc : Cfg f) (F : ∀ x, x < 16 → x ∉ rs → (f .GPR)[x]! = (f0 .GPR)[x]!) (hI : XFr rs I)
    (hrs : 3 ∉ rs ∧ 4 ∉ rs ∧ 5 ∉ rs) : XRk ε I f := by
  obtain ⟨⟨-, h1, h2, h3⟩, hI0, hF⟩ := hr
  obtain ⟨n3, n4, n5⟩ := hrs
  refine ⟨⟨hc, ?_, ?_, ?_⟩, hI f0 f F hI0, hF⟩
  · rw [show RSP = 4 from rfl, F 4 (by omega) n4]; exact h1
  · rw [show R_SLOTS = 3 from rfl, F 3 (by omega) n3]; exact h2
  · rw [show R_FRAME = 5 from rfl, F 5 (by omega) n5]; exact h3

theorem xb_scr35 {rs : List Nat} (hrs : ∀ x ∈ rs, x ∈ xScr) : 3 ∉ rs ∧ 4 ∉ rs ∧ 5 ∉ rs :=
  ⟨fun h => absurd (hrs 3 h) (by decide), fun h => absurd (hrs 4 h) (by decide),
    fun h => absurd (hrs 5 h) (by decide)⟩

theorem xb_regs_fr {ε : XJEnv} {I : Regs → Prop} {f0 f : Regs} {rs : List Nat} (hr : XRk ε I f0)
    (hc : Cfg f) (F : ∀ x, x < 16 → x ∉ rs → (f .GPR)[x]! = (f0 .GPR)[x]!)
    (hrs : ∀ x ∈ rs, x ∈ xScr) : XRk ε I f :=
  xb_regs_frI hr hc F (hr.2.2.mono hrs) (xb_scr35 hrs)

/-- The registers `rs` are scratch registers or `I` does not depend on them. -/
theorem xb_frI {ε : XJEnv} {I : Regs → Prop} {f : Regs} {rs : List Nat} (hr : XRk ε I f)
    (h : (∀ x ∈ rs, x ∈ xScr) ∨ XFr rs I) : XFr rs I :=
  h.elim (fun h => hr.2.2.mono h) id

set_option hygiene false in
/-- Close the frame goal `∀ x, x < 16 → x ∉ rs → (f .GPR)[x]! = (f₀ .GPR)[x]!` using `hgpr`. -/
macro "xjfr" : tactic => `(tactic| (
  intro x _ hn
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, not_or, T0, T1, R11, R10, RAX, RCX, RDX, RSI, RDI] at hn
  repeat rw [vector_set!_getElem!_ne _ _ _ _ (by omega)]))

theorem xb_fin {ε : XJEnv} {I : Regs → Prop} {f0 f : Regs} {rs : List Nat} {G : Vector (BitVec 64) 16}
    (hr : XRk ε I f0) (hc : Cfg f) (hg : f .GPR = G)
    (h : ∀ x, x < 16 → x ∉ rs → G[x]! = (f0 .GPR)[x]!)
    (hrs : ∀ x ∈ rs, x ∈ xScr) :
    XRk ε I f ∧ ∀ x, x < 16 → x ∉ rs → (f .GPR)[x]! = (f0 .GPR)[x]! := by
  have F : ∀ x, x < 16 → x ∉ rs → (f .GPR)[x]! = (f0 .GPR)[x]! := fun x a b => by rw [hg]; exact h x a b
  exact ⟨xb_regs_fr hr hc F hrs, F⟩

theorem xb_fin' {ε : XJEnv} {I : Regs → Prop} {f0 f : Regs} {rs : List Nat} {A : Regs → Prop}
    {G : Vector (BitVec 64) 16}
    (_ : XFr rs A) (hr : XRk ε I f0) (hc : Cfg f) (hg : f .GPR = G)
    (h : ∀ x, x < 16 → x ∉ rs → G[x]! = (f0 .GPR)[x]!)
    (hrs : ∀ x ∈ rs, x ∈ xScr) :
    XRk ε I f ∧ ∀ x, x < 16 → x ∉ rs → (f .GPR)[x]! = (f0 .GPR)[x]! := xb_fin hr hc hg h hrs

/-- `xb_fin` for registers outside the scratch ones that `I` does not depend on. -/
theorem xb_finI {ε : XJEnv} {I : Regs → Prop} {f0 f : Regs} {rs : List Nat} {G : Vector (BitVec 64) 16}
    (hr : XRk ε I f0) (hc : Cfg f) (hg : f .GPR = G)
    (h : ∀ x, x < 16 → x ∉ rs → G[x]! = (f0 .GPR)[x]!) (hI : XFr rs I)
    (hrs : 3 ∉ rs ∧ 4 ∉ rs ∧ 5 ∉ rs) :
    XRk ε I f ∧ ∀ x, x < 16 → x ∉ rs → (f .GPR)[x]! = (f0 .GPR)[x]! := by
  have F : ∀ x, x < 16 → x ∉ rs → (f .GPR)[x]! = (f0 .GPR)[x]! := fun x a b => by rw [hg]; exact h x a b
  exact ⟨xb_regs_frI hr hc F hI hrs, F⟩

theorem xb_set_self {n : Nat} (G : Vector (BitVec 64) n) (i : Nat) (x : BitVec 64) (h : i < n) :
    (G.set! i x)[i]! = x := vector_set!_getElem!_self G i x h
theorem xb_set_ne {n : Nat} (G : Vector (BitVec 64) n) (i j : Nat) (x : BitVec 64) (h : i ≠ j) :
    (G.set! i x)[j]! = G[j]! := vector_set!_getElem!_ne G i j x h

/-- Register reads of `set!` chains. -/
theorem xjget_regs : RAX = 0 ∧ RCX = 1 ∧ RDX = 2 ∧ RSI = 6 ∧ RDI = 7 ∧ T0 = 11 ∧ T1 = 10 ∧
    R8 = 8 ∧ R9 = 9 := by decide

theorem xb_jpc_eq (B : Addr) {a b : Nat} (h : a = b) : jpc B a = jpc B b := by rw [h]

theorem XTr.of_eq {ε : XJEnv} {I : Regs → Prop} {q : Nat} {s : JS} {α β} {m : JM α} {m' : JM β} {R : IP}
    {P Q : Regs → Prop}
    (h : (jexec m ε.i s).2 = (jexec m' ε.i s).2) (t : XTr ε I q s m' R P Q) : XTr ε I q s m R P Q := by
  intro E Φ f hc; rw [h] at hc ⊢; exact t E Φ f hc

/-- `v` is a sign-extended 32-bit value. -/
def xbSx (v : BitVec 64) : Prop := v = (v.setWidth 32).signExtend 64

theorem xbSx_sext (x : BitVec 32) : xbSx (x.signExtend 64) := by unfold xbSx; bv_decide

theorem XFr.and_reg {rs : List Nat} {A : Regs → Prop} {r : Nat} {p : BitVec 64 → Prop} (h : XFr rs A)
    (hr : r < 16) (hn : r ∉ rs) : XFr rs (fun g => A g ∧ p (g .GPR)[r]!) :=
  fun f g hfg ⟨hA, hp⟩ => ⟨h f g hfg hA, by rw [hfg r hr hn]; exact hp⟩

theorem XFr.and_const {rs : List Nat} {A : Regs → Prop} {p : Prop} (h : XFr rs A) :
    XFr rs (fun g => A g ∧ p) := fun f g hfg ⟨hA, hp⟩ => ⟨h f g hfg hA, hp⟩

macro "xjget" : tactic => `(tactic| simp only [RAX, RCX, RDX, RSI, RDI, T0, T1, R11, R10, 
  R8, R9, R12, R13, R14, R15, xb_set_self, xb_set_ne, ne_eq,
  Nat.lt_irrefl, not_false_eq_true, Nat.reduceEqDiff, Nat.reduceLT, gpr32])

set_option hygiene false in
/-- Start a straight-line `XTr` proof with `XTr.plain`. -/
macro "xjplain" : tactic => `(tactic| (
  refine XTr.plain (by simp (config := { decide := true }) [jexec_bind, jexec_emit, emitB, memB, modOf,
      rexOf, tagOf, MOV, MOV32, SHIFTI, ALUI, ALU, TEST, IMUL, IDIV, CQO, NEG, NOT, SHIFT_CL, BTC, MOVSXD,
      SETCC, MOVZX8, LI, MOVQ_XR, MOVQ_RX, ADDSD, MULSD, SUBSD, DIVSD, CVTSI2SD32, UCOMISD, setBool,
      boxBool, boxInt, put64, T0, T1, R11, R10, RAX, RCX, RDX, RSI, RDI, R12, R13, R14, R15,
      TAG_INT, ALU_CMP, ALU_ADD, ALU_SUB, ALU_AND, ALU_OR, ALU_XOR, SH_SHR, SH_SHL, SH_SAR, XMM0, XMM1, le32]; try rfl)
    (by simp) fun E Φ f n hj hfit hr hrip hAf => ?_
  have hcfg := hr.1.1
  iintro #Hc HR HK
  repeat xjstep Hc hj))

theorem xtr_tagcmp {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {r : Nat}
    (hrr : r = RAX ∨ r = RCX ∨ r = T1) (hA : XFr [T0] A) :
    XTr ε I q s (do tagOf r; ALUI ALU_CMP 0 T0 TAG_INT : JM Unit) R A A := by
  rcases hrr with rfl | rfl | rfl
  all_goals
    xjplain
    obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

theorem xtr_movsxd {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {r : Nat}
    (hrr : r = RAX ∨ r = RCX) (hA : XFr [r] A) :
    XTr ε I q s (MOVSXD r r) R A (fun g => A g ∧ xbSx (g .GPR)[r]!) := by
  rcases hrr with rfl | rfl
  all_goals
    xjplain
    obtain ⟨hr', F⟩ := xb_fin' hA hr hcfg hgpr (by xjfr) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
    simp only [hgpr]; xjget; exact xbSx_sext _

/-! ## Register moves and constants -/

/-- `XTr.conseq` using the invariant `I`. -/
theorem XTr.conseqI {ε : XJEnv} {I : Regs → Prop} {q : Nat} {s : JS} {α} {m : JM α} {R : IP}
    {P P' Q Q' : Regs → Prop} (t : XTr ε I q s m R P' Q') (hp : ∀ f, I f → P f → P' f)
    (hq : ∀ f, I f → Q' f → Q f) : XTr ε I q s m R P Q := by
  intro E Φ f hc hs hfit hlen hq' hr hrip hP
  iintro #Hc HR HK
  iapply (t E Φ f hc hs hfit hlen hq' hr hrip (hp f hr.2.1 hP)) $$ Hc HR
  isplit
  · icases HK with ⟨HD, -⟩; iexact HD
  · icases HK with ⟨-, HK⟩
    iintro %g %hg
    iapply HK; ipureintro; exact ⟨hg.1, hg.2.1, hq _ hg.1.2.1 hg.2.2⟩

set_option maxHeartbeats 4000000 in
theorem xtr_MOV {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {rd src : Nat} {v : BitVec 64}
    (hrd : rd = RAX ∨ rd = RCX ∨ rd = RDX ∨ rd = RSI ∨ rd = RDI ∨ rd = T0 ∨ rd = T1)
    (hsrc : src = 6 ∨ src = 7 ∨ src = 8 ∨ src = 9 ∨ src = 12 ∨ src = 13 ∨ src = 14 ∨ src = 15)
    (hIr : (∀ x ∈ [rd], x ∈ xScr) ∨ XFr [rd] I) (hA : XFr [rd] A) :
    XTr ε I q s (MOV rd src) R (fun g => A g ∧ (g .GPR)[src]! = v)
      (fun g => A g ∧ (g .GPR)[rd]! = v) := by
  rcases hrd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hsrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    xjplain
    obtain ⟨hr', F⟩ := xb_finI hr hcfg hgpr (by xjfr) (xb_frI hr hIr) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf.1, ?_⟩ HR
    simp only [hgpr]; xjget; first | exact hAf.2 | simpa using hAf.2

omit G in
theorem xb_ext32_8 (w : BitVec 64) (a b : Nat) (h : b + 8 ≤ 32) :
    (w.extractLsb' a 32).extractLsb' b 8 = w.extractLsb' (a + b) 8 := by
  ext i hi
  simp [BitVec.getElem_extractLsb', show b + i < 32 by omega, Nat.add_assoc]

omit G in
theorem xb_leBytes8 (w : BitVec 64) (g : Nat → Byte) (h0 : g 0 = w.extractLsb' 0 8)
    (h1 : g 1 = w.extractLsb' 8 8) (h2 : g 2 = w.extractLsb' 16 8) (h3 : g 3 = w.extractLsb' 24 8)
    (h4 : g 4 = w.extractLsb' 32 8) (h5 : g 5 = w.extractLsb' 40 8) (h6 : g 6 = w.extractLsb' 48 8)
    (h7 : g 7 = w.extractLsb' 56 8) : leBytes 8 g = w := by
  simp [leBytes, h0, h1, h2, h3, h4, h5, h6, h7]
  bv_decide

/-- A `movabs rd, w` (bytes `x o w₀ … w₇`). -/
theorem xtr_movabs {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {α} {m : JM α} {rd : Nat}
    {w : BitVec 64} (x o : BitVec 8)
    (he : (jexec m ε.i s).2 = { s with buf := s.buf ++ [x, o, w.extractLsb' 0 8, w.extractLsb' 8 8,
      w.extractLsb' 16 8, w.extractLsb' 24 8, w.extractLsb' 32 8, w.extractLsb' 40 8, w.extractLsb' 48 8,
      w.extractLsb' 56 8] })
    (hx : x.extractLsb' 3 5 = 0b01001#5) (ho : o.extractLsb' 3 5 = 0b10111#5)
    (hxo : (x.extractLsb' 0 1 ++ o.extractLsb' 0 3).toNat = rd) (h35 : rd ≠ 3 ∧ rd ≠ 4 ∧ rd ≠ 5)
    (hIr : (∀ x ∈ [rd], x ∈ xScr) ∨ XFr [rd] I) (hA : XFr [rd] A) :
    XTr ε I q s m R A (fun g => A g ∧ (g .GPR)[rd]! = w) := by
  have hrd : rd < 16 := by rw [← hxo]; exact BitVec.isLt _
  refine XTr.plain he (by simp) fun E Φ f n hj hfit hr hrip hAf => ?_
  have hcfg := hr.1.1
  iintro #Hc HR HK
  iapply (wp_step (Post := fun g => Cfg g ∧ g .RIP = jpc ε.B n + 10 ∧ g .GPR = (f .GPR).set! rd w) ?hS) $$ Hc
  case hS =>
    intro μ os hcode
    refine stepS_cycle (not_atSyscall_of hrip (xj_ld0 hcode hfit hj 1 (w := x) (by simp) ((xj_leBytes1 _).trans rfl))
      (fun h => by rw [h] at hx; exact absurd hx (by decide)))
      (fun orc => cycle_mov_r64_imm f _ orc hcfg hrip (xj_textPC hfit hj) x hx o ho w) ?_
    rintro f' evs ⟨hc', hrip', hg', -, -, -, -, -, -, rfl⟩
    refine ⟨μ, ?_, rfl, hc', hrip', by rw [hg', hxo]⟩
    refine serves_cons_ifetch (xj_ld0 hcode hfit hj 1 (by simp) (xj_leBytes1 _))
      (xj_ex0 hcode hfit hj 1 (by simp)) ?_
    refine serves_cons_ifetch (xj_ldk hcode hfit hj 1 1 (by simp) (xj_leBytes1 _))
      (xj_exk hcode hfit hj 1 1 (by simp)) ?_
    refine serves_cons_ifetch (xj_ldk hcode hfit hj 2 8 (by simp)
      (xb_leBytes8 _ _ rfl rfl rfl rfl rfl rfl rfl rfl)) (xj_exk hcode hfit hj 2 8 (by simp)) ?_
    exact serves_nil_self _
  iintro !> %g %⟨hcfg', hrip', hgpr⟩
  obtain ⟨hr', F⟩ := xb_finI hr hcfg' hgpr (fun x _ hn => vector_set!_getElem!_ne _ _ _ _ (fun h => hn (by simp [h]))) (xb_frI hr hIr) (by simp; omega)
  iapply HK $$ %g %⟨hr', by rw [hrip', xj_jpc_10]; rfl, hA _ _ F hAf, ?_⟩ HR
  rw [hgpr, vector_set!_getElem!_self _ _ _ hrd]

theorem xtr_LI {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {rd : Nat} {v : Int}
    (hrd : rd = RAX ∨ rd = RCX ∨ rd = RDX ∨ rd = RSI ∨ rd = RDI ∨ rd = T0 ∨ rd = T1)
    (hIr : (∀ x ∈ [rd], x ∈ xScr) ∨ XFr [rd] I) (hA : XFr [rd] A) (hv : -2 ^ 63 ≤ v ∧ v < 2 ^ 64) :
    XTr ε I q s (LI rd v) R A (fun g => A g ∧ (g .GPR)[rd]! = BitVec.ofInt 64 v) := by
  by_cases h1 : 0 ≤ v ∧ v ≤ 0xffffffff
  · rcases hrd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine XTr.plain (by simp [LI, h1, jexec_bind, le32, RAX, RCX, RDX, RSI, RDI, T0, T1, R11, R10]; try rfl)
        (by simp) fun E Φ f n hj hfit hr hrip hAf => ?_
      have hcfg := hr.1.1
      iintro #Hc HR HK
      xjstep Hc hj
      obtain ⟨hr', F⟩ := xb_finI hr hcfg hgpr (by xjfr) (xb_frI hr hIr) (by decide)
      iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
      simp only [hgpr]; xjget
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
      omega
  by_cases h2 : -2 ^ 31 ≤ v ∧ v < 2 ^ 31
  · rcases hrd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine XTr.plain (by
          simp only [LI]; rw [if_neg h1, if_pos h2]
          simp [jexec_bind, jexec_emit, emitB, rexOf, modOf, le32, RAX, RCX, RDX, RSI, RDI, T0, T1, R11, R10]; try rfl)
        (by simp) fun E Φ f n hj hfit hr hrip hAf => ?_
      have hcfg := hr.1.1
      iintro #Hc HR HK
      xjstep Hc hj
      obtain ⟨hr', F⟩ := xb_finI hr hcfg hgpr (by xjfr) (xb_frI hr hIr) (by decide)
      iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
      simp only [hgpr]; xjget
      apply BitVec.eq_of_toInt_eq
      simp [BitVec.toInt_signExtend, BitVec.toInt_ofInt, Int.bmod_def]
      repeat' split
      all_goals omega
  · rcases hrd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      exact xtr_movabs _ _ (by
          simp only [LI]; rw [if_neg h1, if_neg h2]
          simp [jexec_bind, put64, le32, xb_ext32_8, RAX, RCX, RDX, RSI, RDI, T0, T1, R11, R10]; exact ⟨rfl, rfl⟩)
        (by decide) (by decide) (by decide) (by decide) hIr hA

/-! ## Stack loads -/

omit G in
theorem xb_toInt_bnd (w : BitVec 64) : -2 ^ 63 ≤ w.toInt ∧ w.toInt < 2 ^ 64 := by
  have := w.le_toInt; have := w.toInt_lt; simp at *; omega

theorem XPendAt.of_le {pk : List Nat} {pa : List (BitVec 64)} {pb : Nat} {f : Regs}
    {ls st : List (BitVec 64)} (h : st.length ≤ pb) : XPendAt pk pa pb f ls st :=
  ⟨by unfold NPOOL; omega, fun k h1 h2 => absurd h2 (by omega)⟩

theorem xpreg_cases (k : Nat) : preg k = 6 ∨ preg k = 7 ∨ preg k = 8 ∨ preg k = 9 := by
  unfold preg NPOOL
  have : k % 4 < 4 := Nat.mod_lt _ (by omega)
  generalize k % 4 = j at this
  rcases j with _ | _ | _ | _ | j
  all_goals first | (simp [pool, RSI, RDI, R8, R9]; done) | omega

section
variable [HG : HeapGS]

theorem xb_res_vstk {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} :
    xjRes ε Φ ls st ⊢ ∃ lm : List (BitVec 64),
      ⌜lm.length = ls.length ∧ (∀ j, NLREG ≤ j → lm[j]? = ls[j]?) ∧ lm.length + st.length ≤ ε.N⌝ ∗
      vstk ε.a (lm ++ st) ∗ (vstk ε.a (lm ++ st) -∗ xjRes ε Φ ls st) := by
  unfold xjRes xjResM xjRes0
  iintro ⟨%lm, %hlm, ⟨⟨%hN, H1, H2, H3, H4, H5, H6, H7, Hv, H8, H9, H10⟩, H11⟩, #Hok⟩
  iexists lm
  isplitr; · ipureintro; exact ⟨hlm.1, hlm.2, hN⟩
  iframe Hv
  iintro Hv
  iexists lm
  isplitr; · ipureintro; exact hlm
  iframe
  isplitr
  · ipureintro; exact hN
  · iexact Hok

theorem xb_slot_addr {ε : XJEnv} {I : Regs → Prop} {f : Regs} {j : Nat} {off : Int} (hr : XRk ε I f)
    (ho : off = (j : Int) * 8) :
    (f .GPR)[R_SLOTS]! + BitVec.ofInt 64 off = ε.a + BitVec.ofNat 64 (8 * j) := by
  rw [hr.1.2.2.1, ho, show (j : Int) * 8 = ((8 * j : Nat) : Int) by omega, BitVec.ofInt_natCast]

/-- A load of the frame slot `j` (of the locals in memory `lm` and the stack `st`). -/
theorem xtr_ldSlot {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {I A : Regs → Prop} {rd j : Nat} {off : Int} {v : BitVec 64}
    (hrd : rd = RAX ∨ rd = RCX ∨ rd = RDX ∨ rd = RSI ∨ rd = RDI ∨ rd = T0 ∨ rd = T1)
    (hIr : (∀ x ∈ [rd], x ∈ xScr) ∨ XFr [rd] I) (hA : XFr [rd] A) (ho : off = (j : Int) * 8)
    (hj : (∃ g, I g) → j < ls.length + st.length)
    (hv : (∃ g, I g) → ∀ lm : List (BitVec 64), lm.length = ls.length → (∀ j, NLREG ≤ j → lm[j]? = ls[j]?) →
      (lm ++ st)[j]? = some v) (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε I q s (LOAD rd R_SLOTS off) (xjRes ε Φ0 ls st) A (fun g => A g ∧ (g .GPR)[rd]! = v) := by
  have hrd' : rd < 16 ∧ rd ≠ 3 ∧ rd ≠ 4 ∧ rd ≠ 5 := by
    rcases hrd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine XTr.plain (bs := ldB rd R_SLOTS off) (by simp) (by simp [ldB, emitB])
    fun E Φ f n hjs hfit hr hrip hAf => ?_
  iintro #Hc HR HK
  ihave ⟨%lm, %hlm, Hv, Hcl⟩ := xb_res_vstk $$ HR
  have hi : j < (lm ++ st).length := by have := hj ⟨f, hr.2.1⟩; simp; omega
  have hlN := hlm.2.2
  have hj8 : off < 2 ^ 31 := by simp at hi; omega
  ihave ⟨Hp, -, Hvc⟩ := vstk_read (lm ++ st) j hi $$ Hv
  have L := wp_jload (E := E) (Φ := Φ) (r := rd) (base := R_SLOTS) (dq := .own 1) (p := rwPerm)
    (w := (lm ++ st)[j]) (by omega) (by decide) (by decide) (by omega)
    hj8 hjs hfit hr.1.1 hrip (xb_slot_addr hr ho) rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  have hv' : (lm ++ st)[j] = v := by
    have := hv ⟨f, hr.2.1⟩ lm hlm.1 hlm.2.1; rw [List.getElem?_eq_getElem hi] at this; exact Option.some.inj this
  iapply HK $$ %f1 %⟨(xb_finI hr hcfg1 hg1 (fun x _ hn => vector_set!_getElem!_ne _ _ _ _ (fun h => hn (by simp [h]))) (xb_frI hr hIr)
      (by simp; omega)).1, hrip1, hA _ _ (xb_fr_set (by simp) hg1) hAf, by
    rw [hg1, vector_set!_getElem!_self _ _ _ hrd'.1, hv']⟩
  iapply Hcl; iapply Hvc; iexact Hp

/-- `loadStack` of a slot in memory. -/
theorem xtr_loadStackM {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {I A : Regs → Prop} {rd : Nat} {k : Int}
    (hrd : rd = RAX ∨ rd = RCX ∨ rd = RDX ∨ rd = RSI ∨ rd = RDI ∨ rd = T0 ∨ rd = T1)
    (hIr : (∀ x ∈ [rd], x ∈ xScr) ∨ XFr [rd] I) (hA : XFr [rd] A) (hm : k < s.pb ∨ s.virt = false)
    (hls : ls.length = ε.i.fc.nlocals) (hk0 : 0 ≤ k) (hk : k.toNat < st.length) (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε I q s (loadStack rd k) (xjRes ε Φ0 ls st) A (fun g => A g ∧ (g .GPR)[rd]! = st[k.toNat]) := by
  refine XTr.of_eq (m' := LOAD rd R_SLOTS ((ε.i.fc.nlocals + k) * 8))
    (by simp only [loadStack, stackOff, jexec_bind, jexec_get, jexec_read, if_pos hm]; rfl)
    (xtr_ldSlot (j := ε.i.fc.nlocals + k.toNat) hrd hIr hA (by omega) (fun _ => by omega) (fun _ lm h1 _ => ?_) hN)
  rw [List.getElem?_append_right (by omega), show ε.i.fc.nlocals + k.toNat - lm.length = k.toNat by omega,
    List.getElem?_eq_getElem hk]

/-- **`loadStack`** of the slot `k` of the stack `st`, whose slots from `s.pb` on are pending. -/
theorem xtr_loadStack {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {I A : Regs → Prop} {rd : Nat} {k : Int}
    (hrd : rd = RAX ∨ rd = RCX ∨ rd = RDX ∨ rd = RSI ∨ rd = RDI ∨ rd = T0 ∨ rd = T1)
    (hIr : (∀ x ∈ [rd], x ∈ xScr) ∨ XFr [rd] I) (hA : XFr [rd] A)
    (hI : ∀ g, I g → XLocOk g ls ∧ XPendAt s.pkind s.parg s.pb g ls st)
    (hvirt : s.virt = false → st.length ≤ s.pb)
    (hls : ls.length = ε.i.fc.nlocals) (hk0 : 0 ≤ k) (hk : k.toNat < st.length) (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε I q s (loadStack rd k) (xjRes ε Φ0 ls (st.take s.pb)) A
      (fun g => A g ∧ (g .GPR)[rd]! = st[k.toNat]) := by
  by_cases hm : k < s.pb ∨ s.virt = false
  · have hk' : k.toNat < (st.take s.pb).length := by
      simp only [List.length_take]
      rcases hm with h | h
      · omega
      · have := hvirt h; omega
    refine XTr.conseq (xtr_loadStackM hrd hIr hA hm hls hk0 hk' hN) (fun _ h => h)
      (fun g ⟨h1, h2⟩ => ⟨h1, by rw [h2, List.getElem_take]⟩)
  have hpb : s.pb ≤ k.toNat := by omega
  have hP := fun g (h : I g) => ((hI g h).2.2 k.toNat hpb hk).1
  unfold xpval at hP
  have hP : ∀ g, I g → st[k.toNat] = xpval g ls k.toNat (s.pkind.getD k.toNat 0) (s.parg.getD k.toNat 0) :=
    fun g h => by
      have := ((hI g h).2.2 k.toNat hpb hk).1
      rw [List.getElem?_eq_getElem hk] at this; exact Option.some.inj this
  unfold xpval at hP
  by_cases hreg : s.pkind.getD k.toNat 0 = P_REG
  · refine XTr.of_eq (m' := MOV rd (preg k.toNat))
      (by simp only [loadStack, jexec_bind, jexec_get, if_neg hm, if_pos hreg]) ?_
    refine (xtr_MOV (v := st[k.toNat]) hrd (by rcases xpreg_cases k.toNat with h | h | h | h <;> simp [h])
      hIr hA).conseqI (fun g hg hA => ⟨hA, by rw [hP g hg, if_pos hreg]⟩) (fun _ _ h => h)
  by_cases hloc : s.pkind.getD k.toNat 0 = P_LOCAL
  · have hl : ∀ g, I g → (s.parg.getD k.toNat 0).toNat < ls.length :=
      fun g h => ((hI g h).2.2 k.toNat hpb hk).2 hloc
    have hv : ∀ g, I g → st[k.toNat] = ls.getD (s.parg.getD k.toNat 0).toNat 0 :=
      fun g h => by rw [hP g h, if_neg hreg, if_pos hloc]
    refine XTr.of_eq (m' := loadLocal rd (s.parg.getD k.toNat 0).toNat)
      (by simp only [loadStack, jexec_bind, jexec_get, if_neg hm, if_neg hreg, if_pos hloc]) ?_
    generalize s.parg.getD k.toNat 0 = a at hl hv
    by_cases hl4 : a.toNat < NLREG
    · refine XTr.of_eq (m' := MOV rd (locReg a.toNat)) (by simp only [loadLocal, if_pos hl4]) ?_
      refine (xtr_MOV (v := st[k.toNat]) hrd
        (by rcases xlocReg_cases hl4 with h | h | h | h <;> simp [h, R12, R13, R14, R15]) hIr hA).conseqI
        (fun g hg hA => ⟨hA, ?_⟩) (fun _ _ h => h)
      rw [hv g hg, (hI g hg).1 a.toNat _ hl4 (List.getElem?_eq_getElem (hl g hg)),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl g hg), Option.getD_some]
    · refine XTr.of_eq (m' := LOAD rd R_SLOTS (localOff a.toNat)) (by simp only [loadLocal, if_neg hl4]) ?_
      refine (xtr_ldSlot (j := a.toNat) (v := ls.getD a.toNat 0) hrd hIr hA (by simp [localOff])
        (fun ⟨g, hg⟩ => by have := hl g hg; omega) (fun ⟨g, hg⟩ lm h1 h2 => ?_) hN).conseqI (fun _ _ h => h)
        (fun g hg ⟨h1, h2⟩ => ⟨h1, by rw [h2, hv g hg]⟩)
      have hl' := hl g hg
      rw [List.getElem?_append_left (by omega), h2 _ (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hl', Option.getD_some]
  · have hv : ∀ g, I g → st[k.toNat] = constVal (s.parg.getD k.toNat 0) :=
      fun g h => by rw [hP g h, if_neg hreg, if_neg hloc]
    refine XTr.of_eq (m' := LI rd (constVal (s.parg.getD k.toNat 0)).toInt)
      (by simp only [loadStack, loadConst, jexec_bind, jexec_get, if_neg hm, if_neg hreg, if_neg hloc]) ?_
    refine (xtr_LI hrd hIr hA (xb_toInt_bnd _)).conseqI
      (fun _ _ h => h) (fun g hg ⟨h1, h2⟩ => ⟨h1, by rw [h2, hv g hg, BitVec.ofInt_toInt]⟩)
end

/-! ## Code-appending actions -/

theorem xap_nb {α} {m : JM α} (h : ∀ i s, (jexec m i s).2.buf = s.buf ∧ (jexec m i s).2.fix = s.fix ∧
    (jexec m i s).2.guards = s.guards ∧ (jexec m i s).2.failed = s.failed ∧ (jexec m i s).2.head = s.head) :
    XAp m :=
  XPl.ap fun i s => ⟨[], by simp [(h i s).1], (h i s).2⟩

theorem xap_deoptIf (c : Nat) : XAp (deoptIf (some c)) := fun i s => by
  by_cases h : s.guards.length = 64
  · have e : (jexec (deoptIf (some c)) i s).2 = { s with failed := true } := by
      simp [deoptIf, jexec_bind, h, fail]
    rw [e]; exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, by simp, rfl⟩
  · rw [jexec_deoptIf c i s h]
    exact ⟨⟨_, rfl⟩, ⟨[], by simp⟩, ⟨[s.buf.length + 2], rfl, by simp⟩, id, rfl⟩

theorem xap_refine (k : Int) (t : Nat) : XAp (refine k t) :=
  xap_nb fun i s => by simp only [refine, jexec_bind, jexec_modify, jexec_get]; split <;> simp

theorem xap_stypeAt (k : Int) : XAp (stypeAt k) := xap_nb fun i s => by simp [stypeAt, jexec_map]

theorem xap_LI (d : Nat) (v : Int) : XAp (LI d v) := XAp.app fun i s => by
  unfold LI; repeat' split
  all_goals simp [jexec_bind, put64, jexec_emit]
  all_goals exact ⟨_, rfl⟩

theorem xap_get : XAp (get : JM JS) := xap_nb fun i s => by simp
theorem xap_read : XAp (read : JM JIn) := xap_nb fun i s => by simp
theorem xap_modify (g : JS → JS) (h : ∀ s, (g s).buf = s.buf ∧ (g s).fix = s.fix ∧ (g s).guards = s.guards ∧
    (g s).failed = s.failed ∧ (g s).head = s.head) : XAp (modify g) :=
  xap_nb fun i s => by simp only [jexec_modify]; exact h s
theorem xap_setPending (k : Int) (kind : Nat) (a : BitVec 64) : XAp (setPending k kind a) :=
  xap_modify _ fun s => by simp
theorem xap_STORE (base : Nat) (off : Int) (r : Nat) : XAp (STORE base off r) := xap_emit _ _ _ _ _ _ _
theorem xap_LOAD (d base : Nat) (off : Int) : XAp (LOAD d base off) := xap_emit _ _ _ _ _ _ _

theorem xap_pure {α} (a : α) : XAp (Pure.pure a : JM α) := xap_nb fun i s => by simp

theorem xap_storeStack (r : Nat) (k : Int) (t : Nat) : XAp (storeStack r k t) := by
  unfold storeStack stackOff MOV
  refine XAp.bind xap_get fun x => ?_
  dsimp only
  split
  · exact XAp.bind (xap_emit _ _ _ _ _ _ _) fun _ => XAp.bind (xap_setPending _ _ _) fun _ =>
      xap_modify _ fun s => by simp
  · exact XAp.bind (XAp.bind xap_read fun _ => xap_pure _) fun _ => XAp.bind (xap_STORE _ _ _) fun _ =>
      xap_modify _ fun s => by simp

theorem xap_loadStack (r : Nat) (k : Int) : XAp (loadStack r k) := by
  unfold loadStack stackOff loadLocal loadConst
  refine XAp.bind xap_get fun _ => XAp.ite (XAp.bind (XAp.bind xap_read fun _ => xap_pure _) fun _ => xap_LOAD _ _ _)
    (XAp.ite (xap_emit _ _ _ _ _ _ _) (XAp.ite (XAp.ite (xap_emit _ _ _ _ _ _ _) (xap_LOAD _ _ _)) (xap_LI _ _)))

theorem xap_MOV (d s : Nat) : XAp (MOV d s) := xap_emit _ _ _ _ _ _ _
theorem xap_MOV32 (d s : Nat) : XAp (MOV32 d s) := xap_emit _ _ _ _ _ _ _
theorem xap_ALU (op w d s : Nat) : XAp (ALU op w d s) := xap_emit _ _ _ _ _ _ _
theorem xap_TEST (w a b : Nat) : XAp (TEST w a b) := xap_emit _ _ _ _ _ _ _
theorem xap_IMUL (w d s : Nat) : XAp (IMUL w d s) := xap_emit _ _ _ _ _ _ _
theorem xap_IDIV (w s : Nat) : XAp (IDIV w s) := xap_emit _ _ _ _ _ _ _
theorem xap_NEG (w r : Nat) : XAp (NEG w r) := xap_emit _ _ _ _ _ _ _
theorem xap_NOT (w r : Nat) : XAp (NOT w r) := xap_emit _ _ _ _ _ _ _
theorem xap_SHIFT_CL (k w r : Nat) : XAp (SHIFT_CL k w r) := xap_emit _ _ _ _ _ _ _
theorem xap_MOVSXD (d s : Nat) : XAp (MOVSXD d s) := xap_emit _ _ _ _ _ _ _
theorem xap_SETCC (c r : Nat) : XAp (SETCC c r) := xap_emit _ _ _ _ _ _ _
theorem xap_MOVZX8 (d s : Nat) : XAp (MOVZX8 d s) := xap_emit _ _ _ _ _ _ _
theorem xap_MOVQ_XR (x r : Nat) : XAp (MOVQ_XR x r) := xap_emit _ _ _ _ _ _ _
theorem xap_MOVQ_RX (r x : Nat) : XAp (MOVQ_RX r x) := xap_emit _ _ _ _ _ _ _
theorem xap_ADDSD (d s : Nat) : XAp (ADDSD d s) := xap_emit _ _ _ _ _ _ _
theorem xap_MULSD (d s : Nat) : XAp (MULSD d s) := xap_emit _ _ _ _ _ _ _
theorem xap_SUBSD (d s : Nat) : XAp (SUBSD d s) := xap_emit _ _ _ _ _ _ _
theorem xap_DIVSD (d s : Nat) : XAp (DIVSD d s) := xap_emit _ _ _ _ _ _ _
theorem xap_CVTSI2SD32 (x r : Nat) : XAp (CVTSI2SD32 x r) := xap_emit _ _ _ _ _ _ _
theorem xap_UCOMISD (a b : Nat) : XAp (UCOMISD a b) := xap_emit _ _ _ _ _ _ _
theorem xap_ALUI (op w d : Nat) (imm : Int) : XAp (ALUI op w d imm) := by
  unfold ALUI; exact XAp.ite (XAp.bind (xap_emit _ _ _ _ _ _ _) fun _ => xap_put8 _) (XAp.bind (xap_emit _ _ _ _ _ _ _) fun _ => xap_put32 _)
theorem xap_SHIFTI (k w r sh : Nat) : XAp (SHIFTI k w r sh) := XAp.bind (xap_emit _ _ _ _ _ _ _) fun _ => xap_put8 _
theorem xap_BTC (r b : Nat) : XAp (BTC r b) := XAp.bind (xap_emit _ _ _ _ _ _ _) fun _ => xap_put8 _
theorem xap_CQO : XAp CQO := XAp.bind (xap_put8 _) fun _ => xap_put8 _
theorem xap_put64 (v : BitVec 64) : XAp (put64 v) := XAp.bind (xap_put32 _) fun _ => xap_put32 _
theorem xap_tagOf (r : Nat) : XAp (tagOf r) := XAp.bind (xap_MOV _ _) fun _ => xap_SHIFTI _ _ _ _

/-- Prove `XAp m` for a composite emitter. -/
macro "xap" : tactic => `(tactic| repeat (with_reducible first
  | exact xap_emit _ _ _ _ _ _ _ | exact xap_put8 _ | exact xap_put32 _ | exact xap_deoptIf _
  | exact xap_refine _ _ | exact xap_storeStack _ _ _ | exact xap_loadStack _ _ | exact xap_stypeAt _
  | apply xap_MOV | apply xap_MOV32 | apply xap_ALU | apply xap_TEST | apply xap_IMUL
  | apply xap_IDIV | apply xap_NEG | apply xap_NOT | apply xap_SHIFT_CL | apply xap_MOVSXD
  | apply xap_SETCC | apply xap_MOVZX8 | apply xap_MOVQ_XR | apply xap_MOVQ_RX
  | apply xap_ADDSD | apply xap_MULSD | apply xap_SUBSD | apply xap_DIVSD
  | apply xap_CVTSI2SD32 | apply xap_UCOMISD | apply xap_ALUI | apply xap_SHIFTI
  | apply xap_BTC | exact xap_CQO | apply xap_LI | apply xap_tagOf
  | exact XAp.pure _ | apply XAp.bind | apply XAp.ite | apply XAp.map | intro _))

theorem xap_tagcmp (r : Nat) : XAp (do tagOf r; ALUI ALU_CMP 0 T0 TAG_INT : JM Unit) := by
  xap
theorem xap_guardInt (r : Nat) (k : Int) : XAp (guardInt r k) := by
  unfold guardInt; xap

theorem jexec_refine_buf (k : Int) (t : Nat) (i : JIn) (s : JS) : (jexec (refine k t) i s).2.buf = s.buf := by
  simp only [refine, jexec_bind, jexec_modify, jexec_get]; split <;> simp

theorem xtr_guardInt {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {I A : Regs → Prop} {r : Nat} {k : Int}
    (hrr : r = RAX ∨ r = RCX) (hA : XFr [T0, r] A) :
    XTr ε I q s (guardInt r k) R A (fun g => A g ∧ xbSx (g .GPR)[r]!) := by
  have hA1 : XFr [r] A := hA.mono (by simp)
  by_cases h : s.stype[k.toNat]?.getD 0 = AT_INT
  · exact XTr.of_eq (m' := MOVSXD r r) (by simp [guardInt, stypeAt, jexec_bind, h])
      (xtr_movsxd hrr hA1)
  refine XTr.of_eq (m' := (do tagOf r; ALUI ALU_CMP 0 T0 TAG_INT : JM Unit) >>= fun _ =>
      deoptIf (some CC_NE) >>= fun _ => refine k AT_INT >>= fun _ => MOVSXD r r)
    (by simp [guardInt, stypeAt, jexec_bind, h]) ?_
  refine XTr.bind (xap_tagcmp r) (fun _ => by xap)
    (xtr_tagcmp (by rcases hrr with rfl | rfl <;> simp) (hA.mono (by simp))) ?_
  refine XTr.bind (xap_deoptIf _) (fun _ => by xap)
    (XTr.conseq (xtr_deoptIf (by decide) hA.stab) (fun _ h => h) (fun _ h => h.1)) ?_
  refine XTr.bind (xap_refine _ _) (fun _ => by xap) (XTr.nocode (jexec_refine_buf ..)) ?_
  exact xtr_movsxd hrr hA1

end SafeJIT.X86.Jit
