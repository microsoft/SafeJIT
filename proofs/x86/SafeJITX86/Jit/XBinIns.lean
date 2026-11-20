import SafeJITX86.Jit.XBinSeq
import SafeJITX86.Jit.OpDup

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

/-- `A` only depends on the general registers outside `rs`. -/
def XFr (rs : List Nat) (A : Regs → Prop) : Prop :=
  ∀ f g : Regs, (∀ r, r < 16 → r ∉ rs → (g .GPR)[r]! = (f .GPR)[r]!) → A f → A g

theorem XFr.stab {rs : List Nat} {A : Regs → Prop} (h : XFr rs A) : XStab A :=
  fun f g hg _ _ _ _ _ _ hA => h f g (fun r _ _ => by rw [hg]) hA

theorem XFr.mono {rs rs' : List Nat} {A : Regs → Prop} (h : XFr rs' A) (hs : ∀ r ∈ rs, r ∈ rs') :
    XFr rs A := fun f g hfg hA => h f g (fun r hr hn => hfg r hr (fun hm => hn (hs r hm))) hA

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

theorem xb_regs_fr {ε : XJEnv} {f0 f : Regs} {rs : List Nat} (hr : XRegsOk ε f0) (hc : Cfg f)
    (F : ∀ x, x < 16 → x ∉ rs → (f .GPR)[x]! = (f0 .GPR)[x]!)
    (hrs : 3 ∉ rs ∧ 4 ∉ rs ∧ 5 ∉ rs ∧ 12 ∉ rs ∧ 13 ∉ rs ∧ 14 ∉ rs ∧ 15 ∉ rs) : XRegsOk ε f := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := hr
  obtain ⟨n3, n4, n5, n12, n13, n14, n15⟩ := hrs
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show RSP = 4 from rfl, F 4 (by omega) n4]; exact h1
  · rw [show R_SLOTS = 3 from rfl, F 3 (by omega) n3]; exact h2
  · rw [show R_FRAME = 5 from rfl, F 5 (by omega) n5]; exact h3
  · rw [show R_GLOBALS = 12 from rfl, F 12 (by omega) n12]; exact h4
  · rw [show R_HELPERS = 13 from rfl, F 13 (by omega) n13]; exact h5
  · rw [show R_INTBOX = 14 from rfl, F 14 (by omega) n14]; exact h6
  · rw [show R_FALSE = 15 from rfl, F 15 (by omega) n15]; exact h7

set_option hygiene false in
/-- Close the frame goal `∀ x, x < 16 → x ∉ rs → (f .GPR)[x]! = (f₀ .GPR)[x]!` using `hgpr`. -/
macro "xjfr" : tactic => `(tactic| (
  intro x _ hn
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, not_or, T0, T1, R11, R10, RAX, RCX, RDX, RSI, RDI] at hn
  repeat rw [vector_set!_getElem!_ne _ _ _ _ (by omega)]))

theorem xb_fin {ε : XJEnv} {f0 f : Regs} {rs : List Nat} {G : Vector (BitVec 64) 16}
    (hr : XRegsOk ε f0) (hc : Cfg f) (hg : f .GPR = G)
    (h : ∀ x, x < 16 → x ∉ rs → G[x]! = (f0 .GPR)[x]!)
    (hrs : 3 ∉ rs ∧ 4 ∉ rs ∧ 5 ∉ rs ∧ 12 ∉ rs ∧ 13 ∉ rs ∧ 14 ∉ rs ∧ 15 ∉ rs) :
    XRegsOk ε f ∧ ∀ x, x < 16 → x ∉ rs → (f .GPR)[x]! = (f0 .GPR)[x]! := by
  have F : ∀ x, x < 16 → x ∉ rs → (f .GPR)[x]! = (f0 .GPR)[x]! := fun x a b => by rw [hg]; exact h x a b
  exact ⟨xb_regs_fr hr hc F hrs, F⟩

theorem xb_fin' {ε : XJEnv} {f0 f : Regs} {rs : List Nat} {A : Regs → Prop} {G : Vector (BitVec 64) 16}
    (_ : XFr rs A) (hr : XRegsOk ε f0) (hc : Cfg f) (hg : f .GPR = G)
    (h : ∀ x, x < 16 → x ∉ rs → G[x]! = (f0 .GPR)[x]!)
    (hrs : 3 ∉ rs ∧ 4 ∉ rs ∧ 5 ∉ rs ∧ 12 ∉ rs ∧ 13 ∉ rs ∧ 14 ∉ rs ∧ 15 ∉ rs) :
    XRegsOk ε f ∧ ∀ x, x < 16 → x ∉ rs → (f .GPR)[x]! = (f0 .GPR)[x]! := xb_fin hr hc hg h hrs

theorem xb_set_self {n : Nat} (G : Vector (BitVec 64) n) (i : Nat) (x : BitVec 64) (h : i < n) :
    (G.set! i x)[i]! = x := vector_set!_getElem!_self G i x h
theorem xb_set_ne {n : Nat} (G : Vector (BitVec 64) n) (i j : Nat) (x : BitVec 64) (h : i ≠ j) :
    (G.set! i x)[j]! = G[j]! := vector_set!_getElem!_ne G i j x h

/-- Register reads of `set!` chains. -/
theorem xjget_regs : RAX = 0 ∧ RCX = 1 ∧ RDX = 2 ∧ RSI = 6 ∧ RDI = 7 ∧ T0 = 11 ∧ T1 = 10 ∧ R_INTBOX = 14 ∧
    R_FALSE = 15 := by decide

theorem xb_jpc_eq (B : Addr) {a b : Nat} (h : a = b) : jpc B a = jpc B b := by rw [h]

section
variable [HG : HeapGS]

theorem xb_res_vstk {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} :
    xjRes ε Φ ls st ⊢ ⌜ls.length + st.length ≤ ε.N⌝ ∗ vstk ε.a (ls ++ st) ∗
      (vstk ε.a (ls ++ st) -∗ xjRes ε Φ ls st) := by
  unfold xjRes xjRes0
  iintro ⟨⟨%hN, H1, H2, H3, H4, H5, H6, H7, Hv, H8, H9, H10⟩, H11⟩
  isplitr; · ipureintro; exact hN
  iframe Hv
  iintro Hv
  iframe
  ipureintro; exact hN

theorem xb_slot_addr {ε : XJEnv} {f : Regs} {nl : Nat} {k : Int} (hr : XRegsOk ε f) (hk : 0 ≤ k) :
    (f .GPR)[R_SLOTS]! + BitVec.ofInt 64 ((nl + k) * 8) = ε.a + BitVec.ofNat 64 (8 * (nl + k.toNat)) := by
  rw [hr.2.2.1, show ((nl : Int) + k) * 8 = ((8 * (nl + k.toNat) : Nat) : Int) by omega, BitVec.ofInt_natCast]

theorem xtr_loadStack {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {q : Nat} {s : JS}
    {A : Regs → Prop} {rd : Nat} {k : Int}
    (hrd : rd = RAX ∨ rd = RCX ∨ rd = RDX ∨ rd = RSI ∨ rd = RDI ∨ rd = T0 ∨ rd = T1) (hA : XFr [rd] A)
    (hls : ls.length = ε.i.fc.nlocals) (hk0 : 0 ≤ k) (hk : k.toNat < st.length) (hN : 8 * ε.N ≤ 0x800000) :
    XTr ε q s (loadStack rd k) (xjRes ε Φ0 ls st) A (fun g => A g ∧ (g .GPR)[rd]! = st[k.toNat]) := by
  have hrd' : rd < 16 ∧ rd ≠ 3 ∧ rd ≠ 4 ∧ rd ≠ 5 ∧ rd ≠ 12 ∧ rd ≠ 13 ∧ rd ≠ 14 ∧ rd ≠ 15 := by
    rcases hrd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine XTr.plain (bs := ldB rd R_SLOTS ((ε.i.fc.nlocals + k) * 8))
    (by simp [loadStack, stackOff, jexec_bind]) (by simp [ldB, emitB]) fun E Φ f n hj hfit hr hrip hAf => ?_
  iintro #Hc HR HK
  ihave ⟨%hN', Hv, Hcl⟩ := xb_res_vstk $$ HR
  have hi : ε.i.fc.nlocals + k.toNat < (ls ++ st).length := by simp; omega
  ihave ⟨Hp, -, Hvc⟩ := vstk_read (ls ++ st) (ε.i.fc.nlocals + k.toNat) hi $$ Hv
  have L := wp_jload (E := E) (Φ := Φ) (r := rd) (base := R_SLOTS) (dq := .own 1) (p := rwPerm)
    (w := (ls ++ st)[ε.i.fc.nlocals + k.toNat]) (by omega) (by decide) (by decide) (by omega)
    (by omega) hj hfit hr.1 hrip (xb_slot_addr hr hk0) rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f1 %h1
  obtain ⟨hcfg1, hrip1, hg1, -⟩ := h1
  have hv : (ls ++ st)[ε.i.fc.nlocals + k.toNat] = st[k.toNat] := by
    rw [List.getElem_append_right (by omega)]; congr 1; omega
  iapply HK $$ %f1 %⟨xb_regs_set hr hcfg1 hg1 hrd'.2, hrip1, hA _ _ (xb_fr_set (by simp) hg1) hAf, by
    rw [hg1, vector_set!_getElem!_self _ _ _ hrd'.1, hv]⟩
  iapply Hcl; iapply Hvc; iexact Hp
end

theorem XTr.of_eq {ε : XJEnv} {q : Nat} {s : JS} {α β} {m : JM α} {m' : JM β} {R : IP} {P Q : Regs → Prop}
    (h : (jexec m ε.i s).2 = (jexec m' ε.i s).2) (t : XTr ε q s m' R P Q) : XTr ε q s m R P Q := by
  intro E Φ f hc; rw [h] at hc ⊢; exact t E Φ f hc

/-- `v` is a sign-extended 32-bit value. -/
def xbSx (v : BitVec 64) : Prop := v = (v.setWidth 32).signExtend 64

theorem xbSx_sext (x : BitVec 32) : xbSx (x.signExtend 64) := by unfold xbSx; bv_decide

theorem XFr.and_reg {rs : List Nat} {A : Regs → Prop} {r : Nat} {p : BitVec 64 → Prop} (h : XFr rs A)
    (hr : r < 16) (hn : r ∉ rs) : XFr rs (fun g => A g ∧ p (g .GPR)[r]!) :=
  fun f g hfg ⟨hA, hp⟩ => ⟨h f g hfg hA, by rw [hfg r hr hn]; exact hp⟩

theorem XFr.and_const {rs : List Nat} {A : Regs → Prop} {p : Prop} (h : XFr rs A) :
    XFr rs (fun g => A g ∧ p) := fun f g hfg ⟨hA, hp⟩ => ⟨h f g hfg hA, hp⟩

macro "xjget" : tactic => `(tactic| simp only [RAX, RCX, RDX, RSI, RDI, T0, T1, R11, R10, R_INTBOX,
  R14, R_FALSE, R15, xb_set_self, xb_set_ne, ne_eq,
  Nat.lt_irrefl, not_false_eq_true, Nat.reduceEqDiff, Nat.reduceLT, gpr32])

set_option hygiene false in
/-- Start a straight-line `XTr` proof with `XTr.plain`. -/
macro "xjplain" : tactic => `(tactic| (
  refine XTr.plain (by simp (config := { decide := true }) [jexec_bind, jexec_emit, emitB, memB, modOf,
      rexOf, tagOf, MOV, MOV32, SHIFTI, ALUI, ALU, TEST, IMUL, IDIV, CQO, NEG, NOT, SHIFT_CL, BTC, MOVSXD,
      SETCC, MOVZX8, LI, MOVQ_XR, MOVQ_RX, ADDSD, MULSD, SUBSD, DIVSD, CVTSI2SD32, UCOMISD, setBool,
      boxBool, boxInt, put64, T0, T1, R11, R10, RAX, RCX, RDX, RSI, RDI, R_INTBOX, R14, R_FALSE, R15,
      TAG_INT, ALU_CMP, ALU_ADD, ALU_SUB, ALU_AND, ALU_OR, ALU_XOR, SH_SHR, SH_SHL, SH_SAR, XMM0, XMM1, le32]; try rfl)
    (by simp) fun E Φ f n hj hfit hr hrip hAf => ?_
  have hcfg := hr.1
  iintro #Hc HR HK
  repeat xjstep Hc hj))

theorem xtr_tagcmp {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} {r : Nat}
    (hrr : r = RAX ∨ r = RCX ∨ r = T1) (hA : XFr [T0] A) :
    XTr ε q s (do tagOf r; ALUI ALU_CMP 0 T0 TAG_INT : JM Unit) R A A := by
  rcases hrr with rfl | rfl | rfl
  all_goals
    xjplain
    obtain ⟨hr', F⟩ := xb_fin (rs := [T0]) hr hcfg hgpr (by xjfr) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf⟩ HR

theorem xtr_movsxd {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} {r : Nat}
    (hrr : r = RAX ∨ r = RCX) (hA : XFr [r] A) :
    XTr ε q s (MOVSXD r r) R A (fun g => A g ∧ xbSx (g .GPR)[r]!) := by
  rcases hrr with rfl | rfl
  all_goals
    xjplain
    obtain ⟨hr', F⟩ := xb_fin' hA hr hcfg hgpr (by xjfr) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
    simp only [hgpr]; xjget; exact xbSx_sext _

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

theorem xap_storeStack (r : Nat) (k : Int) (t : Nat) : XAp (storeStack r k t) := fun i s => by
  simp only [storeStack, stackOff, jexec_bind, jexec_read, jexec_STORE, jexec_modify]
  exact ⟨⟨_, rfl⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, id, rfl⟩

theorem xap_loadStack (r : Nat) (k : Int) : XAp (loadStack r k) := fun i s => by
  simp only [loadStack, stackOff, jexec_bind, jexec_read, jexec_LOAD]
  exact ⟨⟨_, rfl⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, id, rfl⟩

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
theorem xap_LI (d : Nat) (v : Int) : XAp (LI d v) := XAp.app fun i s => by
  unfold LI; repeat' split
  all_goals simp [jexec_bind, put64, jexec_emit]
  all_goals exact ⟨_, rfl⟩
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

theorem xtr_guardInt {ε : XJEnv} {q : Nat} {s : JS} {R : IP} {A : Regs → Prop} {r : Nat} {k : Int}
    (hrr : r = RAX ∨ r = RCX) (hA : XFr [T0, r] A) :
    XTr ε q s (guardInt r k) R A (fun g => A g ∧ xbSx (g .GPR)[r]!) := by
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
