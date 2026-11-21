import SafeJITX86.Jit.XOpArrElem

set_option linter.unusedSectionVars false

/-! # x86 JIT: `GET_PROP`/`SET_PROP`, the emitted code

The inline-cache part of `genGetProp`/`genSetProp` (`xiGpMid`/`xiSpMid`: the receiver check, the
hit path, the jump over the miss path and the call of the helper) emits closed bytes; the
argument loads before it are plain emitters (`xi_ptr_loadStack`, `xi_ptr_LI_RSI`). -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `genGetProp` after the argument loads, before the store of the result. -/
def xiGpMid : JM Unit := do
  let ms ← genIcCheck RDI RSI
  LOAD RCX RSI IC_NEXT
  TEST 1 RCX RCX
  let m4 ← branchFwd (some CC_NE)
  LOAD32 RCX RSI IC_SLOT
  LOAD T0 T0 OB_SLOTS
  SHIFTI SH_SHL 1 RCX 3
  ALU ALU_ADD 1 T0 RCX
  LOAD RAX T0 0
  let done ← jumpFwd
  patchAll (ms ++ [m4])
  callHelper H_GET_PROP
  patchHere done

/-- `genSetProp` after the argument loads, before the store of the result. -/
def xiSpMid : JM Unit := do
  let ms ← genIcCheck RDI RSI
  LOAD32 RCX RSI IC_SLOT
  LOAD T1 T0 OB_SLOTS
  SHIFTI SH_SHL 1 RCX 3
  ALU ALU_ADD 1 T1 RCX
  STORE T1 0 RDX
  LOAD RCX RSI IC_NEXT
  TEST 1 RCX RCX
  let same ← branchFwd (some CC_E)
  STORE T0 OB_SHAPE RCX
  patchHere same
  MOV RAX RDX
  let done ← jumpFwd
  patchAll ms
  callHelper H_SET_PROP
  patchHere done

/-- The bytes of `genIcCheck RDI RSI` with the miss branches' `rel32`s `r1 r2 r3`. -/
def xiIcB (r1 r2 r3 : BitVec 32) : List (BitVec 8) :=
  [0x49, 0x89, 0xfb, 0x49, 0xc1, 0xeb, 0x30, 0x41, 0x81, 0xfb, 0xfc, 0xff, 0x00, 0x00, 0x0f, 0x85,
   r1.extractLsb' 0 8, r1.extractLsb' 8 8, r1.extractLsb' 16 8, r1.extractLsb' 24 8,
   0x49, 0x89, 0xfb, 0x49, 0xc1, 0xe3, 0x10, 0x49, 0xc1, 0xeb, 0x10, 0x45, 0x8b, 0x13,
   0x41, 0x83, 0xfa, 0x04, 0x0f, 0x85,
   r2.extractLsb' 0 8, r2.extractLsb' 8 8, r2.extractLsb' 16 8, r2.extractLsb' 24 8,
   0x4d, 0x8b, 0x53, 0x08, 0x48, 0x8b, 0x0e, 0x49, 0x39, 0xca, 0x0f, 0x85,
   r3.extractLsb' 0 8, r3.extractLsb' 8 8, r3.extractLsb' 16 8, r3.extractLsb' 24 8]

/-- The `GET_PROP` hit path after the receiver check (offset 60), up to the call (offset 95). -/
def xiGpHitB : List (BitVec 8) :=
  [0x48, 0x8b, 0x4e, 0x08, 0x48, 0x85, 0xc9, 0x0f, 0x85, 0x16, 0x00, 0x00, 0x00,
   0x8b, 0x4e, 0x14, 0x4d, 0x8b, 0x5b, 0x10, 0x48, 0xc1, 0xe1, 0x03, 0x49, 0x01, 0xcb,
   0x49, 0x8b, 0x03, 0xe9, 0x04, 0x00, 0x00, 0x00]

/-- The `SET_PROP` hit path after the receiver check (offset 60), up to the call (offset 102). -/
def xiSpHitB : List (BitVec 8) :=
  [0x8b, 0x4e, 0x14, 0x4d, 0x8b, 0x53, 0x10, 0x48, 0xc1, 0xe1, 0x03, 0x49, 0x01, 0xca,
   0x49, 0x89, 0x12, 0x48, 0x8b, 0x4e, 0x08, 0x48, 0x85, 0xc9, 0x0f, 0x84, 0x04, 0x00, 0x00, 0x00,
   0x49, 0x89, 0x4b, 0x08, 0x48, 0x89, 0xd0, 0xe9, 0x04, 0x00, 0x00, 0x00]

def xiGpB : List (BitVec 8) := xiIcB 0x4b 0x33 0x23 ++ xiGpHitB ++ xjCallB H_GET_PROP
def xiSpB : List (BitVec 8) := xiIcB 0x52 0x3a 0x2a ++ xiSpHitB ++ xjCallB H_SET_PROP

theorem xi_relTo (L a b : Nat) : relTo (L + a) (L + b) = relTo a b := by
  unfold relTo; congr 1; push_cast; omega

theorem xi_gpMid_eq (i : JIn) (s : JS) :
    (jexec xiGpMid i s).2 = { s with buf := s.buf ++ xiGpB } := by
  simp (config := { decide := true }) [xiGpMid, genIcCheck, patchAll, jexec_bind, jexec_emit, emitB, memB,
    modOf, rexOf, tagOf, MOV, SHIFTI, ALUI, ALU, TEST, LOAD32, ldB, T0, T1, R11, R10, RAX, RCX, RSI, RDI,
    TAG_OBJ, OBJ_OBJECT, ALU_CMP, ALU_ADD, SH_SHR, SH_SHL, le32, jexec_branchFwd_some, jexec_jumpFwd,
    jexec_patchHere, jexec_callHelper H_GET_PROP (by decide), xbSJ, IC_NEXT, IC_SLOT, OB_SLOTS, IC_SHAPE,
    OB_SHAPE, CC_NE]
  simp only [Nat.add_assoc, Nat.reduceAdd, xi_relTo, xb_set_app,
    show (xjCallB H_GET_PROP).length = 4 from rfl]
  simp only [xiGpB, xiIcB, xiGpHitB, List.append_assoc]
  rfl

theorem xi_spMid_eq (i : JIn) (s : JS) :
    (jexec xiSpMid i s).2 = { s with buf := s.buf ++ xiSpB } := by
  simp (config := { decide := true }) [xiSpMid, genIcCheck, patchAll, jexec_bind, jexec_emit, emitB, memB,
    modOf, rexOf, tagOf, MOV, SHIFTI, ALUI, ALU, TEST, LOAD32, STORE, ldB, T0, T1, R11, R10, RAX, RCX,
    RDX, RSI, RDI, TAG_OBJ, OBJ_OBJECT, ALU_CMP, ALU_ADD, SH_SHR, SH_SHL, le32, jexec_branchFwd_some,
    jexec_jumpFwd, jexec_patchHere, jexec_callHelper H_SET_PROP (by decide), xbSJ, IC_NEXT, IC_SLOT,
    OB_SLOTS, IC_SHAPE, OB_SHAPE, CC_NE, CC_E]
  simp only [Nat.add_assoc, Nat.reduceAdd, xi_relTo, xb_set_app,
    show (xjCallB H_SET_PROP).length = 4 from rfl]
  simp only [xiSpB, xiIcB, xiSpHitB, List.append_assoc]
  rfl

theorem xi_ex_GP {pc : Nat} {d : Int} {i : JIn} {s : JS} (hop : i.fc.byte pc = Sep.Op.GET_PROP) :
    (jexec (genInsn pc Sep.Op.GET_PROP d) i s).2 =
      (jexec (loadStack RDI (d - 1) >>= fun _ => LI RSI (icAddr i pc) >>= fun _ =>
        xiGpMid >>= fun _ => storeStack RAX (d - 1) AT_UNKNOWN) i s).2 := by
  have hrd : ∀ s, jexec (read : JM JIn) i s = (i, s) := fun _ => rfl
  simp only [genInsn, jexec_bind, hrd]
  simp +decide [genObjOp, hop, genGetProp, xiGpMid, jexec_bind, hrd, jexec_map]

theorem xi_ex_SP {pc : Nat} {d : Int} {i : JIn} {s : JS} (hop : i.fc.byte pc = Sep.Op.SET_PROP) :
    (jexec (genInsn pc Sep.Op.SET_PROP d) i s).2 =
      (jexec (loadStack RDI (d - 2) >>= fun _ => LI RSI (icAddr i pc) >>= fun _ =>
        loadStack RDX (d - 1) >>= fun _ => xiSpMid >>= fun _ =>
        storeStack RAX (d - 2) (s.stype.getD (d - 1).toNat 0)) i s).2 := by
  have hrd : ∀ s, jexec (read : JM JIn) i s = (i, s) := fun _ => rfl
  simp only [genInsn, jexec_bind, hrd]
  simp +decide [genObjOp, hop, genSetProp, xiSpMid, stypeAt, jexec_bind, hrd, jexec_map]

theorem xi_ap_gpMid : XAp xiGpMid := fun i s => by
  rw [xi_gpMid_eq]; exact ⟨⟨_, rfl⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, id, rfl⟩

theorem xi_ap_spMid : XAp xiSpMid := fun i s => by
  rw [xi_spMid_eq]; exact ⟨⟨_, rfl⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, id, rfl⟩

theorem xi_tk_gpMid : XTk xiGpMid := fun i s => by rw [xi_gpMid_eq]; rfl

theorem xi_tk_spMid : XTk xiSpMid := fun i s => by rw [xi_spMid_eq]; rfl

theorem xi_LIB (v : Int) (i : JIn) (s : JS) :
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

theorem xi_ptr_LI_RSI {ε : XJEnv} {s : JS} {R : IP} {A : Regs → Prop} {v : Int}
    (hv : -2 ^ 63 ≤ v ∧ v < 2 ^ 64) (hA : XFr [RSI] A) :
    XPTr ε s (LI RSI v) R A (fun g => A g ∧ (g .GPR)[RSI]! = BitVec.ofInt 64 v) := by
  rcases xi_LIB v ε.i s with ⟨h0, h1, he⟩ | ⟨h0, h1, he⟩ | ⟨h0, he⟩
  · refine ⟨_, he, by simp, fun E Φ f n hj hfit hr hrip hAf => ?_⟩
    have hcfg := hr.1
    iintro #Hc HR HK
    xjstep Hc hj
    obtain ⟨hr', F⟩ := xb_fin' hA hr hcfg hgpr (by xjfr) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
    simp only [hgpr]; xjget
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    omega
  · refine ⟨_, he, by simp, fun E Φ f n hj hfit hr hrip hAf => ?_⟩
    have hcfg := hr.1
    iintro #Hc HR HK
    xjstep Hc hj
    obtain ⟨hr', F⟩ := xb_fin' hA hr hcfg hgpr (by xjfr) (by decide)
    iapply HK $$ %f %⟨hr', by rw [hrip]; exact xb_jpc_eq _ (by simp), hA _ _ F hAf, ?_⟩ HR
    simp only [hgpr]; xjget
    apply BitVec.eq_of_toInt_eq
    simp [BitVec.toInt_signExtend, BitVec.toInt_ofInt, Int.bmod_def]
    repeat' split
    all_goals omega
  · refine ⟨_, he, by simp, fun E Φ f n hj hfit hr hrip hAf => ?_⟩
    have hcfg := hr.1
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
    obtain ⟨hr', F⟩ := xb_fin' hA hr hcfg' hgpr (by xjfr) (by decide)
    iapply HK $$ %g %⟨hr', by rw [hrip', xj_jpc_10]; rfl, hA _ _ F hAf, ?_⟩ HR
    simp only [hgpr]; xjget

section
variable [HG : HeapGS]

theorem xi_ptr_loadStack {ε : XJEnv} {Φ0 : Byte → IP} {ls st : List (BitVec 64)} {s : JS}
    {A : Regs → Prop} {rd : Nat} {k : Int}
    (hrd : rd = RAX ∨ rd = RCX ∨ rd = RDX ∨ rd = RSI ∨ rd = RDI ∨ rd = T0 ∨ rd = T1) (hA : XFr [rd] A)
    (hls : ls.length = ε.i.fc.nlocals) (hk0 : 0 ≤ k) (hk : k.toNat < st.length) (hN : 8 * ε.N ≤ 0x800000) :
    XPTr ε s (loadStack rd k) (xjRes ε Φ0 ls st) A (fun g => A g ∧ (g .GPR)[rd]! = st[k.toNat]) := by
  have hrd' : rd < 16 ∧ rd ≠ 3 ∧ rd ≠ 4 ∧ rd ≠ 5 ∧ rd ≠ 12 ∧ rd ≠ 13 ∧ rd ≠ 14 ∧ rd ≠ 15 := by
    rcases hrd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨ldB rd R_SLOTS ((ε.i.fc.nlocals + k) * 8), by simp [loadStack, stackOff, jexec_bind],
    by simp [ldB, emitB], fun E Φ f n hj hfit hr hrip hAf => ?_⟩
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


/-- `xjRes_rt`, also lending the globals (for the shapes and the inline-cache loans). -/
theorem xi_res_ic {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {W : Nat} (hW : W + 8 ≤ xjW ε) :
    xjRes ε Φ ls st ⊢ slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W ∗ slots (ε.sp - 64#64) 1 ∗
      rtWorld ∗ joinSt ε.nj ∗ globalsInv ∗
      (slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗ rtWorld -∗
        joinSt ε.nj -∗ globalsInv -∗ xjRes ε Φ ls st) := by
  unfold xjRes xjRes0 xjStk
  iintro ⟨⟨%hN, Hra, Hsv, Hpad, Hs, F0, F8, F16, Hv, Hsl, ⟨HW, HG, HJ, HD⟩, HK⟩, F24⟩
  generalize xjW ε = M at hW ⊢
  have e : M - 7 = (M - 8 - W) + (W + 1) := by omega
  have hsp := ε.sp.isLt
  have a1 : ε.sp - 64#64 - BitVec.ofNat 64 (8 * W) =
      ε.sp - BitVec.ofNat 64 (8 * M) + BitVec.ofNat 64 (8 * (M - 8 - W)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have a2 : ε.sp - 64#64 = ε.sp - 64#64 - BitVec.ofNat 64 (8 * W) + BitVec.ofNat 64 (8 * W) := by
    bv_omega
  rw [e]
  ihave ⟨Hs1, Hs2⟩ := (slots_split (M - 8 - W) (W + 1) a1).1 $$ Hs
  ihave ⟨Hs2, Hs3⟩ := (slots_split W 1 a2).1 $$ Hs2
  isplitl [Hs2]; · iexact Hs2
  isplitl [Hs3]; · iexact Hs3
  isplitl [HW]; · iexact HW
  isplitl [HJ]; · iexact HJ
  isplitl [HG]; · iexact HG
  iintro Hs2 Hs3 HW HJ HG
  ihave Hs2 := (slots_split W 1 a2).2 $$ [Hs2 Hs3]
  · isplitl [Hs2]; · iexact Hs2
    iexact Hs3
  ihave Hs := (slots_split (M - 8 - W) (W + 1) a1).2 $$ [Hs1 Hs2]
  · isplitl [Hs1]; · iexact Hs1
    iexact Hs2
  isplitr [F24]
  · isplitl []; · ipureintro; exact hN
    iframe Hra Hsv Hpad Hs F0 F8 F16 Hv Hsl HK
    simp only [vmWorld]
    iframe HW HG HJ HD
  · iexact F24

omit G HG in
theorem xi_kind_code4 {k : Kind} (h : k.code = 4#32) : k = .obj := by
  cases k <;> simp_all [Kind.code] <;> exact absurd h (by decide)

/-- Open the heap at the plain object `p`, inside the runtime's world. -/
theorem xi_rtWorld_objO {p : Addr} :
    ⊢ objAt p .obj -∗ rtWorld -∗ objBodyO p ∗ (objBodyO p -∗ rtWorld) := by
  iintro #Ho HW
  ihave #Ho' := Ho
  unfold objAt
  icases Ho' with ⟨-, #Hty, -⟩
  ihave ⟨HH, Hcl⟩ := rtWorld_heap $$ HW
  ihave ⟨Hb, Hc2⟩ := heap_open $$ HH Hty
  ihave Hb := (show objBody p Kind.obj ⊢ objBodyO p from .rfl) $$ Hb
  iframe Hb
  iintro Hb
  iapply Hcl
  iapply Hc2
  unfold objBody; iexact Hb

end
end

end SafeJIT.X86.Jit
