import SafeJIT.X86.Jit.XOpElemGen
import SafeJIT.X86.Jit.XOpNewArr
import SafeJIT.X86.Jit.XOpCall
import SafeJIT.X86.Jit.XPtrVs
import SafeJIT.X86.Sep.PropLemmas
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.GetElemBase

set_option linter.unusedSectionVars false

/-! # x86 JIT: `GET_PROP`/`SET_PROP`, the emitted code

The inline-cache part of `genGetProp`/`genSetProp` (`xiGpMid`/`xiSpMid`: the receiver check, the
hit path, the jump over the miss path and the call of the helper) emits closed bytes; the
argument loads before it are plain emitters (`vsm2_ptr_loadStackM`, `vsm2_ptr_LI_RSI`). -/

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

/-- The `GET_PROP` hit path after the receiver check (offset 60), up to the helper call (offset
95), with the `rel32` `r` of its jump over the call. -/
def xiGpHitB (r : BitVec 32) : List (BitVec 8) :=
  [0x48, 0x8b, 0x4e, 0x08, 0x48, 0x85, 0xc9, 0x0f, 0x85, 0x16, 0x00, 0x00, 0x00,
   0x8b, 0x4e, 0x14, 0x4d, 0x8b, 0x5b, 0x10, 0x48, 0xc1, 0xe1, 0x03, 0x49, 0x01, 0xcb,
   0x49, 0x8b, 0x03, 0xe9,
   r.extractLsb' 0 8, r.extractLsb' 8 8, r.extractLsb' 16 8, r.extractLsb' 24 8]

/-- The `SET_PROP` hit path after the receiver check (offset 60), up to the helper call (offset
102), with the `rel32` `r` of its jump over the call. -/
def xiSpHitB (r : BitVec 32) : List (BitVec 8) :=
  [0x8b, 0x4e, 0x14, 0x4d, 0x8b, 0x53, 0x10, 0x48, 0xc1, 0xe1, 0x03, 0x49, 0x01, 0xca,
   0x49, 0x89, 0x12, 0x48, 0x8b, 0x4e, 0x08, 0x48, 0x85, 0xc9, 0x0f, 0x84, 0x04, 0x00, 0x00, 0x00,
   0x49, 0x89, 0x4b, 0x08, 0x48, 0x89, 0xd0, 0xe9,
   r.extractLsb' 0 8, r.extractLsb' 8 8, r.extractLsb' 16 8, r.extractLsb' 24 8]

/-- The bytes of `callHelper h` (`xjHelperB i h` once `i.helpers = helpersAddr`). -/
def vsm2_hB (i : JIn) (h : Nat) : List Byte :=
  spillB 0 (xjNl i) ++ absB 0 0xff 2 (i.helpers + BitVec.ofNat 64 (h * 8))

theorem vsm2_jexec_callHelper (h : Nat) (i : JIn) (s : JS) :
    jexec (callHelper h) i s = ((), { s with buf := s.buf ++ vsm2_hB i h }) := by
  simp [callHelper, CALL_ABS, jexec_bind, jexec_spillLocals, jexec_emitAbs, vsm2_hB]

theorem vsm2_hB_eq {i : JIn} (hi : i.helpers = helpersAddr) (h : Nat) : vsm2_hB i h = xjHelperB i h := by
  simp [vsm2_hB, xjHelperB, xjCallB, hi]

theorem vsm2_spillB_len (i : JIn) : (spillB 0 (xjNl i)).length ≤ 40 := by
  have h : xjNl i ≤ 4 := Nat.min_le_right _ _
  generalize xjNl i = n at h
  rcases n with _ | _ | _ | _ | _ | n
  all_goals first | omega | decide

theorem vsm2_hB_len (i : JIn) (h : Nat) : (vsm2_hB i h).length ≤ 47 := by
  have := vsm2_spillB_len i
  simp only [vsm2_hB, absB, List.length_append]
  have : (if rexOf 0 2 0 ≠ 0x40 then [BitVec.ofNat 8 (rexOf 0 2 0)] else []).length = 0 := by decide
  simp only [this]; simp [le32]; omega

/-- The `rel32` of a jump over the call of helper `h` (from just after the jump). -/
def vsm2_relH (i : JIn) (h : Nat) : BitVec 32 := BitVec.ofNat 32 (vsm2_hB i h).length

theorem vsm2_relTo_H (i : JIn) (h a : Nat) :
    relTo a (a + 4 + (vsm2_hB i h).length) = vsm2_relH i h := by
  unfold relTo vsm2_relH
  have := vsm2_hB_len i h
  apply BitVec.eq_of_toNat_eq
  rw [show ((a + 4 + (vsm2_hB i h).length : Nat) : Int) - ((a : Int) + 4) =
    (((vsm2_hB i h).length : Nat) : Int) by push_cast; omega]
  simp

theorem vsm2_jpc_relH (B : Addr) (i : JIn) (h a : Nat) :
    jpc B a + (vsm2_relH i h).signExtend 64 = jpc B (a + (vsm2_hB i h).length) := by
  have hl := vsm2_hB_len i h
  unfold vsm2_relH
  generalize (vsm2_hB i h).length = L at hl ⊢
  rw [← jpc_add]; congr 1
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), if_pos (by omega), if_pos (by omega)]

def xiGpB (i : JIn) : List (BitVec 8) :=
  xiIcB 0x4b 0x33 0x23 ++ xiGpHitB (vsm2_relH i H_GET_PROP) ++ vsm2_hB i H_GET_PROP
def xiSpB (i : JIn) : List (BitVec 8) :=
  xiIcB 0x52 0x3a 0x2a ++ xiSpHitB (vsm2_relH i H_SET_PROP) ++ vsm2_hB i H_SET_PROP

theorem xi_relTo (L a b : Nat) : relTo (L + a) (L + b) = relTo a b := by
  unfold relTo; congr 1; push_cast; omega

theorem xi_gpMid_eq (i : JIn) (s : JS) :
    (jexec xiGpMid i s).2 = { s with buf := s.buf ++ xiGpB i } := by
  simp (config := { decide := true }) [xiGpMid, genIcCheck, patchAll, jexec_bind, jexec_emit, emitB, memB,
    modOf, rexOf, tagOf, MOV, SHIFTI, ALUI, ALU, TEST, LOAD32, ldB, T0, T1, R11, R10, RAX, RCX, RSI, RDI,
    TAG_OBJ, OBJ_OBJECT, ALU_CMP, ALU_ADD, SH_SHR, SH_SHL, le32, jexec_branchFwd_some, jexec_jumpFwd,
    jexec_patchHere, vsm2_jexec_callHelper H_GET_PROP i, xbSJ, IC_NEXT, IC_SLOT, OB_SLOTS, IC_SHAPE,
    OB_SHAPE, CC_NE]
  simp only [Nat.add_assoc, Nat.reduceAdd, xi_relTo, xb_set_app]
  rw [show 95 + (vsm2_hB i H_GET_PROP).length = 91 + 4 + (vsm2_hB i H_GET_PROP).length by omega,
    vsm2_relTo_H]
  simp only [xiGpB, xiIcB, xiGpHitB, List.append_assoc]
  rfl

theorem xi_spMid_eq (i : JIn) (s : JS) :
    (jexec xiSpMid i s).2 = { s with buf := s.buf ++ xiSpB i } := by
  simp (config := { decide := true }) [xiSpMid, genIcCheck, patchAll, jexec_bind, jexec_emit, emitB, memB,
    modOf, rexOf, tagOf, MOV, SHIFTI, ALUI, ALU, TEST, LOAD32, STORE, ldB, T0, T1, R11, R10, RAX, RCX,
    RDX, RSI, RDI, TAG_OBJ, OBJ_OBJECT, ALU_CMP, ALU_ADD, SH_SHR, SH_SHL, le32, jexec_branchFwd_some,
    jexec_jumpFwd, jexec_patchHere, vsm2_jexec_callHelper H_SET_PROP i, xbSJ, IC_NEXT, IC_SLOT,
    OB_SLOTS, IC_SHAPE, OB_SHAPE, CC_NE, CC_E]
  simp only [Nat.add_assoc, Nat.reduceAdd, xi_relTo, xb_set_app]
  rw [show 94 + ((vsm2_hB i H_SET_PROP).length + 8) = 98 + 4 + (vsm2_hB i H_SET_PROP).length by omega,
    vsm2_relTo_H]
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

section
variable [G : EngineGS] [HG : HeapGS]

/-- `xjRes_rt`, also lending the globals (for the shapes and the inline-cache loans). -/
theorem xi_res_ic {ε : XJEnv} {Φ : Byte → IP} {ls st : List (BitVec 64)} {W : Nat} (hW : W + 8 ≤ xjW ε) :
    xjResM ε Φ ls st ⊢ slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W ∗ slots (ε.sp - 64#64) 1 ∗
      rtWorld ∗ joinSt ε.nj ∗ globalsInv ∗
      (slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗ rtWorld -∗
        joinSt ε.nj -∗ globalsInv -∗ xjResM ε Φ ls st) := by
  unfold xjResM xjRes0 xjStk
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

end SafeJIT.X86.Jit
