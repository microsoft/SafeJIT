/-
`guard_array.constprop.0` (`0x40d160`, `src/x86_64/jit.c` `guard_array(j, RDI, k)`): shared
definitions, byte/word access to the `struct J` arrays, and the two epilogues.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.PutBase
import SafeJITX86.Jit.Intf.XGen

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `guard_array.constprop.0`, `0x40d160`–`0x40d484`. -/
def xgaCode : List Byte :=
  [0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x4c, 0x63, 0xe6, 0x55, 0x53, 0x48, 0x8b, 0x87, 0x40, 0x01,
   0x00, 0x00, 0x48, 0x89, 0xfb, 0x42, 0x80, 0x3c, 0x20, 0x04, 0x0f, 0x85, 0xa0, 0x00, 0x00, 0x00,
   0x6a, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0x6a, 0x07, 0x45, 0x31,
   0xc9, 0x41, 0xb8, 0x04, 0x00, 0x00, 0x00, 0xb9, 0xc1, 0x00, 0x00, 0x00, 0xe8, 0x1f, 0xec, 0xff,
   0xff, 0x5e, 0x48, 0x63, 0x53, 0x10, 0x5f, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0x20, 0x02, 0x00, 0x00,
   0x48, 0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x05, 0x00, 0x00, 0x00,
   0x31, 0xf6, 0x89, 0x4b, 0x10, 0x48, 0x89, 0xdf, 0xb9, 0xc1, 0x00, 0x00, 0x00, 0xc6, 0x04, 0x10,
   0x10, 0xba, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x00, 0x6a, 0x07, 0xe8, 0xe1, 0xeb, 0xff, 0xff, 0x58,
   0x48, 0x63, 0x53, 0x10, 0x59, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0xba, 0x01, 0x00, 0x00, 0x48, 0x8b,
   0x43, 0x08, 0x8d, 0x4a, 0x01, 0x89, 0x4b, 0x10, 0xc6, 0x04, 0x10, 0x10, 0x48, 0x8b, 0x83, 0x40,
   0x01, 0x00, 0x00, 0x42, 0x80, 0x3c, 0x20, 0x04, 0x0f, 0x85, 0xd2, 0x00, 0x00, 0x00, 0x5b, 0x5d,
   0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0xc3, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xbe, 0x07, 0x00, 0x00, 0x00, 0x31, 0xed, 0x41, 0xbe, 0xfc, 0xff, 0x00, 0x00, 0xe8, 0x8e, 0xf6,
   0xff, 0xff, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x07, 0x00, 0x00, 0x00, 0x6a, 0x0b, 0xb9,
   0x81, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0x70, 0xeb, 0xff, 0xff,
   0x41, 0x58, 0x41, 0x59, 0x45, 0x89, 0xf5, 0x89, 0xe9, 0x48, 0x63, 0x53, 0x10, 0x48, 0x8b, 0x7b,
   0x08, 0x41, 0xd3, 0xed, 0x3b, 0x53, 0x14, 0x74, 0x4f, 0x8d, 0x42, 0x01, 0x83, 0xc5, 0x08, 0x89,
   0x43, 0x10, 0x44, 0x88, 0x2c, 0x17, 0x83, 0xfd, 0x20, 0x75, 0xd9, 0x48, 0x63, 0xab, 0x38, 0x01,
   0x00, 0x00, 0x83, 0xfd, 0x40, 0x0f, 0x84, 0xb5, 0x01, 0x00, 0x00, 0x8d, 0x45, 0x01, 0xbe, 0x05,
   0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0x89, 0x83, 0x38, 0x01, 0x00, 0x00, 0xe8, 0xaf, 0xe7, 0xff,
   0xff, 0x89, 0x44, 0xab, 0x38, 0x83, 0x83, 0x3c, 0x01, 0x00, 0x00, 0x01, 0xe9, 0xcf, 0xfe, 0xff,
   0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x85, 0xd2, 0x0f, 0x84, 0x40, 0x01, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0x89, 0x53, 0x14, 0xe8, 0xe3, 0xc3, 0xff, 0xff, 0x48, 0x63, 0x53,
   0x10, 0x48, 0x89, 0x43, 0x08, 0x48, 0x89, 0xc7, 0xeb, 0x8f, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x6a, 0x00, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0x31, 0xd2,
   0x6a, 0x07, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0xbf, 0xea, 0xff,
   0xff, 0x6a, 0x00, 0x31, 0xd2, 0x45, 0x31, 0xc9, 0x6a, 0x0b, 0x41, 0xb8, 0x07, 0x00, 0x00, 0x00,
   0xb9, 0x83, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0xa1, 0xea, 0xff, 0xff, 0x48,
   0x63, 0x53, 0x10, 0x48, 0x83, 0xc4, 0x20, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0x20, 0x01, 0x00, 0x00,
   0x48, 0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01, 0x89, 0x4b, 0x10, 0xc6, 0x04, 0x10, 0x01, 0x48, 0x63,
   0xab, 0x38, 0x01, 0x00, 0x00, 0x83, 0xfd, 0x40, 0x0f, 0x84, 0xe2, 0x00, 0x00, 0x00, 0x8d, 0x45,
   0x01, 0xbe, 0x05, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0x89, 0x83, 0x38, 0x01, 0x00, 0x00, 0xe8,
   0xec, 0xe6, 0xff, 0xff, 0x89, 0x44, 0xab, 0x38, 0x83, 0x83, 0x3c, 0x01, 0x00, 0x00, 0x01, 0x48,
   0x8b, 0x83, 0x40, 0x01, 0x00, 0x00, 0x42, 0xc6, 0x04, 0x20, 0x04, 0x48, 0x8b, 0x83, 0x48, 0x01,
   0x00, 0x00, 0x4a, 0x63, 0x04, 0xa0, 0x85, 0xc0, 0x0f, 0x88, 0x80, 0xfe, 0xff, 0xff, 0x48, 0x8b,
   0x93, 0x50, 0x01, 0x00, 0x00, 0xc6, 0x04, 0x02, 0x04, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41,
   0x5e, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x85, 0xd2, 0x75, 0x74, 0xbe, 0x00, 0x10, 0x00,
   0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53, 0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0xee, 0xc2,
   0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0xe9, 0x23, 0xfe, 0xff, 0xff, 0x90,
   0x85, 0xd2, 0x75, 0x3c, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53,
   0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0xc6, 0xc2, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89,
   0x43, 0x08, 0xe9, 0xbd, 0xfd, 0xff, 0xff, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0xe9, 0xb6, 0xfe, 0xff, 0xff, 0x90,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xc7, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0x8f, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xc6, 0x83, 0x58, 0x01, 0x00, 0x00, 0x01, 0xe9, 0x33, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00,
   0xc6, 0x83, 0x58, 0x01, 0x00, 0x00, 0x01, 0xe9, 0x34, 0xfd, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00,
   0x85, 0xd2, 0x74, 0x24, 0x01, 0xd2, 0x48, 0x63, 0xf2, 0x89, 0x53, 0x14, 0x48, 0x8b, 0x7b, 0x08,
   0xe8, 0x4b, 0xc2, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0xe9, 0xc2, 0xfe,
   0xff, 0xff, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10,
   0x00, 0x00, 0xeb, 0xd5]

variable [G : EngineGS] {E : CoPset} {Φ : Byte → IP}

theorem xga_code : textCode ⊢ codeAt 0x40d160#64 xgaCode := textCode_code (by decide +kernel)

theorem xga_bytesOf1 (b : BitVec 8) : bytesOf 1 (b : BitVec (8 * 1)) = [b] := by
  simp [bytesOf]

/-- One byte of a byte array. -/
theorem xga_i32_cons (v : BitVec 32) (ws : List (BitVec 32)) : xjI32 (v :: ws) = bytesOf 4 v ++ xjI32 ws := by
  simp [xjI32]

theorem xga_cons_split {pr : Perm} (b : Byte) (L : List Byte) (p : Addr) :
    bytesAt p pr (b :: L) ⊣⊢ bytesAt p pr [b] ∗ bytesAt (p + BitVec.ofNat 64 [b].length) pr L :=
  bytesQ_append [b] L p

theorem xga_byte_at {pr : Perm} : ∀ (L : List Byte) (i : Nat) (p : Addr), i < L.length →
    bytesAt p pr L ⊢ bytesAt (p + BitVec.ofNat 64 i) pr (bytesOf 1 (L[i]! : BitVec (8 * 1))) ∗
      (∀ w : BitVec (8 * 1), bytesAt (p + BitVec.ofNat 64 i) pr (bytesOf 1 w) -∗ bytesAt p pr (L.set i w))
  | [], _, _, h => absurd h (by simp)
  | b :: L, 0, p, _ => by
    simp only [xga_bytesOf1, List.set_cons_zero, BitVec.add_zero, List.getElem!_cons_zero]
    iintro H
    ihave ⟨H1, H2⟩ := (xga_cons_split b L p).1 $$ H
    iframe H1
    iintro %w Hw
    iapply (xga_cons_split w L p).2
    iframe Hw; iexact H2
  | b :: L, i + 1, p, h => by
    iintro H
    ihave ⟨H1, H2⟩ := (xga_cons_split b L p).1 $$ H
    have e : p + BitVec.ofNat 64 [b].length + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 1) := by
      simp only [List.length_singleton]; rw [add_ofNat_add]; congr 2; omega
    ihave ⟨Hw, K⟩ := xga_byte_at L i _ (by simp at h; omega) $$ H2
    rw [e]
    simp only [List.getElem!_cons_succ]
    iframe Hw
    iintro %w Hw
    ihave H2 := K $$ %w Hw
    simp only [List.cons_append, List.nil_append, List.set_cons_succ]
    iapply (xga_cons_split b (L.set i w) p).2
    iframe H1; iexact H2

/-- One word of an `int` array. -/
theorem xga_word_at {pr : Perm} : ∀ (ws : List (BitVec 32)) (i : Nat) (p : Addr), i < ws.length →
    bytesAt p pr (xjI32 ws) ⊢ bytesAt (p + BitVec.ofNat 64 (4 * i)) pr (bytesOf 4 ws[i]!) ∗
      (∀ w : BitVec 32, bytesAt (p + BitVec.ofNat 64 (4 * i)) pr (bytesOf 4 w) -∗ bytesAt p pr (xjI32 (ws.set i w)))
  | [], _, _, h => absurd h (by simp)
  | v :: ws, 0, p, _ => by
    simp only [xga_i32_cons, List.set_cons_zero, Nat.mul_zero, BitVec.add_zero,
      List.getElem!_cons_zero]
    iintro H
    ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
    iframe H1
    iintro %w Hw
    iapply (bytesQ_append (bytesOf 4 w) _ p).2
    simp only [bytesOf_length]
    iframe Hw; iexact H2
  | v :: ws, i + 1, p, h => by
    simp only [xga_i32_cons, List.set_cons_succ, List.getElem!_cons_succ]
    iintro H
    ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
    have e : p + BitVec.ofNat 64 (bytesOf 4 v).length + BitVec.ofNat 64 (4 * i) = p + BitVec.ofNat 64 (4 * (i + 1)) := by
      simp only [bytesOf_length]; rw [add_ofNat_add]; congr 2; omega
    ihave ⟨Hw, K⟩ := xga_word_at ws i _ (by simp at h; omega) $$ H2
    rw [e]
    iframe Hw
    iintro %w Hw
    ihave H2 := K $$ %w Hw
    iapply (bytesQ_append (bytesOf 4 v) _ p).2
    iframe H1
    iexact H2

section model
open SafeJIT.X86.Jit

/-- `shl rdi, 16; shr rdi, 16`. -/
def xgaShB : List Byte := emitB 0 1 0xc1 4 false 7 0 ++ [0x10] ++ emitB 0 1 0xc1 5 false 7 0 ++ [0x10]
/-- `tag_of(rdi); cmp r11d, 0xfffc`. -/
def xgaHB : List Byte := tagOfB 7 ++ emitB 0 0 0x81 7 false 11 0 ++ le32 (BitVec.ofInt 32 0xfffc)
/-- `mov r11d, [rdi]; cmp r11d, 1`. -/
def xgaTB : List Byte := emitB 0 0 0x8b 11 true 7 0 ++ emitB 0 0 0x83 7 false 11 0 ++ [1]

/-- `deopt_if(j, CC_NE)`. -/
def xgaDe (s : JS) : JS :=
  if s.guards.length = 64 then { s with failed := true }
  else { s with
    buf := s.buf ++ [0x0f, 0x85, 0, 0, 0, 0]
    guards := s.guards ++ [s.buf.length + 2]
    nguardsTotal := s.nguardsTotal + 1 }

/-- `refine(j, k, AT_ARRAY)`. -/
def xgaRf (k : Nat) (s : JS) : JS :=
  if 0 ≤ s.ssrc.getD k (-1) then
    { s with stype := s.stype.set k 4, ltype := s.ltype.set (s.ssrc.getD k (-1)).toNat 4 }
  else { s with stype := s.stype.set k 4 }

/-- Append `bs` to the code buffer. -/
def xgaApp (s : JS) (bs : List Byte) : JS := { s with buf := s.buf ++ bs }

/-- The state after the first (tag) guard. -/
def xgaS1 (s : JS) : JS := xgaDe (xgaApp s xgaHB)

private theorem xga_jexec_map {α β} (g : α → β) (m : JM α) (i : JIn) (s : JS) :
    jexec (g <$> m) i s = (g (jexec m i s).1, (jexec m i s).2) := rfl

theorem xga_de_ty (s : JS) : (xgaDe s).stype = s.stype ∧ (xgaDe s).ssrc = s.ssrc ∧ (xgaDe s).ltype = s.ltype := by
  unfold xgaDe; split <;> exact ⟨rfl, rfl, rfl⟩

private theorem xga_jexec_modify (g : JS → JS) (i : JIn) (s : JS) :
    jexec (modify g : JM PUnit) i s = ((), g s) := rfl

theorem xga_jexec_de (i : JIn) (s : JS) : (jexec (deoptIf (some CC_NE)) i s).2 = xgaDe s := by
  unfold xgaDe
  split
  · rename_i h; simp [deoptIf, jexec_bind, h, fail, xga_jexec_modify]
  · rename_i h
    simp [deoptIf, jexec_bind, h, xga_jexec_modify, branchFwd, put8, len, le32, xga_jexec_map, CC_NE]

theorem xga_jexec_rf (k : Nat) (i : JIn) (s : JS) : (jexec (refine (k : Int) 4) i s).2 = xgaRf k s := by
  unfold xgaRf
  split
  · rename_i h; simp only [List.getD_eq_getElem?_getD] at h
    simp [refine, jexec_bind, xga_jexec_modify, h]
  · rename_i h; simp only [List.getD_eq_getElem?_getD] at h
    simp [refine, jexec_bind, xga_jexec_modify, h]

theorem xga_jexec (k : Nat) (i : JIn) (s : JS) :
    (jexec (guardArray RDI (k : Int)) i s).2 =
      if s.stype.getD k 0 = 4 then xgaApp s xgaShB
      else xgaRf k (xgaDe (xgaApp (xgaS1 s) (xgaShB ++ xgaTB))) := by
  have hdS : ∀ t : JS, (xgaDe t).stype = t.stype := by intro t; unfold xgaDe; split <;> rfl
  by_cases h : s.stype.getD k 0 = 4
  · rw [if_pos h]; simp only [List.getD_eq_getElem?_getD] at h
    simp [guardArray, stypeAt, jexec_bind, h, AT_ARRAY, SHIFTI, jexec_emit, xgaShB, RDI, SH_SHL, SH_SHR, xgaApp]
  · rw [if_neg h]; simp only [List.getD_eq_getElem?_getD] at h
    simp [guardArray, stypeAt, jexec_bind, h, AT_ARRAY, SHIFTI, jexec_emit, xgaShB, RDI, SH_SHL, SH_SHR,
      jexec_tagOf, ALUI, TAG_OBJ, OBJ_ARRAY, LOAD32, AR_TYPE, xga_jexec_de, hdS, xgaHB, xgaTB, T0, ALU_CMP,
      xga_jexec_rf, xgaApp, xgaS1, xga_jexec_modify, xga_de_ty]
    rfl
end model

/-- The body registers: `rsp = sp - 40` (five pushes), `rbx = j`, `r12 = k`, `r15` unchanged. -/
def xgaR (sp j : Addr) (k : Nat) (r15 : BitVec 64) (f : Regs) : Prop :=
  Cfg f ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[3]! = j ∧ (f .GPR)[12]! = BitVec.ofNat 64 k ∧ (f .GPR)[15]! = r15

/-- Split the body scratch for a call: `a` low slots, the callee's `n` slots below the return
address, and the return-address slot `sp - 48`. -/
theorem xga_open (sp b : Addr) (a n : Nat) (h : a + n = 36) (hb : b = sp - 48 - BitVec.ofNat 64 (8 * n)) :
    slots (sp - 336) 37 ⊣⊢ slots (sp - 336) a ∗ slots b n ∗ slots (sp - 48) 1 := by
  have e : 37 = a + (n + 1) := by omega
  rw [e]
  refine (slots_split (b := b) a (n + 1) (by subst hb; apply BitVec.eq_of_toNat_eq; simp; bv_omega)).trans ?_
  refine sep_congr .rfl (slots_split (b := sp - 48) n 1 (by subst hb; bv_omega))

section q
variable [J : SafeJIT.Sep.JitModel]

/-- The continuation of a body segment ending at a pc satisfying `Np` in state `s`. -/
def xgaQ (E : CoPset) (Φ : Byte → IP) (sp j pmp : Addr) (k : Nat) (r15 : BitVec 64) (os : OS)
    (Np : BitVec 64 → Prop) (s : Jit.JS) : IP :=
  iprop(∀ f', ⌜xgaR sp j k r15 f' ∧ Np (f' .RIP)⌝ -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjSt j pmp s -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

theorem xga_xjT {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjTypes j s.stype s.ssrc s.ltype ∗
      (∀ st ss lt, xjTypes j st ss lt -∗ xjSt j pmp { s with stype := st, ssrc := ss, ltype := lt }) := by
  unfold xjSt
  iintro ⟨%h, H1, H2, H3, H4, H5, HT, H6⟩
  iframe HT
  iintro %st %ss %lt HT
  iframe
  ipureintro; exact h

theorem xga_xjB {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjBuf j s.buf ∗ (∀ bs, xjBuf j bs -∗ xjSt j pmp { s with buf := bs }) := by
  unfold xjSt
  iintro ⟨%h, H1, H2, H3, H4, H5, HT, H6⟩
  iframe H1
  iintro %bs H1
  iframe
  ipureintro; exact h
end q

section epi
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxHeartbeats 8000000 in
/-- The two epilogues (`0x40d20e`, `0x40d399`): `pop rbx; pop rbp; pop r12; pop r13; pop r14; ret`. -/
theorem xga_end {Gr : Vector (BitVec 64) 16} {f : Regs} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d20e#64 ∨ f .RIP = 0x40d399#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40d160#64 xgaCode -∗
      bytesAt (sp - 40) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesAt (sp - 32) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[14]!) -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 40) 5 -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc S4 S3 S2 S1 S0 Hra K
  rcases hrip with hrip | hrip <;> (
  xstep Hc with S4 (v := Gr[3]!)
  all_goals try (rw [h4])
  all_goals try mside
  have e1 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g2 : G2[4]! = sp - 32 := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  xstep Hc with S3 (v := Gr[5]!)
  all_goals try (rw [g2])
  all_goals try mside
  have e2 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g3 : G3[4]! = sp - 24 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g2]; bv_omega
  xstep Hc with S2 (v := Gr[12]!)
  all_goals try (rw [g3])
  all_goals try mside
  have e3 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have g4 : G4[4]! = sp - 16 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g3]; bv_omega
  xstep Hc with S1 (v := Gr[13]!)
  all_goals try (rw [g4])
  all_goals try mside
  have e4 := hgpr
  generalize hG5 : f .GPR = G5 at *
  have g5 : G5[4]! = sp - 8 := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g4]; bv_omega
  xstep Hc with S0 (v := Gr[14]!)
  all_goals try (rw [g5])
  all_goals try mside
  have e5 := hgpr
  generalize hG6 : f .GPR = G6 at *
  have g6 : G6[4]! = sp := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g5]; bv_omega
  xstep Hc with Hra (v := ra)
  all_goals try (rw [g6])
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g6]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e5, e4, e3, e2, e1, h15]
  ihave S0 := ptsN_of_bytes $$ S0
  ihave S0 := slots_of_ptsN $$ S0
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S2 := slots_of_ptsN $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave S4 := ptsN_of_bytes $$ S4
  ihave S4 := slots_of_ptsN $$ S4
  ihave S := slots_cat 1 1 (b := sp - 32) (by bv_omega) $$ S4 S3
  ihave S := slots_cat 2 1 (b := sp - 24) (by bv_omega) $$ S S2
  ihave S := slots_cat 3 1 (b := sp - 16) (by bv_omega) $$ S S1
  ihave S := slots_cat 4 1 (b := sp - 8) (by bv_omega) $$ S S0
  iapply K $$ %f %hret S Hra)
end epi

end SafeJIT.X86.Sep
