/-
`guard_int` (`0x40ca50`, `src/x86_64/jit.c` `guard_int(j, r, k)`): shared definitions, the
model equation, and byte/word access to the `struct J` arrays.

The body lemmas are stated for `sp = rsp₀ - 16` (`rsp₀` the entry `rsp`), so that the body's
`rsp` is `sp - 40` (six pushes and `sub rsp, 8`).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGuardBool

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The bytes of `guard_int`, `0x40ca50`–`0x40cba1`. -/
def xgiCode : List Byte :=
  [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x4c, 0x63, 0xea, 0x41, 0x54, 0x41, 0x89, 0xf4, 0x55, 0x53,
   0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08, 0x48, 0x8b, 0x87, 0x40, 0x01, 0x00, 0x00, 0x42, 0x80,
   0x3c, 0x28, 0x01, 0x75, 0x33, 0x6a, 0x00, 0x45, 0x89, 0xe0, 0x48, 0x89, 0xdf, 0x45, 0x31, 0xc9,
   0x41, 0x54, 0xb9, 0x63, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0xe8, 0x2d,
   0xf3, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x18, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0x41,
   0x5f, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0xe8, 0x13, 0xfe, 0xff, 0xff, 0x6a, 0x00, 0x31,
   0xd2, 0x45, 0x31, 0xc9, 0x6a, 0x0b, 0x41, 0xb8, 0x07, 0x00, 0x00, 0x00, 0xb9, 0x81, 0x00, 0x00,
   0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0x31, 0xed, 0x41, 0xbf, 0xf9, 0xff, 0x00, 0x00, 0xe8, 0xed,
   0xf2, 0xff, 0xff, 0x58, 0x5a, 0x45, 0x89, 0xfe, 0x89, 0xe9, 0x48, 0x63, 0x53, 0x10, 0x48, 0x8b,
   0x7b, 0x08, 0x41, 0xd3, 0xee, 0x3b, 0x53, 0x14, 0x74, 0x76, 0x8d, 0x42, 0x01, 0x83, 0xc5, 0x08,
   0x89, 0x43, 0x10, 0x44, 0x88, 0x34, 0x17, 0x83, 0xfd, 0x20, 0x75, 0xd9, 0x48, 0x63, 0xab, 0x38,
   0x01, 0x00, 0x00, 0x83, 0xfd, 0x40, 0x0f, 0x84, 0x8c, 0x00, 0x00, 0x00, 0x8d, 0x45, 0x01, 0xbe,
   0x05, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0x89, 0x83, 0x38, 0x01, 0x00, 0x00, 0xe8, 0x2e, 0xef,
   0xff, 0xff, 0x89, 0x44, 0xab, 0x38, 0x83, 0x83, 0x3c, 0x01, 0x00, 0x00, 0x01, 0x48, 0x8b, 0x83,
   0x40, 0x01, 0x00, 0x00, 0x42, 0xc6, 0x04, 0x28, 0x01, 0x48, 0x8b, 0x83, 0x48, 0x01, 0x00, 0x00,
   0x4a, 0x63, 0x04, 0xa8, 0x85, 0xc0, 0x0f, 0x88, 0x29, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x93, 0x50,
   0x01, 0x00, 0x00, 0xc6, 0x04, 0x02, 0x01, 0xe9, 0x19, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00,
   0x85, 0xd2, 0x74, 0x24, 0x01, 0xd2, 0x48, 0x63, 0xf2, 0x89, 0x53, 0x14, 0xe8, 0x3f, 0x96, 0xff,
   0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0x48, 0x89, 0xc7, 0xe9, 0x69, 0xff, 0xff,
   0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10,
   0x00, 0x00, 0xeb, 0xd5, 0x0f, 0x1f, 0x40, 0x00, 0xc6, 0x83, 0x58, 0x01, 0x00, 0x00, 0x01, 0xeb,
   0x8c]

theorem xgi_code : textCode ⊢ codeAt 0x40ca50#64 xgiCode := textCode_code (by decide +kernel)

theorem xgi_bytesOf1 (b : BitVec 8) : bytesOf 1 (b : BitVec (8 * 1)) = [b] := by
  simp [bytesOf]

/-- One byte of a byte array. -/
theorem xgi_i32_cons (v : BitVec 32) (ws : List (BitVec 32)) : xjI32 (v :: ws) = bytesOf 4 v ++ xjI32 ws := by
  simp [xjI32]

theorem xgi_cons_split {pr : Perm} (b : Byte) (L : List Byte) (p : Addr) :
    bytesAt p pr (b :: L) ⊣⊢ bytesAt p pr [b] ∗ bytesAt (p + BitVec.ofNat 64 [b].length) pr L :=
  bytesQ_append [b] L p

theorem xgi_byte_at {pr : Perm} : ∀ (L : List Byte) (i : Nat) (p : Addr), i < L.length →
    bytesAt p pr L ⊢ bytesAt (p + BitVec.ofNat 64 i) pr (bytesOf 1 (L[i]! : BitVec (8 * 1))) ∗
      (∀ w : BitVec (8 * 1), bytesAt (p + BitVec.ofNat 64 i) pr (bytesOf 1 w) -∗ bytesAt p pr (L.set i w))
  | [], _, _, h => absurd h (by simp)
  | b :: L, 0, p, _ => by
    simp only [xgi_bytesOf1, List.set_cons_zero, BitVec.add_zero, List.getElem!_cons_zero]
    iintro H
    ihave ⟨H1, H2⟩ := (xgi_cons_split b L p).1 $$ H
    iframe H1
    iintro %w Hw
    iapply (xgi_cons_split w L p).2
    iframe Hw; iexact H2
  | b :: L, i + 1, p, h => by
    iintro H
    ihave ⟨H1, H2⟩ := (xgi_cons_split b L p).1 $$ H
    have e : p + BitVec.ofNat 64 [b].length + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 1) := by
      simp only [List.length_singleton]; rw [add_ofNat_add]; congr 2; omega
    ihave ⟨Hw, K⟩ := xgi_byte_at L i _ (by simp at h; omega) $$ H2
    rw [e]
    simp only [List.getElem!_cons_succ]
    iframe Hw
    iintro %w Hw
    ihave H2 := K $$ %w Hw
    simp only [List.cons_append, List.nil_append, List.set_cons_succ]
    iapply (xgi_cons_split b (L.set i w) p).2
    iframe H1; iexact H2

/-- One word of an `int` array. -/
theorem xgi_word_at {pr : Perm} : ∀ (ws : List (BitVec 32)) (i : Nat) (p : Addr), i < ws.length →
    bytesAt p pr (xjI32 ws) ⊢ bytesAt (p + BitVec.ofNat 64 (4 * i)) pr (bytesOf 4 ws[i]!) ∗
      (∀ w : BitVec 32, bytesAt (p + BitVec.ofNat 64 (4 * i)) pr (bytesOf 4 w) -∗ bytesAt p pr (xjI32 (ws.set i w)))
  | [], _, _, h => absurd h (by simp)
  | v :: ws, 0, p, _ => by
    simp only [xgi_i32_cons, List.set_cons_zero, Nat.mul_zero, BitVec.add_zero,
      List.getElem!_cons_zero]
    iintro H
    ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
    iframe H1
    iintro %w Hw
    iapply (bytesQ_append (bytesOf 4 w) _ p).2
    simp only [bytesOf_length]
    iframe Hw; iexact H2
  | v :: ws, i + 1, p, h => by
    simp only [xgi_i32_cons, List.set_cons_succ, List.getElem!_cons_succ]
    iintro H
    ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
    have e : p + BitVec.ofNat 64 (bytesOf 4 v).length + BitVec.ofNat 64 (4 * i) = p + BitVec.ofNat 64 (4 * (i + 1)) := by
      simp only [bytesOf_length]; rw [add_ofNat_add]; congr 2; omega
    ihave ⟨Hw, K⟩ := xgi_word_at ws i _ (by simp at h; omega) $$ H2
    rw [e]
    iframe Hw
    iintro %w Hw
    ihave H2 := K $$ %w Hw
    iapply (bytesQ_append (bytesOf 4 v) _ p).2
    iframe H1
    iexact H2

section model
open SafeJIT.X86.Jit

/-- `tag_of(r); cmp r11d, 0xfff9`. -/
def xgiHB (r : Nat) : List Byte := tagOfB r ++ emitB 0 0 0x81 7 false 11 0 ++ le32 (BitVec.ofInt 32 0xfff9)
/-- `movsxd r, r`. -/
def xgiMB (r : Nat) : List Byte := emitB 0 1 0x63 r false r 0

/-- `deopt_if(j, CC_NE)`. -/
def xgiDe (s : JS) : JS :=
  if s.guards.length = 64 then { s with failed := true }
  else { s with
    buf := s.buf ++ [0x0f, 0x85, 0, 0, 0, 0]
    guards := s.guards ++ [s.buf.length + 2]
    nguardsTotal := s.nguardsTotal + 1 }

/-- `refine(j, k, AT_INT)`. -/
def xgiRf (k : Nat) (s : JS) : JS :=
  if 0 ≤ s.ssrc.getD k (-1) then
    { s with stype := s.stype.set k 1, ltype := s.ltype.set (s.ssrc.getD k (-1)).toNat 1 }
  else { s with stype := s.stype.set k 1 }

/-- Append `bs` to the code buffer. -/
def xgiApp (s : JS) (bs : List Byte) : JS := { s with buf := s.buf ++ bs }

private theorem xgi_jexec_modify (g : JS → JS) (i : JIn) (s : JS) :
    jexec (modify g : JM PUnit) i s = ((), g s) := rfl

private theorem xgi_jexec_map {α β} (g : α → β) (m : JM α) (i : JIn) (s : JS) :
    jexec (g <$> m) i s = (g (jexec m i s).1, (jexec m i s).2) := rfl

theorem xgi_de_ty (s : JS) : (xgiDe s).stype = s.stype ∧ (xgiDe s).ssrc = s.ssrc ∧ (xgiDe s).ltype = s.ltype := by
  unfold xgiDe; split <;> exact ⟨rfl, rfl, rfl⟩

theorem xgi_jexec_de (i : JIn) (s : JS) : (jexec (deoptIf (some CC_NE)) i s).2 = xgiDe s := by
  unfold xgiDe
  split
  · rename_i h; simp [deoptIf, jexec_bind, h, fail, xgi_jexec_modify]
  · rename_i h
    simp [deoptIf, jexec_bind, h, xgi_jexec_modify, branchFwd, put8, len, le32, xgi_jexec_map, CC_NE]

theorem xgi_jexec_rf (k : Nat) (i : JIn) (s : JS) : (jexec (refine (k : Int) 1) i s).2 = xgiRf k s := by
  unfold xgiRf
  split
  · rename_i h; simp only [List.getD_eq_getElem?_getD] at h
    simp [refine, jexec_bind, xgi_jexec_modify, h]
  · rename_i h; simp only [List.getD_eq_getElem?_getD] at h
    simp [refine, jexec_bind, xgi_jexec_modify, h]

theorem xgi_jexec (r k : Nat) (i : JIn) (s : JS) :
    (jexec (guardInt r (k : Int)) i s).2 =
      if s.stype.getD k 0 = 1 then xgiApp s (xgiMB r)
      else xgiApp (xgiRf k (xgiDe (xgiApp s (xgiHB r)))) (xgiMB r) := by
  by_cases h : s.stype.getD k 0 = 1
  · rw [if_pos h]; simp only [List.getD_eq_getElem?_getD] at h
    simp [guardInt, stypeAt, jexec_bind, h, AT_INT, MOVSXD, jexec_emit, xgiMB, xgiApp]
  · rw [if_neg h]; simp only [List.getD_eq_getElem?_getD] at h
    simp [guardInt, stypeAt, jexec_bind, h, AT_INT, MOVSXD, jexec_emit, xgiMB, jexec_tagOf, ALUI,
      TAG_INT, put32, put8, le32, xgi_jexec_de, xgiHB, T0, ALU_CMP, xgi_jexec_rf, xgiApp, xgi_jexec_modify,
      xgi_de_ty, R11]
    try rfl
end model

/-- The body registers: `rsp = sp - 40`, `rbx = j`, `r13 = k`, `r12 = r`. -/
def xgiR (sp j : Addr) (k r : Nat) (f : Regs) : Prop :=
  Cfg f ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[3]! = j ∧ (f .GPR)[13]! = BitVec.ofNat 64 k ∧
    (f .GPR)[12]! = BitVec.ofNat 64 r

/-- Split the body scratch for a call: `a` low slots, the callee's `n` slots below the return
address, and the return-address slot `sp - 48`. -/
theorem xgi_open (sp b : Addr) (a n : Nat) (h : a + n = 36) (hb : b = sp - 48 - BitVec.ofNat 64 (8 * n)) :
    slots (sp - 336) 37 ⊣⊢ slots (sp - 336) a ∗ slots b n ∗ slots (sp - 48) 1 := by
  have e : 37 = a + (n + 1) := by omega
  rw [e]
  refine (slots_split (b := b) a (n + 1) (by subst hb; apply BitVec.eq_of_toNat_eq; simp; bv_omega)).trans ?_
  refine sep_congr .rfl (slots_split (b := sp - 48) n 1 (by subst hb; bv_omega))

section q
variable [J : SafeJIT.Sep.JitModel]

/-- The continuation of a body segment ending at a pc satisfying `Np` in state `s`. -/
def xgiQ (E : CoPset) (Φ : Byte → IP) (sp j pmp : Addr) (k r : Nat) (os : OS)
    (Np : BitVec 64 → Prop) (s : Jit.JS) : IP :=
  iprop(∀ f', ⌜xgiR sp j k r f' ∧ Np (f' .RIP)⌝ -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjSt j pmp s -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

theorem xgi_xjT {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjTypes j s.stype s.ssrc s.ltype ∗
      (∀ st ss lt, xjTypes j st ss lt -∗ xjSt j pmp { s with stype := st, ssrc := ss, ltype := lt }) := by
  unfold xjSt
  iintro ⟨%h, H1, H2, H3, H4, H5, HT, H6⟩
  iframe HT
  iintro %st %ss %lt HT
  iframe
  ipureintro; exact h

theorem xgi_xjB {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjBuf j s.buf ∗ (∀ bs, xjBuf j bs -∗ xjSt j pmp { s with buf := bs }) := by
  unfold xjSt
  iintro ⟨%h, H1, H2, H3, H4, H5, HT, H6⟩
  iframe H1
  iintro %bs H1
  iframe
  ipureintro; exact h
end q

theorem xgi_xjGF {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjBuf j s.buf ∗ xjGuards j s.guards s.nguardsTotal ∗ xjFailed j s.failed ∗
      (∀ bs gs t b, xjBuf j bs -∗ xjGuards j gs t -∗ xjFailed j b -∗
        xjSt j pmp { s with buf := bs, guards := gs, nguardsTotal := t, failed := b }) := by
  unfold xjSt
  iintro ⟨%h, H1, H2, H3, H4, H5, HT, H6⟩
  iframe H1; iframe H5; iframe H6
  iintro %bs %gs %t %b H1 H5 H6
  iframe
  ipureintro; exact h

end SafeJIT.X86.Sep
