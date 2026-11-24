import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.Put8
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `guard_array` (`src/x86_64/jit.c`): the code bytes, and the inlined `put32(j, 0xfffc)` loop
(`0x40e4c0`), one iteration per byte with an inlined `put8` (fast path `xga_st`, grow path
`xga_grow`). Adapted from `LoadDoubleLoop` (counter `r14`, constant `r15`, byte in `ecx`,
preserved `rbx`, `rbp`, `r12`, `r13`); the grow path spills `ecx` to `0xc(%rsp)` across
`xrealloc`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `guard_array`, `0x40e3c0`–`0x40f7f0`. -/
def xgaCode : List Byte :=
  [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x4c, 0x63, 0xea, 0x41, 0x54, 0x4d, 0x89, 0xec, 0x55, 0x89,
   0xf5, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x18, 0x48, 0x8b, 0x87, 0x40, 0x01, 0x00, 0x00,
   0x42, 0x80, 0x3c, 0x28, 0x04, 0x0f, 0x85, 0xa5, 0x00, 0x00, 0x00, 0x6a, 0x00, 0xba, 0x01, 0x00,
   0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0x55, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x04, 0x00, 0x00,
   0x00, 0xb9, 0xc1, 0x00, 0x00, 0x00, 0xe8, 0x15, 0xdf, 0xff, 0xff, 0x5e, 0x48, 0x63, 0x53, 0x10,
   0x5f, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0xd6, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x43, 0x08, 0x8d, 0x4a,
   0x01, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x05, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x89, 0x4b, 0x10, 0x48,
   0x89, 0xdf, 0xb9, 0xc1, 0x00, 0x00, 0x00, 0xc6, 0x04, 0x10, 0x10, 0xba, 0x01, 0x00, 0x00, 0x00,
   0x6a, 0x00, 0x55, 0xe8, 0xd8, 0xde, 0xff, 0xff, 0x58, 0x48, 0x63, 0x53, 0x10, 0x59, 0x3b, 0x53,
   0x14, 0x0f, 0x84, 0x69, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01, 0x89, 0x4b,
   0x10, 0xc6, 0x04, 0x10, 0x10, 0x48, 0x8b, 0x83, 0x40, 0x01, 0x00, 0x00, 0x42, 0x80, 0x3c, 0x28,
   0x04, 0x0f, 0x85, 0xb9, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x18, 0x5b, 0x5d, 0x41, 0x5c, 0x41,
   0x5d, 0x41, 0x5e, 0x41, 0x5f, 0xc3, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xe8, 0xdb, 0xec, 0xff, 0xff, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x07, 0x00, 0x00, 0x00,
   0x6a, 0x0b, 0xb9, 0x81, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0x45, 0x31,
   0xf6, 0x41, 0xbf, 0xfc, 0xff, 0x00, 0x00, 0xe8, 0x64, 0xde, 0xff, 0xff, 0x41, 0x58, 0x41, 0x59,
   0x44, 0x89, 0xf1, 0x44, 0x89, 0xf8, 0x48, 0x63, 0x53, 0x10, 0x48, 0x8b, 0x7b, 0x08, 0xd3, 0xe8,
   0x89, 0xc1, 0x3b, 0x53, 0x14, 0x74, 0x29, 0x8d, 0x42, 0x01, 0x41, 0x83, 0xc6, 0x08, 0x89, 0x43,
   0x10, 0x88, 0x0c, 0x17, 0x41, 0x83, 0xfe, 0x20, 0x75, 0xd6, 0xbe, 0x05, 0x00, 0x00, 0x00, 0x48,
   0x89, 0xdf, 0xe8, 0xa9, 0xdc, 0xff, 0xff, 0xe9, 0xef, 0xfe, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00,
   0x85, 0xd2, 0x0f, 0x84, 0x18, 0x01, 0x00, 0x00, 0x01, 0xd2, 0x48, 0x63, 0xf2, 0x89, 0x53, 0x14,
   0x89, 0x4c, 0x24, 0x0c, 0xe8, 0x97, 0x7c, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x8b, 0x4c, 0x24,
   0x0c, 0x48, 0x89, 0x43, 0x08, 0x48, 0x89, 0xc7, 0xeb, 0xad, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x6a, 0x00, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0x31, 0xd2,
   0x55, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0xd0, 0xdd, 0xff, 0xff,
   0x6a, 0x00, 0x31, 0xd2, 0x45, 0x31, 0xc9, 0x6a, 0x0b, 0x41, 0xb8, 0x07, 0x00, 0x00, 0x00, 0xb9,
   0x83, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0xb2, 0xdd, 0xff, 0xff, 0x48, 0x63,
   0x53, 0x10, 0x48, 0x83, 0xc4, 0x20, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0xd1, 0x00, 0x00, 0x00, 0x48,
   0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01, 0x48, 0x89, 0xdf, 0xbe, 0x05, 0x00, 0x00, 0x00, 0x89, 0x4b,
   0x10, 0xc6, 0x04, 0x10, 0x01, 0xe8, 0x06, 0xdc, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x18, 0x44, 0x89,
   0xe6, 0x48, 0x89, 0xdf, 0xba, 0x04, 0x00, 0x00, 0x00, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41,
   0x5e, 0x41, 0x5f, 0xe9, 0x18, 0xd4, 0xff, 0xff, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x85, 0xd2, 0x75, 0x7c, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53,
   0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0xd6, 0x7b, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89,
   0x43, 0x08, 0xe9, 0x74, 0xfe, 0xff, 0xff, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x85, 0xd2, 0x75, 0x3c, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53,
   0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0xa6, 0x7b, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89,
   0x43, 0x08, 0xe9, 0x07, 0xfe, 0xff, 0xff, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0xe9, 0xde, 0xfe, 0xff, 0xff, 0x90,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xc7, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0x87, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x85, 0xd2, 0x74, 0x24, 0x01, 0xd2, 0x48, 0x63, 0xf2, 0x89, 0x53, 0x14, 0x48, 0x8b, 0x7b, 0x08,
   0xe8, 0x4b, 0x7b, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0xe9, 0x11, 0xff,
   0xff, 0xff, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10,
   0x00, 0x00, 0xeb, 0xd5, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x90]

variable [G : EngineGS]

theorem xgaCode_code : textCode ⊢ codeAt 0x40e3c0#64 xgaCode := textCode_code (by decide +kernel)

theorem xga_b8 (a b : BitVec 32) : bytesOf 8 (b ++ a) = bytesOf 4 a ++ bytesOf 4 b := by
  simp only [bytesOf, Nat.reduceMul, List.cons_append, List.nil_append, List.cons.injEq]
  and_intros <;> first | trivial | bv_decide

/-- Open a slot as two 4-byte halves. -/
theorem xga_spill_open {a : Addr} :
    slots a 1 ⊢ ∃ lo hi : BitVec 32, bytesAt a rwPerm (bytesOf 4 lo) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 hi) := by
  iintro L
  ihave ⟨⟨%w, L⟩, -⟩ := slots_succ.1 $$ L
  have hw : w = w.extractLsb' 32 32 ++ w.extractLsb' 0 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split <;> simp_all <;> congr 1 <;> omega
  rw [ptsN_eq_bytes, hw, xga_b8]
  have hs := bytesQ_append (dq := .own 1) (p := rwPerm) (bytesOf 4 (w.extractLsb' 0 32))
    (bytesOf 4 (w.extractLsb' 32 32)) a
  rw [bytesOf_length] at hs
  ihave ⟨L1, L2⟩ := hs.1 $$ L
  iexists w.extractLsb' 0 32, w.extractLsb' 32 32
  iframe L1
  iexact L2

/-- Close two 4-byte halves into a slot. -/
theorem xga_spill_close {a : Addr} {lo hi : BitVec 32} :
    bytesAt a rwPerm (bytesOf 4 lo) ∗ bytesAt (a + 4#64) rwPerm (bytesOf 4 hi) ⊢ slots a 1 := by
  iintro ⟨L, H⟩
  iapply slots_succ.2
  isplitl [L H]
  · iexists hi ++ lo
    rw [ptsN_eq_bytes, xga_b8]
    have hs := bytesQ_append (dq := .own 1) (p := rwPerm) (bytesOf 4 lo) (bytesOf 4 hi) a
    rw [bytesOf_length] at hs
    iapply hs.2
    iframe L
    iexact H
  iapply slots_zero

/-- Byte `i` of `le32 0xfffc`. -/
def xgaB (i : Nat) : Byte := (BitVec.ofNat 32 (0xfffc >>> (8 * i))).setWidth 8

/-- The registers at the head of iteration `i` of the loop (after the loop: `0x40e4ea`). -/
def xgaL (c j a5 a12 a13 : Addr) (i : Nat) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = (if i < 4 then 0x40e4c0#64 else 0x40e4ea#64) ∧ (f .GPR)[4]! = c ∧
    (f .GPR)[3]! = j ∧ (f .GPR)[5]! = a5 ∧ (f .GPR)[12]! = a12 ∧ (f .GPR)[13]! = a13 ∧
    (f .GPR)[14]! = BitVec.ofNat 64 (8 * i) ∧ (f .GPR)[15]! = 0xfffc#64

/-- The continuation of one iteration. -/
abbrev xgaK (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (m : Nat) (c a5 a12 a13 : Addr) (i : Nat) (s : Jit.JS) : IP :=
  iprop(∀ f', ⌜xgaL c e.j a5 a12 a13 (i + 1) f'⌝ -∗ xgW e m c { s with buf := s.buf ++ [xgaB i] } -∗
    slots (c + 8) 1 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxHeartbeats 16000000 in
/-- The fast path of the `put8` from `0x40e4d7` (`rdi` the buffer, `rdx` its length). -/
theorem xga_st {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c a5 a12 a13 b : Addr} {cap i : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e4d7#64) (h4 : (f .GPR)[4]! = c) (h3 : (f .GPR)[3]! = e.j)
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (h5 : (f .GPR)[5]! = a5) (h12 : (f .GPR)[12]! = a12) (h13 : (f .GPR)[13]! = a13)
    (h14 : (f .GPR)[14]! = BitVec.ofNat 64 (8 * i))
    (h1 : (f .GPR)[1]!.setWidth 8 = xgaB i) (h15 : (f .GPR)[15]! = 0xfffc#64) (hi : i < 4)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40e3c0#64 xgaCode -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      (∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
        xgW e m c { s with buf := bs }) -∗
      slots (c + 8) 1 -∗ xgaK e Φ E m c a5 a12 a13 i s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hos Hpb Hlen Hcap Bc Cl Sp K
  generalize hG : f .GPR = G0 at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%eax; add $8,%r14d
  xstep Hc
  have hr14 : gpr32 f 14 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [h14]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hr14] at hgpr
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (s.buf.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 0 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- mov %eax,0x10(%rbx)
  rw [ptsN_eq_bytes 4 (e.j + 16#64) _]
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try (rw [hl])
  all_goals try pside
  -- mov %cl,(%rdi,%rdx,1)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (G0[1]!.setWidth 8))
  all_goals try (first | rw [h7, h2] | (xreg; rw [h7, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  rw [show G0[1]!.setWidth 8 = xgaB i from h1]
  ihave Bc := Kc $$ Hb
  rw [← xg8_byte]
  subst hl1
  ihave Hbuf := xg8_close_buf (j := e.j) (b := b) (bs := s.buf ++ [xgaB i]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [xgaB i]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [xgaB i]) %(by simp) Hs Hos Hbuf
  -- cmp $0x20,%r14d; jne
  have hr14b : gpr32 f 14 = BitVec.ofNat 32 (8 * (i + 1)) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  xstep Hc
  rw [hr14b] at hrip
  have hr : f .RIP = if i + 1 < 4 then 0x40e4c0#64 else 0x40e4ea#64 := by
    rw [hrip]; obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  iapply K $$ %f %⟨hcfg, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ HW Sp
  all_goals rw [hgpr]
  all_goals simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try assumption
  apply BitVec.eq_of_toNat_eq; simp <;> omega

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The grow path of the `put8` from `0x40e50d` (`edx = esi = nc` the new capacity, `rdi` the
old buffer): store the capacity, spill `ecx`, `xrealloc`, reload, and back to `xga_st`. -/
theorem xga_grow {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c a5 a12 a13 b : Addr} {nc i : Nat} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e50d#64) (h4 : (f .GPR)[4]! = c) (h3 : (f .GPR)[3]! = e.j)
    (h7 : (f .GPR)[7]! = b)
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h5 : (f .GPR)[5]! = a5) (h12 : (f .GPR)[12]! = a12) (h13 : (f .GPR)[13]! = a13)
    (h14 : (f .GPR)[14]! = BitVec.ofNat 64 (8 * i))
    (h1 : (f .GPR)[1]!.setWidth 8 = xgaB i) (h15 : (f .GPR)[15]! = 0xfffc#64) (hi : i < 4)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40e3c0#64 xgaCode -∗ gP e Φ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      (∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
        xgW e m c { s with buf := bs }) -∗
      slots (c + 8) 1 -∗ xgaK e Φ E m c a5 a12 a13 i s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl Sp K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := c - 8) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  ihave ⟨%lo, %hw, Sl, Sh⟩ := xga_spill_open $$ Sp
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (c - 8) w1,
    show c + 8 + 4#64 = c + 12#64 by bv_omega]
  -- mov %edx,0x14(%rbx)
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h3])
  all_goals try (rw [hx2])
  all_goals try pside
  -- mov %ecx,0xc(%rsp)
  obtain ⟨v1, hv0⟩ : ∃ v : BitVec 32, v = gpr32 f 1 := ⟨_, rfl⟩
  have hv1 : v1 = G0[1]!.setWidth 32 := by rw [hv0]; simp only [gpr32]; congr 1; first | rw [hgpr] | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  xstep Hc with Sh writes (bytesOf 4 v1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hv0; pside)
  all_goals try pside
  -- call xrealloc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e519#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [hgpr]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = c - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have M := xg8_xrealloc (os := e.os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := e.pm)
    (cap := s.buf.length) (n := nc) (bs := s.buf) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show c - 8 - 144 = c - 152 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have hkk : ∀ i ∈ calleeSaved, G2[i]! = G0[i]! := fun i hi => by rw [hk2 i hi, hk1 i hi]
  have h32 : G2[3]! = e.j := by rw [hkk 3 (by decide), h3]
  have h42' : G2[4]! = c := by rw [h42]; bv_omega
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h32])
  all_goals try pside
  -- mov 0xc(%rsp),%ecx
  xstep Hc with Sh (v := v1)
  all_goals try (first | rw [h42'] | (xreg; rw [h42']))
  all_goals try pside
  -- mov %rax,0x8(%rbx)
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  -- mov %rax,%rdi; jmp 0x40e4d7
  xstep Hc
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Sp := xga_spill_close (a := c + 8) $$ [Sl Sh]
  · rw [show c + 8 + 4#64 = c + 12#64 by bv_omega]; iframe Sl; iexact Sh
  subst hb2
  iapply xga_st (e := e) (m := m) (s := s) (b := G2[0]!) (cap := nc) (i := i)
    hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h42')
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h32)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 5 (by decide)]; exact h5)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 12 (by decide)]; exact h12)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 13 (by decide)]; exact h13)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 14 (by decide)]; exact h14)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [← h1, hv1]; apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 15 (by decide)]; exact h15)
    hi hlt hcap hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl Sp K

set_option maxHeartbeats 16000000 in
/-- One iteration of the loop from `0x40e4c0`: `put8(j, 0xfffc >> 8i)`. -/
theorem xga_it {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c a5 a12 a13 : Addr} {i : Nat} (hm : 19 ≤ m) (hi : i < 4) (hL : xgaL c e.j a5 a12 a13 i f)
    (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40e3c0#64 xgaCode -∗ gP e Φ -∗ xgW e m c s -∗ slots (c + 8) 1 -∗
      xgaK e Φ E m c a5 a12 a13 i s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Sp K
  obtain ⟨hcfg, hrip, h4, h3, h5, h12, h13, h14, h15⟩ := hL
  rw [if_pos hi] at hrip
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hos, HB, Cl⟩ := xg8_open (n := m) hm $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xg8_gbuf_len $$ Bc
  -- mov %r14d,%ecx; mov %r15d,%eax
  have hr14 : gpr32 f 14 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hG, h14]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hr14] at hgpr
  have hr15 : gpr32 f 15 = 0xfffc#32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [h15]; rfl
  xstep Hc
  rw [hr15] at hgpr
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  -- mov 0x8(%rbx),%rdi
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try mside
  -- shr %cl,%eax
  have hr0 : gpr32 f 0 = 0xfffc#32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  xstep Hc
  rw [hr0] at hgpr
  -- mov %eax,%ecx
  have hr0' : gpr32 f 0 = BitVec.ofNat 32 (0xfffc >>> (8 * i)) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  xstep Hc
  rw [hr0'] at hgpr
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  -- cmp 0x14(%rbx),%edx
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  rw [hx2] at hzf
  -- je
  xstep Hc
  have hk4 : (f .GPR)[4]! = c := by xreg; exact h4
  have hk3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have hk7 : (f .GPR)[7]! = b := by xreg
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  have hk5 : (f .GPR)[5]! = a5 := by xreg; exact h5
  have hk12 : (f .GPR)[12]! = a12 := by xreg; exact h12
  have hk13 : (f .GPR)[13]! = a13 := by xreg; exact h13
  have hk14 : (f .GPR)[14]! = BitVec.ofNat 64 (8 * i) := by xreg; exact h14
  have hk15 : (f .GPR)[15]! = 0xfffc#64 := by xreg; exact h15
  have hk1 : (f .GPR)[1]!.setWidth 8 = xgaB i := by
    xreg; obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  clear hgpr
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    -- test %edx,%edx; je
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    by_cases hz : s.buf.length = 0
    · rw [if_pos (by rw [hz]; decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx; jmp
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xga_grow (e := e) (m := m) (s := s) (b := b) (nc := 4096) (i := i)
        hcfg hrip (by xreg; exact hk4) (by xreg; exact hk3) (by xreg; exact hk7)
        (by simp only [gpr32]; xreg; rfl) (by xreg)
        (by xreg; exact hk5) (by xreg; exact hk12) (by xreg; exact hk13) (by xreg; exact hk14)
        (by xreg; exact hk1) (by xreg; exact hk15) hi (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sp K
    · rw [if_neg (by
        have : BitVec.ofNat 32 s.buf.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 s.buf.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      -- add %edx,%edx; movslq %edx,%rsi
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * s.buf.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp <;> omega
      xstep Hc
      rw [hy] at hgpr
      iapply xga_grow (e := e) (m := m) (s := s) (b := b) (nc := 2 * s.buf.length) (i := i)
        hcfg hrip (by xreg; exact hk4) (by xreg; exact hk3) (by xreg; exact hk7)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega)
        (by xreg; exact cs_sext_ofNat (by omega))
        (by xreg; exact hk5) (by xreg; exact hk12) (by xreg; exact hk13) (by xreg; exact hk14)
        (by xreg; exact hk1) (by xreg; exact hk15) hi (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sp K
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    iapply xga_st (e := e) (m := m) (s := s) (b := b) (cap := cap) (i := i)
      hcfg hrip hk4 hk3 hk7 hk2 hk5 hk12 hk13 hk14 hk1 hk15 hi (by omega) hc1 hl
      $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl Sp K

/-- The bytes iterations `i..3` append. -/
def xgaBs (i : Nat) : List Byte := (List.range' i (4 - i)).map xgaB

theorem xgaBs_succ {i : Nat} (hi : i < 4) : xgaBs i = xgaB i :: xgaBs (i + 1) := by
  obtain _ | _ | _ | _ | i := i <;> first | rfl | omega

/-- The loop, from iteration `i` (`k = 4 - i` iterations left) to `0x40e4ea`. -/
theorem xga_loop {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {c a5 a12 a13 : Addr} (hm : 19 ≤ m) :
    ∀ (k i : Nat) (s : Jit.JS) (f : Regs), i + k = 4 → xgaL c e.j a5 a12 a13 i f →
      s.buf.length + k < 2 ^ 29 →
      ⊢ codeAt 0x40e3c0#64 xgaCode -∗ gP e Φ -∗ xgW e m c s -∗ slots (c + 8) 1 -∗
        (∀ f', ⌜xgaL c e.j a5 a12 a13 4 f'⌝ -∗ xgW e m c { s with buf := s.buf ++ xgaBs i } -∗
          slots (c + 8) 1 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i s f hik hL _
    obtain rfl : i = 4 := by omega
    iintro #Hc #HP HW Sp K
    have h0 : s.buf ++ xgaBs 4 = s.buf := by simp [xgaBs]
    rw [h0]
    iapply K $$ %f %hL HW Sp
  | succ k ih =>
    intro i s f hik hL hl
    have hi : i < 4 := by omega
    iintro #Hc #HP HW Sp K
    iapply xga_it (s := s) hm hi hL (by omega) $$ Hc HP HW Sp
    iintro %f' %hL' HW Sp
    iapply ih (i + 1) { s with buf := s.buf ++ [xgaB i] } f' (by omega) hL' (by simp; omega) $$ Hc HP HW Sp
    iintro %f'' %hL'' HW Sp
    have h1 : s.buf ++ xgaBs i = s.buf ++ [xgaB i] ++ xgaBs (i + 1) := by rw [xgaBs_succ hi]; simp
    rw [h1]
    iapply K $$ %f'' %hL'' HW Sp

end SafeJIT.X86.Sep
