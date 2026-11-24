import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.Put8
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState

/-! `load_double` (`src/x86_64/jit.c`): the inlined `put32(j, 0xfff9)` loop (`0x40f331`), one
iteration per byte with an inlined `put8` (fast path `xld_st`, grow path `xld_grow`). Adapted
from `GuardIntLoop` (counter `r12`, constant `r14`, scratch `r13`, preserved `rbp`, `r15`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `load_double`, `0x40f2c0`–`0x40f4ca`. -/
def xldCode : List Byte :=
  [0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x4c, 0x63, 0xe2, 0x55, 0x44, 0x89, 0xe2, 0x89, 0xf5, 0xbe,
   0x0a, 0x00, 0x00, 0x00, 0x53, 0x48, 0x89, 0xfb, 0xe8, 0x93, 0xf7, 0xff, 0xff, 0x48, 0x8b, 0x83,
   0x40, 0x01, 0x00, 0x00, 0x42, 0x0f, 0xb6, 0x04, 0x20, 0x3c, 0x01, 0x0f, 0x84, 0xaf, 0x01, 0x00,
   0x00, 0x3c, 0x02, 0x0f, 0x84, 0x77, 0x01, 0x00, 0x00, 0xbe, 0x0a, 0x00, 0x00, 0x00, 0x48, 0x89,
   0xdf, 0x45, 0x31, 0xe4, 0x41, 0xbe, 0xf9, 0xff, 0x00, 0x00, 0xe8, 0x61, 0xde, 0xff, 0xff, 0x6a,
   0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x07, 0x00, 0x00, 0x00, 0x6a, 0x0b, 0xb9, 0x81, 0x00, 0x00,
   0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0xf3, 0xcf, 0xff, 0xff, 0x41, 0x59, 0x41,
   0x5a, 0x45, 0x89, 0xf5, 0x44, 0x89, 0xe1, 0x48, 0x63, 0x53, 0x10, 0x48, 0x8b, 0x7b, 0x08, 0x41,
   0xd3, 0xed, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0xe5, 0x00, 0x00, 0x00, 0x8d, 0x42, 0x01, 0x41, 0x83,
   0xc4, 0x08, 0x89, 0x43, 0x10, 0x44, 0x88, 0x2c, 0x17, 0x41, 0x83, 0xfc, 0x20, 0x75, 0xd2, 0xbe,
   0x05, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0xb4, 0xcc, 0xff, 0xff, 0x6a, 0x00, 0x41, 0x89,
   0xe8, 0xb9, 0x2a, 0x0f, 0x00, 0x00, 0x6a, 0x0a, 0x45, 0x31, 0xc9, 0x31, 0xd2, 0xbe, 0xf2, 0x00,
   0x00, 0x00, 0x48, 0x89, 0xdf, 0x41, 0x89, 0xc4, 0xe8, 0x93, 0xcf, 0xff, 0xff, 0xbe, 0xff, 0xff,
   0xff, 0xff, 0x48, 0x89, 0xdf, 0xe8, 0x86, 0xcc, 0xff, 0xff, 0x8b, 0x7b, 0x10, 0x5e, 0x31, 0xc9,
   0x41, 0x89, 0xc5, 0x41, 0x8d, 0x44, 0x24, 0x04, 0x41, 0x58, 0x29, 0xc7, 0x49, 0x63, 0xc4, 0x48,
   0x8b, 0x53, 0x08, 0x89, 0xfe, 0xd3, 0xee, 0x83, 0xc1, 0x08, 0x40, 0x88, 0x34, 0x02, 0x48, 0x83,
   0xc0, 0x01, 0x83, 0xf9, 0x20, 0x75, 0xe8, 0xbe, 0x03, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8,
   0xcc, 0xcd, 0xff, 0xff, 0x6a, 0x00, 0xb9, 0x6e, 0x0f, 0x00, 0x00, 0x48, 0x89, 0xdf, 0x6a, 0x0a,
   0xba, 0x01, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc9, 0x41, 0x89, 0xe8, 0xbe, 0x66, 0x00, 0x00, 0x00,
   0xe8, 0x2b, 0xcf, 0xff, 0xff, 0x8b, 0x7b, 0x10, 0x41, 0x8d, 0x45, 0x04, 0x5a, 0x59, 0x31, 0xc9,
   0x29, 0xc7, 0x49, 0x63, 0xc5, 0x48, 0x8b, 0x53, 0x08, 0x89, 0xfe, 0xd3, 0xee, 0x83, 0xc1, 0x08,
   0x40, 0x88, 0x34, 0x02, 0x48, 0x83, 0xc0, 0x01, 0x83, 0xf9, 0x20, 0x75, 0xe8, 0x5b, 0x5d, 0x41,
   0x5c, 0x41, 0x5d, 0x41, 0x5e, 0xc3, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x85, 0xd2, 0x75, 0x2c, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53,
   0x14, 0xe8, 0x6a, 0x6d, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0x48, 0x89,
   0xc7, 0xe9, 0xf5, 0xfe, 0xff, 0xff, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xd7, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x6a, 0x00, 0x41, 0x89, 0xe8, 0x48, 0x89, 0xdf, 0x45, 0x31, 0xc9, 0x6a, 0x0a, 0xb9, 0x6e, 0x0f,
   0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0xbe, 0x66, 0x00, 0x00, 0x00, 0xe8, 0x8f, 0xce, 0xff,
   0xff, 0x41, 0x5b, 0x5b, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0xc3, 0x0f, 0x1f, 0x00,
   0x6a, 0x00, 0x41, 0x89, 0xe8, 0x48, 0x89, 0xdf, 0x45, 0x31, 0xc9, 0x6a, 0x0a, 0xb9, 0x2a, 0x0f,
   0x00, 0x00, 0x31, 0xd2, 0xbe, 0xf2, 0x00, 0x00, 0x00, 0xe8, 0x62, 0xce, 0xff, 0xff, 0x5d, 0x41,
   0x5c, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0xc3]

variable [G : EngineGS]

theorem xldCode_code : textCode ⊢ codeAt 0x40f2c0#64 xldCode := textCode_code (by decide +kernel)

/-- Byte `i` of `le32 0xfff9`. -/
def xldB (i : Nat) : Byte := (BitVec.ofNat 32 (0xfff9 >>> (8 * i))).setWidth 8

/-- The registers at the head of iteration `i` of the loop (after the loop: `0x40f35f`). -/
def xldL (c j a5 a15 : Addr) (i : Nat) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = (if i < 4 then 0x40f331#64 else 0x40f35f#64) ∧ (f .GPR)[4]! = c ∧
    (f .GPR)[3]! = j ∧ (f .GPR)[5]! = a5 ∧ (f .GPR)[15]! = a15 ∧
    (f .GPR)[12]! = BitVec.ofNat 64 (8 * i) ∧ (f .GPR)[14]! = 0xfff9#64

/-- The continuation of one iteration. -/
abbrev xldK (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (m : Nat) (c a5 a15 : Addr) (i : Nat) (s : Jit.JS) : IP :=
  iprop(∀ f', ⌜xldL c e.j a5 a15 (i + 1) f'⌝ -∗ xgW e m c { s with buf := s.buf ++ [xldB i] } -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxHeartbeats 16000000 in
/-- The fast path of the `put8` from `0x40f34b` (`rdi` the buffer, `rdx` its length). -/
theorem xld_st {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c a5 a15 b : Addr} {cap i : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40f34b#64) (h4 : (f .GPR)[4]! = c) (h3 : (f .GPR)[3]! = e.j)
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (h5 : (f .GPR)[5]! = a5) (h15 : (f .GPR)[15]! = a15) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 (8 * i))
    (h13 : (f .GPR)[13]!.setWidth 8 = xldB i) (h14 : (f .GPR)[14]! = 0xfff9#64) (hi : i < 4)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40f2c0#64 xldCode -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      (∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
        xgW e m c { s with buf := bs }) -∗
      xldK e Φ E m c a5 a15 i s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  generalize hG : f .GPR = G0 at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%eax; add $8,%r13d
  xstep Hc
  have hr12 : gpr32 f 12 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [h12]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hr12] at hgpr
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
  -- mov %r14b,(%rdi,%rdx,1)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (G0[13]!.setWidth 8))
  all_goals try (first | rw [h7, h2] | (xreg; rw [h7, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  rw [show G0[13]!.setWidth 8 = xldB i from h13]
  ihave Bc := Kc $$ Hb
  rw [← xg8_byte]
  subst hl1
  ihave Hbuf := xg8_close_buf (j := e.j) (b := b) (bs := s.buf ++ [xldB i]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [xldB i]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [xldB i]) %(by simp) Hs Hos Hbuf
  -- cmp $0x20,%r13d; jne
  have hr12b : gpr32 f 12 = BitVec.ofNat 32 (8 * (i + 1)) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  xstep Hc
  rw [hr12b] at hrip
  have hr : f .RIP = if i + 1 < 4 then 0x40f331#64 else 0x40f35f#64 := by
    rw [hrip]; obtain _ | _ | _ | _ | i := i <;> first | decide | omega
  iapply K $$ %f %⟨hcfg, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩ HW
  all_goals rw [hgpr]
  all_goals simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  all_goals try assumption
  apply BitVec.eq_of_toNat_eq; simp <;> omega

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The grow path of the `put8` from `0x40f43e` (`edx = esi = nc` the new capacity, `rdi` the
old buffer): store the capacity, `xrealloc`, reload, and back to `xld_st`. -/
theorem xld_grow {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c a5 a15 b : Addr} {nc i : Nat} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40f43e#64) (h4 : (f .GPR)[4]! = c) (h3 : (f .GPR)[3]! = e.j)
    (h7 : (f .GPR)[7]! = b)
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (h5 : (f .GPR)[5]! = a5) (h15 : (f .GPR)[15]! = a15) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 (8 * i))
    (h13 : (f .GPR)[13]!.setWidth 8 = xldB i) (h14 : (f .GPR)[14]! = 0xfff9#64) (hi : i < 4)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40f2c0#64 xldCode -∗ gP e Φ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      (∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
        xgW e m c { s with buf := bs }) -∗
      xldK e Φ E m c a5 a15 i s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := c - 8) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (c - 8) w1]
  -- mov %edx,0x14(%rbx)
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h3])
  all_goals try (rw [hx2])
  all_goals try pside
  -- call xrealloc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f446#64 := ⟨_, rfl⟩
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
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h32])
  all_goals try pside
  -- mov %rax,0x8(%rbx)
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  -- mov %rax,%rdi; jmp 0x40f34b
  xstep Hc
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply xld_st (e := e) (m := m) (s := s) (b := G2[0]!) (cap := nc) (i := i)
    hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h32)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 5 (by decide)]; exact h5)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 15 (by decide)]; exact h15)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 12 (by decide)]; exact h12)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 13 (by decide)]; exact h13)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkk 14 (by decide)]; exact h14)
    hi hlt hcap hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

set_option maxHeartbeats 16000000 in
/-- One iteration of the loop from `0x40f331`: `put8(j, 0xfff9 >> 8i)`. -/
theorem xld_it {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c a5 a15 : Addr} {i : Nat} (hm : 19 ≤ m) (hi : i < 4) (hL : xldL c e.j a5 a15 i f)
    (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40f2c0#64 xldCode -∗ gP e Φ -∗ xgW e m c s -∗ xldK e Φ E m c a5 a15 i s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  obtain ⟨hcfg, hrip, h4, h3, h5, h15, h12, h14⟩ := hL
  rw [if_pos hi] at hrip
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hos, HB, Cl⟩ := xg8_open (n := m) hm $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xg8_gbuf_len $$ Bc
  -- mov %r15d,%r14d; mov %r13d,%ecx
  have hr14 : gpr32 f 14 = 0xfff9#32 := by simp only [gpr32, hG, h14]; rfl
  xstep Hc
  rw [hr14] at hgpr
  have hr12 : gpr32 f 12 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [h12]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hr12] at hgpr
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
  -- shr %cl,%r14d
  have hr13 : gpr32 f 13 = 0xfff9#32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  xstep Hc
  rw [hr13] at hgpr
  have h13 : (f .GPR)[13]!.setWidth 8 = xldB i := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    obtain _ | _ | _ | _ | i := i <;> first | decide | omega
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
  have hk15 : (f .GPR)[15]! = a15 := by xreg; exact h15
  have hk12 : (f .GPR)[12]! = BitVec.ofNat 64 (8 * i) := by xreg; exact h12
  have hk14 : (f .GPR)[14]! = 0xfff9#64 := by xreg; exact h14
  have hk13 : (f .GPR)[13]!.setWidth 8 = xldB i := by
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
    -- test %edx,%edx; jne
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    by_cases hz : s.buf.length = 0
    · rw [if_neg (by rw [hz]; decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx
      xstep Hc
      xstep Hc
      iapply xld_grow (e := e) (m := m) (s := s) (b := b) (nc := 4096) (i := i)
        hcfg hrip (by xreg; exact hk4) (by xreg; exact hk3) (by xreg; exact hk7)
        (by simp only [gpr32]; xreg; rfl) (by xreg)
        (by xreg; exact hk5) (by xreg; exact hk15) (by xreg; exact hk12) (by xreg; exact hk13)
        (by xreg; exact hk14) hi (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · rw [if_pos (by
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
      -- jmp
      xstep Hc
      iapply xld_grow (e := e) (m := m) (s := s) (b := b) (nc := 2 * s.buf.length) (i := i)
        hcfg hrip (by xreg; exact hk4) (by xreg; exact hk3) (by xreg; exact hk7)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega)
        (by xreg; exact cs_sext_ofNat (by omega))
        (by xreg; exact hk5) (by xreg; exact hk15) (by xreg; exact hk12) (by xreg; exact hk13)
        (by xreg; exact hk14) hi (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    iapply xld_st (e := e) (m := m) (s := s) (b := b) (cap := cap) (i := i)
      hcfg hrip hk4 hk3 hk7 hk2 hk5 hk15 hk12 hk13 hk14 hi (by omega) hc1 hl
      $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

/-- The bytes iterations `i..3` append. -/
def xldBs (i : Nat) : List Byte := (List.range' i (4 - i)).map xldB

theorem xldBs_succ {i : Nat} (hi : i < 4) : xldBs i = xldB i :: xldBs (i + 1) := by
  obtain _ | _ | _ | _ | i := i <;> first | rfl | omega

/-- The loop, from iteration `i` (`k = 4 - i` iterations left) to `0x40f35f`. -/
theorem xld_loop {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {c a5 a15 : Addr} (hm : 19 ≤ m) :
    ∀ (k i : Nat) (s : Jit.JS) (f : Regs), i + k = 4 → xldL c e.j a5 a15 i f →
      s.buf.length + k < 2 ^ 29 →
      ⊢ codeAt 0x40f2c0#64 xldCode -∗ gP e Φ -∗ xgW e m c s -∗
        (∀ f', ⌜xldL c e.j a5 a15 4 f'⌝ -∗ xgW e m c { s with buf := s.buf ++ xldBs i } -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i s f hik hL _
    obtain rfl : i = 4 := by omega
    iintro #Hc #HP HW K
    have h0 : s.buf ++ xldBs 4 = s.buf := by simp [xldBs]
    rw [h0]
    iapply K $$ %f %hL HW
  | succ k ih =>
    intro i s f hik hL hl
    have hi : i < 4 := by omega
    iintro #Hc #HP HW K
    iapply xld_it (s := s) hm hi hL (by omega) $$ Hc HP HW
    iintro %f' %hL' HW
    iapply ih (i + 1) { s with buf := s.buf ++ [xldB i] } f' (by omega) hL' (by simp; omega) $$ Hc HP HW
    iintro %f'' %hL'' HW
    have h1 : s.buf ++ xldBs i = s.buf ++ [xldB i] ++ xldBs (i + 1) := by rw [xldBs_succ hi]; simp
    rw [h1]
    iapply K $$ %f'' %hL'' HW

end SafeJIT.X86.Sep
