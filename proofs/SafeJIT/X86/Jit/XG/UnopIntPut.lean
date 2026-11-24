import SafeJIT.X86.Jit.XG.UnopBoolPut

/-! `gen_unop_int` (`src/x86_64/jit.c`), the inlined `put8(1)` of `add/sub $1,%rax`: the entry
`xui_s` (`0x40f05f`: the `emit` arguments popped, length/capacity check), the fast path `xui_t`
and the grow path `xui_m` (`xrealloc`), ending before the call to `deopt_if` (`xubK`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_unop_int`, `0x40ef70`–`0x40f187`. -/
def xuiCode : List Byte :=
  [0x41, 0x54, 0x41, 0x89, 0xf4, 0x31, 0xf6, 0x55, 0x8d, 0x6a, 0xff, 0x53, 0x89, 0xea, 0x48, 0x89,
   0xfb, 0xe8, 0xea, 0xfa, 0xff, 0xff, 0x31, 0xf6, 0x89, 0xea, 0x48, 0x89, 0xdf, 0xe8, 0x6e, 0xe3,
   0xff, 0xff, 0x41, 0x83, 0xfc, 0x1d, 0x0f, 0x84, 0x14, 0x01, 0x00, 0x00, 0x0f, 0x8f, 0x8e, 0x00,
   0x00, 0x00, 0x41, 0x83, 0xfc, 0x1b, 0x0f, 0x84, 0x3c, 0x01, 0x00, 0x00, 0x41, 0x83, 0xfc, 0x1c,
   0x0f, 0x85, 0xd1, 0x00, 0x00, 0x00, 0x6a, 0x00, 0x48, 0x89, 0xdf, 0x45, 0x31, 0xc9, 0x45, 0x31,
   0xc0, 0x6a, 0x00, 0xb9, 0x85, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0xe8, 0x4f, 0xd3, 0xff,
   0xff, 0x6a, 0x00, 0x48, 0x89, 0xdf, 0x45, 0x31, 0xc9, 0x6a, 0x00, 0x45, 0x31, 0xc0, 0xb9, 0x94,
   0x0f, 0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0xe8, 0x34, 0xd3, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x20,
   0xb9, 0xb6, 0x0f, 0x00, 0x00, 0x31, 0xd2, 0x6a, 0x00, 0x48, 0x89, 0xdf, 0x45, 0x31, 0xc9, 0x45,
   0x31, 0xc0, 0x6a, 0x00, 0x31, 0xf6, 0xe8, 0x15, 0xd3, 0xff, 0xff, 0x48, 0x89, 0xdf, 0x31, 0xf6,
   0xe8, 0xeb, 0xda, 0xff, 0xff, 0x58, 0x48, 0x89, 0xdf, 0x5a, 0xb9, 0x03, 0x00, 0x00, 0x00, 0x5b,
   0x89, 0xea, 0x31, 0xf6, 0x5d, 0x41, 0x5c, 0xe9, 0x54, 0xe6, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00,
   0x41, 0x8d, 0x44, 0x24, 0xe1, 0x83, 0xf8, 0x01, 0x77, 0x4d, 0x6a, 0x00, 0x31, 0xc0, 0x41, 0x83,
   0xfc, 0x1f, 0x48, 0x89, 0xdf, 0x6a, 0x00, 0x0f, 0x95, 0xc0, 0xb9, 0x83, 0x00, 0x00, 0x00, 0x31,
   0xd2, 0x44, 0x8d, 0x04, 0x80, 0x45, 0x31, 0xc9, 0x31, 0xf6, 0xe8, 0xc1, 0xd2, 0xff, 0xff, 0x5f,
   0x48, 0x63, 0x53, 0x10, 0x41, 0x58, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0xe1, 0x00, 0x00, 0x00, 0x48,
   0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0x89, 0x4b, 0x10, 0xc6, 0x04,
   0x10, 0x01, 0xe8, 0x19, 0xd1, 0xff, 0xff, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0x4f, 0xdb, 0xff,
   0xff, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x89, 0xea, 0x48, 0x89, 0xdf, 0x31, 0xf6, 0x5b, 0x5d, 0x41,
   0x5c, 0xe9, 0xda, 0xe5, 0xff, 0xff, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x6a, 0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x02, 0x00, 0x00, 0x00, 0xb9, 0xf7, 0x00, 0x00, 0x00,
   0x6a, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0x52, 0xd2, 0xff, 0xff, 0x59, 0x48,
   0x89, 0xdf, 0x5e, 0x31, 0xf6, 0xe8, 0x06, 0xdb, 0xff, 0xff, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xeb,
   0xb5, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xc0,
   0xb9, 0x85, 0x00, 0x00, 0x00, 0x6a, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0x1d,
   0xd2, 0xff, 0xff, 0xbe, 0x04, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x90, 0xd0, 0xff, 0xff,
   0x6a, 0x00, 0xb9, 0xf7, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc9, 0x6a, 0x00, 0x41, 0xb8, 0x03, 0x00,
   0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0xf2, 0xd1, 0xff, 0xff, 0x48, 0x83,
   0xc4, 0x20, 0x31, 0xf6, 0x48, 0x89, 0xdf, 0xe8, 0x64, 0xd0, 0xff, 0xff, 0x31, 0xf6, 0x48, 0x89,
   0xdf, 0xe8, 0x9a, 0xda, 0xff, 0xff, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xe9, 0x46, 0xff, 0xff, 0xff,
   0x85, 0xd2, 0x75, 0x2c, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53,
   0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0x46, 0x70, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89,
   0x43, 0x08, 0xe9, 0xfc, 0xfe, 0xff, 0xff, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xd7]

/-- The arguments of `deopt_if` after the `put8`. -/
def xuiX (e : XGEnv) (f : Regs) : Prop := (f .GPR)[7]! = e.j ∧ (f .GPR)[6]! = 0#64

variable [G : EngineGS]

theorem xuiCode_code : textCode ⊢ codeAt 0x40ef70#64 xuiCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 16000000 in
/-- Site , fast path from `0x40f073` (`rax` the buffer, `rdx` its length): `buf[len++] = 0x01`. -/
theorem xui_t {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {b : Addr} {cap : Nat} {k : Int}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40f073#64) (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k) (h0 : (f .GPR)[0]! = b)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 160 < 2 ^ 29)
    (hks : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x40ef70#64 xuiCode -∗ slots (sp - 176) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xubCl e n sp s -∗ xubK E Φ e n Gr sp k 0x40f082#64 (xuiX e) (xubP s 0x01#8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  generalize hG : f .GPR = G0 at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%ecx
  xstep Hc
  -- xor %esi,%esi; mov %rbx,%rdi
  xstep Hc
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (s.buf.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- mov %ecx,0x10(%rbx)
  rw [ptsN_eq_bytes 4 (e.j + 16#64) _]
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try (rw [hl])
  all_goals try pside
  -- movb $0x01,(%rax,%rdx)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (0x01#8 : BitVec 8))
  all_goals try (first | rw [h0, h2] | (xreg; rw [h0, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← q5p_byte]
  subst hl1
  ihave Hbuf := q5p_close_buf (j := e.j) (b := b) (bs := s.buf ++ [0x01#8]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [0x01#8]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [0x01#8]) %(by simp) Hs Hos Hbuf
  have r4 : (f .GPR)[4]! = sp - 24 := by xreg; exact h4
  have r3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have r5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact h5
  have rk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := fun i hi h3' h5' => by
    have hx : i ≠ 1 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hks i hi h3' h5'
  have rx : xuiX e f := ⟨by xreg; exact h3, by xreg⟩
  iapply K $$ %f %⟨⟨hcfg, hrip, r4, r3, r5, rk⟩, rx⟩ HW

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] in
set_option maxHeartbeats 16000000 in
/-- Site , grow path from `0x40f15e` (`edx = esi = nc` the new capacity): store the capacity,
`xrealloc`, reload, and back to `xui_t`. -/
theorem xui_m {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {b : Addr} {nc : Nat} {k : Int} {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40f15e#64) (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k)
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 160 < 2 ^ 29)
    (hks : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x40ef70#64 xuiCode -∗ gP e Φ -∗ slots (sp - 176) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xubCl e n sp s -∗ xubK E Φ e n Gr sp k 0x40f082#64 (xuiX e) (xubP s 0x01#8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := sp - 32) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (e.j + 8#64) b, show sp - 32 = sp - 24 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 24 - 8) w1]
  -- mov %edx,0x14(%rbx)
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h3])
  all_goals try (rw [hx2])
  all_goals try pside
  -- mov 0x8(%rbx),%rdi
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h3])
  all_goals try mside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  -- call xrealloc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f16a#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 24 - 8 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have M := q5p_xrealloc (os := e.os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := e.pm)
    (cap := s.buf.length) (n := nc) (bs := s.buf) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show sp - 24 - 8 - 144 = sp - 176 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have h32 : G2[3]! = e.j := by rw [hk2 3 (by decide), hk1 3 (by decide), h3]
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h32])
  all_goals try pside
  -- mov %rax,0x8(%rbx)
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  -- jmp 0x40f073
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply xui_t (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := G2[0]!) (cap := nc) (k := k)
    hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h32)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [hk2 5 (by decide), hk1 5 (by decide)]; exact h5)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    hlt hcap hl
    (fun i hi h3' h5' => by
      have hx : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
      rw [hk2 i hi, hk1 i hi]; exact hks i hi h3' h5')
    $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] in
set_option maxHeartbeats 16000000 in
/-- From `0x40f05f`: pop the `emit` arguments, read the buffer length and capacity, then the fast
path `xui_t` or the grow path `xui_m`. -/
theorem xui_s {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {k : Int} {v1 v2 : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40f05f#64) (h4 : (f .GPR)[4]! = sp - 40) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k)
    (hks : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]!)
    (hn : 24 ≤ n) (hsp : 8 * n ≤ sp.toNat) (hl : s.buf.length + 160 < 2 ^ 29) :
    ⊢ codeAt 0x40ef70#64 xuiCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 v1 -∗ ptsN (sp - 32) (.own 1) rwPerm 8 v2 -∗
      xubK E Φ e n Gr sp k 0x40f082#64 (xuiX e) (xubP s 0x01#8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW A1 A2 K
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  generalize hG : f .GPR = G0 at *
  -- pop %rdi
  rw [ptsN_eq_bytes 8 (sp - 40) v1]
  xstep Hc with A1 (v := v1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  -- movslq 0x10(%rbx),%rdx
  ihave ⟨Hs', Hos', HB, Cl'⟩ := q5p_open (c := sp - 40) (n := n - 5) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := q5p_open_buf $$ HB
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave HB := q5p_close_buf hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave HW := Cl' $$ %s.buf %(le_refl _) Hs' Hos' HB
  -- pop %r8
  have hq : G0[4]! + 8 = sp - 32 := by rw [h4]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 32) v2]
  xstep Hc with A2 (v := v2)
  all_goals try (first | rw [hq] | (xreg; rw [hq]))
  all_goals try mside
  ihave A1 := ptsN_of_bytes $$ A1
  ihave A2 := ptsN_of_bytes $$ A2
  ihave HW := xgW_pop (e := e) (sp := sp - 24) (n := n - 3) (s := s) 2 (by omega) (by bv_omega) $$ [HW A1 A2]
  · rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show n - 3 - 2 = n - 5 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [A1]
    · iexists _; iexact A1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [A2]
    · iexists _; iexact A2
    iapply slots_zero
  ihave ⟨Hs, Hos, HB, Cl⟩ := q5p_open (c := sp - 24) (n := n - 3) (by omega) $$ HW
  rw [show sp - 24 - 152 = sp - 176 by bv_omega]
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := q5p_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := q5p_gbuf_len $$ Bc
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  have h4 : G0[4]! + 8 + 8 = sp - 24 := by rw [h4]; bv_omega
  -- cmp 0x14(%rbx),%edx
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  rw [hx2] at hzf
  -- je
  xstep Hc
  have hk4 : (f .GPR)[4]! = sp - 24 := by xreg; exact h4
  have hk3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have hk5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact h5
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  have hkr : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := fun i hi h3' h5' => by
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 7 ∧ i ≠ 8 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hks i hi h3' h5'
  clear hgpr
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    -- test %edx,%edx
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    by_cases hz : s.buf.length = 0
    · rw [if_neg (by rw [hz]; decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx
      xstep Hc
      xstep Hc
      iapply xui_m (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096) (k := k)
        hcfg hrip (by xreg; exact hk4) (by xreg; exact hk3) (by xreg; exact hk5)
        (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl) (by omega) (by omega) hl
        (fun i hi h3' h5' => by
          have hx : i ≠ 2 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
          rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hkr i hi h3' h5')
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
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      xstep Hc
      iapply xui_m (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
        (k := k)
        hcfg hrip (by xreg; exact hk4) (by xreg; exact hk3) (by xreg; exact hk5)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by omega) (by omega) hl
        (fun i hi h3' h5' => by
          have hx : i ≠ 2 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
          rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hkr i hi h3' h5')
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    -- mov 0x8(%rbx),%rax
    rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xui_t (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap) (k := k)
      hcfg hrip (by xreg; exact hk4) (by xreg; exact hk3) (by xreg; exact hk5)
      (by xreg) (by xreg; exact hk2) (by omega) hc1 hl
      (fun i hi h3' h5' => by
        have hx : i ≠ 0 := by simp [calleeSaved] at hi; omega
        rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hkr i hi h3' h5')
      $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

end SafeJIT.X86.Sep
