import SafeJITX86.Jit.XGenBuf
import SafeJITX86.Jit.XG.Arr
import SafeJITX86.Jit.XG.PutW7
import SafeJITX86.Jit.Intf.XGenLeaf
import SafeJITX86.Jit.Intf.XGenOps
import SafeJITX86.Sep.StepTac
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Sep.CompState
import SafeJITX86.BridgeW7

/-! `gen_get_local` (`src/x86_64/jit.c`), part A: the code, the register invariant between the inlined
`put8` sites of the `STORE` (`4c 89 5b/9b disp`), and the sites of the first two bytes `4c 89`:
per site the entry `xgl_s*` (length/capacity check), the fast path `xgl_t*` and the grow path
`xgl_m*` (`xrealloc`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_get_local`, `0x40d9d0`–`0x40dcc2`. -/
def xglCode : List Byte :=
  [0x41, 0x57, 0x8d, 0x04, 0xf5, 0x00, 0x00, 0x00, 0x00, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0x41, 0xb9,
   0x01, 0x00, 0x00, 0x00, 0x41, 0x56, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0x41, 0x55, 0x41, 0x54,
   0x41, 0x89, 0xf4, 0x31, 0xf6, 0x55, 0x48, 0x63, 0xea, 0xba, 0x01, 0x00, 0x00, 0x00, 0x53, 0x48,
   0x89, 0xfb, 0x48, 0x83, 0xec, 0x08, 0x50, 0x6a, 0x03, 0xe8, 0xb2, 0xe7, 0xff, 0xff, 0x48, 0x8b,
   0x03, 0x48, 0x63, 0x53, 0x10, 0x44, 0x8b, 0x70, 0x14, 0x58, 0x59, 0x41, 0x01, 0xee, 0x46, 0x8d,
   0x2c, 0xf5, 0x00, 0x00, 0x00, 0x00, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0x21, 0x02, 0x00, 0x00, 0x48,
   0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01, 0x89, 0x4b, 0x10, 0xc6, 0x04, 0x10, 0x4c, 0x48, 0x63, 0x53,
   0x10, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0xfe, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x43, 0x08, 0x8d, 0x4a,
   0x01, 0x89, 0x4b, 0x10, 0xc6, 0x04, 0x10, 0x89, 0x48, 0x63, 0x53, 0x10, 0x8b, 0x43, 0x14, 0x45,
   0x85, 0xf6, 0x75, 0x4c, 0x39, 0xc2, 0x0f, 0x84, 0x54, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x43, 0x08,
   0x8d, 0x4a, 0x01, 0x89, 0x4b, 0x10, 0xc6, 0x04, 0x10, 0x1b, 0x48, 0x8b, 0x93, 0x50, 0x01, 0x00,
   0x00, 0x49, 0x63, 0xc4, 0x0f, 0xb6, 0x14, 0x02, 0x48, 0x8b, 0x83, 0x40, 0x01, 0x00, 0x00, 0x88,
   0x14, 0x28, 0x48, 0x8b, 0x83, 0x48, 0x01, 0x00, 0x00, 0x44, 0x89, 0x24, 0xa8, 0x48, 0x83, 0xc4,
   0x08, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0x41, 0x5f, 0xc3, 0x0f, 0x1f, 0x40, 0x00,
   0x41, 0x8d, 0x8d, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x7b, 0x08, 0x81, 0xf9, 0xff, 0x00, 0x00,
   0x00, 0x76, 0x4d, 0x39, 0xc2, 0x0f, 0x84, 0xc5, 0x01, 0x00, 0x00, 0x8d, 0x42, 0x01, 0x89, 0x43,
   0x10, 0xc6, 0x04, 0x17, 0x9b, 0x45, 0x31, 0xf6, 0x45, 0x89, 0xef, 0x44, 0x89, 0xf1, 0x48, 0x63,
   0x53, 0x10, 0x48, 0x8b, 0x7b, 0x08, 0x41, 0xd3, 0xef, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0x7e, 0x00,
   0x00, 0x00, 0x8d, 0x42, 0x01, 0x41, 0x83, 0xc6, 0x08, 0x89, 0x43, 0x10, 0x44, 0x88, 0x3c, 0x17,
   0x41, 0x83, 0xfe, 0x20, 0x75, 0xd2, 0xe9, 0x6f, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x39, 0xc2, 0x0f, 0x84, 0x60, 0x01, 0x00, 0x00, 0x8d, 0x42, 0x01, 0x89, 0x43, 0x10, 0xc6, 0x04,
   0x17, 0x5b, 0x48, 0x63, 0x53, 0x10, 0x48, 0x8b, 0x7b, 0x08, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0xdd,
   0x00, 0x00, 0x00, 0x8d, 0x42, 0x01, 0x89, 0x43, 0x10, 0x44, 0x88, 0x2c, 0x17, 0xe9, 0x38, 0xff,
   0xff, 0xff, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x85, 0xd2, 0x75, 0x54, 0xbe, 0x00, 0x10, 0x00,
   0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53, 0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0x4e, 0x86,
   0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0xe9, 0xdf, 0xfe, 0xff, 0xff, 0x90,
   0x85, 0xd2, 0x75, 0x3c, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53,
   0x14, 0xe8, 0x2a, 0x86, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0x48, 0x89,
   0xc7, 0xe9, 0x5c, 0xff, 0xff, 0xff, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xaf, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xc7, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x8b, 0x7b, 0x08, 0x41, 0xbf, 0x1b, 0x00, 0x00, 0x00, 0x85, 0xc0, 0x74, 0x72, 0x01, 0xc0,
   0x48, 0x63, 0xf0, 0x89, 0x43, 0x14, 0xe8, 0xd5, 0x85, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48,
   0x89, 0x43, 0x08, 0x8d, 0x4a, 0x01, 0x89, 0x4b, 0x10, 0x44, 0x88, 0x3c, 0x10, 0x41, 0x83, 0xfe,
   0x01, 0x0f, 0x84, 0x2b, 0xff, 0xff, 0xff, 0x41, 0x83, 0xfe, 0x02, 0x0f, 0x85, 0x79, 0xfe, 0xff,
   0xff, 0xe9, 0xcf, 0xfe, 0xff, 0xff, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x85, 0xd2, 0x0f, 0x85, 0xa0, 0x00, 0x00, 0x00, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10,
   0x00, 0x00, 0x89, 0x53, 0x14, 0xe8, 0x86, 0x85, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89,
   0x43, 0x08, 0x48, 0x89, 0xc7, 0xe9, 0xf9, 0xfe, 0xff, 0xff, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0xbe, 0x00, 0x10, 0x00, 0x00, 0xb8, 0x00, 0x10, 0x00, 0x00, 0xeb, 0x87, 0x0f, 0x1f, 0x40, 0x00,
   0x85, 0xd2, 0x74, 0x54, 0x01, 0xd2, 0x48, 0x63, 0xf2, 0x89, 0x53, 0x14, 0x48, 0x8b, 0x7b, 0x08,
   0xe8, 0x4b, 0x85, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0xe9, 0xc1, 0xfd,
   0xff, 0xff, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x41, 0xbf, 0x5b, 0x00, 0x00, 0x00, 0x41, 0xbe,
   0x01, 0x00, 0x00, 0x00, 0xe9, 0x41, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x41, 0xbf, 0x9b, 0xff, 0xff, 0xff, 0x41, 0xbe, 0x02, 0x00, 0x00, 0x00, 0xe9, 0x29, 0xff, 0xff,
   0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10,
   0x00, 0x00, 0xeb, 0xa5, 0x0f, 0x1f, 0x40, 0x00, 0x01, 0xd2, 0x48, 0x63, 0xf2, 0xe9, 0x60, 0xff,
   0xff, 0xff]

/-- The registers between the sites: `rsp = sp - 56`, `rbx = j`, `rbp = D`, `r12 = r12v` (the
stack offset), `r13 = m` and `r15` as on entry. -/
def xglV (e : XGEnv) (Gr : Vector (BitVec 64) 16) (sp : Addr) (D : Nat) (r12v m : BitVec 64)
    (G : Vector (BitVec 64) 16) : Prop :=
  G[4]! = sp - 56 ∧ G[3]! = e.j ∧ G[5]! = BitVec.ofNat 64 D ∧ G[13]! = r12v ∧ G[14]! = m ∧
    G[12]! = Gr[12]!

set_option hygiene false in
/-- Re-establish `xglV` after steps that do not write `rbx, rbp, rsp, r12, r13, r15`. -/
macro "xglv" : tactic => `(tactic|
  (obtain ⟨_v4, _v3, _v5, _v12, _v13, _v15⟩ := ‹xglV _ _ _ _ _ _ _›
   exact ⟨by xreg; exact _v4, by xreg; exact _v3, by xreg; exact _v5, by xreg; exact _v12,
     by xreg; exact _v13, by xreg; exact _v15⟩))

variable [G : EngineGS]

theorem xglCode_code : textCode ⊢ codeAt 0x40d9d0#64 xglCode := textCode_code (by decide +kernel)

/-- The continuation after a site. -/
abbrev xglK (E : CoPset) (Φ : Byte → IP) (e : XGEnv) (n : Nat) (Gr : Vector (BitVec 64) 16) (sp : Addr)
    (D : Nat) (r12v m : BitVec 64) (rip : BitVec 64) (s : Jit.JS) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = rip ∧ xglV e Gr sp D r12v m (f' .GPR)⌝ -∗ xgW e (n - 7) (sp - 56) s -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- The closure of `w7_open` at `sp - 56`. -/
abbrev xglCl (e : XGEnv) (n : Nat) (sp : Addr) (s : Jit.JS) : IP :=
  iprop(∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (sp - 208) 19 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
    xgW e (n - 7) (sp - 56) { s with buf := bs })

abbrev xglP (s : Jit.JS) (v : Byte) : Jit.JS := { s with buf := s.buf ++ [v] }

set_option maxHeartbeats 16000000 in
/-- Site A, fast path from `0x40da33` (`rax` the buffer, `rdx` its length): `buf[len++] = 0x4c`. -/
theorem xgl_tA {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v m : BitVec 64} {b : Addr} {cap : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40da33#64) (hV : xglV e Gr sp D r12v m (f .GPR))
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ slots (sp - 208) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xglCl e n sp s -∗ xglK E Φ e n Gr sp D r12v m 0x40da3d#64 (xglP s 0x4c#8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%ecx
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
  -- movb $0x4c,(%rax,%rdx)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (0x4c#8 : BitVec 8))
  all_goals try (first | rw [h0, h2] | (xreg; rw [h0, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← w7_byte]
  subst hl1
  ihave Hbuf := w7_close_buf (j := e.j) (b := b) (bs := s.buf ++ [0x4c#8]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [0x4c#8]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [0x4c#8]) %(by simp) Hs Hos Hbuf
  have hV' : xglV e Gr sp D r12v m (f .GPR) := by xglv
  iapply K $$ %f %⟨hcfg, hrip, hV'⟩ HW

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] in
set_option maxHeartbeats 16000000 in
/-- Site A, grow path from `0x40dc59` (`edx = esi = nc` the new capacity): store the capacity,
`xrealloc`, reload, and back to `xgl_tA`. -/
theorem xgl_mA {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v m : BitVec 64} {b : Addr} {nc : Nat}
    {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dc59#64) (hV : xglV e Gr sp D r12v m (f .GPR))
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ gP e Φ -∗ slots (sp - 208) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xglCl e n sp s -∗ xglK E Φ e n Gr sp D r12v m 0x40da3d#64 (xglP s 0x4c#8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  have h4 := hV.1
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := sp - 64) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (e.j + 8#64) b, show sp - 64 = sp - 56 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 56 - 8) w1]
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40dc65#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 56 - 8 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have M := w7_xrealloc (os := e.os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := e.pm)
    (cap := s.buf.length) (n := nc) (bs := s.buf) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show sp - 56 - 8 - 144 = sp - 208 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have hV2 : xglV e Gr sp D r12v m G2 := by
    obtain ⟨v4, v3, v5, v12, v13, v15⟩ := hV
    refine ⟨by rw [h42]; bv_omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hk2 3 (by decide), hk1 3 (by decide)]; assumption)
      | (rw [hk2 5 (by decide), hk1 5 (by decide)]; assumption)
      | (rw [hk2 13 (by decide), hk1 13 (by decide)]; assumption)
      | (rw [hk2 14 (by decide), hk1 14 (by decide)]; assumption)
      | (rw [hk2 12 (by decide), hk1 12 (by decide)]; assumption)
  clear hV
  have h32 : G2[3]! = e.j := hV2.2.1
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
  -- jmp
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply xgl_tA (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := G2[0]!) (cap := nc)
    hcfg hrip (by xglv)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    hlt hcap hl
    $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

theorem xgl_r13 {a b : Nat} (h : a + b < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 a + BitVec.ofNat 32 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem xgl_r12 {x : Nat} (h : x * 8 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x <<< 3#2 + 0#64)) = BitVec.ofNat 64 (x * 8) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] in
set_option maxHeartbeats 16000000 in
/-- Site A from `0x40da0e` (after `load_stack`): `r13 = nl + D`, `r12 = 8 (nl + D)`, then read the
buffer length and capacity, then the fast path `xgl_tA` or the grow path `xgl_mA`. -/
theorem xgl_sA {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12a ma : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40da0e#64) (hV : xglV e Gr (sp - 16) D r12a ma (f .GPR))
    (hD : D < 2 ^ 20) (hn : 26 ≤ n) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xglK E Φ e n Gr sp D (BitVec.ofNat 64 ((e.fi.fc.nlocals + D) * 8))
        (BitVec.ofNat 64 (e.fi.fc.nlocals + D)) 0x40da3d#64 (xglP s 0x4c#8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have hnl := e.hnl
  ihave #Hnl := gP_nl $$ HP
  ihave #Hnb := (show ptsN (e.fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.nlocals) ⊢
      bytesQ (e.fp + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 e.fi.fc.nlocals)) by
    rw [ptsN_eq_bytes]) $$ Hnl
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  have h5 := hV.2.2.1
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  -- mov (%rbx),%rax
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [h3])
  all_goals try pside
  ihave HW := HWc $$ Hfn
  ihave ⟨Hs, Hos, HB, Cl⟩ := w7_open (c := sp - 56) (by omega) $$ HW
  rw [show sp - 56 - 152 = sp - 208 by bv_omega]
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := w7_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := w7_gbuf_len $$ Bc
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  -- mov 0x14(%rax),%r13d
  have h0 : (f .GPR)[0]! = e.fp := by xreg
  xstep Hc with Hnb (v := BitVec.ofNat 32 e.fi.fc.nlocals)
  all_goals try (rw [h0])
  all_goals try pside
  -- pop %rax; pop %rcx
  have h4a : G0[4]! = sp - 72 := by rw [hV.1]; bv_omega
  ihave ⟨Hs, Hq⟩ := (slots_split (a := sp - 208) (b := sp - 72) 17 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%q1, Q1⟩, Hq⟩ := slots_succ.1 $$ Hq
  ihave ⟨⟨%q2, Q2⟩, -⟩ := slots_succ.1 $$ Hq
  rw [show sp - 72 + 8 = sp - 64 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 72) q1]
  xstep Hc with Q1 (v := q1)
  all_goals try (rw [h4a])
  all_goals try mside
  have h4b : (f .GPR)[4]! = sp - 64 := by xreg; rw [h4a]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 64) q2]
  xstep Hc with Q2 (v := q2)
  all_goals try (rw [h4b])
  all_goals try (rw [h4a, show sp - 72 + 8 = sp - 64 by bv_omega])
  all_goals try mside
  ihave Q1 := ptsN_of_bytes $$ Q1
  ihave Q2 := ptsN_of_bytes $$ Q2
  ihave Hs := (slots_split (a := sp - 208) (b := sp - 72) 17 2 (by bv_omega)).2 $$ [Hs Q1 Q2]
  · iframe Hs
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show sp - 72 + 8 = sp - 64 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  -- add %ebp,%r13d
  have e13 : gpr32 f 14 = BitVec.ofNat 32 e.fi.fc.nlocals := by
    unfold gpr32; xreg; apply BitVec.eq_of_toNat_eq; simp
  have e5 : gpr32 f 5 = BitVec.ofNat 32 D := by
    unfold gpr32; xreg; rw [h5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [e13, e5] at hgpr
  -- lea 0x0(,%r13,8),%r12d
  xstep Hc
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
  have hnD : e.fi.fc.nlocals + D < 2 ^ 21 := by omega
  rw [xgl_r13 (by omega), xgl_r12 (by omega)] at hgpr
  have hV' : xglV e Gr sp D (BitVec.ofNat 64 ((e.fi.fc.nlocals + D) * 8)) (BitVec.ofNat 64 (e.fi.fc.nlocals + D))
      (f .GPR) := by
    obtain ⟨v4, v3, v5, v12, v13, v15⟩ := hV
    exact ⟨by xreg; rw [v4]; bv_omega, by xreg; exact v3, by xreg; exact v5, by xreg, by xreg, by xreg; exact v15⟩
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  clear hgpr hV
  generalize hG1 : f .GPR = G1 at *
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hG1, hk2]; apply BitVec.eq_of_toNat_eq; simp
    -- test %edx,%edx
    xstep Hc
    rw [hx] at hzf
    -- je
    xstep Hc
    by_cases hz : s.buf.length = 0
    · rw [if_pos (by rw [hz]; decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx; jmp
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xgl_mA (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096)
        hcfg hrip (by xglv) (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · rw [if_neg (by
        have : BitVec.ofNat 32 s.buf.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 s.buf.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
        simp only [gpr32, hgpr, hG1, hk2]; apply BitVec.eq_of_toNat_eq; simp
      -- add %edx,%edx; movslq %edx,%rsi
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * s.buf.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      iapply xgl_mA (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
        hcfg hrip (by xglv)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    -- mov 0x8(%rbx),%rax
    have h3 := hV'.2.1
    rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [h3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xgl_tA (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap)
      hcfg hrip (by xglv) (by xreg) (by xreg; exact hk2) (by omega) hc1 hl
      $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

set_option maxHeartbeats 16000000 in
/-- Site B, fast path from `0x40da4e` (`rax` the buffer, `rdx` its length): `buf[len++] = 0x89`. -/
theorem xgl_tB {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v m : BitVec 64} {b : Addr} {cap : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40da4e#64) (hV : xglV e Gr sp D r12v m (f .GPR))
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ slots (sp - 208) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xglCl e n sp s -∗ xglK E Φ e n Gr sp D r12v m 0x40da58#64 (xglP s 0x89#8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%ecx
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
  -- movb $0x4c,(%rax,%rdx)
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (0x89#8 : BitVec 8))
  all_goals try (first | rw [h0, h2] | (xreg; rw [h0, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← w7_byte]
  subst hl1
  ihave Hbuf := w7_close_buf (j := e.j) (b := b) (bs := s.buf ++ [0x89#8]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [0x89#8]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [0x89#8]) %(by simp) Hs Hos Hbuf
  have hV' : xglV e Gr sp D r12v m (f .GPR) := by xglv
  iapply K $$ %f %⟨hcfg, hrip, hV'⟩ HW

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] in
set_option maxHeartbeats 16000000 in
/-- Site B, grow path from `0x40db56` (`edx = esi = nc` the new capacity): store the capacity,
`xrealloc`, reload, and back to `xgl_tB`. -/
theorem xgl_mB {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v m : BitVec 64} {b : Addr} {nc : Nat}
    {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40db56#64) (hV : xglV e Gr sp D r12v m (f .GPR))
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ gP e Φ -∗ slots (sp - 208) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xglCl e n sp s -∗ xglK E Φ e n Gr sp D r12v m 0x40da58#64 (xglP s 0x89#8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  have h4 := hV.1
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := sp - 64) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (e.j + 8#64) b, show sp - 64 = sp - 56 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 56 - 8) w1]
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40db62#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 56 - 8 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have M := w7_xrealloc (os := e.os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := e.pm)
    (cap := s.buf.length) (n := nc) (bs := s.buf) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show sp - 56 - 8 - 144 = sp - 208 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have hV2 : xglV e Gr sp D r12v m G2 := by
    obtain ⟨v4, v3, v5, v12, v13, v15⟩ := hV
    refine ⟨by rw [h42]; bv_omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hk2 3 (by decide), hk1 3 (by decide)]; assumption)
      | (rw [hk2 5 (by decide), hk1 5 (by decide)]; assumption)
      | (rw [hk2 13 (by decide), hk1 13 (by decide)]; assumption)
      | (rw [hk2 14 (by decide), hk1 14 (by decide)]; assumption)
      | (rw [hk2 12 (by decide), hk1 12 (by decide)]; assumption)
  clear hV
  have h32 : G2[3]! = e.j := hV2.2.1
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
  -- jmp
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply xgl_tB (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := G2[0]!) (cap := nc)
    hcfg hrip (by xglv)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    hlt hcap hl
    $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] in
set_option maxHeartbeats 16000000 in
/-- Site B from `0x40da3d`: read the buffer length and capacity, then the fast path `xgl_tB` or
the grow path `xgl_mB`. -/
theorem xgl_sB {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v m : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40da3d#64) (hV : xglV e Gr sp D r12v m (f .GPR))
    (hn : 26 ≤ n) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d9d0#64 xglCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xglK E Φ e n Gr sp D r12v m 0x40da58#64 (xglP s 0x89#8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  ihave ⟨Hs, Hos, HB, Cl⟩ := w7_open (c := sp - 56) (by omega) $$ HW
  rw [show sp - 56 - 152 = sp - 208 by bv_omega]
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := w7_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := w7_gbuf_len $$ Bc
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h3])
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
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
  have hV' : xglV e Gr sp D r12v m (f .GPR) := by xglv
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  clear hgpr hV
  generalize hG1 : f .GPR = G1 at *
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hG1, hk2]; apply BitVec.eq_of_toNat_eq; simp
    -- test %edx,%edx
    xstep Hc
    rw [hx] at hzf
    -- jne
    xstep Hc
    by_cases hz : s.buf.length = 0
    · rw [if_neg (by rw [hz]; decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx
      xstep Hc
      xstep Hc
      iapply xgl_mB (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096)
        hcfg hrip (by xglv) (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · rw [if_pos (by
        have : BitVec.ofNat 32 s.buf.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 s.buf.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
        simp only [gpr32, hgpr, hG1, hk2]; apply BitVec.eq_of_toNat_eq; simp
      -- add %edx,%edx; movslq %edx,%rsi; jmp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * s.buf.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      xstep Hc
      iapply xgl_mB (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
        hcfg hrip (by xglv)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    -- mov 0x8(%rbx),%rax
    have h3 := hV'.2.1
    rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [h3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xgl_tB (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap)
      hcfg hrip (by xglv) (by xreg) (by xreg; exact hk2) (by omega) hc1 hl
      $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

end SafeJIT.X86.Sep
