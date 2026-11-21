import SafeJITX86.Jit.XG.Dup

/-! `gen_dup2` (`src/x86_64/jit.c`), part A: the code, the register invariant between the inlined
`put8` sites of a `STORE` (`4c 89 5b/9b disp`) of one iteration, the opening of `xgW` (frame at
`sp - 56`, `rsp = sp - 72`), and the sites of the first two bytes `4c 89`: per site the entry
`xd2_s*`, the fast path `xd2_t*` and the grow path `xd2_m*` (`xrealloc`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_dup2`, `0x40d330`–`0x40d614`. -/
def xd2Code : List Byte :=
  [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x44, 0x8d, 0x66, 0xfe, 0x55, 0x48, 0x63, 0xee,
   0x53, 0x4c, 0x8d, 0x6d, 0x02, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x18, 0x44, 0x89, 0xe2, 0xbe,
   0x0b, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0xd4, 0xfc, 0xff, 0xff, 0x48, 0x8b, 0x03, 0x48,
   0x63, 0x53, 0x10, 0x8b, 0x40, 0x14, 0x45, 0x8d, 0x7c, 0x04, 0x02, 0x46, 0x8d, 0x34, 0xfd, 0x00,
   0x00, 0x00, 0x00, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0x04, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x43, 0x08,
   0x8d, 0x4a, 0x01, 0x89, 0x4b, 0x10, 0xc6, 0x04, 0x10, 0x4c, 0x48, 0x63, 0x53, 0x10, 0x3b, 0x53,
   0x14, 0x0f, 0x84, 0xc1, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01, 0x89, 0x4b,
   0x10, 0xc6, 0x04, 0x10, 0x89, 0x45, 0x85, 0xff, 0x75, 0x5e, 0x48, 0x63, 0x53, 0x10, 0x8b, 0x43,
   0x14, 0x39, 0xc2, 0x0f, 0x84, 0x07, 0x02, 0x00, 0x00, 0x48, 0x8b, 0x43, 0x08, 0x8d, 0x4a, 0x01,
   0x89, 0x4b, 0x10, 0xc6, 0x04, 0x10, 0x1b, 0x48, 0x8b, 0x83, 0x40, 0x01, 0x00, 0x00, 0x41, 0x83,
   0xc4, 0x01, 0x0f, 0xb6, 0x54, 0x28, 0xfe, 0x88, 0x14, 0x28, 0x48, 0x8b, 0x83, 0x48, 0x01, 0x00,
   0x00, 0x8b, 0x54, 0xa8, 0xf8, 0x89, 0x14, 0xa8, 0x48, 0x83, 0xc5, 0x01, 0x49, 0x39, 0xed, 0x0f,
   0x85, 0x57, 0xff, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x18, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41,
   0x5e, 0x41, 0x5f, 0xc3, 0x0f, 0x1f, 0x40, 0x00, 0x41, 0x8d, 0x8e, 0x80, 0x00, 0x00, 0x00, 0x48,
   0x8b, 0x7b, 0x08, 0x48, 0x63, 0x53, 0x10, 0x8b, 0x43, 0x14, 0x81, 0xf9, 0xff, 0x00, 0x00, 0x00,
   0x77, 0x5e, 0x39, 0xc2, 0x0f, 0x84, 0xb6, 0x00, 0x00, 0x00, 0x8d, 0x42, 0x01, 0x89, 0x43, 0x10,
   0xc6, 0x04, 0x17, 0x5b, 0x48, 0x63, 0x53, 0x10, 0x48, 0x8b, 0x7b, 0x08, 0x3b, 0x53, 0x14, 0x0f,
   0x84, 0x9b, 0x01, 0x00, 0x00, 0x8d, 0x42, 0x01, 0x89, 0x43, 0x10, 0x44, 0x88, 0x34, 0x17, 0xe9,
   0x73, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00, 0x85, 0xd2, 0x75, 0x74, 0xbe, 0x00, 0x10, 0x00,
   0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53, 0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0x3e, 0x8d,
   0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0xe9, 0x1c, 0xff, 0xff, 0xff, 0x90,
   0x39, 0xc2, 0x0f, 0x84, 0xa8, 0x00, 0x00, 0x00, 0x8d, 0x42, 0x01, 0x89, 0x43, 0x10, 0xc6, 0x04,
   0x17, 0x9b, 0x45, 0x31, 0xff, 0x44, 0x89, 0xf9, 0x44, 0x89, 0xf0, 0x48, 0x63, 0x53, 0x10, 0x48,
   0x8b, 0x7b, 0x08, 0xd3, 0xe8, 0x89, 0xc1, 0x3b, 0x53, 0x14, 0x0f, 0x84, 0xa0, 0x00, 0x00, 0x00,
   0x8d, 0x42, 0x01, 0x41, 0x83, 0xc7, 0x08, 0x89, 0x43, 0x10, 0x88, 0x0c, 0x17, 0x41, 0x83, 0xff,
   0x20, 0x75, 0xd2, 0xe9, 0xff, 0xfe, 0xff, 0xff, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0x8f, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xb9, 0x5b, 0x00, 0x00, 0x00, 0x41, 0xbf, 0x01, 0x00, 0x00, 0x00, 0x85, 0xc0, 0x74, 0x50, 0x01,
   0xc0, 0x48, 0x63, 0xf0, 0x89, 0x43, 0x14, 0x88, 0x4c, 0x24, 0x0c, 0xe8, 0xb0, 0x8c, 0xff, 0xff,
   0x48, 0x63, 0x53, 0x10, 0x0f, 0xb6, 0x4c, 0x24, 0x0c, 0x48, 0x89, 0x43, 0x08, 0x8d, 0x72, 0x01,
   0x89, 0x73, 0x10, 0x88, 0x0c, 0x10, 0x41, 0x83, 0xff, 0x01, 0x0f, 0x84, 0x14, 0xff, 0xff, 0xff,
   0x41, 0x83, 0xff, 0x02, 0x0f, 0x85, 0x9d, 0xfe, 0xff, 0xff, 0xe9, 0x63, 0xff, 0xff, 0xff, 0x90,
   0xb9, 0x9b, 0xff, 0xff, 0xff, 0x41, 0xbf, 0x02, 0x00, 0x00, 0x00, 0x85, 0xc0, 0x75, 0xb0, 0xbe,
   0x00, 0x10, 0x00, 0x00, 0xb8, 0x00, 0x10, 0x00, 0x00, 0xeb, 0xa9, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x85, 0xd2, 0x74, 0x5c, 0x01, 0xd2, 0x48, 0x63, 0xf2, 0x89, 0x53, 0x14, 0x89, 0x4c, 0x24, 0x0c,
   0xe8, 0x4b, 0x8c, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x8b, 0x4c, 0x24, 0x0c, 0x48, 0x89, 0x43,
   0x08, 0x48, 0x89, 0xc7, 0xe9, 0x37, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x85, 0xd2, 0x75, 0x4c, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0x89, 0x53,
   0x14, 0x48, 0x8b, 0x7b, 0x08, 0xe8, 0x16, 0x8c, 0xff, 0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89,
   0x43, 0x08, 0xe9, 0xd9, 0xfd, 0xff, 0xff, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10, 0x00, 0x00, 0xeb, 0x9d, 0x0f, 0x1f, 0x40, 0x00,
   0x48, 0x8b, 0x7b, 0x08, 0xb9, 0x1b, 0x00, 0x00, 0x00, 0xe9, 0x1d, 0xff, 0xff, 0xff, 0x66, 0x90,
   0x01, 0xd2, 0x48, 0x63, 0xf2, 0xeb, 0xb7, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x85, 0xd2, 0x74, 0x24, 0x01, 0xd2, 0x48, 0x63, 0xf2, 0x89, 0x53, 0x14, 0xe8, 0xbf, 0x8b, 0xff,
   0xff, 0x48, 0x63, 0x53, 0x10, 0x48, 0x89, 0x43, 0x08, 0x48, 0x89, 0xc7, 0xe9, 0x44, 0xfe, 0xff,
   0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0xbe, 0x00, 0x10, 0x00, 0x00, 0xba, 0x00, 0x10,
   0x00, 0x00, 0xeb, 0xd5]

/-- The registers between the sites: `rsp = sp - 72`, `rbx = j`, `rbp = D`, `r14 = o` (the
stack offset), `r15 = m`, and `r12, r13` as in `Gr`. -/
def xd2V (e : XGEnv) (Gr : Vector (BitVec 64) 16) (sp : Addr) (D : Nat) (o m : BitVec 64)
    (G : Vector (BitVec 64) 16) : Prop :=
  G[4]! = sp - 72 ∧ G[3]! = e.j ∧ G[5]! = BitVec.ofNat 64 D ∧ G[14]! = o ∧ G[15]! = m ∧
    G[12]! = Gr[12]! ∧ G[13]! = Gr[13]!

set_option hygiene false in
/-- Re-establish `xd2V` after steps that do not write `rbx, rbp, rsp, r12`–`r15`. -/
macro "xd2v" : tactic => `(tactic|
  (obtain ⟨_v4, _v3, _v5, _v14, _v15, _v12, _v13⟩ := ‹xd2V _ _ _ _ _ _ _›
   exact ⟨by xreg; exact _v4, by xreg; exact _v3, by xreg; exact _v5, by xreg; exact _v14,
     by xreg; exact _v15, by xreg; exact _v12, by xreg; exact _v13⟩))

/-- `xd2V` survives a call that preserves the callee-saved registers. -/
theorem xd2V_cs {e : XGEnv} {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {o m : BitVec 64}
    {G0 G2 : Vector (BitVec 64) 16} (hV : xd2V e Gr sp D o m G0) (h4 : G2[4]! = sp - 72)
    (hk : ∀ i ∈ calleeSaved, G2[i]! = G0[i]!) : xd2V e Gr sp D o m G2 := by
  obtain ⟨v4, v3, v5, v14, v15, v12, v13⟩ := hV
  exact ⟨h4, (hk 3 (by decide)).trans v3, (hk 5 (by decide)).trans v5, (hk 14 (by decide)).trans v14,
    (hk 15 (by decide)).trans v15, (hk 12 (by decide)).trans v12, (hk 13 (by decide)).trans v13⟩

variable [G : EngineGS]

theorem xd2Code_code : textCode ⊢ codeAt 0x40d330#64 xd2Code := textCode_code (by decide +kernel)

/-- Open `xgW` at a `put8` site: the 21 slots below `c` (for a call to `xrealloc` from
`rsp = c - 16`), the allocator's world and the code buffer; a longer buffer closes it again. -/
theorem xd2_open {e : XGEnv} {n : Nat} {c : Addr} {s : Jit.JS} (hn : 21 ≤ n) :
    xgW e n c s ⊢ slots (c - 168) 21 ∗ xjOs e.os ∗ xjBuf e.j s.buf ∗
      (∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (c - 168) 21 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
        xgW e n c { s with buf := bs }) := by
  iintro H
  ihave ⟨%hn8, H⟩ := xgW_sp $$ H
  ihave ⟨Hs, H⟩ := xgW_push 21 hn $$ H
  ihave ⟨Hs2, Hos, Hb, Hcl⟩ := xgW_buf0 $$ H
  rw [show c - BitVec.ofNat 64 (8 * 21) = c - 168 from rfl]
  iframe Hs Hos Hb
  iintro %bs %hb Hs Hos Hb
  ihave H := Hcl $$ %bs %hb Hs2 Hos Hb
  iapply xgW_pop (e := e) (s := { s with buf := bs }) 21 hn (by omega)
  iframe H; iexact Hs

/-- The slots of `xd2_open` at a call: the 18 for the callee, the return address slot, and two. -/
theorem xd2_split {sp : Addr} :
    slots (sp - 224) 21 ⊢ slots (sp - 224) 18 ∗ (∃ w : BitVec (8 * 8), ptsN (sp - 80) (.own 1) rwPerm 8 w) ∗
      slots (sp - 72) 2 := by
  iintro H
  ihave ⟨Hs, H1⟩ := (slots_split (b := sp - 80) 18 3 (by bv_omega)).1 $$ H
  ihave ⟨H0, H1⟩ := slots_succ.1 $$ H1
  rw [show sp - 80 + 8 = sp - 72 by bv_omega]
  iframe

theorem xd2_cat {sp : Addr} :
    ⊢ slots (sp - 224) 18 -∗ slots (sp - 72 - 8) 1 -∗ slots (sp - 72) 2 -∗ slots (sp - 224) 21 := by
  iintro Hs H0 H1
  ihave ⟨H0, -⟩ := slots_succ.1 $$ H0
  ihave H1 := slots_succ.2 $$ [H0 H1]
  · iframe H0; rw [show sp - 72 - 8 + 8 = sp - 72 by bv_omega]; iexact H1
  iapply (slots_split (b := sp - 72 - 8) 18 3 (by bv_omega)).2
  iframe

/-- The continuation after a site. -/
abbrev xd2K (E : CoPset) (Φ : Byte → IP) (e : XGEnv) (n : Nat) (Gr : Vector (BitVec 64) 16) (sp : Addr)
    (D : Nat) (r12v m : BitVec 64) (rip : BitVec 64) (s : Jit.JS) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = rip ∧ xd2V e Gr sp D r12v m (f' .GPR)⌝ -∗ xgW e (n - 7) (sp - 56) s -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- The closure of `xd2_open` at `sp - 56`. -/
abbrev xd2Cl (e : XGEnv) (n : Nat) (sp : Addr) (s : Jit.JS) : IP :=
  iprop(∀ bs, ⌜s.buf.length ≤ bs.length⌝ -∗ slots (sp - 224) 21 -∗ xjOs e.os -∗ xjBuf e.j bs -∗
    xgW e (n - 7) (sp - 56) { s with buf := bs })

set_option maxHeartbeats 16000000 in
/-- Site A, fast path from `0x40d09e` (`rax` the buffer, `rdx` its length): `buf[len++] = 0x4c`. -/
theorem xd2_tA {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v m : BitVec 64} {b : Addr} {cap : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d380#64) (hV : xd2V e Gr sp D r12v m (f .GPR))
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ slots (sp - 224) 21 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xd2Cl e n sp s -∗ xd2K E Φ e n Gr sp D r12v m 0x40d38a#64 (xdpP s 0x4c#8) -∗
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
  have hV' : xd2V e Gr sp D r12v m (f .GPR) := by xd2v
  iapply K $$ %f %⟨hcfg, hrip, hV'⟩ HW

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] in
set_option maxHeartbeats 16000000 in
/-- Site A, grow path from `0x40d2b9` (`edx = esi = nc` the new capacity): store the capacity,
`xrealloc`, reload, and back to `xd2_tA`. -/
theorem xd2_mA {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v m : BitVec 64} {b : Addr} {nc : Nat}
    {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d58e#64) (hV : xd2V e Gr sp D r12v m (f .GPR))
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ slots (sp - 224) 21 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xd2Cl e n sp s -∗ xd2K E Φ e n Gr sp D r12v m 0x40d38a#64 (xdpP s 0x4c#8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  have h4 := hV.1
  ihave ⟨Hs, ⟨%w1, H0⟩, Hs2⟩ := xd2_split $$ Hs
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (e.j + 8#64) b, show sp - 80 = sp - 72 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 72 - 8) w1]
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d59a#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 72 - 8 := by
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
  rw [h4c, h7c, show sp - 72 - 8 - 144 = sp - 224 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := xd2_cat $$ Hs H0 Hs2
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have hV2 : xd2V e Gr sp D r12v m G2 :=
    xd2V_cs hV (by rw [h42]; bv_omega) (fun i hi => (hk2 i hi).trans (hk1 i hi))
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
  iapply xd2_tA (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := G2[0]!) (cap := nc)
    hcfg hrip (by xd2v)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    hlt hcap hl
    $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

theorem xd2_r15 {S nl : Nat} (h : nl + (S + 2) < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 S + BitVec.setWidth 64 (BitVec.ofNat 32 nl) + 2#64)) = BitVec.ofNat 64 (nl + (S + 2)) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] in
set_option maxHeartbeats 16000000 in
/-- Site A from `0x40d35c` (after `load_stack`, `r12 = S`): `r15 = nl + S + 2`, `r14 = 8 r15`,
then read the buffer length and capacity, then the fast path `xd2_tA` or the grow path `xd2_mA`. -/
theorem xd2_sA {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {S : Nat} {oa ma : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d35c#64) (hV : xd2V e Gr sp (S + 2) oa ma (f .GPR))
    (hS : Gr[12]! = BitVec.ofNat 64 S) (hD : S + 2 < 2 ^ 20) (hn : 28 ≤ n) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xd2K E Φ e n Gr sp (S + 2) (BitVec.ofNat 64 ((e.fi.fc.nlocals + (S + 2)) * 8))
        (BitVec.ofNat 64 (e.fi.fc.nlocals + (S + 2))) 0x40d38a#64 (xdpP s 0x4c#8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have hnl := e.hnl
  ihave #Hnl := gP_nl $$ HP
  ihave #Hnb := (show ptsN (e.fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 e.fi.fc.nlocals) ⊢
      bytesQ (e.fp + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 e.fi.fc.nlocals)) by
    rw [ptsN_eq_bytes]) $$ Hnl
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  have h12 : G0[12]! = BitVec.ofNat 64 S := hV.2.2.2.2.2.1.trans hS
  ihave ⟨Hfn, HWc⟩ := xgW_fn $$ HW
  -- mov (%rbx),%rax
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfn (v := e.fp)
  all_goals try (rw [h3])
  all_goals try pside
  ihave HW := HWc $$ Hfn
  ihave ⟨Hs, Hos, HB, Cl⟩ := xd2_open (c := sp - 56) (by omega) $$ HW
  rw [show sp - 56 - 168 = sp - 224 by bv_omega]
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := w7_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := w7_gbuf_len $$ Bc
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  -- mov 0x14(%rax),%eax
  have h0 : (f .GPR)[0]! = e.fp := by xreg
  xstep Hc with Hnb (v := BitVec.ofNat 32 e.fi.fc.nlocals)
  all_goals try (rw [h0])
  all_goals try pside
  -- lea 0x2(%r12,%rax,1),%r15d
  xstep Hc
  rw [h12, xd2_r15 (by omega)] at hgpr
  -- lea 0x0(,%r15,8),%r14d
  xstep Hc
  rw [xdp_r12 (by omega)] at hgpr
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
  have hV' : xd2V e Gr sp (S + 2) (BitVec.ofNat 64 ((e.fi.fc.nlocals + (S + 2)) * 8))
      (BitVec.ofNat 64 (e.fi.fc.nlocals + (S + 2))) (f .GPR) := by
    obtain ⟨v4, v3, v5, v14, v15, v12, v13⟩ := hV
    exact ⟨by xreg; exact v4, by xreg; exact v3, by xreg; exact v5, by xreg, by xreg, by xreg; exact v12,
      by xreg; exact v13⟩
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
      iapply xd2_mA (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096)
        hcfg hrip (by xd2v) (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl) (by omega) (by omega) hl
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
      iapply xd2_mA (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
        hcfg hrip (by xd2v)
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
    iapply xd2_tA (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap)
      hcfg hrip (by xd2v) (by xreg) (by xreg; exact hk2) (by omega) hc1 hl
      $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

set_option maxHeartbeats 16000000 in
/-- Site B, fast path from `0x40d0b9` (`rax` the buffer, `rdx` its length): `buf[len++] = 0x89`. -/
theorem xd2_tB {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v m : BitVec 64} {b : Addr} {cap : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d39b#64) (hV : xd2V e Gr sp D r12v m (f .GPR))
    (h0 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ slots (sp - 224) 21 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xd2Cl e n sp s -∗ xd2K E Φ e n Gr sp D r12v m 0x40d3a5#64 (xdpP s 0x89#8) -∗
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
  have hV' : xd2V e Gr sp D r12v m (f .GPR) := by xd2v
  iapply K $$ %f %⟨hcfg, hrip, hV'⟩ HW

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] in
set_option maxHeartbeats 16000000 in
/-- Site B, grow path from `0x40d1b6` (`edx = esi = nc` the new capacity): store the capacity,
`xrealloc`, reload, and back to `xd2_tB`. -/
theorem xd2_mB {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v m : BitVec 64} {b : Addr} {nc : Nat}
    {wc : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d466#64) (hV : xd2V e Gr sp D r12v m (f .GPR))
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ slots (sp - 224) 21 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xd2Cl e n sp s -∗ xd2K E Φ e n Gr sp D r12v m 0x40d3a5#64 (xdpP s 0x89#8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  have h4 := hV.1
  ihave ⟨Hs, ⟨%w1, H0⟩, Hs2⟩ := xd2_split $$ Hs
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (e.j + 8#64) b, show sp - 80 = sp - 72 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 72 - 8) w1]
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d472#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 72 - 8 := by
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
  rw [h4c, h7c, show sp - 72 - 8 - 144 = sp - 224 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := xd2_cat $$ Hs H0 Hs2
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have hV2 : xd2V e Gr sp D r12v m G2 :=
    xd2V_cs hV (by rw [h42]; bv_omega) (fun i hi => (hk2 i hi).trans (hk1 i hi))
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
  iapply xd2_tB (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := G2[0]!) (cap := nc)
    hcfg hrip (by xd2v)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    hlt hcap hl
    $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] in
set_option maxHeartbeats 16000000 in
/-- Site B from `0x40d0a8`: read the buffer length and capacity, then the fast path `xd2_tB` or
the grow path `xd2_mB`. -/
theorem xd2_sB {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v m : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d38a#64) (hV : xd2V e Gr sp D r12v m (f .GPR))
    (hn : 28 ≤ n) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d330#64 xd2Code -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xd2K E Φ e n Gr sp D r12v m 0x40d3a5#64 (xdpP s 0x89#8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  ihave ⟨Hs, Hos, HB, Cl⟩ := xd2_open (c := sp - 56) (by omega) $$ HW
  rw [show sp - 56 - 168 = sp - 224 by bv_omega]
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
  have hV' : xd2V e Gr sp D r12v m (f .GPR) := by xd2v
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
      iapply xd2_mB (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096)
        hcfg hrip (by xd2v) (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl) (by omega) (by omega) hl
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
      iapply xd2_mB (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
        hcfg hrip (by xd2v)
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
    iapply xd2_tB (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap)
      hcfg hrip (by xd2v) (by xreg) (by xreg; exact hk2) (by omega) hc1 hl
      $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

end SafeJIT.X86.Sep
