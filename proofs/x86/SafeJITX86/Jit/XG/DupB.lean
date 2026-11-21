import SafeJITX86.Jit.XG.DupA

/-! `gen_dup` (`src/x86_64/jit.c`), part B: the ModRM byte of the `STORE` (`5b`, `disp8`, or `9b`,
`disp32`) at site C and the shared grow path `G` at `0x40d22a`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The continuation after a site, for any `r13`. -/
abbrev xdpKA (E : CoPset) (Φ : Byte → IP) (e : XGEnv) (n : Nat) (Gr : Vector (BitVec 64) 16) (sp : Addr)
    (D : Nat) (r12v : BitVec 64) (rip : BitVec 64) (s : Jit.JS) : IP :=
  iprop(∀ f' m, ⌜Cfg f' ∧ f' .RIP = rip ∧ xdpV e Gr sp D r12v m (f' .GPR)⌝ -∗ xgW e (n - 5) (sp - 40) s -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The shared grow path from `0x40d233` (`eax = esi = nc` the new capacity, `rdi` the buffer,
`r14b = v`, `r13 = fl` the site): `xrealloc`, `buf[len++] = v`, and back to the site `fl`. -/
theorem xdp_gm {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp : Addr} {D : Nat} {r12v : BitVec 64} {b : Addr} {nc fl : Nat}
    {v : Byte} {wc : BitVec 32} {rip' : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d233#64) (hV : xdpV e Gr sp D r12v (BitVec.ofNat 64 fl) (f .GPR))
    (hx0 : gpr32 f 0 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc) (h7 : (f .GPR)[7]! = b)
    (h14 : (f .GPR)[14]!.setWidth 8 = v) (hfl : fl = 1 ∨ fl = 2)
    (hr : rip' = if fl = 1 then 0x40d182#64 else 0x40d136#64)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40d060#64 xdpCode -∗ gP e Φ -∗ slots (sp - 192) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xdpCl e n sp s -∗ xdpKA E Φ e n Gr sp D r12v rip' (xdpP s v) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  generalize hG : f .GPR = G0 at *
  have h3 := hV.2.1
  have h4 := hV.1
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := sp - 48) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, show sp - 48 = sp - 40 - 8 by bv_omega,
    ptsN_eq_bytes 8 (sp - 40 - 8) w1]
  -- mov %eax,0x14(%rbx)
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h3])
  all_goals try (rw [hx0])
  all_goals try pside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  -- call xrealloc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d23b#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h4]) | rw [h4] | rw [e1, h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 40 - 8 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have M := w7_xrealloc (os := e.os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := e.pm)
    (cap := s.buf.length) (n := nc) (bs := s.buf) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show sp - 40 - 8 - 144 = sp - 192 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr e1 hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  have hV2 : xdpV e Gr sp D r12v (BitVec.ofNat 64 fl) G2 := by
    obtain ⟨v4, v3, v5, v12, v13, v15⟩ := hV
    refine ⟨by rw [h42]; bv_omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [hk2 3 (by decide), hk1 3 (by decide)]; assumption)
      | (rw [hk2 5 (by decide), hk1 5 (by decide)]; assumption)
      | (rw [hk2 12 (by decide), hk1 12 (by decide)]; assumption)
      | (rw [hk2 13 (by decide), hk1 13 (by decide)]; assumption)
      | (rw [hk2 15 (by decide), hk1 15 (by decide)]; assumption)
  have h142 : G2[14]!.setWidth 8 = v := by rw [hk2 14 (by decide), hk1 14 (by decide)]; exact h14
  clear hV
  have h32 : G2[3]! = e.j := hV2.2.1
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := G2[0]!) 1 (by omega) (by omega) $$ Bc
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h32])
  all_goals try pside
  -- mov %rax,0x8(%rbx)
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb writes (bytesOf 8 G2[0]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try mside
  -- lea 0x1(%rdx),%ecx
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (s.buf.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f2 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  -- mov %ecx,0x10(%rbx)
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (first | rw [h32] | (xreg; rw [h32]))
  all_goals try (rw [hl])
  all_goals try pside
  -- mov %r14b,(%rax,%rdx)
  have h2 : (f2 .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by xreg; exact cs_sext_ofNat (by omega)
  have h0 : (f2 .GPR)[0]! = G2[0]! := by xreg
  have h14' : (f2 .GPR)[14]!.setWidth 8 = v := by xreg; exact h142
  rw [ptsN_eq_bytes 1 (G2[0]! + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 v)
  all_goals try (first | rw [h0, h2] | (xreg; rw [h0, h2]))
  all_goals try (first | rw [h14'] | rw [h142])
  all_goals try (rw [cs_sext_ofNat (by omega)])
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← w7_byte]
  subst hl1
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hbuf := w7_close_buf (j := e.j) (b := G2[0]!) (bs := s.buf ++ [v]) (cap := nc)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [v]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [v]) %(by simp) Hs Hos Hbuf
  have hV3 : xdpV e Gr sp D r12v (BitVec.ofNat 64 fl) (f2 .GPR) := by xdpv
  have e13 : gpr32 f2 13 = BitVec.ofNat 32 fl := by
    unfold gpr32; rw [hV3.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq; simp
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  have e13f : ∀ g : Regs, g .GPR = G3 → gpr32 g 13 = BitVec.ofNat 32 fl := by
    intro g hg; rw [← e13]; unfold gpr32; rw [hg, hG3]
  -- cmp $0x1,%r13d; je
  xstep Hc
  rw [e13] at hzf
  xstep Hc
  rcases hfl with rfl | rfl
  · rw [if_pos (by decide)] at hrip
    iapply K $$ %f2 %(BitVec.ofNat 64 1) %⟨hcfg, by rw [hrip, hr]; rfl, by rw [hgpr]; exact hV3⟩ HW
  · rw [if_neg (by decide)] at hrip
    xstep Hc
    rw [e13f _ (by assumption)] at hzf
    xstep Hc
    rw [if_neg (by decide)] at hrip
    xstep Hc
    iapply K $$ %f2 %(BitVec.ofNat 64 2) %⟨hcfg, by rw [hrip, hr]; rfl, by rw [hgpr]; exact hV3⟩ HW

end SafeJIT.X86.Sep
