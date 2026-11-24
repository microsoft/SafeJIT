import SafeJIT.X86.Jit.XG.NewArrayCode

/-! `gen_new_array` (`src/x86_64/jit.c`), part D: the shared grow path of the `ModRM` byte. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- Where the shared grow path at `0x40dbba` continues (by `r14d`). -/
def xnaT (t : Nat) : BitVec 64 := if t = 1 then 0x40db12#64 else if t = 2 then 0x40dac5#64 else 0x40da62#64

variable [G : EngineGS]

set_option maxHeartbeats 16000000 in
/-- The store of the shared `put8` grow path at `0x40dbd3` (the byte in `r15b`), then the dispatch on `r14d`. -/
theorem xna_stG {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {cap : Nat} {G0 : Vector (BitVec 64) 16} {y : Byte} {t : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dbd3#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h7 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hy : G0[15]!.setWidth 8 = y) (ht : G0[14]! = BitVec.ofNat 64 t) (ht2 : t ≤ 2)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d9e0#64 xnaCode -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xq6Cl e m c s -∗ xq6K e Φ E m c G0 (xnaT t) { s with buf := s.buf ++ [y] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  xstep Hc
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (s.buf.length + 1) := ⟨_, rfl⟩
  have hl : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [ptsN_eq_bytes 4 (e.j + 16#64) _]
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try (rw [hl])
  all_goals try pside
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (Gi[15]!.setWidth 8))
  all_goals try (first | rw [h7, h2] | (xreg; rw [h7, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  have hy' : Gi[15]!.setWidth 8 = y := by rw [hk 15 (by decide), hy]
  rw [hy']
  ihave Bc := Kc $$ Hb
  rw [← xq6p_byte]
  subst hl1
  ihave Hbuf := xq6p_close_buf (j := e.j) (b := b) (bs := s.buf ++ [y]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [y]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [y]) %(by simp) Hs Hos Hbuf
  have hkk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  have hk4 : (f .GPR)[4]! = c := by xreg; exact h4
  have hx14 : gpr32 f 14 = BitVec.ofNat 32 t := by
    unfold gpr32; rw [hkk 14 (by decide), ht]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  have hx14g : G1[14]!.setWidth 32 = BitVec.ofNat 32 t := by rw [← hx14]; unfold gpr32; rw [hG1]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
  · xstep Hc
    rw [hx14] at hzf
    xstep Hc
    replace hrip : f .RIP = 0x40dbe7#64 := by rw [hrip]; decide
    have hx : gpr32 f 14 = BitVec.ofNat 32 0 := by unfold gpr32; rw [hgpr]; exact hx14g
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    iapply K $$ %f %⟨hcfg, by rw [hrip]; decide, by rw [hgpr]; exact hk4, fun i hi => by rw [hgpr]; exact hkk i hi⟩ HW
  · xstep Hc
    rw [hx14] at hzf
    xstep Hc
    iapply K $$ %f %⟨hcfg, by rw [hrip]; decide, by rw [hgpr]; exact hk4, fun i hi => by rw [hgpr]; exact hkk i hi⟩ HW
  · xstep Hc
    rw [hx14] at hzf
    xstep Hc
    replace hrip : f .RIP = 0x40dbe7#64 := by rw [hrip]; decide
    have hx : gpr32 f 14 = BitVec.ofNat 32 2 := by unfold gpr32; rw [hgpr]; exact hx14g
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    replace hrip : f .RIP = 0x40dbf1#64 := by rw [hrip]; decide
    xstep Hc
    iapply K $$ %f %⟨hcfg, by rw [hrip]; decide, by rw [hgpr]; exact hk4, fun i hi => by rw [hgpr]; exact hkk i hi⟩ HW

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The grow-and-store path shared by the `ModRM` byte sites, from `0x40dbc3`. -/
theorem xna_gG {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {nc : Nat} {wc : BitVec 32} {G0 : Vector (BitVec 64) 16} {y : Byte} {t : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40dbc3#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h7 : (f .GPR)[7]! = b)
    (hx2 : gpr32 f 0 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hy : G0[15]!.setWidth 8 = y) (ht : G0[14]! = BitVec.ofNat 64 t) (ht2 : t ≤ 2)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d9e0#64 xnaCode -∗ gP e Φ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xq6Cl e m c s -∗ xq6K e Φ E m c G0 (xnaT t) { s with buf := s.buf ++ [y] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := c - 8) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (e.j + 20#64) wc, ptsN_eq_bytes 8 (c - 8) w1]
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h3'])
  all_goals try (rw [hx2])
  all_goals try pside
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40dbcb#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [hgpr]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = c - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h7
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 nc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  have M := xq6p_xrealloc (os := e.os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := e.pm)
    (cap := s.buf.length) (n := nc) (bs := s.buf) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show c - 8 - 144 = c - 152 by bv_omega] at M
  iapply M $$ HR HΦ Hs Hos Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, Hos, Bc⟩ H0
  subst hra1
  ihave H0 := xeb_slot $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  clear hgpr hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  replace hk : ∀ i ∈ calleeSaved, G2[i]! = G0[i]! := fun i hi => by rw [hk2 i hi, hk1 i hi]
  have h32 : G2[3]! = e.j := by rw [hk 3 (by decide), h3]
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h32])
  all_goals try pside
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G2[0]! := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h32])
  all_goals try (subst hb2; mside)
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply xna_stG (e := e) (m := m) (s := s) (b := G2[0]!) (cap := nc) (G0 := G0)
    hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    (by xq6_ck) h3
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega)) hy ht ht2
    hlt hcap hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

end SafeJIT.X86.Sep
