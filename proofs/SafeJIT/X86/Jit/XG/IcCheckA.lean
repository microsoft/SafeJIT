import SafeJIT.X86.Jit.XG.IcCheckCode
import SafeJIT.X86.Jit.XG.NewArrayC

/-! `gen_ic_check` (`src/x86_64/jit.c`), part A: the three inlined `put8` sites (of `SHIFTI`,
`SHIFTI` and `ALUI`), each with its fast path (`xicc_stK`) and grow path (`xicc_gK`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- After the first site (`0x40e198`): the arguments of the next `emit` set so far. -/
def xiccR1 (j : Addr) (f : Regs) : Prop :=
  (f .GPR)[7]! = j ∧ (f .GPR)[6]!.setWidth 32 = 0#32 ∧ (f .GPR)[1]!.setWidth 32 = 0xc1#32 ∧
    (f .GPR)[8]!.setWidth 32 = 5#32 ∧ (f .GPR)[9]!.setWidth 8 = 0#8

/-- After the second site (`0x40e1d9`). -/
def xiccR2 (j : Addr) (f : Regs) : Prop :=
  (f .GPR)[7]! = j ∧ (f .GPR)[6]!.setWidth 32 = 0#32 ∧ (f .GPR)[1]!.setWidth 32 = 0x8b#32 ∧
    (f .GPR)[8]!.setWidth 32 = 0xa#32 ∧ (f .GPR)[9]!.setWidth 8 = 1#8

/-- After the third site (`0x40e229`). -/
def xiccR3 (j : Addr) (f : Regs) : Prop :=
  (f .GPR)[7]! = j ∧ (f .GPR)[6]!.setWidth 32 = 5#32

variable [G : EngineGS]

/-- The continuation of a site ending at `rip`, with the register facts `R`. -/
abbrev xiccK (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (m : Nat) (c : Addr) (G0 : Vector (BitVec 64) 16)
    (rip : BitVec 64) (R : Regs → Prop) (s : Jit.JS) : IP :=
  iprop(∀ f', ⌜xq6Post G0 c rip f' ∧ R f'⌝ -∗ xgW e m c s -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The fast path of site 1 from `0x40e17b` (`rax` the buffer, `rdx` its length). -/
theorem xicc_st1 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {cap : Nat} {G0 : Vector (BitVec 64) 16}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e17b#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h7 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40e0a0#64 xiccCode -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xq6Cl e m c s -∗ xiccK e Φ E m c G0 0x40e198#64 (xiccR1 e.j) { s with buf := s.buf ++ [0x10#8] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%ecx
  xstep Hc
  xstep Hc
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
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (0x10#8))
  all_goals try (first | rw [h7, h2] | (xreg; rw [h7, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← xq6p_byte]
  subst hl1
  ihave Hbuf := xq6p_close_buf (j := e.j) (b := b) (bs := s.buf ++ [0x10#8]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [0x10#8]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [0x10#8]) %(by simp) Hs Hos Hbuf
  have hR : xiccR1 e.j f := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | (xreg; exact h3') | (xreg; rfl)
  iapply K $$ %f %⟨⟨hcfg, hrip, by xreg; exact h4, by xq6_ck⟩, hR⟩ HW

set_option maxHeartbeats 16000000 in
/-- The grow path of site 1 from `0x40e312` (`edx = esi = nc` the new capacity). -/
theorem xicc_g1 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {nc : Nat} {wc : BitVec 32} {G0 : Vector (BitVec 64) 16}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e312#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40e0a0#64 xiccCode -∗ gP e Φ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xq6Cl e m c s -∗ xiccK e Φ E m c G0 0x40e198#64 (xiccR1 e.j) { s with buf := s.buf ++ [0x10#8] } -∗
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
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try mside
  ihave Hpb := ptsN_of_bytes $$ Hpb
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e31e#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [hgpr]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = c - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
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
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply xicc_st1 (e := e) (m := m) (s := s) (b := G2[0]!) (cap := nc) (G0 := G0)
    hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    (by xq6_ck) h3
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    hlt hcap hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

set_option maxHeartbeats 16000000 in
/-- Site 1: the `put8(j, 0x10#8)` from `0x40e166`. -/
theorem xicc_s1 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} (hm : 19 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e166#64) (h4 : (f .GPR)[4]! = c - 32)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40e0a0#64 xiccCode -∗ gP e Φ -∗ xgW e m c s -∗ xiccK e Φ E m c G0 0x40e198#64 (xiccR1 e.j) { s with buf := s.buf ++ [0x10#8] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨Hs, Hos, HB, Cl⟩ := xq6p_open (n := m) hm $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xq6p_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xq6p_gbuf_len $$ Bc
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try pside
  -- add $0x20,%rsp
  xstep Hc
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  -- cmp 0x14(%rbx),%edx
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try pside
  rw [hx2] at hzf
  -- je
  xstep Hc
  have hk4 : (f .GPR)[4]! = c := by xreg; rw [h4]; bv_omega
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  have hkk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  clear hk
  have hk := hkk
  clear hkk
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hG1, hk2]; apply BitVec.eq_of_toNat_eq; simp
    -- test %edx,%edx; jne
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    rw [xq6_zf0 (by omega)] at hrip
    by_cases hz : s.buf.length = 0
    · rw [if_pos hz] at hrip
      first | rw [if_pos (by decide)] at hrip | rw [if_neg (by decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx
      xstep Hc
      xstep Hc
      iapply xicc_g1 (e := e) (m := m) (s := s) (b := b) (nc := 4096) (G0 := G0)
        hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3
        (by simp only [gpr32]; xreg; rfl) (by xreg) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · rw [if_neg hz] at hrip
      first | rw [if_pos (by decide)] at hrip | rw [if_neg (by decide)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      -- add %edx,%edx; movslq %edx,%rsi; jmp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * s.buf.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp <;> omega
      xstep Hc
      rw [hy] at hgpr
      xstep Hc
      iapply xicc_g1 (e := e) (m := m) (s := s) (b := b) (nc := 2 * s.buf.length) (G0 := G0)
        hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · rw [if_neg (by rw [xq6_zfne (by omega) (by omega) hc]; decide)] at hrip
    -- mov 0x8(%rbx),%rax
    rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (first | (rw [hk 3 (by decide), h3]) | (xreg; rw [hk 3 (by decide), h3]))
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xicc_st1 (e := e) (m := m) (s := s) (b := b) (cap := cap) (G0 := G0)
      hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3 (by xreg) (by xreg; exact hk2)
      (by omega) hc1 hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

set_option maxHeartbeats 16000000 in
/-- The fast path of site 2 from `0x40e1b9` (`rax` the buffer, `rdx` its length). -/
theorem xicc_st2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {cap : Nat} {G0 : Vector (BitVec 64) 16}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e1b9#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h7 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40e0a0#64 xiccCode -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xq6Cl e m c s -∗ xiccK e Φ E m c G0 0x40e1d9#64 (xiccR2 e.j) { s with buf := s.buf ++ [0x10#8] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%ecx
  xstep Hc
  xstep Hc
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
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try (rw [hl])
  all_goals try pside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (0x10#8))
  all_goals try (first | rw [h7, h2] | (xreg; rw [h7, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← xq6p_byte]
  subst hl1
  ihave Hbuf := xq6p_close_buf (j := e.j) (b := b) (bs := s.buf ++ [0x10#8]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [0x10#8]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [0x10#8]) %(by simp) Hs Hos Hbuf
  have hR : xiccR2 e.j f := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | (xreg; exact h3') | (xreg; rfl)
  iapply K $$ %f %⟨⟨hcfg, hrip, by xreg; exact h4, by xq6_ck⟩, hR⟩ HW

set_option maxHeartbeats 16000000 in
/-- The grow path of site 2 from `0x40e36e` (`edx = esi = nc` the new capacity). -/
theorem xicc_g2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {nc : Nat} {wc : BitVec 32} {G0 : Vector (BitVec 64) 16}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e36e#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40e0a0#64 xiccCode -∗ gP e Φ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xq6Cl e m c s -∗ xiccK e Φ E m c G0 0x40e1d9#64 (xiccR2 e.j) { s with buf := s.buf ++ [0x10#8] } -∗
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
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try mside
  ihave Hpb := ptsN_of_bytes $$ Hpb
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e37a#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [hgpr]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = c - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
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
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply xicc_st2 (e := e) (m := m) (s := s) (b := G2[0]!) (cap := nc) (G0 := G0)
    hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    (by xq6_ck) h3
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    hlt hcap hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

set_option maxHeartbeats 16000000 in
/-- Site 2: the `put8(j, 0x10#8)` from `0x40e1a7`. -/
theorem xicc_s2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} (hm : 19 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e1a7#64) (h4 : (f .GPR)[4]! = c - 8)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40e0a0#64 xiccCode -∗ gP e Φ -∗ xgW e m c s -∗ xiccK e Φ E m c G0 0x40e1d9#64 (xiccR2 e.j) { s with buf := s.buf ++ [0x10#8] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨Hs, Hos, HB, Cl⟩ := xq6p_open (n := m) hm $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xq6p_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xq6p_gbuf_len $$ Bc
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := c - 8) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try pside
  -- pop %rcx
  rw [ptsN_eq_bytes 8 (c - 8) w1]
  xstep Hc with H0 (v := w1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  ihave H0 := ptsN_of_bytes $$ H0
  ihave H0 := slots_of_ptsN $$ H0
  ihave Hs := slots_cat 18 1 (by bv_omega) $$ Hs H0
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  -- cmp 0x14(%rbx),%edx
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try pside
  rw [hx2] at hzf
  -- je
  xstep Hc
  have hk4 : (f .GPR)[4]! = c := by xreg; rw [h4]; bv_omega
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  have hkk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  clear hk
  have hk := hkk
  clear hkk
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hG1, hk2]; apply BitVec.eq_of_toNat_eq; simp
    -- test %edx,%edx; jne
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    rw [xq6_zf0 (by omega)] at hrip
    by_cases hz : s.buf.length = 0
    · rw [if_pos hz] at hrip
      first | rw [if_pos (by decide)] at hrip | rw [if_neg (by decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx
      xstep Hc
      xstep Hc
      iapply xicc_g2 (e := e) (m := m) (s := s) (b := b) (nc := 4096) (G0 := G0)
        hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3
        (by simp only [gpr32]; xreg; rfl) (by xreg) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · rw [if_neg hz] at hrip
      first | rw [if_pos (by decide)] at hrip | rw [if_neg (by decide)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      -- add %edx,%edx; movslq %edx,%rsi; jmp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * s.buf.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp <;> omega
      xstep Hc
      rw [hy] at hgpr
      xstep Hc
      iapply xicc_g2 (e := e) (m := m) (s := s) (b := b) (nc := 2 * s.buf.length) (G0 := G0)
        hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · rw [if_neg (by rw [xq6_zfne (by omega) (by omega) hc]; decide)] at hrip
    -- mov 0x8(%rbx),%rax
    rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (first | (rw [hk 3 (by decide), h3]) | (xreg; rw [hk 3 (by decide), h3]))
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xicc_st2 (e := e) (m := m) (s := s) (b := b) (cap := cap) (G0 := G0)
      hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3 (by xreg) (by xreg; exact hk2)
      (by omega) hc1 hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

set_option maxHeartbeats 16000000 in
/-- The fast path of site 3 from `0x40e217` (`rax` the buffer, `rdx` its length). -/
theorem xicc_st3 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {cap : Nat} {G0 : Vector (BitVec 64) 16}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e217#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h7 : (f .GPR)[0]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hlt : s.buf.length < cap) (hcap : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40e0a0#64 xiccCode -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xq6Cl e m c s -∗ xiccK e Φ E m c G0 0x40e229#64 (xiccR3 e.j) { s with buf := s.buf ++ [0x04#8] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hos Hpb Hlen Hcap Bc Cl K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  -- lea 0x1(%rdx),%ecx
  xstep Hc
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
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try (rw [hl])
  all_goals try pside

  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 s.buf.length) vc]
  xstep Hc with Hb writes (bytesOf 1 (0x04#8))
  all_goals try (first | rw [h7, h2] | (xreg; rw [h7, h2]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  rw [← xq6p_byte]
  subst hl1
  ihave Hbuf := xq6p_close_buf (j := e.j) (b := b) (bs := s.buf ++ [0x04#8]) (cap := cap)
    (by simp; omega) (by simp; omega) $$ Hpb [Hlen] Hcap Bc
  · rw [show (s.buf ++ [0x04#8]).length = s.buf.length + 1 by simp]; iexact Hlen
  ihave HW := Cl $$ %(s.buf ++ [0x04#8]) %(by simp) Hs Hos Hbuf
  have hR : xiccR3 e.j f := by
    refine ⟨?_, ?_⟩ <;> first | (xreg; exact h3') | (xreg; rfl)
  iapply K $$ %f %⟨⟨hcfg, hrip, by xreg; exact h4, by xq6_ck⟩, hR⟩ HW

set_option maxHeartbeats 16000000 in
/-- The grow path of site 3 from `0x40e33e` (`edx = esi = nc` the new capacity). -/
theorem xicc_g3 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {nc : Nat} {wc : BitVec 32} {G0 : Vector (BitVec 64) 16}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e33e#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (hx2 : gpr32 f 2 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hlt : s.buf.length < nc) (hcap : nc ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40e0a0#64 xiccCode -∗ gP e Φ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b s.buf.length s.buf -∗
      xq6Cl e m c s -∗ xiccK e Φ E m c G0 0x40e229#64 (xiccR3 e.j) { s with buf := s.buf ++ [0x04#8] } -∗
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
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try mside
  ihave Hpb := ptsN_of_bytes $$ Hpb
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e34a#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (first | (rw [hgpr]; rw [h4]) | rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = c - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h4]
  have h7c : (f .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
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
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  subst hb2
  iapply xicc_st3 (e := e) (m := m) (s := s) (b := G2[0]!) (cap := nc) (G0 := G0)
    hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [h42]; bv_omega)
    (by xq6_ck) h3
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    hlt hcap hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

set_option maxHeartbeats 16000000 in
/-- Site 3: the `put8(j, 0x04#8)` from `0x40e202`. -/
theorem xicc_s3 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} (hm : 19 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e202#64) (h4 : (f .GPR)[4]! = c - 32)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40e0a0#64 xiccCode -∗ gP e Φ -∗ xgW e m c s -∗ xiccK e Φ E m c G0 0x40e229#64 (xiccR3 e.j) { s with buf := s.buf ++ [0x04#8] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨Hs, Hos, HB, Cl⟩ := xq6p_open (n := m) hm $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xq6p_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xq6p_gbuf_len $$ Bc
  -- movslq 0x10(%rbx),%rdx
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try pside
  -- add $0x20,%rsp
  xstep Hc
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  -- cmp 0x14(%rbx),%edx
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try pside
  rw [hx2] at hzf
  -- je
  xstep Hc
  have hk4 : (f .GPR)[4]! = c := by xreg; rw [h4]; bv_omega
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  have hkk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  clear hk
  have hk := hkk
  clear hkk
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hlen := ptsN_of_bytes $$ Hlen
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hG1, hk2]; apply BitVec.eq_of_toNat_eq; simp
    -- test %edx,%edx; jne
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    rw [xq6_zf0 (by omega)] at hrip
    by_cases hz : s.buf.length = 0
    · rw [if_pos hz] at hrip
      first | rw [if_pos (by decide)] at hrip | rw [if_neg (by decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx
      xstep Hc
      xstep Hc
      iapply xicc_g3 (e := e) (m := m) (s := s) (b := b) (nc := 4096) (G0 := G0)
        hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3
        (by simp only [gpr32]; xreg; rfl) (by xreg) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · rw [if_neg hz] at hrip
      first | rw [if_pos (by decide)] at hrip | rw [if_neg (by decide)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      -- add %edx,%edx; movslq %edx,%rsi; jmp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * s.buf.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp <;> omega
      xstep Hc
      rw [hy] at hgpr
      xstep Hc
      iapply xicc_g3 (e := e) (m := m) (s := s) (b := b) (nc := 2 * s.buf.length) (G0 := G0)
        hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · rw [if_neg (by rw [xq6_zfne (by omega) (by omega) hc]; decide)] at hrip
    -- mov 0x8(%rbx),%rax
    rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (first | (rw [hk 3 (by decide), h3]) | (xreg; rw [hk 3 (by decide), h3]))
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xicc_st3 (e := e) (m := m) (s := s) (b := b) (cap := cap) (G0 := G0)
      hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3 (by xreg) (by xreg; exact hk2)
      (by omega) hc1 hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

end SafeJIT.X86.Sep
