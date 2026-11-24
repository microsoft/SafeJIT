import SafeJIT.X86.Jit.XG.NewArrayB

/-! `gen_new_array` (`src/x86_64/jit.c`), part C: the inlined `put8` sites. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xq6_zf0 {n : Nat} (h : n < 2 ^ 32) :
    BitVec.ofBool (BitVec.ofNat 32 n == 0) = if n = 0 then 1#1 else 0#1 := by
  by_cases hz : n = 0
  · subst hz; rfl
  · rw [if_neg hz]
    have : (BitVec.ofNat 32 n == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h'; apply hz
      have := congrArg BitVec.toNat h'; simp at this; omega
    rw [this]; rfl

theorem xq6_zfne {n cap : Nat} (h1 : n < 2 ^ 32) (h2 : cap < 2 ^ 32) (h : n ≠ cap) :
    (BitVec.ofNat 32 n - BitVec.ofNat 32 cap == 0) = false := by
  simp only [beq_eq_false_iff_ne]; intro h'; apply h
  have := congrArg BitVec.toNat h'; simp [BitVec.toNat_sub] at this; omega

variable [G : EngineGS] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The `put8(j, 0x8d)` from `0x40da25`. -/
theorem xna_s2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} (hm : 19 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40da25#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d9e0#64 xnaCode -∗ gP e Φ -∗ xgW e m c s -∗
      xq6K e Φ E m c G0 0x40da40#64 { s with buf := s.buf ++ [0x8d#8] } -∗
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
  have hk4 : (f .GPR)[4]! = c := by xreg; exact h4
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
      rw [if_neg (by decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx
      xstep Hc
      xstep Hc
      iapply xna_g2 (e := e) (m := m) (s := s) (b := b) (nc := 4096) (G0 := G0)
        hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3
        (by simp only [gpr32]; xreg; rfl) (by xreg) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · rw [if_neg hz] at hrip
      rw [if_pos (by decide)] at hrip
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
      iapply xna_g2 (e := e) (m := m) (s := s) (b := b) (nc := 2 * s.buf.length) (G0 := G0)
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
    iapply xna_st2 (e := e) (m := m) (s := s) (b := b) (cap := cap) (G0 := G0)
      hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3 (by xreg) (by xreg; exact hk2)
      (by omega) hc1 hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

set_option maxHeartbeats 16000000 in
/-- The `put8(j, disp8)` from `0x40db12` (the byte in `r13b`), then to `0x40da62`. -/
theorem xna_s5 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} {y : Byte} (hm : 19 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40db12#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (hy : G0[13]!.setWidth 8 = y) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d9e0#64 xnaCode -∗ gP e Φ -∗ xgW e m c s -∗
      xq6K e Φ E m c G0 0x40da62#64 { s with buf := s.buf ++ [y] } -∗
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
  -- mov 0x8(%rbx),%rdi
  rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try mside
  ihave Hpb := ptsN_of_bytes $$ Hpb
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
  have hk4 : (f .GPR)[4]! = c := by xreg; exact h4
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  have hk7 : (f .GPR)[7]! = b := by xreg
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
      rw [if_neg (by decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx
      xstep Hc
      xstep Hc
      iapply xna_g5 (e := e) (m := m) (s := s) (b := b) (nc := 4096) (G0 := G0)
        hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3 (by xreg; exact hk7)
        (by simp only [gpr32]; xreg; rfl) (by xreg) hy (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · rw [if_neg hz] at hrip
      rw [if_pos (by decide)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      -- add %edx,%edx; movslq %edx,%rsi; jmp
      xstep Hc
      rw [hx2] at hgpr
      have hdbl : gpr32 f 2 = BitVec.ofNat 32 (2 * s.buf.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp <;> omega
      xstep Hc
      rw [hdbl] at hgpr
      xstep Hc
      iapply xna_g5 (e := e) (m := m) (s := s) (b := b) (nc := 2 * s.buf.length) (G0 := G0)
        hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3 (by xreg; exact hk7)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega)
        (by xreg; exact cs_sext_ofNat (by omega)) hy (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · rw [if_neg (by rw [xq6_zfne (by omega) (by omega) hc]; decide)] at hrip
    iapply xna_st5 (e := e) (m := m) (s := s) (b := b) (cap := cap) (G0 := G0)
      hcfg hrip (by rw [hG1]; exact hk4) (by rw [hG1]; exact hk) h3 (by rw [hG1]; exact hk7)
      (by rw [hG1]; exact hk2) hy (by omega) hc1 hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

set_option maxHeartbeats 16000000 in
/-- The `put8(j, 0x48)` from `0x40da12`, with the code buffer open (`rdi` the buffer, `rdx` its
length). -/
theorem xna_s1 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {cap : Nat} {G0 : Vector (BitVec 64) 16}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40da12#64) (h4 : (f .GPR)[4]! = c)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h7 : (f .GPR)[7]! = b) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length)
    (hle : s.buf.length ≤ cap) (hc1 : cap ≤ max 4096 (2 * s.buf.length)) (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d9e0#64 xnaCode -∗ gP e Φ -∗ slots (c - 152) 19 -∗ xjOs e.os -∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (e.j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xq6Cl e m c s -∗ xq6K e Φ E m c G0 0x40da25#64 { s with buf := s.buf ++ [0x48#8] } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP Hs Hos Hpb Hlen Hcap Bc Cl K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hG, h2]; apply BitVec.eq_of_toNat_eq; simp
  -- cmp 0x14(%rbx),%edx
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [h3'] | (xreg; rw [h3']))
  all_goals try pside
  rw [hx2] at hzf
  -- je
  xstep Hc
  have hk4 : (f .GPR)[4]! = c := by rw [hgpr]; exact h4
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by rw [hgpr]; exact h2
  have hk7 : (f .GPR)[7]! = b := by rw [hgpr]; exact h7
  have hkk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by rw [hgpr]; exact hk i hi
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  clear hk
  have hk := hkk
  clear hkk
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hG1, hk2]; apply BitVec.eq_of_toNat_eq; simp
    -- test %edx,%edx; je
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    rw [xq6_zf0 (by omega)] at hrip
    by_cases hz : s.buf.length = 0
    · rw [if_pos hz] at hrip
      rw [if_pos (by decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx; jmp
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xna_g1 (e := e) (m := m) (s := s) (b := b) (nc := 4096) (G0 := G0)
        hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3 (by xreg; exact hk7)
        (by simp only [gpr32]; xreg; rfl) (by xreg) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
    · rw [if_neg hz] at hrip
      rw [if_neg (by decide)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      -- add %edx,%edx; movslq %edx,%rsi
      xstep Hc
      rw [hx2] at hgpr
      have hdbl : gpr32 f 2 = BitVec.ofNat 32 (2 * s.buf.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp <;> omega
      xstep Hc
      rw [hdbl] at hgpr
      iapply xna_g1 (e := e) (m := m) (s := s) (b := b) (nc := 2 * s.buf.length) (G0 := G0)
        hcfg hrip (by xreg; exact hk4) (by xq6_ck) h3 (by xreg; exact hk7)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · rw [if_neg (by rw [xq6_zfne (by omega) (by omega) hc]; decide)] at hrip
    iapply xna_st1 (e := e) (m := m) (s := s) (b := b) (cap := cap) (G0 := G0)
      hcfg hrip (by rw [hG1]; exact hk4) (by rw [hG1]; exact hk) h3 (by rw [hG1]; exact hk7)
      (by rw [hG1]; exact hk2) (by omega) hc1 hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

end SafeJIT.X86.Sep
