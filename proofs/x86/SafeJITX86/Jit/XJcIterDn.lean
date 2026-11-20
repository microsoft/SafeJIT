import SafeJITX86.Jit.XJcIterTail

/-! # One iteration of `jit_compile`'s main loop: an unreachable instruction

`0x40ed90` → `0x40ec8c` (`depth[pc] < 0`): clear the pc map entries of the instruction's other
bytes and `pc += size`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option maxHeartbeats 4000000 in
/-- `0x40edd6`: `pc += k`. -/
theorem xji_dn_end {E : CoPset} {Φ : Byte → IP} {S : Addr} {pc k : Nat} (_hpk : pc + k < 2 ^ 31)
    (f : Regs) (hcfg : Cfg f) (hrip : f .RIP = 0x40edd6#64) (h4 : (f .GPR)[4]! = S)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 k) :
    ⊢ codeAt 0x40ed90#64 xjiDnCode -∗ xjcPc S pc -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40ec8c#64 ∧ g' .GPR = f .GPR⌝ -∗ xjcPc S (pc + k) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hpc K
  unfold xjcPc
  icases Hpc with ⟨Hs, Ha⟩
  rw [ptsN_eq_bytes 4 S (BitVec.ofNat 32 pc)]
  have t12 : BitVec.ofNat 32 pc + gpr32 f 12 = BitVec.ofNat 32 (pc + k) := by
    simp only [gpr32, h12]; apply BitVec.eq_of_toNat_eq; simp; try omega
  generalize hG : f .GPR = Gr at *
  xstep Hc with Hs writes (bytesOf 4 (BitVec.ofNat 32 (pc + k))) (v := BitVec.ofNat 32 pc)
  all_goals try (rw [h4])
  all_goals try xji_side
  · rw [t12]; xji_side
  xstep Hc
  iapply K $$ %f %⟨hcfg, hrip, hgpr⟩ [Hs Ha]
  rw [ptsN_eq_bytes 4 S (BitVec.ofNat 32 (pc + k))]
  isplitl [Hs]
  · iexact Hs
  · iexact Ha

omit G in
theorem xji_dn_sh (pmp : Addr) (pc j : Nat) (_h : pc + j < 2 ^ 31) :
    pmp + (BitVec.ofNat 64 j + BitVec.ofNat 64 pc) <<< 2#2 = pmp + BitVec.ofNat 64 (4 * (pc + j)) := by
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G in
theorem xji_dn_d (pmp : Addr) (a b : Nat) (_h : a + b < 2 ^ 31) :
    pmp + BitVec.ofNat 64 (4 * (a + b)) - (pmp + BitVec.ofNat 64 (4 * a)) = BitVec.ofNat 64 (4 * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

set_option maxHeartbeats 8000000 in
/-- `0x40ed90` → `0x40ec8c` for an instruction of `k` bytes. -/
theorem xji_dn {E : CoPset} {Φ : Byte → IP} {S pmp : Addr} {P : List Int} {pc k : Nat}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hnx : pc + k ≤ P.length) (hL : P.length < 2 ^ 30)
    (g : Regs) (hcfg : Cfg g) (hrip : g .RIP = 0x40ed90#64) (h4 : (g .GPR)[4]! = S)
    (h1 : (g .GPR)[1]! = pmp) (h3 : (g .GPR)[3]! = pmp + BitVec.ofNat 64 (4 * pc))
    (h2 : (g .GPR)[2]! = BitVec.ofNat 64 (k - 1)) (h12 : (g .GPR)[12]! = BitVec.ofNat 64 k)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) :
    ⊢ codeAt 0x40ed90#64 xjiDnCode -∗ xjcPc S pc -∗
      bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40ec8c#64 ∧ ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        xjcPc S (pc + k) -∗ bytesAt pmp rwPerm (xjI32 ((Jit.xjiClr P (pc + 1) (k - 1)).map (BitVec.ofInt 32))) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hpc Hp K
  have t12 : gpr32 g 12 = BitVec.ofNat 32 k := by
    simp only [gpr32, h12]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have hpc31 : pc + k < 2 ^ 31 := by omega
  generalize hG : g .GPR = Gr at *
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · xstep Hc
    xstep Hc
    rw [t12, if_pos (by decide)] at hrip
    iapply xji_dn_end (pc := pc) (k := 1) (by omega) f hcfg hrip (by rw [hgpr, h4]) (by rw [hgpr, h12]) $$ Hc Hpc
    iintro %g' %⟨hc', hr', he'⟩ Hq
    iapply K $$ %g' %⟨hc', hr', fun i _ _ _ => by rw [he', hgpr]⟩ Hq
    rw [show Jit.xjiClr P (pc + 1) (1 - 1) = P from rfl]
    iexact Hp
  · xstep Hc
    xstep Hc
    rw [t12, if_neg (by decide)] at hrip
    subst hgpr
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have r6 : gpr32 f 6 &&& 4#32 = 4#32 := by
      simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne]
      rw [xji_dn_sh pmp pc (2 - 1) (by omega), xji_dn_d pmp pc (2 - 1) (by omega)]; decide
    xstep Hc
    xstep Hc
    rw [r6, if_neg (by decide)] at hrip
    xstep Hc
    have hs := xji_clr_set (pmp := pmp) (P := P) (a := pc + 1) (j := 0) (by omega)
    rw [show Jit.xjiClr P (pc + 1) 0 = P from rfl] at hs
    ihave ⟨%w, Hx, Kx⟩ := hs $$ Hp
    have r3 : (f .GPR)[3]! = pmp + BitVec.ofNat 64 (4 * pc) := by
      simp (disch := decide) only [*, vector_set!_getElem!_ne]
    have r0 : (f .GPR)[0]! = pmp + BitVec.ofNat 64 (4 * (pc + 1)) := by
      simp (disch := decide) only [*, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have r2 : (f .GPR)[2]! = pmp + BitVec.ofNat 64 (4 * (pc + 1)) := by
      simp (disch := decide) only [*, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact xji_dn_sh pmp pc 1 (by omega)
    have r4 : (f .GPR)[4]! = S := by simp (disch := decide) only [*, vector_set!_getElem!_ne]
    have r12 : (f .GPR)[12]! = 2#64 := by simp (disch := decide) only [*, vector_set!_getElem!_ne]
    have ha : pmp + BitVec.ofNat 64 (4 * (pc + 1 + 0)) = pmp + BitVec.ofNat 64 (4 * pc) + 4#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [ha]
    obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
    xstep Hc with Hx writes (bytesOf 4 w1)
    all_goals try rw [h3]
    all_goals try xji_side
    all_goals try (subst hw1; xji_side)
    ihave Hp := Kx $$ [Hx]
    · subst hw1; iexact Hx
    xstep Hc
    xstep Hc
    have e : pmp + BitVec.ofNat 64 (4 * (pc + (2 - 1))) - (pmp + BitVec.ofNat 64 (4 * pc) + 4#64) = 0 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
    rw [h1, h2, h13, h3, xji_dn_sh pmp pc (2 - 1) (by omega), e, if_pos (by decide)] at hrip
    iapply xji_dn_end (pc := pc) (k := 2) (by omega) f hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h12]) $$ Hc Hpc
    iintro %g' %⟨hc', hr', he'⟩ Hq
    iapply K $$ %g' %⟨hc', hr', fun i _ _ _ => by
      rw [he', hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]⟩ Hq
    iexact Hp
  · xstep Hc
    xstep Hc
    rw [t12, if_neg (by decide)] at hrip
    subst hgpr
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have r6 : gpr32 f 6 &&& 4#32 = 0#32 := by
      simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne]
      rw [xji_dn_sh pmp pc (3 - 1) (by omega), xji_dn_d pmp pc (3 - 1) (by omega)]; decide
    xstep Hc
    xstep Hc
    rw [r6, if_pos (by decide)] at hrip
    have hs := xji_clr_set (pmp := pmp) (P := P) (a := pc + 1) (j := 0) (by omega)
    rw [show Jit.xjiClr P (pc + 1) 0 = P from rfl] at hs
    ihave ⟨%w, Hx, Kx⟩ := hs $$ Hp
    have ha : pmp + BitVec.ofNat 64 (4 * (pc + 1 + 0)) = pmp + BitVec.ofNat 64 (4 * pc) + 4#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [ha]
    obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
    xstep Hc with Hx writes (bytesOf 4 w1)
    all_goals try rw [h3]
    all_goals try xji_side
    all_goals try (subst hw1; xji_side)
    ihave Hp := Kx $$ [Hx]
    · subst hw1; iexact Hx
    xstep Hc
    have hs := xji_clr_set (pmp := pmp) (P := P) (a := pc + 1) (j := 1) (by omega)
    ihave ⟨%w, Hx, Kx⟩ := hs $$ Hp
    have ha : pmp + BitVec.ofNat 64 (4 * (pc + 1 + 1)) = pmp + BitVec.ofNat 64 (4 * pc) + 8#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [ha]
    xstep Hc with Hx writes (bytesOf 4 w1)
    all_goals try rw [h3]
    all_goals try xji_side
    all_goals try (subst hw1; xji_side)
    ihave Hp := Kx $$ [Hx]
    · subst hw1; iexact Hx
    xstep Hc
    xstep Hc
    have e : pmp + BitVec.ofNat 64 (4 * (pc + (3 - 1))) - (pmp + BitVec.ofNat 64 (4 * pc) + 8#64) = 0 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
    rw [h1, h2, h13, h3, xji_dn_sh pmp pc (3 - 1) (by omega), e, if_neg (by decide)] at hrip
    iapply xji_dn_end (pc := pc) (k := 3) (by omega) f hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h12]) $$ Hc Hpc
    iintro %g' %⟨hc', hr', he'⟩ Hq
    iapply K $$ %g' %⟨hc', hr', fun i _ _ _ => by
      rw [he', hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]⟩ Hq
    iexact Hp

end SafeJIT.X86.Sep
