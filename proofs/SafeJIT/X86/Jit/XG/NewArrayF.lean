import SafeJIT.X86.Jit.XG.NewArrayE
import SafeJIT.X86.Jit.XG.NewArrayC

/-! `gen_new_array` (`src/x86_64/jit.c`), part F: the `put32(j, off)` loop. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xna_shr (v : BitVec 32) : ∀ i < 4,
    BitVec.setWidth 8 (BitVec.setWidth 64 (v >>> (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 (8 * i))) &&& 31#8))) =
      xnaB v i := by
  intro i hi
  obtain _ | _ | _ | _ | i := i
  all_goals first | omega | skip
  all_goals (unfold xnaB; ext k hk; simp [BitVec.ushiftRight_eq']; try omega)

variable [G : EngineGS] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- One iteration of the loop from `0x40dac8`: `put8(j, off >> 8i)`. -/
theorem xna_lit {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c a5 a12 : Addr} {v : BitVec 32} {i : Nat} (hm : 19 ≤ m) (hi : i < 4) (hL : xnaL c e.j a5 a12 v i f)
    (hl : s.buf.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d9e0#64 xnaCode -∗ gP e Φ -∗ xgW e m c s -∗ xnaLK e Φ E m c a5 a12 v i s -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  obtain ⟨hcfg, hrip, h4, h3, h5, h12, h14, h13⟩ := hL
  rw [if_pos hi] at hrip
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hos, HB, Cl⟩ := xq6p_open (n := m) hm $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xq6p_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xq6p_gbuf_len $$ Bc
  -- mov %r13d,%r15d; mov %r14d,%ecx
  have hr13 : gpr32 f 13 = v := by simp only [gpr32, hG, h13]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hr13] at hgpr
  have hr14 : gpr32 f 14 = BitVec.ofNat 32 (8 * i) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [h14]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hr14] at hgpr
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
  -- shr %cl,%r15d
  have hr15 : gpr32 f 15 = v := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hr15] at hgpr
  have h15 : (f .GPR)[15]!.setWidth 8 = xnaB v i := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xna_shr v i hi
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
  have hk14 : (f .GPR)[14]! = BitVec.ofNat 64 (8 * i) := by xreg; exact h14
  have hk13 : (f .GPR)[13]! = v.setWidth 64 := by xreg; exact h13
  have hk15 : (f .GPR)[15]!.setWidth 8 = xnaB v i := by xreg; exact xna_shr v i hi
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave Hpb := ptsN_of_bytes $$ Hpb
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
      iapply xna_lgrow (e := e) (m := m) (s := s) (b := b) (nc := 4096) (i := i) (v := v)
        hcfg hrip (by xreg; exact hk4) (by xreg; exact hk3) (by xreg; exact hk7)
        (by simp only [gpr32]; xreg; rfl) (by xreg)
        (by xreg; exact hk5) (by xreg; exact hk12) (by xreg; exact hk14) (by xreg; exact hk15)
        (by xreg; exact hk13) hi (by omega) (by omega) hl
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
      iapply xna_lgrow (e := e) (m := m) (s := s) (b := b) (nc := 2 * s.buf.length) (i := i) (v := v)
        hcfg hrip (by xreg; exact hk4) (by xreg; exact hk3) (by xreg; exact hk7)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega)
        (by xreg; exact cs_sext_ofNat (by omega))
        (by xreg; exact hk5) (by xreg; exact hk12) (by xreg; exact hk14) (by xreg; exact hk15)
        (by xreg; exact hk13) hi (by omega) (by omega) hl
        $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl K
  · rw [if_neg (by rw [xq6_zfne (by omega) (by omega) hc]; decide)] at hrip
    iapply xna_lst (e := e) (m := m) (s := s) (b := b) (cap := cap) (i := i) (v := v)
      hcfg hrip (by rw [hG1]; exact hk4) (by rw [hG1]; exact hk3) (by rw [hG1]; exact hk7)
      (by rw [hG1]; exact hk2) (by rw [hG1]; exact hk5) (by rw [hG1]; exact hk12)
      (by rw [hG1]; exact hk14) (by rw [hG1]; exact hk15) (by rw [hG1]; exact hk13)
      hi (by omega) hc1 hl $$ Hc Hs Hos Hpb Hlen Hcap Bc Cl K

/-- The bytes iterations `i..3` append. -/
def xnaBs (v : BitVec 32) (i : Nat) : List Byte := (List.range' i (4 - i)).map (xnaB v)

theorem xnaBs_succ {v : BitVec 32} {i : Nat} (hi : i < 4) : xnaBs v i = xnaB v i :: xnaBs v (i + 1) := by
  obtain _ | _ | _ | _ | i := i <;> first | rfl | omega

theorem xnaBs_zero (v : BitVec 32) : xnaBs v 0 = Jit.le32 v := by
  simp [xnaBs, xnaB, Jit.le32, List.range']

/-- The loop, from iteration `i` (`k = 4 - i` iterations left) to `0x40daf6`. -/
theorem xna_loop {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {c a5 a12 : Addr} {v : BitVec 32}
    (hm : 19 ≤ m) :
    ∀ (k i : Nat) (s : Jit.JS) (f : Regs), i + k = 4 → xnaL c e.j a5 a12 v i f →
      s.buf.length + k < 2 ^ 29 →
      ⊢ codeAt 0x40d9e0#64 xnaCode -∗ gP e Φ -∗ xgW e m c s -∗
        (∀ f', ⌜xnaL c e.j a5 a12 v 4 f'⌝ -∗ xgW e m c { s with buf := s.buf ++ xnaBs v i } -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i s f hik hL _
    obtain rfl : i = 4 := by omega
    iintro #Hc #HP HW K
    have h0 : s.buf ++ xnaBs v 4 = s.buf := by simp [xnaBs]
    rw [h0]
    iapply K $$ %f %hL HW
  | succ k ih =>
    intro i s f hik hL hl
    have hi : i < 4 := by omega
    iintro #Hc #HP HW K
    iapply xna_lit (s := s) hm hi hL (by omega) $$ Hc HP HW
    iintro %f' %hL' HW
    iapply ih (i + 1) { s with buf := s.buf ++ [xnaB v i] } f' (by omega) hL' (by simp; omega) $$ Hc HP HW
    iintro %f'' %hL'' HW
    have h1 : s.buf ++ xnaBs v i = s.buf ++ [xnaB v i] ++ xnaBs v (i + 1) := by rw [xnaBs_succ hi]; simp
    rw [h1]
    iapply K $$ %f'' %hL'' HW

end SafeJIT.X86.Sep
