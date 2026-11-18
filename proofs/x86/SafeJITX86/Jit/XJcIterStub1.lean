import SafeJITX86.Jit.XJcIterStubG
import SafeJITX86.Jit.Intf.Helpers

/-! # One iteration of `jit_compile`'s main loop: the deopt stub, part 1

`0x40bce0` → `0x40bd47`: `over = jump_fwd(j)` and `patch_all(j, guards)`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xji_slot {a : Addr} {w : BitVec 64} : ⊢ bytesAt a rwPerm (qword w) -∗ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

omit G in
theorem xji_jle0 (n : Nat) (h0 : 0 < n) (h : n < 2 ^ 31) :
    ¬(BitVec.ofBool (BitVec.ofNat 32 n == 0) = 1#1 ∨ BitVec.ofBool (BitVec.ofNat 32 n).msb ≠ 0) := by
  have hb : ∀ a : BitVec 32, 0#32 < a → a < 0x80000000#32 →
      ¬(BitVec.ofBool (a == 0) = 1#1 ∨ BitVec.ofBool a.msb ≠ 0) := by
    intro a; bv_decide
  exact hb _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega)

omit G in
theorem xji_bfB_length : (Jit.branchFwdB none).length = 5 := rfl

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- The stub up to the guard patching (`0x40bce0` → `0x40bd47`). -/
theorem xji_st1 {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm} {S : Addr}
    {bs : List Byte} {gs : List Nat} {tot : Nat}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40bce0#64) (h4 : (g .GPR)[4]! = S) (hS : S.toNat % 16 = 0)
    (hsl : 2056 ≤ S.toNat) (hgs : gs ≠ []) (hb : ∀ x ∈ gs, x + 4 ≤ bs.length)
    (hl : bs.length + 64 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x40bce0#64 xjiStCode -∗ slots (S - 312#64) 39 -∗ xjOs os -∗
      xjBuf (S + 0x60#64) bs -∗ xjGuards (S + 0x60#64) gs tot -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40bd47#64 ∧ (g' .GPR)[4]! = S ∧
          (g' .GPR)[5]! = BitVec.ofNat 64 (bs.length + 1) ∧
          ∀ i ∈ calleeSaved, i ≠ 5 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        slots (S - 312#64) 39 -∗ xjOs os -∗
        xjBuf (S + 0x60#64) (Jit.xjPatchAllB (bs ++ Jit.branchFwdB none) (bs.length + 5) gs) -∗
        xjGuards (S + 0x60#64) gs tot -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hc Hs Hos Hbuf Hgd K
  ihave ⟨Hs38, Hs1⟩ := (slots_split (b := S - 8#64) 38 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs14, Hs24⟩ := (slots_split (b := S - 200#64) 14 24 (by bv_omega)).1 $$ Hs38
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (S - 8#64) w0]
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40bcef#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = 0xffffffff#32 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (bs := bs) (cc := none) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c (by simp) (by omega)
  rw [h4c, show S - 8#64 - 192 = S - 200#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs24 Hos Hbuf H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hax, Hs24, Hos, Hbuf⟩ H0
  subst hra1
  ihave H0 := xji_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  rw [List.length_append, xji_bfB_length] at hax
  clear hk2 hk1 h6c h7c h4c hs8 e1 hcfg hrip h42 M
  have hx5 : BitVec.signExtend 64 (gpr32 f2 0) = BitVec.ofNat 64 (bs.length + 1) := by
    rw [show bs.length + 5 - 4 = bs.length + 1 by omega] at hax
    simp only [gpr32]; rw [hax]; exact cs_sext_ofNat (by omega)
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  have q4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4'
  unfold xjGuards
  icases Hgd with ⟨%vs, %⟨hgl, hvl, hvs⟩, Hv, Hn, Ht⟩
  have hn0 : 0 < gs.length := List.length_pos_iff.2 hgs
  rw [show S + 0x60#64 + 312#64 = S + 408#64 by bv_omega, ptsN_eq_bytes 4 (S + 408#64)]
  xstep Hc with Hn (v := BitVec.ofNat 32 gs.length)
  all_goals try rw [q4]
  all_goals try rw [h4']
  all_goals try pside
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 gs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact cs_sext_ofNat (by omega)
  have g0 : gpr32 f 0 = BitVec.ofNat 32 gs.length := by
    simp only [gpr32]; rw [r0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  rw [g0, if_neg (xji_jle0 _ hn0 (by omega))] at hrip
  unfold xjBuf
  icases Hbuf with ⟨%b, %cap, %⟨hcap, hbl⟩, Hb8, Hl, Hcp, Hg⟩
  ihave ⟨%hbc, Hg⟩ := xjf_gbuf_len $$ Hg
  rw [show S + 96#64 + 16#64 = S + 112#64 by bv_omega, ptsN_eq_bytes 4 (S + 112#64) (BitVec.ofNat 32 (bs ++ Jit.branchFwdB none).length),
    show S + 96#64 + 8#64 = S + 104#64 by bv_omega, ptsN_eq_bytes 8 (S + 104#64) b]
  xstep Hc with Hl (v := BitVec.ofNat 32 (bs ++ Jit.branchFwdB none).length)
  all_goals try rw [h4']
  all_goals try pside
  xstep Hc with Hb8 (v := b)
  all_goals try rw [h4']
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [List.length_append, xji_bfB_length] at hbl hbc hcap
  have hf : ∀ i, i ≠ 0 → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → (f .GPR)[i]! = G2[i]! := by
    intro i h0 h5 h6 h7 h8 h9
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h6), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h9),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h7), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h8),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h5)]
  have f5 : (f .GPR)[5]! = BitVec.ofNat 64 (bs.length + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact hx5
  have hb' : ∀ x ∈ gs, x + 4 ≤ (bs ++ Jit.branchFwdB none).length := by
    intro x hx; have := hb x hx; simp [xji_bfB_length]; omega
  have M := xji_gloop (E := E) (Φ := Φ) (M := bs.length + 5) (cap := cap) (b := b) (j := S + 96#64)
    hvl hgl hvs gs.length 0 f (bs ++ Jit.branchFwdB none) (by omega) hn0 hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4']; simp)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']
        rw [cs_sext_ofNat (show gs.length < 2 ^ 31 by omega), BitVec.shiftLeft_eq']
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp [xji_bfB_length])
    hb' (by simp [xji_bfB_length]; omega) (by simpa [xji_bfB_length] using hbc)
  rw [List.drop_zero] at M
  iapply M $$ Hc Hv Hg
  iintro %g' %⟨hcfg', hrip', hk'⟩ Hv Hg
  have hg' : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 10 →
      (g' .GPR)[i]! = G2[i]! := fun i h0 h1 h2 h5 h6 h7 h8 h9 h10 =>
    (hk' i h0 h1 h2 h9 h10).trans (hf i h0 h5 h6 h7 h8 h9)
  iapply K $$ %g' %⟨hcfg', hrip', (hg' 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans h4',
    (hk' 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans f5,
    fun i hi h5 => by
      have := hk2' i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hg' i (by omega) (by omega) (by omega) h5 (by omega) (by omega) (by omega) (by omega) (by omega), this]⟩
    [Hs14 Hs24 H0] [Hos] [Hb8 Hl Hcp Hg] [Hv Hn Ht]
  · iapply (slots_split (b := S - 8#64) 38 1 (by bv_omega)).2
    isplitl [Hs14 Hs24]
    · iapply (slots_split (b := S - 200#64) 14 24 (by bv_omega)).2
      iframe
    · iexact H0
  · iexact Hos
  · iexists b, cap
    simp only [Jit.xjPatchAllB_length, List.length_append, xji_bfB_length]
    isplitr
    · ipureintro; exact ⟨hcap, hbl⟩
    rw [ptsN_eq_bytes 8 (S + 104#64) b, ptsN_eq_bytes 4 (S + 112#64) (BitVec.ofNat 32 (bs.length + 5))]
    iframe
  · iexists vs
    isplitr
    · ipureintro; exact ⟨hgl, hvl, hvs⟩
    iframe

end

end SafeJIT.X86.Sep
