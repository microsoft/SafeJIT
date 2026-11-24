/-
`gen_prologue`: the push loop (`0x40dcf3`–`0x40dcf1`) and the pop loop (`0x40ded6`–`0x40ded3`).
-/
import SafeJIT.X86.Jit.XG.GenPrologueA
import SafeJIT.X86.Jit.XG.GenPrologueA2
import SafeJIT.X86.Jit.XG.GenPrologueM
import SafeJIT.X86.Jit.XG.GenPrologueM2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The loop state: configuration, `rip = a`, `rsp = S`, `r13 = r13`, and the callee-saved
registers of `Gr` except `r12`/`r13`. -/
def xprInv (Gr : Vector (BitVec 64) 16) (S a r13 : BitVec 64) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = a ∧ (f .GPR)[4]! = S ∧ (∀ i ∈ calleeSaved, i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]!) ∧
    (f .GPR)[13]! = r13

theorem xpr_saved_lt : ∀ k, k < 6 → xprSaved k < 16 := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem xpr_jg : ∀ k, k < 6 →
    ((BitVec.ofBool (BitVec.ofNat 32 (xprSaved k) - 7#32 == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 (xprSaved k) - 7#32).msb =
        BitVec.ofBool ((BitVec.ofNat 32 (xprSaved k)).ssubOverflow 7#32)) ↔ 8 ≤ xprSaved k) := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem xpr_w64 {x : Nat} (h : x < 16) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem xpr_w32 {x : Nat} (h : x < 16) :
    BitVec.setWidth 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp; try omega

theorem xpr_r13s (k : Nat) (h : k < 6) :
    BitVec.ofNat 64 (0x419d50 + 4 * k) + 4 = BitVec.ofNat 64 (0x419d50 + 4 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
theorem xpr_pushIt {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {S j : Addr} {bs : List Byte} {k : Nat}
    (hk : k < 6) (hI : xprInv Gr S 0x40dcf3#64 (BitVec.ofNat 64 (0x419d50 + 4 * k)) f) (hj : Gr[3]! = j)
    (hl : bs.length + 2 < 2 ^ 29) :
    ⊢ codeAt 0x40dcc0#64 xprCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xprInv Gr S 0x40dcee#64 (BitVec.ofNat 64 (0x419d50 + 4 * (k + 1))) f'⌝ -∗
        slots (S - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ Jit.xjPushB (xprSaved k)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hr, h13⟩ := hI
  have hsl := xpr_saved_lt k hk
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave %hpr := rtCtx_pm $$ HR
  ihave #Hj := xpr_ro (pm := pm) hk $$ HR
  xstep Hc with Hj (v := BitVec.ofNat 32 (xprSaved k))
  all_goals try (rw [h13])
  all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
  all_goals try (rw [BitVec.add_zero]; exact hdat.load4 hfit)
  all_goals try (simpa using hdat.readable hfit hpr (n := 4) (off := 0) (by simp [bytesOf]))
  have h12f : gpr32 f 12 = BitVec.ofNat 32 (xprSaved k) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [xpr_w64 hsl, xpr_w32 hsl]
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  rw [h12f] at hrip
  have h4' : (f .GPR)[4]! = S := by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have hj1 : G1[3]! = j := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact (hr 3 (by decide) (by decide) (by decide)).trans hj
  have hk1 : xgpK G1 f := by intro i _; rw [hgpr]
  have h121 : G1[12]! = BitVec.ofNat 64 (xprSaved k) := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self]; exact xpr_w64 hsl
  have hfin : ∀ f', xprPushP (G1.set! 12 (BitVec.ofNat 64 (0x50 ||| xprSaved k % 8))) S
      (fun r => r = 0x40dcee#64) f' → xprInv Gr S 0x40dcee#64 (BitVec.ofNat 64 (0x419d50 + 4 * (k + 1))) f' := by
    rintro f' ⟨hc', hr', h4'', hk'⟩
    refine ⟨hc', hr', h4'', ?_, ?_⟩
    · intro i hi h1 h2
      rw [hk' i hi]; simp (disch := omega) only [vector_set!_getElem!_ne]
      rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hr i hi h1 h2
    · rw [hk' 13 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h13]; exact xpr_r13s k hk
  by_cases hb : 8 ≤ xprSaved k
  · rw [if_pos ((xpr_jg k hk).2 hb)] at hrip
    iapply (xpr_sA (Φ := Φ) (os := os) hcfg hrip h4' hj1 hk1 (by omega)) $$ Hc HR HΦ Hs HW HB
    iintro %f1 %⟨hc1, hr1, h41, hk1'⟩ Hs HW HB
    iapply (xpr_sM (Φ := Φ) (os := os) hc1 hr1 h41 hj1 hk1' h121 hsl (by simp; omega)) $$ Hc HR HΦ Hs HW HB
    iintro %f2 %hp Hs HW HB
    iapply K $$ %f2 %(hfin f2 hp) Hs HW
    simp only [Jit.xjPushB, if_pos hb, List.append_assoc, List.singleton_append]
    iexact HB
  · rw [if_neg (fun h => hb ((xpr_jg k hk).1 h))] at hrip
    iapply (xpr_sM (Φ := Φ) (os := os) hcfg hrip h4' hj1 hk1 h121 hsl (by omega)) $$ Hc HR HΦ Hs HW HB
    iintro %f2 %hp Hs HW HB
    iapply K $$ %f2 %(hfin f2 hp) Hs HW
    simp only [Jit.xjPushB, if_neg hb, List.nil_append]
    iexact HB

set_option maxHeartbeats 8000000 in
theorem xpr_popIt {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {S j : Addr} {bs : List Byte} {k : Nat}
    (hk : k < 6) (hI : xprInv Gr S 0x40ded6#64 (BitVec.ofNat 64 (0x419d50 + 4 * k)) f) (hj : Gr[3]! = j)
    (hl : bs.length + 2 < 2 ^ 29) :
    ⊢ codeAt 0x40dcc0#64 xprCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xprInv Gr S 0x40dece#64 (BitVec.ofNat 64 (0x419d50 + 4 * k)) f' ∧
          (f' .GPR)[0]! = BitVec.ofNat 64 (0x419d50 + 4 * k) - 4⌝ -∗
        slots (S - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ Jit.xjPopB (xprSaved k)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hr, h13⟩ := hI
  have hsl := xpr_saved_lt k hk
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave %hpr := rtCtx_pm $$ HR
  ihave #Hj := xpr_ro (pm := pm) hk $$ HR
  xstep Hc with Hj (v := BitVec.ofNat 32 (xprSaved k))
  all_goals try (rw [h13])
  all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
  all_goals try (rw [BitVec.add_zero]; exact hdat.load4 hfit)
  all_goals try (simpa using hdat.readable hfit hpr (n := 4) (off := 0) (by simp [bytesOf]))
  have h12f : gpr32 f 12 = BitVec.ofNat 32 (xprSaved k) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [xpr_w64 hsl, xpr_w32 hsl]
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  rw [h12f] at hrip
  have h4' : (f .GPR)[4]! = S := by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have hj1 : G1[3]! = j := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact (hr 3 (by decide) (by decide) (by decide)).trans hj
  have hk1 : xgpK G1 f := by intro i _; rw [hgpr]
  have h121 : G1[12]! = BitVec.ofNat 64 (xprSaved k) := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self]; exact xpr_w64 hsl
  have hfin : ∀ f', xprPopP (G1.set! 12 (BitVec.ofNat 64 (0x58 ||| xprSaved k % 8))) S
      (fun r => r = 0x40dece#64) f' → xprInv Gr S 0x40dece#64 (BitVec.ofNat 64 (0x419d50 + 4 * k)) f' ∧
          (f' .GPR)[0]! = BitVec.ofNat 64 (0x419d50 + 4 * k) - 4 := by
    rintro f' ⟨⟨hc', hr', h4'', hk'⟩, h0⟩
    have g13 : (G1.set! 12 (BitVec.ofNat 64 (0x58 ||| xprSaved k % 8)))[13]! = BitVec.ofNat 64 (0x419d50 + 4 * k) := by
      simp (disch := decide) only [vector_set!_getElem!_ne]
      rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h13
    refine ⟨⟨hc', hr', h4'', ?_, ?_⟩, by rw [h0, g13]⟩
    · intro i hi h1 h2
      rw [hk' i hi]; simp (disch := omega) only [vector_set!_getElem!_ne]
      rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hr i hi h1 h2
    · rw [hk' 13 (by decide), g13]
  by_cases hb : 8 ≤ xprSaved k
  · rw [if_pos ((xpr_jg k hk).2 hb)] at hrip
    iapply (xpr_sA2 (Φ := Φ) (os := os) hcfg hrip h4' hj1 hk1 (by omega)) $$ Hc HR HΦ Hs HW HB
    iintro %f1 %⟨hc1, hr1, h41, hk1'⟩ Hs HW HB
    iapply (xpr_sM2 (Φ := Φ) (os := os) hc1 hr1 h41 hj1 hk1' h121 hsl (by simp; omega)) $$ Hc HR HΦ Hs HW HB
    iintro %f2 %hp Hs HW HB
    iapply K $$ %f2 %(hfin f2 hp) Hs HW
    simp only [Jit.xjPopB, if_pos hb, List.append_assoc, List.singleton_append]
    iexact HB
  · rw [if_neg (fun h => hb ((xpr_jg k hk).1 h))] at hrip
    iapply (xpr_sM2 (Φ := Φ) (os := os) hcfg hrip h4' hj1 hk1 h121 hsl (by omega)) $$ Hc HR HΦ Hs HW HB
    iintro %f2 %hp Hs HW HB
    iapply K $$ %f2 %(hfin f2 hp) Hs HW
    simp only [Jit.xjPopB, if_neg hb, List.nil_append]
    iexact HB

end SafeJIT.X86.Sep
