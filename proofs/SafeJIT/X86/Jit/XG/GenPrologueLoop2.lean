/-
`gen_prologue`: the loop tests (`0x40dcee`, `0x40dece`) and the two loops by induction.
-/
import SafeJIT.X86.Jit.XG.GenPrologueLoop

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xpr_eq6 : ∀ k, k ≤ 6 →
    (BitVec.ofBool (0x419d68#64 - BitVec.ofNat 64 (0x419d50 + 4 * k) == 0) = 1#1 ↔ k = 6) := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem xpr_eq0 : ∀ k, k < 6 →
    (BitVec.ofBool (0x419d50#64 - BitVec.ofNat 64 (0x419d50 + 4 * k) == 0) = 1#1 ↔ k = 0) := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem xpr_r13p (k : Nat) (h : 0 < k) (h' : k < 6) :
    BitVec.ofNat 64 (0x419d50 + 4 * k) - 4 = BitVec.ofNat 64 (0x419d50 + 4 * (k - 1)) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem xpr_dropP : ∀ k, k < 6 → Jit.savedRegs.drop k = xprSaved k :: Jit.savedRegs.drop (k + 1) := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem xpr_takeR : ∀ k, k < 6 →
    (Jit.savedRegs.take (k + 1)).reverse = xprSaved k :: (Jit.savedRegs.take k).reverse := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem xpr_pushB_len (r : Nat) : (Jit.xjPushB r).length ≤ 2 := by
  unfold Jit.xjPushB; split <;> simp
theorem xpr_popB_len (r : Nat) : (Jit.xjPopB r).length ≤ 2 := by
  unfold Jit.xjPopB; split <;> simp

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
theorem xpr_pushCmp {Gr : Vector (BitVec 64) 16} {f : Regs} {S : Addr} {k : Nat}
    (hk : k ≤ 6) (hI : xprInv Gr S 0x40dcee#64 (BitVec.ofNat 64 (0x419d50 + 4 * k)) f)
    (h14 : Gr[14]! = 0x419d68#64) :
    ⊢ codeAt 0x40dcc0#64 xprCode -∗
      (∀ f', ⌜(k = 6 ∧ xprInv Gr S 0x40dd60#64 (BitVec.ofNat 64 (0x419d50 + 4 * k)) f') ∨
          (k < 6 ∧ xprInv Gr S 0x40dcf3#64 (BitVec.ofNat 64 (0x419d50 + 4 * k)) f')⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hr, h13⟩ := hI
  have h14f : (f .GPR)[14]! = 0x419d68#64 := (hr 14 (by decide) (by decide) (by decide)).trans h14
  generalize hG : f .GPR = G0 at *
  iintro #Hc K
  xstep Hc
  xstep Hc
  rw [h14f, h13] at hrip
  have hI : ∀ a, f .RIP = a → xprInv Gr S a (BitVec.ofNat 64 (0x419d50 + 4 * k)) f := by
    intro a ha
    exact ⟨hcfg, ha, by rw [hgpr, h4], fun i hi h1 h2 => by rw [hgpr]; exact hr i hi h1 h2, by rw [hgpr, h13]⟩
  by_cases h6 : k = 6
  · rw [if_pos ((xpr_eq6 k hk).2 h6)] at hrip
    iapply K $$ %f %(Or.inl ⟨h6, hI _ hrip⟩)
  · rw [if_neg (fun h => h6 ((xpr_eq6 k hk).1 h))] at hrip
    iapply K $$ %f %(Or.inr ⟨by omega, hI _ hrip⟩)

set_option maxHeartbeats 8000000 in
theorem xpr_popCmp {Gr : Vector (BitVec 64) 16} {f : Regs} {S : Addr} {k : Nat}
    (hk : k < 6) (hI : xprInv Gr S 0x40dece#64 (BitVec.ofNat 64 (0x419d50 + 4 * k)) f)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 (0x419d50 + 4 * k) - 4)
    (h5 : Gr[5]! = 0x419d50#64) :
    ⊢ codeAt 0x40dcc0#64 xprCode -∗
      (∀ f', ⌜(k = 0 ∧ xprInv Gr S 0x40df48#64 (BitVec.ofNat 64 (0x419d50 + 4 * k)) f') ∨
          (0 < k ∧ xprInv Gr S 0x40ded6#64 (BitVec.ofNat 64 (0x419d50 + 4 * (k - 1))) f')⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hr, h13⟩ := hI
  have h5f : (f .GPR)[5]! = 0x419d50#64 := (hr 5 (by decide) (by decide) (by decide)).trans h5
  generalize hG : f .GPR = G0 at *
  iintro #Hc K
  xstep Hc
  xstep Hc
  rw [h5f, h13] at hrip
  by_cases hz : k = 0
  · rw [if_pos ((xpr_eq0 k hk).2 hz)] at hrip
    iapply K $$ %f %(Or.inl ⟨hz, hcfg, hrip, by rw [hgpr, h4],
      fun i hi h1 h2 => by rw [hgpr]; exact hr i hi h1 h2, by rw [hgpr, h13]⟩)
  · rw [if_neg (fun h => hz ((xpr_eq0 k hk).1 h))] at hrip
    xstep Hc
    iapply K $$ %f %(Or.inr ⟨by omega, hcfg, hrip, by xreg; exact h4,
      fun i hi h1 h2 => by rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hr i hi h1 h2,
      by xreg; rw [h0]; exact xpr_r13p k (by omega) hk⟩)

theorem xpr_pushLoop {Gr : Vector (BitVec 64) 16} {pm : Perm} {S j : Addr}
    (h14 : Gr[14]! = 0x419d68#64) (hj : Gr[3]! = j) :
    ∀ m k (f : Regs) (bs : List Byte), k + m = 6 → 0 < m →
    xprInv Gr S 0x40dcf3#64 (BitVec.ofNat 64 (0x419d50 + 4 * k)) f → bs.length + 2 * m < 2 ^ 29 →
    ⊢ codeAt 0x40dcc0#64 xprCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xprInv Gr S 0x40dd60#64 (BitVec.ofNat 64 (0x419d50 + 4 * 6)) f'⌝ -∗
        slots (S - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ ((Jit.savedRegs.drop k).map Jit.xjPushB).flatten) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero => intro k f bs _ h; omega
  | succ m ih =>
    intro k f bs hkm _ hI hl
    iintro #Hc #HR #HΦ Hs HW HB K
    iapply (xpr_pushIt (Φ := Φ) (os := os) (by omega) hI hj (by omega)) $$ Hc HR HΦ Hs HW HB
    iintro %f1 %hI1 Hs HW HB
    iapply (xpr_pushCmp (Φ := Φ) (E := E) (by omega) hI1 h14) $$ Hc
    iintro %f2 %hc
    rw [xpr_dropP k (by omega), List.map_cons, List.flatten_cons, ← List.append_assoc]
    rcases hc with ⟨h6, hI2⟩ | ⟨h6, hI2⟩
    · have hd : Jit.savedRegs.drop (k + 1) = [] := by rw [h6]; rfl
      rw [hd, h6] at *
      iapply K $$ %f2 %hI2 Hs HW
      simp only [List.map_nil, List.flatten_nil, List.append_nil]
      iexact HB
    · have := xpr_pushB_len (xprSaved k)
      iapply (ih (k + 1) f2 _ (by omega) (by omega) hI2 (by simp; omega)) $$ Hc HR HΦ Hs HW HB
      iexact K

theorem xpr_popLoop {Gr : Vector (BitVec 64) 16} {pm : Perm} {S j : Addr}
    (h5 : Gr[5]! = 0x419d50#64) (hj : Gr[3]! = j) :
    ∀ k (f : Regs) (bs : List Byte), k < 6 →
    xprInv Gr S 0x40ded6#64 (BitVec.ofNat 64 (0x419d50 + 4 * k)) f → bs.length + 2 * (k + 1) < 2 ^ 29 →
    ⊢ codeAt 0x40dcc0#64 xprCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xprInv Gr S 0x40df48#64 (BitVec.ofNat 64 (0x419d50 + 4 * 0)) f'⌝ -∗
        slots (S - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ (((Jit.savedRegs.take (k + 1)).reverse).map Jit.xjPopB).flatten) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro f bs hk hI hl
    iintro #Hc #HR #HΦ Hs HW HB K
    iapply (xpr_popIt (Φ := Φ) (os := os) (by omega) hI hj (by omega)) $$ Hc HR HΦ Hs HW HB
    iintro %f1 %⟨hI1, h01⟩ Hs HW HB
    iapply (xpr_popCmp (Φ := Φ) (E := E) (by omega) hI1 h01 h5) $$ Hc
    iintro %f2 %hc
    rcases hc with ⟨_, hI2⟩ | ⟨h6, _⟩
    · iapply K $$ %f2 %hI2 Hs HW
      have : ((Jit.savedRegs.take (0 + 1)).reverse.map Jit.xjPopB).flatten = Jit.xjPopB (xprSaved 0) := rfl
      rw [this]; iexact HB
    · omega
  | succ k ih =>
    intro f bs hk hI hl
    iintro #Hc #HR #HΦ Hs HW HB K
    iapply (xpr_popIt (Φ := Φ) (os := os) (by omega) hI hj (by omega)) $$ Hc HR HΦ Hs HW HB
    iintro %f1 %⟨hI1, h01⟩ Hs HW HB
    iapply (xpr_popCmp (Φ := Φ) (E := E) (by omega) hI1 h01 h5) $$ Hc
    iintro %f2 %hc
    rw [xpr_takeR (k + 1) (by omega), List.map_cons, List.flatten_cons, ← List.append_assoc]
    rcases hc with ⟨h6, _⟩ | ⟨_, hI2⟩
    · omega
    · have := xpr_popB_len (xprSaved (k + 1))
      iapply (ih f2 _ (by omega) hI2 (by simp; omega)) $$ Hc HR HΦ Hs HW HB
      iexact K

end SafeJIT.X86.Sep
