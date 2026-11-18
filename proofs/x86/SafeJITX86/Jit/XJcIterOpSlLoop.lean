import SafeJITX86.Jit.XJcIterOpDupT

/-! # `xji_case`: `SET_LOCAL`'s `ssrc` loop (`0x40c6b4`)

`for (k = 0; k < d - 1; k++) if (j->ssrc[k] == l) j->ssrc[k] = -1;` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The words `[a, b)` of `ws` equal to `w`, replaced by `-1`. -/
def xjoClr (ws : List (BitVec 32)) (w : BitVec 32) (a b : Nat) : List (BitVec 32) :=
  ws.mapIdx fun i x => if a ≤ i ∧ i < b ∧ x = w then 0xffffffff#32 else x

theorem xjo5_clr_nil (ws : List (BitVec 32)) (w : BitVec 32) (n : Nat) : xjoClr ws w n n = ws := by
  apply List.ext_getElem (by simp [xjoClr])
  intro i h1 h2
  simp only [xjoClr, List.getElem_mapIdx]
  rw [if_neg (by omega)]

theorem xjo5_clr_step (ws : List (BitVec 32)) (w : BitVec 32) (k n : Nat) (hk : k < n) (hkl : k < ws.length) :
    xjoClr ws w k n = xjoClr (ws.set k (if ws[k]! = w then 0xffffffff#32 else ws[k]!)) w (k + 1) n := by
  apply List.ext_getElem (by simp [xjoClr])
  intro i h1 h2
  simp only [xjoClr, List.getElem_mapIdx, List.getElem_set]
  have e : ws[k]! = ws[k] := getElem!_pos ws k hkl
  simp only [e]
  by_cases hi : k = i
  · subst hi
    by_cases hw : ws[k] = w <;> simp [hw, hk]
  · rw [if_neg hi]
    simp only [show (k ≤ i ↔ k + 1 ≤ i) from by omega]

variable [G : EngineGS]

def xjoSlTCode : List Byte :=
  [0x45, 0x85, 0xd2, 0x7e, 0x36, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x8d, 0x75, 0xfe,
   0x48, 0x8d, 0x51, 0x04, 0x48, 0x8d, 0x34, 0xb2, 0xeb, 0x0e, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc2, 0x04, 0x44, 0x39, 0x39, 0x75, 0x06, 0xc7, 0x01, 0xff,
   0xff, 0xff, 0xff, 0x48, 0x89, 0xd1, 0x48, 0x39, 0xd6, 0x75, 0xe9, 0x48, 0x8b, 0x94, 0x24, 0xa0,
   0x01, 0x00, 0x00, 0x48, 0x0f, 0xbf, 0xc0, 0x0f, 0xb6, 0x4c, 0x02, 0xff, 0x48, 0x8b, 0x94, 0x24,
   0xb0, 0x01, 0x00, 0x00, 0x41, 0x0f, 0xb7, 0xc3, 0x88, 0x0c, 0x02, 0x8b, 0x84, 0x24, 0x98, 0x01,
   0x00, 0x00, 0xe9, 0x2d, 0xf0, 0xff, 0xff]

theorem xjo5_slt_code : textCode ⊢ codeAt 0x40c68c#64 xjoSlTCode := textCode_code (by decide +kernel)

variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 4000000 in
/-- From `0x40c6bf` (word `k` done): the loop's test and the rest of the loop. -/
theorem xjo5_slbf {pq : Addr} {n k : Nat} {w : BitVec 32} (hn : n < 2 ^ 28)
    (IH : k + 1 < n → ∀ (f : Regs) (ws : List (BitVec 32)), n ≤ ws.length → Cfg f → f .RIP = 0x40c6b4#64 →
      (f .GPR)[1]! = pq + BitVec.ofNat 64 (4 * (k + 1)) → (f .GPR)[2]! = pq + BitVec.ofNat 64 (4 * (k + 1 + 1)) →
      (f .GPR)[6]! = pq + BitVec.ofNat 64 (4 * n) → gpr32 f 15 = w →
      ⊢ codeAt 0x40c68c#64 xjoSlTCode -∗ bytesAt pq rwPerm (xjI32 ws) -∗
        (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c6c7#64 ∧ ∀ i, i ≠ 1 → i ≠ 2 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
          bytesAt pq rwPerm (xjI32 (xjoClr ws w (k + 1) n)) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) :
    ∀ (f : Regs) (ws : List (BitVec 32)), k + 1 ≤ n → n ≤ ws.length → Cfg f → f .RIP = 0x40c6bf#64 →
      (f .GPR)[2]! = pq + BitVec.ofNat 64 (4 * (k + 1)) → (f .GPR)[6]! = pq + BitVec.ofNat 64 (4 * n) →
      gpr32 f 15 = w →
      ⊢ codeAt 0x40c68c#64 xjoSlTCode -∗ bytesAt pq rwPerm (xjI32 ws) -∗
        (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c6c7#64 ∧ ∀ i, i ≠ 1 → i ≠ 2 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
          bytesAt pq rwPerm (xjI32 (xjoClr ws w (k + 1) n)) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro f ws hkn hnl hcfg hrip h2 h6 h15
  iintro #Hc Hb K
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  xstep Hc
  by_cases hkn' : k + 1 = n
  · rw [if_neg (by rw [h2, h6, hkn']; simp)] at hrip
    iapply K
    · ipureintro; refine ⟨hcfg, hrip, ?_⟩
      intro i h1 h2'; rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1)]
    · rw [← hkn', xjo5_clr_nil]; iexact Hb
  · have hne : Gr[6]! ≠ Gr[2]! := by
      rw [h2, h6]; intro he
      have he' := congrArg BitVec.toNat he
      have := pq.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at he'; omega
    have hb : ∀ a b : BitVec 64, a ≠ b → BitVec.ofBool (a - b == 0) = 0#1 := by
      intro a b h; bv_decide
    rw [if_pos (hb _ _ hne)] at hrip
    xstep Hc
    iapply (IH (by omega) f ws hnl hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h2)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h2]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6)
      (by simp only [gpr32] at h15 ⊢; rw [hG] at h15; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15)) $$ Hc Hb
    iintro %f' %⟨hc', hr', hp'⟩ Hb
    iapply K $$ %f' %⟨hc', hr', fun i h1 h2' => by
      rw [hp' i h1 h2', hgpr]
      simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2')]⟩ Hb

set_option maxHeartbeats 4000000 in
theorem xjo5_slloop {pq : Addr} {n : Nat} {w : BitVec 32} (hn : n < 2 ^ 28) :
    ∀ (m k : Nat) (f : Regs) (ws : List (BitVec 32)), k + 1 + m = n → n ≤ ws.length → Cfg f →
      f .RIP = 0x40c6b4#64 → (f .GPR)[1]! = pq + BitVec.ofNat 64 (4 * k) →
      (f .GPR)[2]! = pq + BitVec.ofNat 64 (4 * (k + 1)) → (f .GPR)[6]! = pq + BitVec.ofNat 64 (4 * n) →
      gpr32 f 15 = w →
      ⊢ codeAt 0x40c68c#64 xjoSlTCode -∗ bytesAt pq rwPerm (xjI32 ws) -∗
        (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c6c7#64 ∧ ∀ i, i ≠ 1 → i ≠ 2 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
          bytesAt pq rwPerm (xjI32 (xjoClr ws w k n)) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro k f ws hm hnl hcfg hrip h1 h2 h6 h15
  have IH' : k + 1 < n → ∀ (f : Regs) (ws : List (BitVec 32)), n ≤ ws.length → Cfg f → f .RIP = 0x40c6b4#64 →
      (f .GPR)[1]! = pq + BitVec.ofNat 64 (4 * (k + 1)) → (f .GPR)[2]! = pq + BitVec.ofNat 64 (4 * (k + 1 + 1)) →
      (f .GPR)[6]! = pq + BitVec.ofNat 64 (4 * n) → gpr32 f 15 = w →
      ⊢ codeAt 0x40c68c#64 xjoSlTCode -∗ bytesAt pq rwPerm (xjI32 ws) -∗
        (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c6c7#64 ∧ ∀ i, i ≠ 1 → i ≠ 2 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
          bytesAt pq rwPerm (xjI32 (xjoClr ws w (k + 1) n)) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} :=
    fun hlt f' ws' a b c d e g h => ih (m - 1) (by omega) (k + 1) f' ws' (by omega) a b c d e g h
  iintro #Hc Hb K
  have hkl : k < ws.length := by omega
  ihave ⟨Wk, Kw⟩ := xgi_word_at ws k pq hkl $$ Hb
  generalize hG : f .GPR = Gr at *
  rw [← h1]
  xstep Hc with Wk (v := ws[k]!)
  all_goals try mside
  all_goals try xjo5_wside
  xstep Hc
  rw [h15] at hrip
  have hb : ∀ a b : BitVec 32, a ≠ b → BitVec.ofBool (a - b == 0) = 0#1 := by
    intro a b h; bv_decide
  have h2' : (f .GPR)[2]! = pq + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hgpr]; exact h2
  have h6' : (f .GPR)[6]! = pq + BitVec.ofNat 64 (4 * n) := by rw [hgpr]; exact h6
  have h15' : gpr32 f 15 = w := by simp only [gpr32] at h15 ⊢; rw [hG] at h15; rw [hgpr]; exact h15
  by_cases hw : ws[k]! = w
  · rw [if_neg (by rw [hw]; simp)] at hrip
    obtain ⟨wm, hwm⟩ : ∃ v : BitVec 32, v = 0xffffffff#32 := ⟨_, rfl⟩
    xstep Hc with Wk writes (bytesOf 4 wm)
    all_goals try (subst hwm; xjo5_wside)
    all_goals try xjo5_wside
    ihave Hb := Kw $$ %wm Wk
    iapply (xjo5_slbf hn IH' f (ws.set k wm) (by omega) (by simp; omega) hcfg hrip
      (by rw [hgpr]; exact h2) (by rw [hgpr]; exact h6) (by simp only [gpr32] at h15 ⊢; rw [hG] at h15; rw [hgpr]; exact h15)) $$ Hc Hb
    iintro %f' %⟨hc', hr', hp'⟩ Hb
    iapply K $$ %f' %⟨hc', hr', fun i h1 h2' => by rw [hp' i h1 h2', hgpr]⟩
    rw [xjo5_clr_step ws w k n (by omega) hkl, if_pos hw, ← hwm]; iexact Hb
  · rw [if_pos (hb _ _ hw)] at hrip
    ihave Hb := Kw $$ %(ws[k]!) Wk
    rw [xjo5_set_self _ _ hkl]
    iapply (xjo5_slbf hn IH' f ws (by omega) hnl hcfg hrip h2' h6' h15') $$ Hc Hb
    iintro %f' %⟨hc', hr', hp'⟩ Hb
    iapply K $$ %f' %⟨hc', hr', fun i h1 h2' => by rw [hp' i h1 h2', hgpr]⟩
    rw [xjo5_clr_step ws w k n (by omega) hkl, if_neg hw, xjo5_set_self _ _ hkl]; iexact Hb

end SafeJIT.X86.Sep
