/-
`rt_binop`'s equality operators (`==`, `!=`, `===`, `!==`): `loose_eq` / `strict_eq`, then
the (negated) boolean.
-/
import SafeJIT.X86.Sep.BinopBase

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds to_number_spec.Stmt] [SafeJIT.Holds to_int32_spec.Stmt]
variable [SafeJIT.Holds mk_number_spec.Stmt]
variable [SafeJIT.Holds loose_eq_spec.Stmt] [SafeJIT.Holds strict_eq_spec.Stmt]

section heap
set_option maxRecDepth 100000

theorem bo_bool_valOk {r : BitVec 64} (h : isBoolV r) : ⊢ valOk r := by
  iapply special_valOk
  rcases h with h | h <;> (rw [h]; unfold IsSpecial ptrMask; decide)

/-- The epilogue at `0x4073eb` with a boolean in RAX. -/
theorem bo_retb {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {op : BitVec 64}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4073eb#64) (h4 : (f .GPR)[4]! = sp - 88)
    (hb : isBoolV (f .GPR)[0]!) :
    ⊢ codeAt 0x407310#64 boCode -∗ boFr sp nj Gr -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Fr HW HJ Hra K
  iapply (bo_ret (op := op) hpr' hcfg hrip h4 (fun _ => hb)) $$ Hc [] Fr HW HJ Hra K
  iapply bo_bool_valOk hb

set_option maxHeartbeats 16000000 in
/-- `call loose_eq` (at `pc`) with the operands in RDI, RSI. -/
theorem bo_lecall {E : CoPset} {Φ : Byte → IP} {sp : Addr} {nj : Nat}
    {pm : Perm} {f : Regs} {x y : BitVec 64} {pc : Addr}
    (hpc : pc = 0x4073d6#64 ∨ pc = 0x407686#64)
    (hsl : 8 * boWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 88) (h7 : (f .GPR)[7]! = x)
    (h6 : (f .GPR)[6]! = y) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk x -∗ □ valOk y -∗
      slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) -∗ slots (sp - 96) 1 -∗ rtWorld -∗
      joinSt nj -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = pc + 5 ∧ (f' .GPR)[4]! = sp - 88 ∧
          ((f' .GPR)[0]!.setWidth 8 = 0#8 ∨ (f' .GPR)[0]!.setWidth 8 = 1#8)⌝ -∗
        slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) -∗ slots (sp - 96) 1 -∗ rtWorld -∗
        joinSt nj -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx #Hy A B HW HJ K
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 96) w0]
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = sp - 96 := by rw [h4]; bv_omega
  have hA : sp - 96 - BitVec.ofNat 64 (8 * leWx nj) = sp - BitVec.ofNat 64 (8 * boWx nj) := by
    unfold boWx leWx t32Wx at *; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = pc + 5 := ⟨_, rfl⟩
  rcases hpc with rfl | rfl
  all_goals
    xstep Hc with B writes (bytesOf 8 ra1)
    all_goals bo_noniris (try (rw [hs8]))
    all_goals bo_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 96 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F0[i]! := by
      intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h7c := (g 7 (by decide)).trans h7
    have h6c := (g 6 (by decide)).trans h6
    have M := loose_eq_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (nj := nj) hcfg hrip rfl (by rw [h4c]; bv_omega)
      (by rw [h4c]; unfold boWx leWx t32Wx at *; bv_omega)
    rw [h4c, h7c, h6c, hA] at M
    rw [show t32Wx nj = leWx nj from rfl]
    iapply M $$ HC HΦ Hx Hy A HW HJ B
    iintro %f3 %⟨hcfg3, hrip3, h43, -⟩ ⟨%hb, A, HW, HJ⟩ B
    ihave B := bo_slot $$ B
    iapply K $$ %f3 [] A B HW HJ
    ipureintro
    exact ⟨hcfg3, by rw [hrip3, hra1], by rw [h43]; bv_omega, hb⟩

theorem bo_split_se {sp : Addr} {nj : Nat} :
    slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) ⊣⊢
      slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (tnWx nj + 2) ∗ slots (sp - 96 - 16) 2 := by
  rw [show t32Wx nj = tnWx nj + 2 + 2 by unfold t32Wx; omega]
  exact slots_split (tnWx nj + 2) 2 (by unfold boWx t32Wx; bv_omega)

set_option maxHeartbeats 16000000 in
/-- `call strict_eq` (at `pc`) with the operands in RDI, RSI. -/
theorem bo_secall {E : CoPset} {Φ : Byte → IP} {sp : Addr} {nj : Nat}
    {pm : Perm} {f : Regs} {x y : BitVec 64} {pc : Addr}
    (hpc : pc = 0x407666#64 ∨ pc = 0x4076a6#64)
    (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 88) (h7 : (f .GPR)[7]! = x)
    (h6 : (f .GPR)[6]! = y) :
    ⊢ □ rtCtx pm -∗ codeAt 0x407310#64 boCode -∗ □ valOk x -∗ □ valOk y -∗
      slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) -∗ slots (sp - 96) 1 -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = pc + 5 ∧ (f' .GPR)[4]! = sp - 88 ∧
          ((f' .GPR)[0]!.setWidth 8 = 0#8 ∨ (f' .GPR)[0]!.setWidth 8 = 1#8)⌝ -∗
        slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) -∗ slots (sp - 96) 1 -∗ rtWorld -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc #Hx #Hy A B HW K
  ihave #Ht := rtCtx_text $$ HC
  ihave ⟨A, S⟩ := bo_split_se.1 $$ A
  ihave ⟨HH, Hwc⟩ := rtWorld_heap $$ HW
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 96) w0]
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = sp - 96 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = pc + 5 := ⟨_, rfl⟩
  rcases hpc with rfl | rfl
  all_goals
    xstep Hc with B writes (bytesOf 8 ra1)
    all_goals bo_noniris (try (rw [hs8]))
    all_goals bo_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 96 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
    have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F0[i]! := by
      intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h7c := (g 7 (by decide)).trans h7
    have h6c := (g 6 (by decide)).trans h6
    have M := strict_eq_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl
    rw [h4c, h7c, h6c] at M
    iapply M $$ Ht Hx Hy HH S B
    iintro %f3 %⟨hcfg3, hrip3, h43, -⟩ ⟨%hb, HH, S⟩ B
    ihave B := bo_slot $$ B
    ihave HW := Hwc $$ HH
    ihave A := bo_split_se.2 $$ [A S]
    · iframe
    iapply K $$ %f3 [] A B HW
    ipureintro
    exact ⟨hcfg3, by rw [hrip3, hra1], by rw [h43]; bv_omega, hb⟩

set_option maxHeartbeats 16000000 in
/-- The equality operators (at `pc`, from the jump table): `a` in RBX, `b` in RBP. -/
theorem bo_eq {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {a b op : BitVec 64} {pc : Addr}
    (hpc : pc = 0x4073d0#64 ∨ pc = 0x407680#64 ∨ pc = 0x4076a0#64 ∨ pc = 0x407660#64)
    (hpr' : pm'.r = true) (hsl : 8 * boWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hcfg : Cfg f) (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 88) (h3 : (f .GPR)[3]! = a)
    (h5 : (f .GPR)[5]! = b) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407310#64 boCode -∗ □ valOk a -∗ □ valOk b -∗ boFr sp nj Gr -∗
      rtWorld -∗ joinSt nj -∗ bytesQ sp dq' pm' (qword ra) -∗ boK E Φ Gr sp ra dq' pm' nj op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx #Hy ⟨A, B, Fr⟩ HW HJ Hra K
  ihave Fr : iprop(slots (sp - BitVec.ofNat 64 (8 * boWx nj)) (t32Wx nj) ∗ slots (sp - 96) 1 -∗
    boFr sp nj Gr) $$ [Fr]
  · iintro ⟨A, B⟩; unfold boFr; iframe
  generalize hF : f .GPR = F0 at *
  rcases hpc with rfl | rfl | rfl | rfl
  · xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    have q7 : (f .GPR)[7]! = a := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h3
    have q6 : (f .GPR)[6]! = b := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h5
    clear hgpr
    iapply (bo_lecall (E := E) (pc := 0x4073d6#64) (by simp) hsl hal hcfg hrip q4 q7 q6) $$ HC HΦ Hc Hx Hy A B HW HJ
    iintro %f3 %⟨hcfg3, hrip3, h43, hb⟩ A B HW HJ
    simp only [BitVec.reduceAdd] at hrip3
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc; xstep Hc; xstep Hc
    have r4 : (f3 .GPR)[4]! = sp - 88 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h43
    have r0 : isBoolV (f3 .GPR)[0]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      unfold isBoolV; generalize F3[0]! = z at hb ⊢; bv_decide
    ihave Fr := Fr $$ [A B]
    · iframe
    iapply (bo_retb (op := op) hpr' hcfg hrip r4 r0) $$ Hc Fr HW HJ Hra K
  · xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    have q7 : (f .GPR)[7]! = a := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h3
    have q6 : (f .GPR)[6]! = b := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h5
    clear hgpr
    iapply (bo_lecall (E := E) (pc := 0x407686#64) (by simp) hsl hal hcfg hrip q4 q7 q6) $$ HC HΦ Hc Hx Hy A B HW HJ
    iintro %f3 %⟨hcfg3, hrip3, h43, hb⟩ A B HW HJ
    simp only [BitVec.reduceAdd] at hrip3
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have r4 : (f3 .GPR)[4]! = sp - 88 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h43
    have r0 : isBoolV (f3 .GPR)[0]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      unfold isBoolV; generalize F3[0]! = z at hb ⊢; bv_decide
    ihave Fr := Fr $$ [A B]
    · iframe
    iapply (bo_retb (op := op) hpr' hcfg hrip r4 r0) $$ Hc Fr HW HJ Hra K
  · xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    have q7 : (f .GPR)[7]! = a := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h3
    have q6 : (f .GPR)[6]! = b := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h5
    clear hgpr
    iapply (bo_secall (E := E) (nj := nj) (pc := 0x4076a6#64) (by simp) hcfg hrip q4 q7 q6) $$ HC Hc Hx Hy A B HW
    iintro %f3 %⟨hcfg3, hrip3, h43, hb⟩ A B HW
    simp only [BitVec.reduceAdd] at hrip3
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have r4 : (f3 .GPR)[4]! = sp - 88 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h43
    have r0 : isBoolV (f3 .GPR)[0]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      unfold isBoolV; generalize F3[0]! = z at hb ⊢; bv_decide
    ihave Fr := Fr $$ [A B]
    · iframe
    iapply (bo_retb (op := op) hpr' hcfg hrip r4 r0) $$ Hc Fr HW HJ Hra K
  · xstep Hc; xstep Hc
    have q4 : (f .GPR)[4]! = sp - 88 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
    have q7 : (f .GPR)[7]! = a := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact h3
    have q6 : (f .GPR)[6]! = b := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h5
    clear hgpr
    iapply (bo_secall (E := E) (nj := nj) (pc := 0x407666#64) (by simp) hcfg hrip q4 q7 q6) $$ HC Hc Hx Hy A B HW
    iintro %f3 %⟨hcfg3, hrip3, h43, hb⟩ A B HW
    simp only [BitVec.reduceAdd] at hrip3
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have r4 : (f3 .GPR)[4]! = sp - 88 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h43
    have r0 : isBoolV (f3 .GPR)[0]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      unfold isBoolV; generalize F3[0]! = z at hb ⊢; bv_decide
    ihave Fr := Fr $$ [A B]
    · iframe
    iapply (bo_retb (op := op) hpr' hcfg hrip r4 r0) $$ Hc Fr HW HJ Hra K

end heap

end SafeJIT.X86.Sep
