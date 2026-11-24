/-
`loose_eq` (at `0x407020`, `src/runtime.c`) in the separation logic, on top of `to_number_spec`
and `strict_eq_spec`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.LooseEq
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Bridges

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `loose_eq`, `0x407020`–`0x4070e3`. -/
def leCode : List Byte :=
  [0x48, 0xba, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0x05, 0x00, 0x48, 0x8d, 0x04, 0x17, 0x48, 0x83,
   0xf8, 0x01, 0x0f, 0x96, 0xc0, 0x48, 0x01, 0xf2, 0x48, 0x83, 0xfa, 0x01, 0x0f, 0x96, 0xc2, 0x84,
   0xc0, 0x75, 0x5d, 0x84, 0xd2, 0x75, 0x59, 0x53, 0x48, 0x89, 0xf8, 0x48, 0x89, 0xf3, 0x48, 0xc1,
   0xe8, 0x30, 0x48, 0x83, 0xec, 0x10, 0x48, 0x3d, 0xfc, 0xff, 0x00, 0x00, 0x75, 0x0f, 0x48, 0x89,
   0xf0, 0x48, 0xc1, 0xe8, 0x30, 0x48, 0x3d, 0xfc, 0xff, 0x00, 0x00, 0x74, 0x3b, 0xe8, 0x0e, 0xfd,
   0xff, 0xff, 0x48, 0x89, 0xdf, 0xf2, 0x0f, 0x11, 0x44, 0x24, 0x08, 0xe8, 0x00, 0xfd, 0xff, 0xff,
   0xf2, 0x0f, 0x10, 0x4c, 0x24, 0x08, 0xba, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0f, 0x2e, 0xc8, 0x0f,
   0x9b, 0xc0, 0x0f, 0x45, 0xc2, 0x48, 0x83, 0xc4, 0x10, 0x5b, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x21, 0xd0, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   0x00, 0x00, 0x48, 0x89, 0xfa, 0x48, 0x21, 0xc2, 0x8b, 0x12, 0x85, 0xd2, 0x74, 0x12, 0x48, 0x39,
   0xdf, 0x0f, 0x94, 0xc0, 0xeb, 0xcf, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x21, 0xf0, 0x8b, 0x00, 0x85, 0xc0, 0x75, 0xe5, 0x48, 0x83, 0xc4, 0x10, 0x5b, 0xe9, 0x2d,
   0xed, 0xff, 0xff]

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds to_number_spec.Stmt] [SafeJIT.Holds strict_eq_spec.Stmt]

open Lean Elab Tactic in
/-- Run `t` unless the goal is an Iris entailment (the continuation of `xstep`). -/
elab "le_noniris " t:tactic : tactic => do
  let g ← getMainGoal
  if (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 then
    pure ()
  else evalTactic t

theorem loose_eq_code : textCode ⊢ codeAt 0x407020#64 leCode := textCode_code (by decide +kernel)

/-- A boolean in AL. -/
abbrev leAL (f : Regs) : Prop := (f .GPR)[0]!.setWidth 8 = 0#8 ∨ (f .GPR)[0]!.setWidth 8 = 1#8

/-- The continuation of `loose_eq_spec`. -/
abbrev leK (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (dq' : DFrac)
    (pm' : Perm) (nj : Nat) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun f' => iprop(⌜leAL f'⌝ ∗
    slots (sp - BitVec.ofNat 64 (8 * leWx nj)) (leWx nj) ∗ rtWorld ∗ joinSt nj))

theorem le_slot {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (qword w) ⊢ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

set_option maxHeartbeats 4000000 in
/-- The epilogue at `0x407095`: `add $0x10,%rsp; pop %rbx; ret`. -/
theorem le_exit {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} (hpr' : pm'.r = true) (hcfg : Cfg f)
    (hsl : 8 * leWx nj ≤ sp.toNat)
    (hrip : f .RIP = 0x407095#64) (h4 : (f .GPR)[4]! = sp - 24)
    (h5 : (f .GPR)[5]! = Gr[5]!) (h12 : (f .GPR)[12]! = Gr[12]!) (h13 : (f .GPR)[13]! = Gr[13]!)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (ha : leAL f) :
    ⊢ codeAt 0x407020#64 leCode -∗ bytesAt (sp - 8) rwPerm (qword Gr[3]!) -∗
      slots (sp - BitVec.ofNat 64 (8 * leWx nj)) (tnWx nj + 3) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ leK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H3 Hs HW HJ Hra K
  unfold leAL at ha
  generalize hF : f .GPR = F0 at *
  xstep Hc
  xstep Hc with H3 (v := Gr[3]!)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h4, show sp - 24 + 16#64 = sp - 8 by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  xstep Hc with Hra (v := ra)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [show F0[4]! + 16#64 + 8 = sp by rw [h4]; bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
      bv_omega
    · intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5, h12,
          h13, h14, h15]
  have hal : leAL f := by
    unfold leAL; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact ha
  iapply K $$ %f %hret [Hs H3 HW HJ] Hra
  isplitl []; · ipureintro; exact hal
  iframe HW HJ
  ihave H3 := le_slot $$ H3
  rw [show leWx nj = tnWx nj + 3 + 1 from rfl]
  iapply (slots_cat (tnWx nj + 3) 1 ?_) $$ Hs H3
  unfold leWx at hsl; bv_omega

set_option maxHeartbeats 4000000 in
/-- `0x4070a0`: one value is `null` or `undefined`: `and %edx,%eax; ret`. -/
theorem le_early {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} (hpr' : pm'.r = true) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4070a0#64) (h4 : (f .GPR)[4]! = sp)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!)
    (ha : (f .GPR)[0]!.setWidth 8 = 0#8 ∨ (f .GPR)[0]!.setWidth 8 = 1#8)
    (hd : (f .GPR)[2]!.setWidth 8 = 0#8 ∨ (f .GPR)[2]!.setWidth 8 = 1#8) :
    ⊢ codeAt 0x407020#64 leCode -∗
      slots (sp - BitVec.ofNat 64 (8 * leWx nj)) (leWx nj) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ leK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  xstep Hc
  xstep Hc with Hra (v := ra)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
    · intro j hj
      have := hk j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, this]
  have hal : leAL f := by
    unfold leAL; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [gpr32, hF]
    revert ha hd; generalize F0[0]! = a; generalize F0[2]! = d
    intro ha hd
    first | (left; bv_decide) | (right; bv_decide) | (rcases ha with ha | ha <;> rcases hd with hd | hd <;>
      first | (left; bv_decide) | (right; bv_decide))
  iapply K $$ %f %hret [Hs HW HJ] Hra
  isplitl []; · ipureintro; exact hal
  iframe

set_option maxHeartbeats 4000000 in
/-- `0x4070be`: `cmp %rbx,%rdi; sete %al; jmp 0x407095`. -/
theorem le_ne {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} (hpr' : pm'.r = true) (hcfg : Cfg f)
    (hsl : 8 * leWx nj ≤ sp.toNat)
    (hrip : f .RIP = 0x4070be#64) (h4 : (f .GPR)[4]! = sp - 24)
    (h5 : (f .GPR)[5]! = Gr[5]!) (h12 : (f .GPR)[12]! = Gr[12]!) (h13 : (f .GPR)[13]! = Gr[13]!)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x407020#64 leCode -∗ bytesAt (sp - 8) rwPerm (qword Gr[3]!) -∗
      slots (sp - BitVec.ofNat 64 (8 * leWx nj)) (tnWx nj + 3) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ leK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H3 Hs HW HJ Hra K
  generalize hF : f .GPR = F0 at *
  xstep Hc; xstep Hc; xstep Hc
  have hal : leAL f := by
    unfold leAL; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    split
    all_goals first | (left; bv_decide) | (right; bv_decide)
  have g : ∀ i, i ≠ 0 → (f .GPR)[i]! = F0[i]! := by
    intro i hi; rw [hgpr]; exact vector_set!_getElem!_ne _ _ _ _ (by omega)
  iapply (le_exit hpr' hcfg hsl hrip ((g 4 (by decide)).trans h4) ((g 5 (by decide)).trans h5)
    ((g 12 (by decide)).trans h12) ((g 13 (by decide)).trans h13) ((g 14 (by decide)).trans h14)
    ((g 15 (by decide)).trans h15) hal) $$ Hc H3 Hs HW HJ Hra K

theorem le_valOk {v : BitVec 64} (ht : v >>> 48 = 0xFFFC#64) : valOk v ⊢ ∃ k, objAt (v &&& ptrMask) k := by
  unfold valOk
  iintro H
  icases H with (%hn | %hs | ⟨%k, -, #Ho⟩)
  · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
  · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
  iexists k; iexact Ho

set_option maxHeartbeats 16000000 in
/-- `0x4070a8`: both values are objects: compare by identity unless both are strings, which
`strict_eq` compares by contents. -/
theorem le_obj {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {x y : BitVec 64} (hpr' : pm'.r = true) (hcfg : Cfg f)
    (hsl : 8 * leWx nj ≤ sp.toNat) (hx : x >>> 48 = 0xFFFC#64) (hy : y >>> 48 = 0xFFFC#64)
    (hrip : f .RIP = 0x4070a8#64) (h4 : (f .GPR)[4]! = sp - 24)
    (h7 : (f .GPR)[7]! = x) (h6 : (f .GPR)[6]! = y) (h3 : (f .GPR)[3]! = y)
    (h5 : (f .GPR)[5]! = Gr[5]!) (h12 : (f .GPR)[12]! = Gr[12]!) (h13 : (f .GPR)[13]! = Gr[13]!)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ textCode -∗ codeAt 0x407020#64 leCode -∗ □ valOk x -∗ □ valOk y -∗
      bytesAt (sp - 8) rwPerm (qword Gr[3]!) -∗
      slots (sp - BitVec.ofNat 64 (8 * leWx nj)) (tnWx nj + 3) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ leK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht #Hc #Hx #Hy H3 Hs HW HJ Hra K
  ihave ⟨%kx, #Hox⟩ := le_valOk hx $$ Hx
  ihave ⟨%ky, #Hoy⟩ := le_valOk hy $$ Hy
  generalize hF : f .GPR = F0 at *
  xstep Hc; xstep Hc; xstep Hc
  have m2 : (f .GPR)[2]! = x &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h7]; rfl
  have m0 : (f .GPR)[0]! = 0xffffffffffff#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g : ∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = F0[i]! := by
    intro i h0 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h4' := (g 4 (by decide) (by decide)).trans h4
  have h3' := (g 3 (by decide) (by decide)).trans h3
  have h5' := (g 5 (by decide) (by decide)).trans h5
  have h6' := (g 6 (by decide) (by decide)).trans h6
  have h7' := (g 7 (by decide) (by decide)).trans h7
  have h12' := (g 12 (by decide) (by decide)).trans h12
  have h13' := (g 13 (by decide) (by decide)).trans h13
  have h14' := (g 14 (by decide) (by decide)).trans h14
  have h15' := (g 15 (by decide) (by decide)).trans h15
  clear g hgpr h3 h4 h5 h6 h7 h12 h13 h14 h15
  generalize hF1 : f .GPR = F1 at *
  ihave ⟨HH, Hwc⟩ := rtWorld_heap $$ HW
  ihave ⟨%dq, V, Hret⟩ := heap_view $$ HH Hox
  ihave ⟨T, Tr⟩ := objView_ty $$ V
  simp only [ptsN_eq_bytes]
  xstep Hc with T (v := kx.code)
  all_goals try (rw [m2])
  all_goals try pside
  have hc0 : gpr32 f 2 = kx.code := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    simp
  xstep Hc; xstep Hc
  ihave V := Tr $$ T
  ihave HH := Hret $$ V
  ihave HW := Hwc $$ HH
  have g : ∀ i, i ≠ 2 → (f .GPR)[i]! = F1[i]! := by
    intro i h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  split at hrip
  rotate_left
  · iapply (le_ne hpr' hcfg hsl hrip ((g 4 (by decide)).trans h4') ((g 5 (by decide)).trans h5')
      ((g 12 (by decide)).trans h12') ((g 13 (by decide)).trans h13') ((g 14 (by decide)).trans h14')
      ((g 15 (by decide)).trans h15')) $$ Hc H3 Hs HW HJ Hra K
  have h0 := (g 0 (by decide)).trans m0
  have h4 := (g 4 (by decide)).trans h4'
  have h3 := (g 3 (by decide)).trans h3'
  have h5 := (g 5 (by decide)).trans h5'
  have h6 := (g 6 (by decide)).trans h6'
  have h7 := (g 7 (by decide)).trans h7'
  have h12 := (g 12 (by decide)).trans h12'
  have h13 := (g 13 (by decide)).trans h13'
  have h14 := (g 14 (by decide)).trans h14'
  have h15 := (g 15 (by decide)).trans h15'
  clear g hgpr h3' h4' h5' h6' h7' h12' h13' h14' h15' m0 m2 hc0
  generalize hF2 : f .GPR = F2 at *
  xstep Hc
  have m0 : (f .GPR)[0]! = y &&& ptrMask := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h0, h6]; unfold ptrMask; bv_decide
  have g : ∀ i, i ≠ 0 → (f .GPR)[i]! = F2[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h4' := (g 4 (by decide)).trans h4
  have h3' := (g 3 (by decide)).trans h3
  have h5' := (g 5 (by decide)).trans h5
  have h6' := (g 6 (by decide)).trans h6
  have h7' := (g 7 (by decide)).trans h7
  have h12' := (g 12 (by decide)).trans h12
  have h13' := (g 13 (by decide)).trans h13
  have h14' := (g 14 (by decide)).trans h14
  have h15' := (g 15 (by decide)).trans h15
  clear g hgpr h0 h3 h4 h5 h6 h7 h12 h13 h14 h15
  generalize hF3 : f .GPR = F3 at *
  ihave ⟨HH, Hwc⟩ := rtWorld_heap $$ HW
  ihave ⟨%dq, V, Hret⟩ := heap_view $$ HH Hoy
  ihave ⟨T, Tr⟩ := objView_ty $$ V
  simp only [ptsN_eq_bytes]
  xstep Hc with T (v := ky.code)
  all_goals try (rw [m0])
  all_goals try pside
  xstep Hc; xstep Hc
  ihave V := Tr $$ T
  ihave HH := Hret $$ V
  have g : ∀ i, i ≠ 0 → (f .GPR)[i]! = F3[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  split at hrip
  · ihave HW := Hwc $$ HH
    iapply (le_ne hpr' hcfg hsl hrip ((g 4 (by decide)).trans h4') ((g 5 (by decide)).trans h5')
      ((g 12 (by decide)).trans h12') ((g 13 (by decide)).trans h13') ((g 14 (by decide)).trans h14')
      ((g 15 (by decide)).trans h15')) $$ Hc H3 Hs HW HJ Hra K
  have h4 := (g 4 (by decide)).trans h4'
  have h5 := (g 5 (by decide)).trans h5'
  have h6 := (g 6 (by decide)).trans h6'
  have h7 := (g 7 (by decide)).trans h7'
  have h12 := (g 12 (by decide)).trans h12'
  have h13 := (g 13 (by decide)).trans h13'
  have h14 := (g 14 (by decide)).trans h14'
  have h15 := (g 15 (by decide)).trans h15'
  clear g hgpr h3' h4' h5' h6' h7' h12' h13' h14' h15' m0
  generalize hF4 : f .GPR = F4 at *
  xstep Hc
  xstep Hc with H3 (v := Gr[3]!)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h4, show sp - 24 + 16#64 = sp - 8 by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  xstep Hc
  have q4 : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
    bv_omega
  have q6 : (f .GPR)[6]! = y := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have q7 : (f .GPR)[7]! = x := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro j hj
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rw [hgpr]
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5, h12,
        h13, h14, h15]
  have M := strict_eq_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') hcfg hrip hpr'
  rw [q4, q6, q7] at M
  ihave H3 := le_slot $$ H3
  ihave ⟨Hs, H2⟩ := (slots_split (a := sp - BitVec.ofNat 64 (8 * leWx nj)) (b := sp - 16) (tnWx nj + 2) 1
    (by unfold leWx at hsl ⊢; bv_omega)).1 $$ Hs
  ihave H2 : slots (sp - 16) 2 $$ [H2 H3]
  · iapply (slots_cat 1 1 (by bv_omega)) $$ H2 H3
  iapply M $$ Ht Hx Hy HH H2 Hra
  iintro %f' %hr ⟨%hal, HH, H2⟩ Hra
  iapply K $$ %f' %(hr.mono hk) [Hs H2 HH HJ Hwc] Hra
  isplitl []; · ipureintro; exact hal
  ihave HW := Hwc $$ HH
  iframe HW HJ
  rw [show leWx nj = tnWx nj + 2 + 2 from rfl]
  iapply (slots_cat (tnWx nj + 2) 2 ?_) $$ Hs H2
  unfold leWx at hsl; bv_omega

theorem le_b32 {sp : Addr} {nj : Nat} (hsl : 8 * leWx nj ≤ sp.toNat) :
    sp - 32 = sp - BitVec.ofNat 64 (8 * leWx nj) + BitVec.ofNat 64 (8 * tnWx nj) := by
  unfold leWx at hsl ⊢; bv_omega

set_option maxHeartbeats 16000000 in
/-- `0x40706d`: not both objects: convert both values with `to_number` and compare. -/
theorem le_num {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {f : Regs} {x y : BitVec 64} (hpr' : pm'.r = true)
    (hcfg : Cfg f) (hsl : 8 * leWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hrip : f .RIP = 0x40706d#64) (h4 : (f .GPR)[4]! = sp - 24)
    (h7 : (f .GPR)[7]! = x) (h3 : (f .GPR)[3]! = y)
    (h5 : (f .GPR)[5]! = Gr[5]!) (h12 : (f .GPR)[12]! = Gr[12]!) (h13 : (f .GPR)[13]! = Gr[13]!)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407020#64 leCode -∗ □ valOk x -∗ □ valOk y -∗
      bytesAt (sp - 8) rwPerm (qword Gr[3]!) -∗
      slots (sp - BitVec.ofNat 64 (8 * leWx nj)) (tnWx nj + 3) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ sp dq' pm' (qword ra) -∗ leK E Φ Gr sp ra dq' pm' nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx #Hy H3 Hs HW HJ Hra K
  ihave ⟨A, Hs⟩ := (slots_split (a := sp - BitVec.ofNat 64 (8 * leWx nj)) (b := sp - 32) (tnWx nj) 3
    (by unfold leWx at hsl ⊢; bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, B⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨C, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, D⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show sp - 32 + 8 + 8 = sp - 16 by bv_omega, ptsN_eq_bytes 8 (sp - 32) w0,
    ptsN_eq_bytes 8 (sp - 16) w2]
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = sp - 32 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x407072#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals le_noniris (try (rw [hs8]))
  all_goals le_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F0[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h7c := (g 7 (by decide)).trans h7
  have hk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
    intro j hj h3
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h3
    · exact (g 5 (by decide)).trans h5
    · exact (g 12 (by decide)).trans h12
    · exact (g 13 (by decide)).trans h13
    · exact (g 14 (by decide)).trans h14
    · exact (g 15 (by decide)).trans h15
  have h3c := (g 3 (by decide)).trans h3
  have M := to_number_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (nj := nj) hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; unfold leWx at hsl; bv_omega)
  rw [h4c, h7c, show sp - 32 - BitVec.ofNat 64 (8 * tnWx nj) = sp - BitVec.ofNat 64 (8 * leWx nj) by
    unfold leWx at hsl ⊢; bv_omega] at M
  iapply M $$ HC HΦ Hx A HW HJ B
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨A, HW, HJ⟩ B
  subst hra1
  have hk' : ∀ i ∈ calleeSaved, i ≠ 3 → (f3 .GPR)[i]! = Gr[i]! := fun i hi h => (hk3 i hi).trans (hk i hi h)
  have h33 : (f3 .GPR)[3]! = y := (hk3 3 (by decide)).trans h3c
  clear M hk hk3 g hgpr h4c h7c h3c hs8 hrip
  generalize hF3 : f3 .GPR = F3 at *
  obtain ⟨V, hV⟩ : ∃ V : BitVec 64, V = ((f3 .ZMM)[0]!).extractLsb' 0 64 := ⟨_, rfl⟩
  xstep Hc
  xstep Hc with D writes (bytesOf 8 V)
  all_goals try (rw [← hV])
  all_goals le_noniris (try (rw [show F3[4]! + 8#64 = sp - 16 by rw [h43]; bv_omega]))
  all_goals le_noniris (try mside)
  have g : ∀ i, i ≠ 7 → (f3 .GPR)[i]! = F3[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h4c : (f3 .GPR)[4]! = sp - 24 := by rw [g 4 (by decide), h43]; bv_omega
  have h7c : (f3 .GPR)[7]! = y := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h33]
  have hk : ∀ i ∈ calleeSaved, i ≠ 3 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h; rw [g i (by simp [calleeSaved] at hi; omega)]; exact hk' i hi h
  have h3c : (f3 .GPR)[3]! = y := (g 3 (by decide)).trans h33
  clear g hgpr hk' h33 h43
  generalize hF4 : f3 .GPR = F4 at *
  ihave B := le_slot $$ B
  ihave ⟨⟨%w1, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 32) w1]
  have hs8 : F4[4]! - 8 = sp - 32 := by rw [h4c]; bv_omega
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x407080#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra2)
  all_goals le_noniris (try (rw [hs8]))
  all_goals le_noniris (try (subst hra2; mside))
  rw [bytesOf_qword ra2]
  have h4d : (f3 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have g : ∀ i, i ≠ 4 → (f3 .GPR)[i]! = F4[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h7d := (g 7 (by decide)).trans h7c
  have h3d := (g 3 (by decide)).trans h3c
  have hk2 : ∀ i ∈ calleeSaved, i ≠ 3 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h; rw [g i (by simp [calleeSaved] at hi; omega)]; exact hk i hi h
  have M := to_number_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (nj := nj) hcfg hrip rfl (by rw [h4d]; bv_omega) (by rw [h4d]; unfold leWx at hsl; bv_omega)
  rw [h4d, h7d, show sp - 32 - BitVec.ofNat 64 (8 * tnWx nj) = sp - BitVec.ofNat 64 (8 * leWx nj) by
    unfold leWx at hsl ⊢; bv_omega] at M
  iapply M $$ HC HΦ Hy A HW HJ B
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨A, HW, HJ⟩ B
  subst hra2
  have hk5 : ∀ i ∈ calleeSaved, i ≠ 3 → (f4 .GPR)[i]! = Gr[i]! := fun i hi h => (hk4 i hi).trans (hk2 i hi h)
  have h34 : (f4 .GPR)[3]! = y := (hk4 3 (by decide)).trans h3d
  clear M hk hk2 hk4 g hgpr h4c h7c h3c h4d h7d h3d hs8 hrip
  generalize hF5 : f4 .GPR = F5 at *
  xstep Hc with D (v := V)
  all_goals le_noniris (try (rw [show F5[4]! + 8#64 = sp - 16 by rw [h44]; bv_omega]))
  all_goals le_noniris (try mside)
  xstep Hc; xstep Hc; xstep Hc
  have hd : gpr32 f4 2 = 0#32 := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have ha : (gpr32 f4 0).setWidth 8 = 0#8 ∨ (gpr32 f4 0).setWidth 8 = 1#8 := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    split
    all_goals first | (left; bv_decide) | (right; bv_decide)
  have g : ∀ i, i ≠ 0 → i ≠ 2 → (f4 .GPR)[i]! = F5[i]! := by
    intro i h0 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h4c : (f4 .GPR)[4]! = sp - 24 := by rw [g 4 (by decide) (by decide), h44]; bv_omega
  have hk : ∀ i ∈ calleeSaved, i ≠ 3 → (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi h; rw [g i (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega)]
    exact hk5 i hi h
  clear g hgpr hk5 h44
  generalize hF6 : f4 .GPR = F6 at *
  xstep Hc
  have hal : leAL f4 := by
    unfold leAL; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hd]
    revert ha; generalize gpr32 _ 0 = z
    split <;> bv_decide
  have g : ∀ i, i ≠ 0 → (f4 .GPR)[i]! = F6[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  ihave D := ptsN_of_bytes $$ D
  ihave D := slots_of_ptsN $$ D
  ihave B := le_slot $$ B
  ihave ⟨%wc, C⟩ := C
  ihave C := slots_of_ptsN $$ C
  ihave Hs : slots (sp - BitVec.ofNat 64 (8 * leWx nj)) (tnWx nj + 3) $$ [A B C D]
  · iapply (slots_cat (a := sp - BitVec.ofNat 64 (8 * leWx nj)) (b := sp - 32) (tnWx nj) 3 (le_b32 hsl)) $$ A
    iapply (slots_cat (a := sp - 32) (b := sp - 32 + 8) 1 2 (by bv_omega)) $$ B
    iapply (slots_cat (a := sp - 32 + 8) (b := sp - 16) 1 1 (by bv_omega)) $$ C D
  iapply (le_exit hpr' hcfg hsl hrip ((g 4 (by decide)).trans h4c)
    ((g 5 (by decide)).trans (hk 5 (by decide) (by decide)))
    ((g 12 (by decide)).trans (hk 12 (by decide) (by decide)))
    ((g 13 (by decide)).trans (hk 13 (by decide) (by decide)))
    ((g 14 (by decide)).trans (hk 14 (by decide) (by decide)))
    ((g 15 (by decide)).trans (hk 15 (by decide) (by decide))) hal) $$ Hc H3 Hs HW HJ Hra K

theorem le_split8 {sp : Addr} {nj : Nat} (hsl : 8 * leWx nj ≤ sp.toNat) :
    slots (sp - BitVec.ofNat 64 (8 * leWx nj)) (leWx nj) ⊢
      slots (sp - BitVec.ofNat 64 (8 * leWx nj)) (tnWx nj + 3) ∗ slots (sp - 8) 1 :=
  (slots_split (tnWx nj + 3) 1 (by unfold leWx at hsl ⊢; bv_omega)).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
spec_holds loose_eq_spec := by
  replace hrip : f .RIP = 0x407020#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ #Hx #Hy Hs HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := loose_eq_code $$ Ht
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have ha : (f .GPR)[0]!.setWidth 8 = 0#8 ∨ (f .GPR)[0]!.setWidth 8 = 1#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    split
    all_goals first | (left; bv_decide) | (right; bv_decide)
  have hd : (f .GPR)[2]!.setWidth 8 = 0#8 ∨ (f .GPR)[2]!.setWidth 8 = 1#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    split
    all_goals first | (left; bv_decide) | (right; bv_decide)
  have g : ∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; exact g i (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega)
  have h4 : (f .GPR)[4]! = sp := (g 4 (by decide) (by decide)).trans hsp
  have h6 := g 6 (by decide) (by decide)
  have h7 := g 7 (by decide) (by decide)
  clear g hgpr
  generalize hF1 : f .GPR = F1 at *
  xstep Hc; xstep Hc
  have e : f .GPR = F1 := hgpr
  split at hrip
  · rw [← e] at h4 hk ha hd
    iapply (le_early hpr' hcfg hrip h4 hk ha hd) $$ Hc Hs HW HJ Hra K
  xstep Hc; xstep Hc
  have e : f .GPR = F1 := hgpr
  split at hrip
  · rw [← e] at h4 hk ha hd
    iapply (le_early hpr' hcfg hrip h4 hk ha hd) $$ Hc Hs HW HJ Hra K
  clear ha hd
  rw [← e] at h4 hk h6 h7
  clear e hgpr
  generalize hF2 : f .GPR = F2 at *
  ihave ⟨Hs, H3⟩ := le_split8 hsl $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ H3
  rw [ptsN_eq_bytes 8 (sp - 8) w3]
  have hs8 : F2[4]! - 8 = sp - 8 := by rw [h4]
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = F2[3]! := ⟨_, rfl⟩
  xstep Hc with H3 writes (bytesOf 8 b3)
  all_goals le_noniris (try (rw [hs8]))
  all_goals le_noniris (try (subst hb3; mside))
  rw [bytesOf_qword b3, show b3 = Gr[3]! from hb3.trans (hk 3 (by decide))]
  clear hb3 b3
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have g : ∀ i, i ≠ 0 → i ≠ 3 → i ≠ 4 → (f .GPR)[i]! = F2[i]! := by
    intro i h0 h3 h4; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h4c : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs8]
    bv_omega
  have h3c : (f .GPR)[3]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h6]
  have h0c : (f .GPR)[0]! = Gr[7]! >>> 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
    bv_decide
  have h6c := (g 6 (by decide) (by decide) (by decide)).trans h6
  have h7c := (g 7 (by decide) (by decide) (by decide)).trans h7
  have h5c := (g 5 (by decide) (by decide) (by decide)).trans (hk 5 (by decide))
  have h12c := (g 12 (by decide) (by decide) (by decide)).trans (hk 12 (by decide))
  have h13c := (g 13 (by decide) (by decide) (by decide)).trans (hk 13 (by decide))
  have h14c := (g 14 (by decide) (by decide) (by decide)).trans (hk 14 (by decide))
  have h15c := (g 15 (by decide) (by decide) (by decide)).trans (hk 15 (by decide))
  have hal' : sp.toNat % 16 = 8 := hal
  split at hrip
  · iapply (le_num (pm := pm) hpr' hcfg hsl hal' hrip h4c h7c h3c h5c h12c h13c h14c h15c) $$
      HC HΦ Hc Hx Hy H3 Hs HW HJ Hra K
  rename_i hc
  have hx : Gr[7]! >>> 48 = 0xFFFC#64 := by
    simp (disch := decide) only [show Functions.RAX = 0 from rfl, vector_set!_getElem!_self, h7] at hc
    revert hc; bv_decide
  clear hc g hgpr h0c
  generalize hF3 : f .GPR = F3 at *
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have g : ∀ i, i ≠ 0 → (f .GPR)[i]! = F3[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have q4 := (g 4 (by decide)).trans h4c
  have q3 := (g 3 (by decide)).trans h3c
  have q6 := (g 6 (by decide)).trans h6c
  have q7 := (g 7 (by decide)).trans h7c
  have q5 := (g 5 (by decide)).trans h5c
  have q12 := (g 12 (by decide)).trans h12c
  have q13 := (g 13 (by decide)).trans h13c
  have q14 := (g 14 (by decide)).trans h14c
  have q15 := (g 15 (by decide)).trans h15c
  split at hrip
  · rename_i hc
    have hy : Gr[6]! >>> 48 = 0xFFFC#64 := by
      simp (disch := decide) only [show Functions.RAX = 0 from rfl, vector_set!_getElem!_self, h6c] at hc
      revert hc; bv_decide
    iapply (le_obj hpr' hcfg hsl hx hy hrip q4 q7 q6 q3 q5 q12 q13 q14 q15) $$
      Ht Hc Hx Hy H3 Hs HW HJ Hra K
  · iapply (le_num (pm := pm) hpr' hcfg hsl hal' hrip q4 q7 q3 q5 q12 q13 q14 q15) $$
      HC HΦ Hc Hx Hy H3 Hs HW HJ Hra K

end SafeJIT.X86.Sep
