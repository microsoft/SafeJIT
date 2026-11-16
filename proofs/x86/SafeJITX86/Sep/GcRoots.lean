import SafeJITX86.Sep.GcLemmas

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds gc_mark_spec.Stmt]

section
variable {E : CoPset} {Φ : Byte → IP} {pm : Perm} {sp g15 : Addr} {M : MemF Kind} {L FS : List Addr}

/-- After `call gc_mark` from `gc` (whose `RSP` is `sp - 40`). -/
theorem gc_mark_call {f : Regs} {S T : List Addr} {C : Option Addr} {ra : Addr} (hok : GcOk M L FS)
    (hcfg : Cfg f) (hrip : f .RIP = 0x404e70#64) (h4 : (f .GPR)[4]! = sp - 48) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗ slots (sp - 208) 20 -∗ allocW -∗
      markSt M L S T C -∗ bytesAt (sp - 48) rwPerm (qword ra) -∗
      (∀ f' S' T', ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = sp - 40 ∧
          (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!) ∧ (∀ p ∈ S, p ∈ S') ∧
          MarkedV M S' (f .GPR)[7]!⌝ -∗
        slots (sp - 208) 20 -∗ allocW -∗ markSt M L S' T' C -∗ word8 (sp - 48) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hv Hs HA HM Hr K
  have Mx := gc_mark_spec (E := E) (Φ := Φ) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (S := S) (T := T) (C := C) hcfg (by rw [hrip]) rfl hok
  rw [h4, show sp - 48 - 160 = sp - 208 by bv_omega] at Mx
  iapply Mx $$ HC HΦ Hv Hs HA HM Hr
  iintro %f' %⟨hc, hr, h4', hk⟩ ⟨%S', %T', %⟨hS, hm⟩, Hs, HA, HM⟩ Hr
  iapply K $$ %f' %S' %T' %⟨hc, hr, by rw [h4']; bv_omega, hk, hS, hm⟩ Hs HA HM
  rw [← bytesOf_qword]
  ihave Hr := ptsN_of_bytes $$ Hr
  iexists ra; iexact Hr

set_option hygiene false in
/-- A register fact from the `set!` chain in `hgpr`. -/
local macro "gcfact" : tactic => `(tactic| (
  rw [hgpr]
  try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  try first | rfl | decide | bv_omega | assumption))

set_option maxHeartbeats 4000000 in
/-- One iteration of `gc`'s loop over the VM stack `R` from `B` (`0x404fb0`), at value `i`. -/
theorem gc_stk_iter {B : Addr} {R : List (BitVec 64)} {i : Nat} (hok : GcOk M L FS)
    (hR : B.toNat + 8 * R.length < 2 ^ 64) (hi : i < R.length) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x404fb0#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[3]! = B + BitVec.ofNat 64 (8 * i) ∧
          (f .GPR)[5]! = B + BitVec.ofNat 64 (8 * R.length)⌝ -∗
      vstk B R -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S T none -∗
      (∀ f' S' T', ⌜Cfg f' ∧
          f' .RIP = (if i + 1 < R.length then 0x404fb0#64 else 0x404fc1#64) ∧
          (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[15]! = g15 ∧
          (f' .GPR)[3]! = B + BitVec.ofNat 64 (8 * (i + 1)) ∧
          (f' .GPR)[5]! = B + BitVec.ofNat 64 (8 * R.length) ∧ (∀ p ∈ S, p ∈ S') ∧
          MarkedV M S' R[i]⌝ -∗
        vstk B R -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ %f %S %T %⟨hcfg, hrip, h4, h15, h3, h5⟩ Hv Hs Hw HA HM K
  ihave ⟨He, #Hvi, Hvc⟩ := gcx_vstk_acc R B i hi $$ Hv
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 _ R[i]]
  xstep Hc with He (v := R[i])
  all_goals try rw [h3]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
  xstep Hc
  have e1 := hgpr
  have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by gcfact
  icases Hw with ⟨%w, Hw⟩
  rw [ptsN_eq_bytes 8 (sp - 48) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404fbc#64 := ⟨_, rfl⟩
  xstep Hc with Hw writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (rw [show G0[4]! - 8 = sp - 48 by rw [h4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  ihave Hv := Hvc $$ He
  iapply gc_mark_call hok hcfg hrip (by gcfact) $$ HC HΦ [] Hs HA HM Hw
  · rw [show (f .GPR)[7]! = R[i] by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]]
    iexact Hvi
  iintro %f2 %S2 %T2 %⟨hcfg2, hrip2, h42, hk2, hS2, hm2⟩ Hs HA HM Hw
  subst hra1
  have g3 : (f2 .GPR)[3]! = B + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [hk2 3 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have g5 : (f2 .GPR)[5]! = B + BitVec.ofNat 64 (8 * R.length) := by
    rw [hk2 5 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have k15 : (f2 .GPR)[15]! = g15 := by
    rw [hk2 15 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
  have g7 : (f .GPR)[7]! = R[i] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [g7] at hm2
  clear hgpr e1 hrip hk2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  iapply K $$ %f %S2 %T2 %⟨hcfg, ?_, by gcfact, by gcfact, by gcfact, by gcfact, hS2, hm2⟩ Hv Hs Hw HA HM
  rw [hrip]
  have hb1 : (B + BitVec.ofNat 64 (8 * (i + 1))).toNat = B.toNat + 8 * (i + 1) := by
    simp [BitVec.toNat_add]; omega
  have hb2 : (B + BitVec.ofNat 64 (8 * R.length)).toNat = B.toNat + 8 * R.length := by
    simp [BitVec.toNat_add]; omega
  rw [g3, g5]
  by_cases h : i + 1 < R.length
  · rw [if_pos h, if_pos]; simp only [BitVec.usubOverflow, hb1, hb2]; simp [h]
  · rw [if_neg h, if_neg]; simp only [BitVec.usubOverflow, hb1, hb2]; simp [h]


/-- The VM stack loop of `gc` from element `i` of `R` (`0x404fb0`) to its exit `0x404fc1`. -/
theorem gc_stk_loop {B : Addr} {R : List (BitVec 64)} (hok : GcOk M L FS)
    (hR : B.toNat + 8 * R.length < 2 ^ 64) : ∀ n i, i + n + 1 = R.length →
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x404fb0#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[3]! = B + BitVec.ofNat 64 (8 * i) ∧
          (f .GPR)[5]! = B + BitVec.ofNat 64 (8 * R.length)⌝ -∗
      vstk B R -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S T none -∗
      (∀ f' S' T', ⌜Cfg f' ∧ f' .RIP = 0x404fc1#64 ∧ (f' .GPR)[4]! = sp - 40 ∧
          (f' .GPR)[15]! = g15 ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ j (h : j < R.length), i ≤ j → MarkedV M S' R[j]⌝ -∗
        vstk B R -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro n
  induction n with
  | zero =>
    intro i hi
    iintro Hc #HC #HΦ %f %S %T %hf Hv Hs Hw HA HM K
    iapply gc_stk_iter (i := i) hok hR (by omega) $$ Hc HC HΦ %f %S %T %hf Hv Hs Hw HA HM
    iintro %f' %S' %T' %⟨hc, hr, h4, h15, -, -, hS, hm⟩ Hv Hs Hw HA HM
    rw [if_neg (by omega)] at hr
    iapply K $$ %f' %S' %T' %⟨hc, hr, h4, h15, hS, fun j h hj => by
      obtain rfl : j = i := by omega
      exact hm⟩ Hv Hs Hw HA HM
  | succ n ih =>
    intro i hi
    iintro #Hc #HC #HΦ %f %S %T %hf Hv Hs Hw HA HM K
    iapply gc_stk_iter (i := i) hok hR (by omega) $$ Hc HC HΦ %f %S %T %hf Hv Hs Hw HA HM
    iintro %f' %S' %T' %⟨hc, hr, h4, h15, h3, h5, hS, hm⟩ Hv Hs Hw HA HM
    rw [if_pos (by omega)] at hr
    iapply ih (i + 1) (by omega) $$ Hc HC HΦ %f' %S' %T' %⟨hc, hr, h4, h15, h3, h5⟩ Hv Hs Hw HA HM
    iintro %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, hS2, hm2⟩ Hv Hs Hw HA HM
    iapply K $$ %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, fun p hp => hS2 p (hS p hp), fun j h hj => by
      by_cases e : j = i
      · subst e; exact hm.mono hS2
      · exact hm2 j h (by omega)⟩ Hv Hs Hw HA HM

theorem gc_vm_globals : (&vm_globals#64 : Addr) = 0x42a320#64 := rfl

set_option maxHeartbeats 4000000 in
/-- One iteration of `gc`'s loop over the globals (`0x404fd0`), at value `i`. -/
theorem gc_glb_iter {vals : List (BitVec 64)} {i : Nat} (hok : GcOk M L FS)
    (hvl : vals.length = 4096) (hi : i < vals.length) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x404fd0#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[3]! = &vm_globals#64 + BitVec.ofNat 64 (8 * i) ∧
          (f .GPR)[5]! = 0x432320#64⌝ -∗
      vstk &vm_globals#64 vals -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗
      markSt M L S T none -∗
      (∀ f' S' T', ⌜Cfg f' ∧
          f' .RIP = (if i + 1 < vals.length then 0x404fd0#64 else 0x404fe1#64) ∧
          (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[15]! = g15 ∧
          (f' .GPR)[3]! = &vm_globals#64 + BitVec.ofNat 64 (8 * (i + 1)) ∧
          (f' .GPR)[5]! = 0x432320#64 ∧ (∀ p ∈ S, p ∈ S') ∧ MarkedV M S' vals[i]⌝ -∗
        vstk &vm_globals#64 vals -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗
        markSt M L S' T' none -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ %f %S %T %⟨hcfg, hrip, h4, h15, h3, h5⟩ Hv Hs Hw HA HM K
  ihave ⟨He, #Hvi, Hvc⟩ := gcx_vstk_acc vals _ i hi $$ Hv
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 _ vals[i]]
  xstep Hc with He (v := vals[i])
  all_goals try rw [h3]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
  xstep Hc
  have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by gcfact
  icases Hw with ⟨%w, Hw⟩
  rw [ptsN_eq_bytes 8 (sp - 48) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404fdc#64 := ⟨_, rfl⟩
  xstep Hc with Hw writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (rw [show G0[4]! - 8 = sp - 48 by rw [h4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  ihave Hv := Hvc $$ He
  iapply gc_mark_call hok hcfg hrip (by gcfact) $$ HC HΦ [] Hs HA HM Hw
  · rw [show (f .GPR)[7]! = vals[i] by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]]
    iexact Hvi
  iintro %f2 %S2 %T2 %⟨hcfg2, hrip2, h42, hk2, hS2, hm2⟩ Hs HA HM Hw
  subst hra1
  have g3 : (f2 .GPR)[3]! = &vm_globals#64 + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [hk2 3 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have g5 : (f2 .GPR)[5]! = 0x432320#64 := by
    rw [hk2 5 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have k15 : (f2 .GPR)[15]! = g15 := by
    rw [hk2 15 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
  have g7 : (f .GPR)[7]! = vals[i] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [g7] at hm2
  clear hgpr hrip hk2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  iapply K $$ %f %S2 %T2 %⟨hcfg, ?_, by gcfact, by gcfact, by gcfact, by gcfact, hS2, hm2⟩ Hv Hs Hw HA HM
  rw [hrip, g3, g5, gc_vm_globals]
  rw [hvl]
  by_cases h : i + 1 < 4096
  · rw [if_pos h, if_pos]
    have : (4399904#64 - (4367136#64 + BitVec.ofNat 64 (8 * (i + 1))) == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; bv_omega
    rw [this]; rfl
  · obtain rfl : i = 4095 := by omega
    rw [if_neg h]; rfl

end

end SafeJIT.X86.Sep
