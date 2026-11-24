import SafeJIT.X86.Sep.GcLemmas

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

theorem gc_vm_globals : (&vm_globals#64 : Addr) = 0x435320#64 := rfl

set_option maxHeartbeats 4000000 in
/-- One iteration of `gc`'s loop over the globals (`0x404fd0`), at value `i`. -/
theorem gc_glb_iter {vals : List (BitVec 64)} {i : Nat} (hok : GcOk M L FS)
    (hvl : vals.length = 4096) (hi : i < vals.length) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x404fd0#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[3]! = &vm_globals#64 + BitVec.ofNat 64 (8 * i) ∧
          (f .GPR)[5]! = 0x43d320#64⌝ -∗
      vstk &vm_globals#64 vals -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗
      markSt M L S T none -∗
      (∀ f' S' T', ⌜Cfg f' ∧
          f' .RIP = (if i + 1 < vals.length then 0x404fd0#64 else 0x404fe1#64) ∧
          (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[15]! = g15 ∧
          (f' .GPR)[3]! = &vm_globals#64 + BitVec.ofNat 64 (8 * (i + 1)) ∧
          (f' .GPR)[5]! = 0x43d320#64 ∧ (∀ p ∈ S, p ∈ S') ∧ MarkedV M S' vals[i]⌝ -∗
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
  have g5 : (f2 .GPR)[5]! = 0x43d320#64 := by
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
    have : (4444960#64 - (4412192#64 + BitVec.ofNat 64 (8 * (i + 1))) == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; bv_omega
    rw [this]; rfl
  · obtain rfl : i = 4095 := by omega
    rw [if_neg h]; rfl

theorem gcx_shl3 (i : Nat) : BitVec.ofNat 64 i <<< 3#2 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem gcx_jg (a b : BitVec 32) (ha : a < 0x80000000#32) (hb : b < 0x80000000#32) :
    (BitVec.ofBool (a - b == 0) = 0#1 ∧ BitVec.ofBool (a - b).msb = BitVec.ofBool (a.ssubOverflow b)) ↔
      b < a := by
  bv_decide

theorem gcx_jle0 (a : BitVec 32) (ha : a < 0x80000000#32) :
    (BitVec.ofBool (a == 0) = 1#1 ∨ BitVec.ofBool a.msb ≠ 0) ↔ a = 0 := by
  bv_decide

theorem gcx_markSt_fn {S T : List Addr} {C : Option Addr} {p : Addr} {fi : FnInfo}
    (hk : get? M p = some (.fn fi)) :
    markSt M L S T C ⊢ □ (fnRo p fi ∗ [∗list] v ∈ fi.consts, valOk v) ∗ markSt M L S T C := by
  unfold markSt
  iintro ⟨Ha, Hm, %hT, Hst⟩
  ihave ⟨#Hfc, Hm⟩ := gcx_mEnt_fn hk $$ Hm
  isplitl []
  · iexact Hfc
  iframe; ipureintro; exact hT

/-- The globals loop of `gc` from value `i` (`0x404fd0`) to its exit `0x404fe1`. -/
theorem gc_glb_loop {vals : List (BitVec 64)} (hok : GcOk M L FS) (hvl : vals.length = 4096) :
    ∀ n i, i + n + 1 = vals.length →
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x404fd0#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[3]! = &vm_globals#64 + BitVec.ofNat 64 (8 * i) ∧
          (f .GPR)[5]! = 0x43d320#64⌝ -∗
      vstk &vm_globals#64 vals -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗
      markSt M L S T none -∗
      (∀ f' S' T', ⌜Cfg f' ∧ f' .RIP = 0x404fe1#64 ∧ (f' .GPR)[4]! = sp - 40 ∧
          (f' .GPR)[15]! = g15 ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ j (h : j < vals.length), i ≤ j → MarkedV M S' vals[j]⌝ -∗
        vstk &vm_globals#64 vals -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗
        markSt M L S' T' none -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro n
  induction n with
  | zero =>
    intro i hi
    iintro Hc #HC #HΦ %f %S %T %hf Hv Hs Hw HA HM K
    iapply gc_glb_iter (i := i) hok hvl (by omega) $$ Hc HC HΦ %f %S %T %hf Hv Hs Hw HA HM
    iintro %f' %S' %T' %⟨hc, hr, h4, h15, -, -, hS, hm⟩ Hv Hs Hw HA HM
    rw [if_neg (by omega)] at hr
    iapply K $$ %f' %S' %T' %⟨hc, hr, h4, h15, hS, fun j h hj => by
      obtain rfl : j = i := by omega
      exact hm⟩ Hv Hs Hw HA HM
  | succ n ih =>
    intro i hi
    iintro #Hc #HC #HΦ %f %S %T %hf Hv Hs Hw HA HM K
    iapply gc_glb_iter (i := i) hok hvl (by omega) $$ Hc HC HΦ %f %S %T %hf Hv Hs Hw HA HM
    iintro %f' %S' %T' %⟨hc, hr, h4, h15, h3, h5, hS, hm⟩ Hv Hs Hw HA HM
    rw [if_pos (by omega)] at hr
    iapply ih (i + 1) (by omega) $$ Hc HC HΦ %f' %S' %T' %⟨hc, hr, h4, h15, h3, h5⟩ Hv Hs Hw HA HM
    iintro %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, hS2, hm2⟩ Hv Hs Hw HA HM
    iapply K $$ %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, fun p hp => hS2 p (hS p hp), fun j h hj => by
      by_cases e : j = i
      · subst e; exact hm.mono hS2
      · exact hm2 j h (by omega)⟩ Hv Hs Hw HA HM

set_option maxHeartbeats 4000000 in
/-- One iteration of the loop over the constants of the function `g` (`0x405000`), whose
registry cell is `c`. -/
theorem gc_fc_iter {g c : Addr} {fi : FnInfo} {i : Nat} (hok : GcOk M L FS)
    (hi : i < fi.consts.length) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo g fi -∗
      □ ([∗list] v ∈ fi.consts, valOk v) -∗ □ ptsN c .discard rwPerm 8 g -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x405000#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[0]! = g ∧ (f .GPR)[3]! = BitVec.ofNat 64 i ∧ (f .GPR)[5]! = c⌝ -∗
      slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S T none -∗
      (∀ f' S' T', ⌜Cfg f' ∧
          f' .RIP = (if i + 1 < fi.consts.length then 0x405000#64 else 0x40501a#64) ∧
          (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[15]! = g15 ∧ (f' .GPR)[0]! = g ∧
          (f' .GPR)[3]! = BitVec.ofNat 64 (i + 1) ∧ (f' .GPR)[5]! = c ∧ (∀ p ∈ S, p ∈ S') ∧
          MarkedV M S' fi.consts[i]⌝ -∗
        slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hf #Hcs #Hc9 %f %S %T %⟨hcfg, hrip, h4, h15, h0, h3, h5⟩ Hs Hw HA HM K
  unfold fnRo
  icases Hf with ⟨%hf, -, -, -, -, -, #H48, #H56, -, -, -, -, #Hcb, -, -⟩
  have he := arr_elem (dq := .discard) (p := rwPerm) (rest := []) fi.consts i fi.constsP hi
  rw [List.append_nil] at he
  ihave ⟨#He, -⟩ := he $$ Hcb
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 _ fi.constsP]
  xstep Hc with H48 (v := fi.constsP)
  all_goals try rw [h0]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
  rw [ptsN_eq_bytes 8 _ fi.consts[i]]
  xstep Hc with He (v := fi.consts[i])
  all_goals try rw [h3, gcx_shl3]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
  xstep Hc
  have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by gcfact
  icases Hw with ⟨%w, Hw⟩
  rw [ptsN_eq_bytes 8 (sp - 48) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x405011#64 := ⟨_, rfl⟩
  xstep Hc with Hw writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (rw [show G0[4]! - 8 = sp - 48 by rw [h4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  iapply gc_mark_call hok hcfg hrip (by gcfact) $$ HC HΦ [] Hs HA HM Hw
  · rw [show (f .GPR)[7]! = fi.consts[i] by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]]
    iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hi)) $$ Hcs
  iintro %f2 %S2 %T2 %⟨hcfg2, hrip2, h42, hk2, hS2, hm2⟩ Hs HA HM Hw
  subst hra1
  have g3 : (f2 .GPR)[3]! = BitVec.ofNat 64 (i + 1) := by
    rw [hk2 3 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
    apply BitVec.eq_of_toNat_eq; simp
  have g5 : (f2 .GPR)[5]! = c := by
    rw [hk2 5 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have k15 : (f2 .GPR)[15]! = g15 := by
    rw [hk2 15 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
  have g7 : (f .GPR)[7]! = fi.consts[i] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [g7] at hm2
  clear hgpr hrip hk2
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 c g]
  xstep Hc with Hc9 (v := g)
  all_goals try rw [g5, BitVec.add_zero]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
  have g32 : gpr32 f 3 = BitVec.ofNat 32 (i + 1) := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [g3]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [ptsN_eq_bytes 4 _ (BitVec.ofNat 32 fi.fc.nconsts)]
  xstep Hc with H56 (v := BitVec.ofNat 32 fi.fc.nconsts)
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · exact hdat.load4 hfit
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  xstep Hc
  iapply K $$ %f %S2 %T2 %⟨hcfg, ?_, by gcfact, by gcfact, by gcfact, by gcfact, by gcfact, hS2, hm2⟩ Hs Hw HA HM
  rw [hrip, g32]
  have hn := hf.2.2.1
  have hn' := hf.2.2.2.2.2.2.2.2.2
  have key : BitVec.ofNat 32 (i + 1) < BitVec.ofNat 32 fi.fc.nconsts ↔ i + 1 < fi.consts.length := by
    rw [BitVec.lt_def]; simp; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hc := (gcx_jg _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega)).trans key
  by_cases h : i + 1 < fi.consts.length
  · rw [if_pos h, if_pos (hc.2 h)]
  · rw [if_neg h, if_neg (mt hc.1 h)]

/-- The loop over the constants of `g` from constant `i` (`0x405000`) to its exit `0x40501a`. -/
theorem gc_fc_loop {g c : Addr} {fi : FnInfo} (hok : GcOk M L FS) :
    ∀ k i, i + k + 1 = fi.consts.length →
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo g fi -∗
      □ ([∗list] v ∈ fi.consts, valOk v) -∗ □ ptsN c .discard rwPerm 8 g -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x405000#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[0]! = g ∧ (f .GPR)[3]! = BitVec.ofNat 64 i ∧ (f .GPR)[5]! = c⌝ -∗
      slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S T none -∗
      (∀ f' S' T', ⌜Cfg f' ∧ f' .RIP = 0x40501a#64 ∧ (f' .GPR)[4]! = sp - 40 ∧
          (f' .GPR)[15]! = g15 ∧ (f' .GPR)[5]! = c ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ j (h : j < fi.consts.length), i ≤ j → MarkedV M S' fi.consts[j]⌝ -∗
        slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i hi
    iintro Hc #HC #HΦ #Hf #Hcs #Hcg %f %S %T %hf Hs Hw HA HM K
    iapply gc_fc_iter (i := i) hok (by omega) $$ Hc HC HΦ Hf Hcs Hcg %f %S %T %hf Hs Hw HA HM
    iintro %f' %S' %T' %⟨hc, hr, h4, h15, -, -, h5, hS, hm⟩ Hs Hw HA HM
    rw [if_neg (by omega)] at hr
    iapply K $$ %f' %S' %T' %⟨hc, hr, h4, h15, h5, hS, fun j h hj => by
      obtain rfl : j = i := by omega
      exact hm⟩ Hs Hw HA HM
  | succ n ih =>
    intro i hi
    iintro #Hc #HC #HΦ #Hf #Hcs #Hcg %f %S %T %hf Hs Hw HA HM K
    iapply gc_fc_iter (i := i) hok (by omega) $$ Hc HC HΦ Hf Hcs Hcg %f %S %T %hf Hs Hw HA HM
    iintro %f' %S' %T' %⟨hc, hr, h4, h15, h0, h3, h5, hS, hm⟩ Hs Hw HA HM
    rw [if_pos (by omega)] at hr
    iapply ih (i + 1) (by omega) $$ Hc HC HΦ Hf Hcs Hcg %f' %S' %T' %⟨hc, hr, h4, h15, h0, h3, h5⟩
      Hs Hw HA HM
    iintro %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, h52, hS2, hm2⟩ Hs Hw HA HM
    iapply K $$ %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, h52, fun p hp => hS2 p (hS p hp), fun j h hj => by
      by_cases e : j = i
      · subst e; exact hm.mono hS2
      · exact hm2 j h (by omega)⟩ Hs Hw HA HM

set_option maxHeartbeats 4000000 in
/-- Marking the constants of the function `g` of the registry cell `c` (`0x404ff0`), up to
`0x40501a`. -/
theorem gc_reg_head {g c : Addr} {fi : FnInfo} (hok : GcOk M L FS) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo g fi -∗
      □ ([∗list] v ∈ fi.consts, valOk v) -∗ □ ptsN c .discard rwPerm 8 g -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x404ff0#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[5]! = c⌝ -∗
      slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S T none -∗
      (∀ f' S' T', ⌜Cfg f' ∧ f' .RIP = 0x40501a#64 ∧ (f' .GPR)[4]! = sp - 40 ∧
          (f' .GPR)[15]! = g15 ∧ (f' .GPR)[5]! = c ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ v ∈ fi.consts, MarkedV M S' v⌝ -∗
        slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hf #Hcs #Hcg %f %S %T %⟨hcfg, hrip, h4, h15, h5⟩ Hs Hw HA HM K
  ihave #Hfk := Hf
  unfold fnRo
  icases Hf with ⟨%hf, -, -, -, -, -, -, #H56, -, -, -, -, -, -, -⟩
  have hn := hf.2.2.1
  have hn' := hf.2.2.2.2.2.2.2.2.2
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 c g]
  xstep Hc with Hcg (v := g)
  all_goals try rw [h5, BitVec.add_zero]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
  xstep Hc
  rw [ptsN_eq_bytes 4 _ (BitVec.ofNat 32 fi.fc.nconsts)]
  xstep Hc with H56 (v := BitVec.ofNat 32 fi.fc.nconsts)
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · exact hdat.load4 hfit
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  have g6 : gpr32 f 6 = BitVec.ofNat 32 fi.fc.nconsts := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  xstep Hc
  rw [g6] at hrip
  have key : BitVec.ofNat 32 fi.fc.nconsts = 0 ↔ fi.consts.length = 0 := by
    rw [← BitVec.toNat_inj]; simp only [BitVec.toNat_ofNat]
    rw [show (BitVec.toNat (0 : BitVec 32)) = 0 from rfl]; constructor <;> intro <;> omega
  have hc := (gcx_jle0 _ (by rw [BitVec.lt_def]; simp; omega)).trans key
  by_cases h0 : fi.consts.length = 0
  · rw [if_pos (hc.2 h0)] at hrip
    iapply K $$ %f %S %T %⟨hcfg, hrip, by gcfact, by gcfact, by gcfact, fun p h => h, by
      intro v hv; rw [List.eq_nil_of_length_eq_zero h0] at hv; simp at hv⟩ Hs Hw HA HM
  · rw [if_neg (mt hc.1 h0)] at hrip
    xstep Hc
    iapply gc_fc_loop (g := g) (c := c) (fi := fi) (sp := sp) (g15 := g15) hok (fi.consts.length - 1) 0 (by omega) $$ Hc HC HΦ [] Hcs [] %f %S %T
      %⟨hcfg, hrip, by gcfact, by gcfact, by gcfact, by gcfact, by gcfact⟩ Hs Hw HA HM
    · unfold fnRo; rw [ptsN_eq_bytes 4 (g + 56#64)]; iexact Hfk
    · rw [← ptsN_eq_bytes]; iexact Hcg
    iintro %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, h52, hS2, hm2⟩ Hs Hw HA HM
    iapply K $$ %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, h52, hS2, fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact hm2 j hj (Nat.zero_le _)⟩ Hs Hw HA HM

/-- The loop over the function registry from the cell `c` (`0x404ff0`) to `0x405028`. -/
theorem gc_reg_loop (hok : GcOk M L FS) : ∀ (FS' : List Addr) (c : Addr),
    (∀ g ∈ FS', ∃ fi, get? M g = some (.fn fi)) → FS' ≠ [] →
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnReg c FS' -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x404ff0#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[5]! = c⌝ -∗
      slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S T none -∗
      (∀ f' S' T', ⌜Cfg f' ∧ f' .RIP = 0x405028#64 ∧ (f' .GPR)[4]! = sp - 40 ∧
          (f' .GPR)[15]! = g15 ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ g ∈ FS', ∀ fi, get? M g = some (.fn fi) → ∀ v ∈ fi.consts, MarkedV M S' v⌝ -∗
        slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro FS'
  induction FS' with
  | nil => intro c _ h; exact absurd rfl h
  | cons g fs ih =>
    intro c hfs _
    iintro #Hc #HC #HΦ #Hr %f %S %T %⟨hcfg, hrip, h4, h15, h5⟩ Hs Hw HA HM K
    obtain ⟨fi, hk⟩ := hfs g (by simp)
    rw [fnReg]
    icases Hr with ⟨%c', %hc, #Hcg, #Hc8, #Hr'⟩
    ihave ⟨#Hfc, HM⟩ := gcx_markSt_fn hk $$ HM
    icases Hfc with ⟨#Hf, #Hcs⟩
    iapply gc_reg_head (g := g) (c := c) hok $$ Hc HC HΦ Hf Hcs Hcg %f %S %T
      %⟨hcfg, hrip, h4, h15, h5⟩ Hs Hw HA HM
    iintro %f1 %S1 %T1 %⟨hc1, hr1, h41, h151, h51, hS1, hm1⟩ Hs Hw HA HM
    generalize hG : f1 .GPR = G1 at *
    rw [ptsN_eq_bytes 8 _ c']
    xstep Hc with Hc8 (v := c')
    all_goals try rw [h51]
    · simpa using (huser 0 (by simp [bytesOf])).canonical
    · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
    · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
    xstep Hc
    xstep Hc
    have hK : ∀ S2, (∀ p ∈ S1, p ∈ S2) → (∀ v ∈ fi.consts, MarkedV M S2 v) →
        (∀ g' ∈ fs, ∀ fi, get? M g' = some (.fn fi) → ∀ v ∈ fi.consts, MarkedV M S2 v) →
        ∀ g' ∈ g :: fs, ∀ fi, get? M g' = some (.fn fi) → ∀ v ∈ fi.consts, MarkedV M S2 v := by
      intro S2 _ hm hfs g' hg' fi' hk' v hv
      rcases List.mem_cons.1 hg' with rfl | hg'
      · rw [hk] at hk'; cases hk'; exact hm v hv
      · exact hfs g' hg' fi' hk' v hv
    by_cases hz : c' = 0
    · rw [if_neg (by simp [hz])] at hrip
      cases fs with
      | cons g' fs' => icases fnReg_ne $$ Hr' with %h; exact absurd hz h
      | nil =>
        xstep Hc
        iapply K $$ %f %S1 %T1 %⟨hcfg, hrip, by gcfact, by gcfact, fun p h => hS1 p h,
          hK S1 (fun p h => h) hm1 (by simp)⟩ Hs Hw HA HM
    · rw [if_pos (by rw [show (c' == 0) = false from beq_eq_false_iff_ne.2 hz]; rfl)] at hrip
      cases fs with
      | nil => icases fnReg_nil $$ Hr' with %h; exact absurd h hz
      | cons g' fs' =>
        iapply ih c' (fun g h => hfs g (List.mem_cons_of_mem _ h)) (by simp) $$ Hc HC HΦ Hr' %f %S1
          %T1 %⟨hcfg, hrip, by gcfact, by gcfact, by gcfact⟩ Hs Hw HA HM
        iintro %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, hS2, hm2⟩ Hs Hw HA HM
        iapply K $$ %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, fun p h => hS2 p (hS1 p h),
          hK S2 hS2 (fun v hv => (hm1 v hv).mono hS2) hm2⟩ Hs Hw HA HM

theorem gc_vm_stack : (&vm_stack#64 : Addr) = 0x42d308#64 := rfl

set_option maxHeartbeats 4000000 in
/-- Marking the globals and the functions' constants, from `0x404fc1` to `0x405028`. -/
theorem gc_roots_g {vals : List (BitVec 64)} {c : Addr} (hok : GcOk M L FS)
    (hvl : vals.length = 4096) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnReg c FS -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x404fc1#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15⌝ -∗
      vstk &vm_globals#64 vals -∗ ptsN gcFnsA (.own 1) rwPerm 8 c -∗
      slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S T none -∗
      (∀ f' S' T', ⌜Cfg f' ∧ f' .RIP = 0x405028#64 ∧ (f' .GPR)[4]! = sp - 40 ∧
          (f' .GPR)[15]! = g15 ∧ (∀ p ∈ S, p ∈ S') ∧ (∀ v ∈ vals, MarkedV M S' v) ∧
          ∀ g ∈ FS, ∀ fi, get? M g = some (.fn fi) → ∀ v ∈ fi.consts, MarkedV M S' v⌝ -∗
        vstk &vm_globals#64 vals -∗ ptsN gcFnsA (.own 1) rwPerm 8 c -∗
        slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hr %f %S %T %⟨hcfg, hrip, h4, h15⟩ Hv Hfa Hs Hw HA HM K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  iapply gc_glb_loop (sp := sp) (g15 := g15) hok hvl 4095 0 (by omega) $$ Hc HC HΦ %f %S %T
    %⟨hcfg, hrip, by gcfact, by gcfact, by gcfact, by gcfact⟩ Hv Hs Hw HA HM
  iintro %f1 %S1 %T1 %⟨hc1, hr1, h41, h151, hS1, hm1⟩ Hv Hs Hw HA HM
  have hv1 : ∀ v ∈ vals, MarkedV M S1 v := fun v hv => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact hm1 j hj (Nat.zero_le _)
  clear hgpr hrip
  generalize hG1 : f1 .GPR = G1 at *
  rw [ptsN_eq_bytes 8 gcFnsA c]
  xstep Hc with Hfa (v := c)
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · have h := hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]); simp at h; exact h
  xstep Hc
  xstep Hc
  by_cases hz : c = 0
  · rw [if_pos (by simp [hz])] at hrip
    cases FS with
    | cons g fs => icases fnReg_ne $$ Hr with %h; exact absurd hz h
    | nil =>
      iapply K $$ %f %S1 %T1 %⟨hcfg, hrip, by gcfact, by gcfact, hS1, hv1, by simp⟩ Hv Hfa Hs Hw HA HM
  · rw [if_neg (by rw [show (c == 0) = false from beq_eq_false_iff_ne.2 hz]; decide)] at hrip
    cases FS with
    | nil => icases fnReg_nil $$ Hr with %h; exact absurd h hz
    | cons g fs =>
      xstep Hc
      iapply gc_reg_loop (sp := sp) (g15 := g15) hok (g :: fs) c hok.2.2.2.1 (by simp) $$ Hc HC HΦ Hr
        %f %S1 %T1 %⟨hcfg, hrip, by gcfact, by gcfact, by gcfact⟩ Hs Hw HA HM
      iintro %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, hS2, hm2⟩ Hs Hw HA HM
      iapply K $$ %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, fun p h => hS2 p (hS1 p h),
        fun v hv => (hv1 v hv).mono hS2, hm2⟩ Hv Hfa Hs Hw HA HM

set_option maxHeartbeats 4000000 in
/-- The root scan, from `0x404f9d` (after the initial `gc_mark`) to `0x405028`. -/
theorem gc_roots {B c : Addr} {R vals : List (BitVec 64)} (hok : GcOk M L FS)
    (hvl : vals.length = 4096) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnReg c FS -∗
      □ ptsN &vm_stack#64 .discard rwPerm 8 B -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x404f9d#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          ((f .GPR)[5]!).toNat = B.toNat + 8 * R.length⌝ -∗
      vstk B R -∗ vstk &vm_globals#64 vals -∗ ptsN gcFnsA (.own 1) rwPerm 8 c -∗
      slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S T none -∗
      (∀ f' S' T', ⌜Cfg f' ∧ f' .RIP = 0x405028#64 ∧ (f' .GPR)[4]! = sp - 40 ∧
          (f' .GPR)[15]! = g15 ∧ (∀ p ∈ S, p ∈ S') ∧ (∀ v ∈ R, MarkedV M S' v) ∧
          (∀ v ∈ vals, MarkedV M S' v) ∧
          ∀ g ∈ FS, ∀ fi, get? M g = some (.fn fi) → ∀ v ∈ fi.consts, MarkedV M S' v⌝ -∗
        vstk B R -∗ vstk &vm_globals#64 vals -∗ ptsN gcFnsA (.own 1) rwPerm 8 c -∗
        slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hr #Hvs %f %S %T %⟨hcfg, hrip, h4, h15, h5⟩ Hv Hg Hfa Hs Hw HA HM K
  generalize hG : f .GPR = G0 at *
  have hR : B.toNat + 8 * R.length < 2 ^ 64 := by rw [← h5]; exact BitVec.isLt _
  have h5' : G0[5]! = B + BitVec.ofNat 64 (8 * R.length) := by
    apply BitVec.eq_of_toNat_eq; rw [h5]; simp; omega
  rw [ptsN_eq_bytes 8 &vm_stack#64 B]
  xstep Hc with Hvs (v := B)
  all_goals try simp only [gc_vm_stack] at hdat hfit huser ⊢
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · have h := hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]); simp at h; exact h
  xstep Hc
  xstep Hc
  rcases (Classical.em (R = [])) with rfl | hne
  · have hov : BitVec.usubOverflow B G0[5]! = false := by
      simp only [BitVec.usubOverflow, h5]; simp
    rw [hov, if_pos (by decide)] at hrip
    iapply gc_roots_g (sp := sp) (g15 := g15) hok hvl $$ Hc HC HΦ Hr %f %S %T
      %⟨hcfg, hrip, by gcfact, by gcfact⟩ Hg Hfa Hs Hw HA HM
    iintro %f1 %S1 %T1 %⟨hc1, hr1, h41, h151, hS1, hv1, hf1⟩ Hg Hfa Hs Hw HA HM
    iapply K $$ %f1 %S1 %T1 %⟨hc1, hr1, h41, h151, hS1, by simp, hv1, hf1⟩ Hv Hg Hfa Hs Hw HA HM
  · have hl : 0 < R.length := List.length_pos_iff.2 hne
    have hov : BitVec.usubOverflow B G0[5]! = true := by
      simp only [BitVec.usubOverflow, h5]; simp; omega
    rw [hov, if_neg (by decide)] at hrip
    xstep Hc
    iapply gc_stk_loop (sp := sp) (g15 := g15) hok hR (R.length - 1) 0 (by omega) $$ Hc HC HΦ
      %f %S %T %⟨hcfg, hrip, by gcfact, by gcfact, by gcfact, by gcfact⟩ Hv Hs Hw HA HM
    iintro %f1 %S1 %T1 %⟨hc1, hr1, h41, h151, hS1, hm1⟩ Hv Hs Hw HA HM
    iapply gc_roots_g (sp := sp) (g15 := g15) hok hvl $$ Hc HC HΦ Hr %f1 %S1 %T1
      %⟨hc1, hr1, h41, h151⟩ Hg Hfa Hs Hw HA HM
    iintro %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, hS2, hv2, hf2⟩ Hg Hfa Hs Hw HA HM
    iapply K $$ %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, fun p h => hS2 p (hS1 p h), fun v hv => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        exact (hm1 j hj (Nat.zero_le _)).mono hS2, hv2, hf2⟩ Hv Hg Hfa Hs Hw HA HM

end

end SafeJIT.X86.Sep
