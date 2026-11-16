import SafeJITX86.Sep.GcRoots

/-! `gc`'s drain loop on x86 (`0x405028`–`0x4050a8`): pop arrays and objects off the mark
stack and mark their elements, until the mark stack is empty. -/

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

set_option hygiene false in
/-- A register fact from the `set!` chain in `hgpr`. -/
local macro "gcfact" : tactic => `(tactic| (
  rw [hgpr]
  try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  try first | rfl | decide | bv_omega | assumption))

theorem gcx_ult (i n : Nat) (hi : i < 2 ^ 31) (hn : n < 2 ^ 31) :
    BitVec.ofBool ((BitVec.ofNat 32 i).usubOverflow (BitVec.ofNat 32 n)) = 1#1 ↔ i < n := by
  simp only [BitVec.usubOverflow, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases h : i < n <;> simp [h]

set_option maxHeartbeats 4000000 in
/-- One iteration of the scan of the array `a` (`0x405090`), at element `i`. -/
theorem gc_ascan_iter {a : Addr} {vs : List (BitVec 64)} {i : Nat} (hok : GcOk M L FS)
    (hi : i < vs.length) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x405090#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[5]! = a ∧ (f .GPR)[3]! = BitVec.ofNat 64 i⌝ -∗
      arrRaw a vs -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S T (some a) -∗
      (∀ f' S' T', ⌜Cfg f' ∧
          f' .RIP = (if i + 1 < vs.length then 0x405090#64 else 0x4050a6#64) ∧
          (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[15]! = g15 ∧ (f' .GPR)[5]! = a ∧
          (f' .GPR)[3]! = BitVec.ofNat 64 (i + 1) ∧ (∀ p ∈ S, p ∈ S') ∧ MarkedV M S' vs[i]⌝ -∗
        arrRaw a vs -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗
        markSt M L S' T' (some a) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hvs %f %S %T %⟨hcfg, hrip, h4, h15, h5, h3⟩ Hr Hs Hw HA HM K
  unfold arrRaw
  icases Hr with ⟨%cap, %d, %rest, %hc, Hlen, Hcap, Hpad, Hd, Hb⟩
  unfold mblock
  icases Hb with ⟨%hmb, Hbh, Hbp, Hb⟩
  ihave ⟨He, Hbc⟩ := arr_elem vs rest i d hi $$ Hb
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (a + 16#64) d]
  xstep Hc with Hd (v := d)
  all_goals try rw [h5]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
  rw [ptsN_eq_bytes 8 _ vs[i]]
  xstep Hc with He (v := vs[i])
  all_goals try rw [h3, gcx_shl3]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
  xstep Hc
  ihave Hb := Hbc $$ He
  have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by gcfact
  icases Hw with ⟨%w, Hw⟩
  rw [ptsN_eq_bytes 8 (sp - 48) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4050a1#64 := ⟨_, rfl⟩
  xstep Hc with Hw writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (rw [show G0[4]! - 8 = sp - 48 by rw [h4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  iapply gc_mark_call hok hcfg hrip (by gcfact) $$ HC HΦ [] Hs HA HM Hw
  · rw [show (f .GPR)[7]! = vs[i] by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]]
    iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hi)) $$ Hvs
  iintro %f2 %S2 %T2 %⟨hcfg2, hrip2, h42, hk2, hS2, hm2⟩ Hs HA HM Hw
  subst hra1
  have g3 : (f2 .GPR)[3]! = BitVec.ofNat 64 (i + 1) := by
    rw [hk2 3 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
    apply BitVec.eq_of_toNat_eq; simp
  have g5 : (f2 .GPR)[5]! = a := by
    rw [hk2 5 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have k15 : (f2 .GPR)[15]! = g15 := by
    rw [hk2 15 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
  have g7 : (f .GPR)[7]! = vs[i] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [g7] at hm2
  clear hgpr hrip hk2
  generalize hG2 : f2 .GPR = G2 at *
  have g32 : gpr32 f2 3 = BitVec.ofNat 32 (i + 1) := by
    rw [gpr32, hG2, g3]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [ptsN_eq_bytes 4 (a + 4#64) (BitVec.ofNat 32 vs.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 vs.length)
  all_goals try rw [g5]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · exact hdat.load4 hfit
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  xstep Hc
  iapply K $$ %f %S2 %T2 %⟨hcfg, ?_, by gcfact, by gcfact, by gcfact, by gcfact, hS2, hm2⟩
    [Hlen Hcap Hpad Hd Hbh Hbp Hb] Hs Hw HA HM
  · rw [hrip, g32]
    by_cases h : i + 1 < vs.length
    · rw [if_pos h, if_pos ((gcx_ult _ _ (by omega) (by omega)).2 h)]
    · rw [if_neg h, if_neg (mt (gcx_ult _ _ (by omega) (by omega)).1 h)]
  iexists cap, d, rest
  rw [ptsN_eq_bytes 8 (a + 16#64) d]
  iframe Hlen Hcap Hpad Hd Hbh Hbp Hb
  ipureintro; exact ⟨hc, hmb⟩

set_option maxHeartbeats 4000000 in
/-- One iteration of the scan of the object `a` (`0x405060`), at slot `i`. -/
theorem gc_oscan_iter {a sh : Addr} {ns : List Nat} {vs : List (BitVec 64)} {i : Nat} (hok : GcOk M L FS)
    (hi : i < vs.length) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      □ ptsN (sh + 12#64) .discard rwPerm 4 (BitVec.ofNat 32 vs.length) -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x405060#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[5]! = a ∧ (f .GPR)[3]! = BitVec.ofNat 64 i⌝ -∗
      objRaw a sh ns vs -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S T (some a) -∗
      (∀ f' S' T', ⌜Cfg f' ∧
          f' .RIP = (if i + 1 < vs.length then 0x405060#64 else 0x40507a#64) ∧
          (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[15]! = g15 ∧ (f' .GPR)[5]! = a ∧
          (f' .GPR)[3]! = BitVec.ofNat 64 (i + 1) ∧ (∀ p ∈ S, p ∈ S') ∧ MarkedV M S' vs[i]⌝ -∗
        objRaw a sh ns vs -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗
        markSt M L S' T' (some a) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hvs #Hnp %f %S %T %⟨hcfg, hrip, h4, h15, h5, h3⟩ Hr Hs Hw HA HM K
  unfold objRaw
  icases Hr with ⟨%cap, %d, %rest, %hc, Hcap, Hsh, Hd, Hb⟩
  unfold mblock
  icases Hb with ⟨%hmb, Hbh, Hbp, Hb⟩
  ihave ⟨He, Hbc⟩ := arr_elem vs rest i d hi $$ Hb
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (a + 16#64) d]
  xstep Hc with Hd (v := d)
  all_goals try rw [h5]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
  rw [ptsN_eq_bytes 8 _ vs[i]]
  xstep Hc with He (v := vs[i])
  all_goals try rw [h3, gcx_shl3]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
  xstep Hc
  ihave Hb := Hbc $$ He
  have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by gcfact
  icases Hw with ⟨%w, Hw⟩
  rw [ptsN_eq_bytes 8 (sp - 48) w]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x405071#64 := ⟨_, rfl⟩
  xstep Hc with Hw writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (rw [show G0[4]! - 8 = sp - 48 by rw [h4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  iapply gc_mark_call hok hcfg hrip (by gcfact) $$ HC HΦ [] Hs HA HM Hw
  · rw [show (f .GPR)[7]! = vs[i] by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]]
    iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hi)) $$ Hvs
  iintro %f2 %S2 %T2 %⟨hcfg2, hrip2, h42, hk2, hS2, hm2⟩ Hs HA HM Hw
  subst hra1
  have g3 : (f2 .GPR)[3]! = BitVec.ofNat 64 (i + 1) := by
    rw [hk2 3 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
    apply BitVec.eq_of_toNat_eq; simp
  have g5 : (f2 .GPR)[5]! = a := by
    rw [hk2 5 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have k15 : (f2 .GPR)[15]! = g15 := by
    rw [hk2 15 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
  have g7 : (f .GPR)[7]! = vs[i] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [g7] at hm2
  clear hgpr hrip hk2
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (a + 8#64) sh]
  xstep Hc with Hsh (v := sh)
  all_goals try rw [g5]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
  have g32 : gpr32 f 3 = BitVec.ofNat 32 (i + 1) := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; simp only [hG2, g3]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [ptsN_eq_bytes 4 (sh + 12#64) (BitVec.ofNat 32 vs.length)]
  xstep Hc with Hnp (v := BitVec.ofNat 32 vs.length)
  all_goals try rw [hgpr]
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · exact hdat.load4 hfit
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  xstep Hc
  iapply K $$ %f %S2 %T2 %⟨hcfg, ?_, by gcfact, by gcfact, by gcfact, by gcfact, hS2, hm2⟩
    [Hcap Hsh Hd Hbh Hbp Hb] Hs Hw HA HM
  · rw [hrip, g32]
    by_cases h : i + 1 < vs.length
    · rw [if_pos h, if_pos ((gcx_ult _ _ (by omega) (by omega)).2 h)]
    · rw [if_neg h, if_neg (mt (gcx_ult _ _ (by omega) (by omega)).1 h)]
  iexists cap, d, rest
  rw [ptsN_eq_bytes 8 (a + 16#64) d]
  iframe Hcap Hsh Hd Hbh Hbp Hb
  ipureintro; exact ⟨hc, hmb⟩

/-- The scan of the array `a` from element `i` (`0x405090`) to its exit `0x4050a6`. -/
theorem gc_ascan_loop {a : Addr} {vs : List (BitVec 64)} (hok : GcOk M L FS) :
    ∀ k i, i + k + 1 = vs.length →
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x405090#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[5]! = a ∧ (f .GPR)[3]! = BitVec.ofNat 64 i⌝ -∗
      arrRaw a vs -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S T (some a) -∗
      (∀ f' S' T', ⌜Cfg f' ∧ f' .RIP = 0x4050a6#64 ∧ (f' .GPR)[4]! = sp - 40 ∧
          (f' .GPR)[15]! = g15 ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ j (h : j < vs.length), i ≤ j → MarkedV M S' vs[j]⌝ -∗
        arrRaw a vs -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗
        markSt M L S' T' (some a) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i hi
    iintro Hc #HC #HΦ #Hvs %f %S %T %hf Hr Hs Hw HA HM K
    iapply gc_ascan_iter (i := i) hok (by omega) $$ Hc HC HΦ Hvs %f %S %T %hf Hr Hs Hw HA HM
    iintro %f' %S' %T' %⟨hc, hr, h4, h15, -, -, hS, hm⟩ Hr Hs Hw HA HM
    rw [if_neg (by omega)] at hr
    iapply K $$ %f' %S' %T' %⟨hc, hr, h4, h15, hS, fun j h hj => by
      obtain rfl : j = i := by omega
      exact hm⟩ Hr Hs Hw HA HM
  | succ n ih =>
    intro i hi
    iintro #Hc #HC #HΦ #Hvs %f %S %T %hf Hr Hs Hw HA HM K
    iapply gc_ascan_iter (i := i) hok (by omega) $$ Hc HC HΦ Hvs %f %S %T %hf Hr Hs Hw HA HM
    iintro %f' %S' %T' %⟨hc, hr, h4, h15, h5, h3, hS, hm⟩ Hr Hs Hw HA HM
    rw [if_pos (by omega)] at hr
    iapply ih (i + 1) (by omega) $$ Hc HC HΦ Hvs %f' %S' %T' %⟨hc, hr, h4, h15, h5, h3⟩
      Hr Hs Hw HA HM
    iintro %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, hS2, hm2⟩ Hr Hs Hw HA HM
    iapply K $$ %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, fun p hp => hS2 p (hS p hp), fun j h hj => by
      by_cases e : j = i
      · subst e; exact hm.mono hS2
      · exact hm2 j h (by omega)⟩ Hr Hs Hw HA HM

/-- The scan of the object `a` from slot `i` (`0x405060`) to its exit `0x40507a`. -/
theorem gc_oscan_loop {a sh : Addr} {ns : List Nat} {vs : List (BitVec 64)} (hok : GcOk M L FS) :
    ∀ k i, i + k + 1 = vs.length →
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      □ ptsN (sh + 12#64) .discard rwPerm 4 (BitVec.ofNat 32 vs.length) -∗
      ∀ f S T, ⌜Cfg f ∧ f .RIP = 0x405060#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
          (f .GPR)[5]! = a ∧ (f .GPR)[3]! = BitVec.ofNat 64 i⌝ -∗
      objRaw a sh ns vs -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S T (some a) -∗
      (∀ f' S' T', ⌜Cfg f' ∧ f' .RIP = 0x40507a#64 ∧ (f' .GPR)[4]! = sp - 40 ∧
          (f' .GPR)[15]! = g15 ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ j (h : j < vs.length), i ≤ j → MarkedV M S' vs[j]⌝ -∗
        objRaw a sh ns vs -∗ slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗
        markSt M L S' T' (some a) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i hi
    iintro Hc #HC #HΦ #Hvs #Hnp %f %S %T %hf Hr Hs Hw HA HM K
    iapply gc_oscan_iter (i := i) hok (by omega) $$ Hc HC HΦ Hvs Hnp %f %S %T %hf Hr Hs Hw HA HM
    iintro %f' %S' %T' %⟨hc, hr, h4, h15, -, -, hS, hm⟩ Hr Hs Hw HA HM
    rw [if_neg (by omega)] at hr
    iapply K $$ %f' %S' %T' %⟨hc, hr, h4, h15, hS, fun j h hj => by
      obtain rfl : j = i := by omega
      exact hm⟩ Hr Hs Hw HA HM
  | succ n ih =>
    intro i hi
    iintro #Hc #HC #HΦ #Hvs #Hnp %f %S %T %hf Hr Hs Hw HA HM K
    iapply gc_oscan_iter (i := i) hok (by omega) $$ Hc HC HΦ Hvs Hnp %f %S %T %hf Hr Hs Hw HA HM
    iintro %f' %S' %T' %⟨hc, hr, h4, h15, h5, h3, hS, hm⟩ Hr Hs Hw HA HM
    rw [if_pos (by omega)] at hr
    iapply ih (i + 1) (by omega) $$ Hc HC HΦ Hvs Hnp %f' %S' %T' %⟨hc, hr, h4, h15, h5, h3⟩
      Hr Hs Hw HA HM
    iintro %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, hS2, hm2⟩ Hr Hs Hw HA HM
    iapply K $$ %f2 %S2 %T2 %⟨hc2, hr2, h42, h152, fun p hp => hS2 p (hS p hp), fun j h hj => by
      by_cases e : j = i
      · subst e; exact hm.mono hS2
      · exact hm2 j h (by omega)⟩ Hr Hs Hw HA HM

end

end SafeJIT.X86.Sep
