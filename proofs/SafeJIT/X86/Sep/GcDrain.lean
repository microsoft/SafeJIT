import SafeJIT.X86.Sep.GcRoots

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

theorem gcx_gcNA : (gcNA : Addr) = 0x42d2e0#64 := rfl
theorem gcx_gcStkA : (gcStkA : Addr) = 0x42d2e8#64 := rfl

variable (E Φ sp g15 M L) in
/-- The drain loop's invariant at its head `0x405036`: `RAX` holds the depth of the mark stack
`T` (in the block `d`, also in `RDI`). -/
abbrev drH (S0 : List Addr) : IP := iprop(∀ (f : Regs) (S T : List Addr) (d : Addr),
  ⌜Cfg f ∧ f .RIP = 0x405036#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
    (f .GPR)[0]! = BitVec.ofNat 64 T.length ∧ (f .GPR)[7]! = d ∧ (∀ p ∈ S0, p ∈ S) ∧
    (∀ p ∈ T, get? M p = some .arr ∨ get? M p = some .obj)⌝ -∗
  slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ (HG.γh ↪●MAP M) -∗
  ([∗map] p ↦ k ∈ M, mEnt M (mhdr L S) S T none p k) -∗ mstkD d T -∗
  WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

variable (E Φ sp g15 M L) in
/-- The drain loop's entry `0x405028`. -/
abbrev drE (S0 : List Addr) : IP := iprop(∀ (f : Regs) (S T : List Addr),
  ⌜Cfg f ∧ f .RIP = 0x405028#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
    (∀ p ∈ S0, p ∈ S)⌝ -∗
  slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ markSt M L S T none -∗
  WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

variable (E Φ sp g15 M L) in
/-- The drain loop's exit `0x4050a8`, with the mark stack empty. -/
abbrev drK (S0 : List Addr) : IP := iprop(∀ (f : Regs) (S : List Addr) (d : Addr),
  ⌜Cfg f ∧ f .RIP = 0x4050a8#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
    (f .GPR)[7]! = d ∧ (∀ p ∈ S0, p ∈ S)⌝ -∗
  slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ (HG.γh ↪●MAP M) -∗
  ([∗map] p ↦ k ∈ M, mEnt M (mhdr L S) S [] none p k) -∗ mstkD d [] -∗
  WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

set_option maxHeartbeats 4000000 in
/-- The drain loop's entry `0x405028` loads `gc_n` and `gc_stk` and goes to the head. -/
theorem gc_drain_entry {S0 : List Addr} :
    ⊢ codeAt 0x404f60#64 gcCode -∗ drH E Φ sp g15 M L S0 -∗ drE E Φ sp g15 M L S0 := by
  iintro #Hc K %f %S %T %⟨hcfg, hrip, h4, h15, hS⟩ Hs Hw HA HM
  unfold markSt
  icases HM with ⟨Hauth, Hm, %hT, Hstk⟩
  ihave ⟨%d, Hstk⟩ := mstk_d.1 $$ Hstk
  unfold mstkD
  icases Hstk with ⟨%cap, %rest, %hc, Hcap, Hn, Hsk, Hb⟩
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 gcNA (BitVec.ofNat 64 T.length)]
  xstep Hc with Hn (v := BitVec.ofNat 64 T.length)
  all_goals try simp only [gcx_gcNA] at hdat hfit huser ⊢
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · have h := hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]); simp at h; exact h
  rw [ptsN_eq_bytes 8 gcStkA d]
  xstep Hc with Hsk (v := d)
  all_goals try simp only [gcx_gcStkA] at hdat hfit huser ⊢
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · have h := hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf]); simp at h; exact h
  iapply K $$ %f %S %T %d %⟨hcfg, hrip, by gcfact, by gcfact, by gcfact, by gcfact, hS, hT⟩
    Hs Hw HA Hauth Hm [Hcap Hn Hsk Hb]
  unfold mstkD
  rw [ptsN_eq_bytes 8 gcNA (BitVec.ofNat 64 T.length), ptsN_eq_bytes 8 gcStkA d]
  iexists cap, rest; iframe; ipureintro; exact hc

/-- The mark stack after popping `a`. -/
theorem gcx_mstk_pop {T : List Addr} {a d : Addr} {cap : Nat} {rest : List Byte}
    (hc : (T ++ [a]).length ≤ cap ∧ 0 < cap)
    (hdm : d.toNat % 16 = 0 ∧ 16 ≤ d.toNat ∧ d.toNat + 8 * cap < 2 ^ 64 ∧
      (wordsBytes (T ++ [a]) ++ rest).length = 8 * cap) :
    ⊢ ptsN gcCapA (.own 1) rwPerm 8 (BitVec.ofNat 64 cap) -∗
      ptsN gcNA (.own 1) rwPerm 8 (BitVec.ofNat 64 T.length) -∗ ptsN gcStkA (.own 1) rwPerm 8 d -∗
      ptsN (d - 16) (.own 1) rwPerm 8 (BitVec.ofNat (8 * 8) (8 * cap)) -∗ mpad d (8 * cap) -∗
      bytesAt d rwPerm (wordsBytes (T ++ [a]) ++ rest) -∗ mstkD d T := by
  iintro Hcap Hn Hsk Hdh Hdp Hdb
  unfold mstkD mblock
  rw [gcx_wordsBytes_pop] at hdm ⊢
  iexists cap, bytesOf 8 a ++ rest; iframe; ipureintro
  exact ⟨⟨by simp at hc; omega, hc.2⟩, hdm⟩

theorem gcx_mstkD_len {d : Addr} {T : List Addr} : mstkD d T ⊢ ⌜T.length < 2 ^ 61⌝ ∗ mstkD d T := by
  iintro Hstk
  unfold mstkD
  icases Hstk with ⟨%cap, %rest, %hc, Hcap, Hn, Hsk, Hb⟩
  unfold mblock
  icases Hb with ⟨%hdm, Hdh, Hdp, Hdb⟩
  isplitr
  · ipureintro; have := hdm.2.2.1; have := hc.1; omega
  · iexists cap, rest; iframe; ipureintro; exact ⟨hc, hdm⟩

set_option maxHeartbeats 8000000 in
/-- The drain loop's body (`0x40503b`): pop `a` off the mark stack and scan it. -/
theorem gc_drain_body {S0 : List Addr} (hok : GcOk M L FS) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ drH E Φ sp g15 M L S0 -∗
      ∀ (f : Regs) (S T : List Addr) (a d : Addr),
      ⌜Cfg f ∧ f .RIP = 0x40503b#64 ∧ (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[15]! = g15 ∧
        (f .GPR)[0]! = BitVec.ofNat 64 (T.length + 1) ∧ (f .GPR)[7]! = d ∧ (∀ p ∈ S0, p ∈ S) ∧
        (∀ p ∈ T ++ [a], get? M p = some .arr ∨ get? M p = some .obj)⌝ -∗
      slots (sp - 208) 20 -∗ word8 (sp - 48) -∗ allocW -∗ (HG.γh ↪●MAP M) -∗
      ([∗map] p ↦ k ∈ M, mEnt M (mhdr L S) S (T ++ [a]) none p k) -∗ mstkD d (T ++ [a]) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ K %f %S %T %a %d %⟨hcfg, hrip, h4, h15, h0, h7, hS, hT⟩ Hs Hw HA Hauth Hm Hstk
  unfold mstkD
  icases Hstk with ⟨%cap, %rest, %hc, Hcap, Hn, Hsk, Hb⟩
  unfold mblock
  icases Hb with ⟨%hdm, Hdh, Hdp, Hdb⟩
  have hTl : T.length + 1 < 2 ^ 61 := by
    have := hdm.2.2.1; have := hc.1; simp at this; omega
  have he := arr_elem (dq := .own 1) (p := rwPerm) (T ++ [a]) rest T.length d (by simp)
  simp only [List.getElem_concat_length] at he
  ihave ⟨He, Hbc⟩ := he $$ Hdb
  generalize hG : f .GPR = G0 at *
  have e0 : G0[0]! - 1#64 = BitVec.ofNat 64 T.length := by
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  xstep Hc
  rw [ptsN_eq_bytes 8 _ a]
  xstep Hc with He (v := a)
  all_goals try rw [e0, h7, gcx_shl3]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
  ihave Hdb := Hbc $$ He
  rw [ptsN_eq_bytes 8 gcNA _]
  xstep Hc with Hn writes (bytesOf 8 (BitVec.ofNat 64 T.length))
  all_goals try (simp only [gcx_gcNA, e0] at hdat hfit huser ⊢)
  · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp)
  · exact writes_store _
  · exact hdat.store (n := 8) (by simp) (by decide) _
  ihave Hstk := gcx_mstk_pop hc hdm $$ Hcap [Hn] Hsk Hdh Hdp Hdb
  · rw [ptsN_eq_bytes]; iexact Hn
  have hT' : ∀ p ∈ T, get? M p = some .arr ∨ get? M p = some .obj := fun p h => hT p (by simp [h])
  have g0 : (f .GPR)[0]! = BitVec.ofNat 64 T.length := by gcfact
  have g5 : (f .GPR)[5]! = a := by gcfact
  have g7 : (f .GPR)[7]! = d := by gcfact
  have g4 : (f .GPR)[4]! = sp - 40 := by gcfact
  have g15 : (f .GPR)[15]! = g15 := by gcfact
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rcases hT a (by simp) with ha | ha
  · ihave ⟨Hty, Htc⟩ := gcx_mEnt_ty ha $$ Hm
    rw [ptsN_eq_bytes 4 a 1]
    xstep Hc with Hty (v := 1)
    all_goals try rw [g5, BitVec.add_zero]
    · simpa using (huser 0 (by simp [bytesOf])).canonical
    · exact hdat.load4 hfit
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
    ihave Hm := Htc $$ Hty
    xstep Hc
    rw [if_pos (by decide)] at hrip
    ihave ⟨⟨%vs, Hr, #Hvs⟩, Hm⟩ := gcx_drain_open ha $$ Hm
    unfold arrRaw
    icases Hr with ⟨%acap, %ad, %arest, %hac, Hlen, Hacap, Hapad, Had, Hab⟩
    rw [ptsN_eq_bytes 4 (a + 4#64) (BitVec.ofNat 32 vs.length)]
    xstep Hc with Hlen (v := BitVec.ofNat 32 vs.length)
    all_goals try rw [g5]
    · simpa using (huser 0 (by simp [bytesOf])).canonical
    · exact hdat.load4 hfit
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
    have g2 : gpr32 f 2 = BitVec.ofNat 32 vs.length := by
      rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
    xstep Hc
    xstep Hc
    by_cases hv : vs = []
    · subst hv
      rw [g2, if_pos (by decide)] at hrip
      ihave Hm := gcx_drain_close ha (vs := []) (by simp) $$ Hm [Hlen Hacap Hapad Had Hab] Hvs
      · unfold arrRaw; iexists acap, ad, arest; rw [ptsN_eq_bytes 4 (a + 4#64)]; iframe
        ipureintro; exact hac
      iapply K $$ %f %S %T %d %⟨hcfg, hrip, ?_⟩ Hs Hw HA Hauth Hm Hstk
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      exact ⟨g4, g15, g0, g7, hS, hT'⟩
    · have hl : vs.length ≠ 0 := by simpa using hv
      have hne : (BitVec.ofNat 32 vs.length == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [g2, hne] at hrip
      simp only [if_neg (by decide : ¬ BitVec.ofBool false = 1#1)] at hrip
      xstep Hc
      xstep Hc
      iapply gc_ascan_loop hok (vs.length - 1) 0 (by omega) $$ Hc HC HΦ Hvs %f %S %T
        %⟨hcfg, hrip, ?_⟩ [Hlen Hacap Hapad Had Hab] Hs Hw HA [Hauth Hm Hstk]
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact ⟨g4, g15, g5, trivial⟩
      · unfold arrRaw; iexists acap, ad, arest; rw [ptsN_eq_bytes 4 (a + 4#64)]; iframe
        ipureintro; exact hac
      · unfold markSt; iframe Hauth Hm; isplitr
        · ipureintro; exact hT'
        · iapply mstk_d.2; iexists d; iexact Hstk
      iintro %f' %S' %T' %⟨hc', hr', h4', h15', hS', hm⟩ Hr Hs Hw HA HM
      unfold markSt
      icases HM with ⟨Hauth, Hm, %hT'', Hstk⟩
      ihave Hm := gcx_drain_close ha (vs := vs) (fun v hv => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv; exact hm j hj (Nat.zero_le _)) $$ Hm Hr Hvs
      clear hgpr hrip hcfg
      xstep Hc
      iapply gc_drain_entry $$ Hc K %f' %S' %T' %⟨hcfg, hrip, ?_⟩ Hs Hw HA [Hauth Hm Hstk]
      · rw [hgpr]; exact ⟨h4', h15', fun p h => hS' p (hS p h)⟩
      · unfold markSt; iframe Hauth Hm Hstk; ipureintro; exact hT''
  · ihave ⟨Hty, Htc⟩ := gcx_mEnt_tyO ha $$ Hm
    rw [ptsN_eq_bytes 4 a 4]
    xstep Hc with Hty (v := 4)
    all_goals try rw [g5, BitVec.add_zero]
    · simpa using (huser 0 (by simp [bytesOf])).canonical
    · exact hdat.load4 hfit
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
    ihave Hm := Htc $$ Hty
    xstep Hc
    rw [if_neg (by decide)] at hrip
    ihave ⟨⟨%sh, %ns, %vs, Hr, #Hsh, #Hvs⟩, Hm⟩ := gcx_drain_openO ha $$ Hm
    unfold objRaw
    icases Hr with ⟨%acap, %ad, %arest, %hac, Hcap', Hshp, Had, Hab⟩
    ihave #Hnp := shapeAt_nprops (n := vs.length) hac.1.symm $$ Hsh
    rw [ptsN_eq_bytes 8 (a + 8#64) sh]
    xstep Hc with Hshp (v := sh)
    all_goals try rw [g5]
    · simpa using (huser 0 (by simp [bytesOf])).canonical
    · rw [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit
    · simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf])
    xstep Hc
    rw [ptsN_eq_bytes 4 (sh + 12#64) (BitVec.ofNat 32 vs.length)]
    xstep Hc with Hnp (v := BitVec.ofNat 32 vs.length)
    all_goals try rw [hgpr]
    all_goals try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · simpa using (huser 0 (by simp [bytesOf])).canonical
    · exact hdat.load4 hfit
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
    have g2 : gpr32 f 1 = BitVec.ofNat 32 vs.length := by
      rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
    xstep Hc
    xstep Hc
    by_cases hv : vs = []
    · subst hv
      rw [g2, if_pos (by decide)] at hrip
      ihave Hm := gcx_drain_closeO ha (vs := []) (by simp) $$ Hm [Hcap' Hshp Had Hab] Hsh Hvs
      · unfold objRaw; iexists acap, ad, arest; rw [ptsN_eq_bytes 8 (a + 8#64)]; iframe
        ipureintro; exact hac
      iapply K $$ %f %S %T %d %⟨hcfg, hrip, ?_⟩ Hs Hw HA Hauth Hm Hstk
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      exact ⟨g4, g15, g0, g7, hS, hT'⟩
    · have hne : (BitVec.ofNat 32 vs.length == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this
        have : vs.length ≠ 0 := by simpa using hv
        omega
      rw [g2, hne] at hrip
      simp only [if_neg (by decide : ¬ BitVec.ofBool false = 1#1)] at hrip
      have hl : vs.length ≠ 0 := by simpa using hv
      xstep Hc
      ihave #Hnp' := shapeAt_nprops (n := vs.length) hac.1.symm $$ Hsh
      iapply gc_oscan_loop hok (vs.length - 1) 0 (by omega) $$ Hc HC HΦ Hvs Hnp' %f %S %T
        %⟨hcfg, hrip, ?_⟩ [Hcap' Hshp Had Hab] Hs Hw HA [Hauth Hm Hstk]
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact ⟨g4, g15, g5, trivial⟩
      · unfold objRaw; iexists acap, ad, arest; rw [ptsN_eq_bytes 8 (a + 8#64)]; iframe
        ipureintro; exact hac
      · unfold markSt; iframe Hauth Hm; isplitr
        · ipureintro; exact hT'
        · iapply mstk_d.2; iexists d; iexact Hstk
      iintro %f' %S' %T' %⟨hc', hr', h4', h15', hS', hm⟩ Hr Hs Hw HA HM
      unfold markSt
      icases HM with ⟨Hauth, Hm, %hT'', Hstk⟩
      ihave Hm := gcx_drain_closeO ha (vs := vs) (fun v hv => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv; exact hm j hj (Nat.zero_le _)) $$ Hm Hr Hsh Hvs
      clear hgpr hrip hcfg
      xstep Hc
      iapply gc_drain_entry $$ Hc K %f' %S' %T' %⟨hcfg, hrip, ?_⟩ Hs Hw HA [Hauth Hm Hstk]
      · rw [hgpr]; exact ⟨h4', h15', fun p h => hS' p (hS p h)⟩
      · unfold markSt; iframe Hauth Hm Hstk; ipureintro; exact hT''


set_option maxHeartbeats 4000000 in
/-- The drain loop's head `0x405036`: pop and scan until the mark stack is empty. -/
theorem gc_drain_head {S0 : List Addr} (hok : GcOk M L FS) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      drK E Φ sp g15 M L S0 -∗ drH E Φ sp g15 M L S0 := by
  iintro #Hc #HC #HΦ
  iloeb as IH
  iintro K %f %S %T %d %⟨hcfg, hrip, h4, h15, h0, h7, hS, hT⟩ Hs Hw HA Hauth Hm Hstk
  ihave ⟨%hTl, Hstk⟩ := gcx_mstkD_len $$ Hstk
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  rw [h0] at hrip
  rcases List.eq_nil_or_concat T with rfl | ⟨T', a, hT'⟩
  · rw [if_pos (by decide)] at hrip
    iapply K $$ %f %S %d %⟨hcfg, hrip, by rw [hgpr]; exact h4, by rw [hgpr]; exact h15,
      by rw [hgpr]; exact h7, hS⟩ Hs Hw HA Hauth Hm Hstk
  · rw [List.concat_eq_append] at hT'; subst hT'
    have hne : (BitVec.ofNat 64 (T' ++ [a]).length == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this hTl; omega
    rw [hne] at hrip
    simp only [if_neg (by decide : ¬ BitVec.ofBool false = 1#1)] at hrip
    iapply gc_drain_body (sp := sp) (g15 := g15) hok $$ Hc HC HΦ [IH K] %f %S %T' %a %d
      %⟨hcfg, hrip, by rw [hgpr]; exact h4, by rw [hgpr]; exact h15, by rw [hgpr, h0]; try simp,
        by rw [hgpr]; exact h7, hS, hT⟩ Hs Hw HA Hauth Hm Hstk
    iapply IH $$ K

/-- The drain loop, from its entry `0x405028` to its exit `0x4050a8`. -/
theorem gc_drain {S0 : List Addr} (hok : GcOk M L FS) :
    ⊢ codeAt 0x404f60#64 gcCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      drK E Φ sp g15 M L S0 -∗ drE E Φ sp g15 M L S0 := by
  iintro #Hc #HC #HΦ K
  iapply gc_drain_entry $$ Hc
  iapply gc_drain_head hok $$ Hc HC HΦ K

end

end SafeJIT.X86.Sep
