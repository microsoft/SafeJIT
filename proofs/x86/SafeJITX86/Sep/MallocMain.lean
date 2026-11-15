import SafeJITX86.Sep.MallocBump
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 8000000 in
/-- Huge blocks (`0x40f8d9`): a dedicated page-rounded mmap. -/
theorem m_huge (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} {n : Nat} {os : OS}
    (hn : n ≤ 2 ^ 40) (hcfg : Cfg f) (hrip : f .RIP = 0x40f8d9#64)
    (hfr : MFr Gr sp (f .GPR)) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 (mcap n))
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (mcap n + 16)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 n) :
    ⊢ codeAt 0x40f7f0#64 mallocCode -∗ codeAt 0x411080#64 mmapCode -∗ allocInv -∗
      osIs os -∗ errno -∗
      slots (sp - 32) 2 -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗ bytesQ sp dq' pm' (qword ra) -∗
      mallocK E Φ sp ra n os dq' pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨-, hnc, hcap, hc16⟩ := mclass_spec hn
  have hfr' := hfr
  obtain ⟨h4, hcs⟩ := hfr
  generalize hG : f .GPR = G at *
  iintro #Hc #Hm HA Hos He Hs Hb3 Hb5 Hr K
  iterate 7 xstep Hc
  have ha1 : ∀ r : BitVec 64, r ≤ 1099511627776#64 → 0#64 < (r + 4111#64 &&& 18446744073709547520#64) ∧
      r + 16#64 ≤ (r + 4111#64 &&& 18446744073709547520#64) ∧
      (r + 4111#64 &&& 18446744073709547520#64) ≤ r + 4111#64 ∧
      (r + 4111#64 &&& 18446744073709547520#64) % 4096#64 = 0 := by intro r; bv_decide
  obtain ⟨ha0, ha16, haub, ha4⟩ := ha1 (BitVec.ofNat 64 (mcap n)) (by bv_omega)
  rw [h6] at hgpr
  generalize BitVec.ofNat 64 (mcap n) + 4111#64 &&& 18446744073709547520#64 = a1 at *
  have ha1' : a1.toNat % 4096 = 0 := by have h := congrArg BitVec.toNat ha4; simpa using h
  ihave Hs := slots_succ.1 $$ Hs
  icases Hs with ⟨⟨%w0, H0⟩, Hs1⟩
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  have hsp : G[4]! - 8 = sp - 32 := by rw [h4]; bv_omega
  obtain ⟨ra', hra'⟩ : ∃ v : BitVec 64, v = 0x40f901#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra')
  all_goals try (rw [hsp])
  all_goals try (subst hra'; mside)
  rw [bytesOf_qword]
  have hsp' : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), hsp]
  iapply (mmap_spec (dq' := DFrac.own 1) (pm' := rwPerm) hcfg hrip hsp'
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    rfl) $$ Hm Hos He H0
  iintro %f1 %v %L %⟨hcfg1, hrip1, h01, h41, hk1, hv⟩ Hmm Hos He H0
  subst hra'
  have hfr1 : MFr Gr sp (f1 .GPR) := by
    refine ⟨by rw [h41]; bv_omega, fun i hi => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
    · rw [hk1 _ (by decide), hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne]; exact hcs _ (by simp)
  have h31 : (f1 .GPR)[3]! = BitVec.ofNat 64 n := by
    rw [hk1 3 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have hpm : Perm.ofProt (BitVec.signExtend 64 (BitVec.setWidth 32 (f .GPR)[2]!)) = rwPerm := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hl6 : (f .GPR)[6]!.toNat = a1.toNat := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  rw [hpm] at *
  rw [hl6] at hv
  clear hk1 hsp' hgpr hpm hl6
  generalize hG1 : f1 .GPR = G1 at *
  ihave Hs := slots2_close $$ H0 Hs1
  xstep Hc; xstep Hc; xstep Hc
  rcases hv with ⟨rfl, rfl⟩ | ⟨hok, hL⟩
  · rw [if_pos (by rw [h01]; decide)] at hrip
    iclear Hmm
    iapply (m_fail hpr' hcfg hrip (by rw [hgpr]; exact MFr_set _ hfr1 (by decide)))
      $$ Hc Hs Hb3 Hb5 Hr HA Hos He K
  rw [pageUp_of_aligned (by simpa [Proc.pageSize] using ha1')] at hL
  subst hL
  have hvt := hok.2
  have hva : v.toNat % 4096 = 0 := by
    have := hok.1; simpa [SafeJIT.Proc.Sys.pageAligned, SafeJIT.Proc.pageSize] using this
  simp only [Sys.userTop, Proc.pageSize] at hvt
  have hcL : mcap n + 16 ≤ a1.toNat := by bv_omega
  have hb1 : (v - 18446744073709551615#64 == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; bv_omega
  rw [if_neg (by rw [h01, hb1]; decide)] at hrip
  xstep Hc; xstep Hc; xstep Hc
  by_cases hv0 : v = 0
  · subst hv0
    rw [if_neg (by rw [h01]; decide)] at hrip
    iclear Hmm
    iapply (m_fail hpr' hcfg hrip (by
        rw [hgpr]; exact MFr_set _ (MFr_set _ hfr1 (by decide)) (by decide)))
      $$ Hc Hs Hb3 Hb5 Hr HA Hos He K
  have hb0 : (v == 0) = false := by simpa using hv0
  rw [if_pos (by rw [h01, hb0]; decide)] at hrip
  xstep Hc
  ihave ⟨Hh, H8, Hb, -, -⟩ := carve v (mcap n) (mcap n) a1.toNat (le_refl _) hcL $$ Hmm
  have hfr2 : MFr Gr sp (f1 .GPR) := by
    rw [hgpr]; exact MFr_set _ (MFr_set _ hfr1 (by decide)) (by decide)
  have e7 : (f1 .GPR)[7]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h01]
  iapply (m_exit hpr' hcfg hrip hfr2 0) $$ Hc [Hh] Hs Hb3 Hb5 Hr
  · rw [e7]; iexact Hh
  iintro %f' %hret Hh Hs Hr
  have e2 : (f1 .GPR)[2]! = v + 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h01]; rfl
  have e3 : (f1 .GPR)[3]! = BitVec.ofNat 64 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h31]
  rw [e2] at hret
  rw [e7, e3]
  iapply K $$ %f' %(v + 16) %hret [Hh H8 Hb] HA Hs Hos He Hr
  iright
  iapply (mblock_mk (v + 16) n _ rfl ⟨by bv_omega, by bv_omega, hn, by bv_omega⟩)
  rw [show v + 16 - 8 = v + 8 by bv_omega, show v + 16 - 16 = v by bv_omega]
  iframe Hh H8
  iapply zeros_mblock (v + 16) n hn $$ Hb
end

omit G in
theorem big_shift_all_x86 : ∀ i, i < 30 →
    (2048#64 <<< (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 (i + 65) + 18446744073709551551#64))) &&& 63#8) : BitVec 64) =
      BitVec.ofNat 64 (ccap (i + 65)) := by
  decide

omit G in
/-- The capacity of a big class, as `malloc` computes it: `0x800 << (k - 65)`. -/
theorem big_shift_x86 {k : Nat} (h1 : 64 < k) (h2 : k ≤ 94) :
    (2048#64 <<< (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 k + 18446744073709551551#64))) &&& 63#8) : BitVec 64) =
      BitVec.ofNat 64 (ccap k) := by
  have := big_shift_all_x86 (k - 65) (by omega)
  rwa [show k - 65 + 65 = k by omega] at this

set_option maxHeartbeats 8000000 in
/-- `malloc(n)` (`0x40f7f0`). -/
theorem malloc_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {ra : Addr} {dq' : DFrac}
    {pm' : Perm} (hcfg : Cfg f) (hrip : f .RIP = 0x40f7f0#64) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40f7f0#64 mallocCode -∗ codeAt 0x40f7a0#64 sizeClassCode -∗
      codeAt 0x411080#64 mmapCode -∗ allocInv -∗ osIs os -∗ errno -∗
      slots ((f .GPR)[4]! - 32) 4 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      mallocK E Φ (f .GPR)[4]! ra (f .GPR)[7]!.toNat os dq' pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp
  generalize hN : Gr[7]!.toNat = n
  have hdi : Gr[7]! = BitVec.ofNat 64 n := by rw [← hN]; simp
  have hn64 : n < 2 ^ 64 := by rw [← hN]; exact BitVec.isLt _
  iintro #Hc #Hz #Hm HA Hos He Hs Hr K
  xstep Hc; xstep Hc; xstep Hc
  by_cases hbig : 2 ^ 40 < n
  · have hu : (1099511627776#64).usubOverflow Gr[7]! = true := by
      rw [hdi]; simp only [BitVec.usubOverflow, decide_eq_true_eq]; bv_omega
    rw [hu, if_pos (by decide)] at hrip
    xstep Hc
    xstep Hc with Hr (v := ra)
    · simp (disch := decide) only [hsp]; exact hdat.load8 hfit
    · simp (disch := decide) only [hsp]
      simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    have hret : MRet Gr sp ra f 0 := by
      refine ⟨hcfg, hrip, ?_, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rfl
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]
      · intro i hi
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rw [hgpr]; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne]
    iapply K $$ %f %0 %hret [] HA Hs Hos He Hr
    ileft; ipureintro; rfl
  have hu : (1099511627776#64).usubOverflow Gr[7]! = false := by
    rw [hdi]; simp only [BitVec.usubOverflow, decide_eq_false_iff_not]; bv_omega
  rw [hu, if_neg (by decide)] at hrip
  have hn : n ≤ 2 ^ 40 := by omega
  obtain ⟨hk, hnc, hcap, hc16⟩ := mclass_spec hn
  ihave ⟨Hs, ⟨%w5, H5⟩, -⟩ := slots_pick (b := sp - 8) 3 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w3, H3⟩, -⟩ := slots_pick (b := sp - 16) 2 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w1, H1⟩, -⟩ := slots_pick (b := sp - 24) 1 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs0, ⟨%w0, H0⟩, -⟩ := slots_pick (b := sp - 32) 0 0 rfl (by bv_omega) rfl $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 8) w5, ptsN_eq_bytes 8 (sp - 16) w3, ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨b5, hb5⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H5 writes (bytesOf 8 b5)
  all_goals try (rw [hs8])
  all_goals try (subst hb5; mside)
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [hsp]; bv_omega
  have hf3 : (f .GPR)[3]! = b3 := by
    rw [hgpr, hb3]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e0 := hgpr
  generalize hG0 : f .GPR = G0 at *
  xstep Hc with H3 writes (bytesOf 8 G0[3]!)
  all_goals try (rw [hs16])
  all_goals try mside
  xstep Hc; xstep Hc
  have hs32 : G0[4]! - 8 - 8#64 - 8 = sp - 32 := by rw [hs16]; bv_omega
  obtain ⟨ra', hra'⟩ : ∃ v : BitVec 64, v = 0x40f811#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra')
  all_goals try (rw [hs32])
  all_goals try (subst hra'; mside)
  rw [bytesOf_qword ra']
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]! = BitVec.ofNat 64 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne, hdi]
  have hsc := size_class_spec (E := E) (Φ := Φ) (ra := ra') (dq' := .own 1) hcfg hrip
    (by rw [h7c]; simp; omega) (pm' := rwPerm) rfl
  rw [h4c, h7c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at hsc
  iapply hsc $$ Hz H0
  iintro %f2 %rdx %⟨hcfg2, hrip2, hg2⟩ H0
  subst hra'
  have hfr2 : MFr Gr sp (f2 .GPR) := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
    · simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hg2, hgpr, e0]
      rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have h32 : (f2 .GPR)[3]! = BitVec.ofNat 64 n := by
    rw [hg2, hgpr, e0]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hdi]
  have h02 : (f2 .GPR)[0]! = BitVec.ofNat 64 (mclass n) := by
    rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hb5' : Gr[5]! = b5 := hb5.symm
  have he3 : G0[3]! = Gr[3]! := by
    rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hg2 hgpr hs8 hs16 hs32 h4c h7c hsc
  generalize hG2 : f2 .GPR = G2 at *
  ihave H1 := slots_of_ptsN $$ H1
  ihave H1 := slots_mv (b := sp - 32 + 8) (by bv_omega) $$ H1
  ihave Hs := slots2_close $$ H0 H1
  rw [he3, ← hb5']
  ihave H5 := ptsN_of_bytes $$ H5
  ihave H3 := ptsN_of_bytes $$ H3
  iclear Hs0
  xstep Hc; xstep Hc
  unfold allocInv
  icases HA with ⟨HAr, HB⟩
  ihave ⟨Hbk, HBw⟩ := binsFrom_get 95 0 (mclass n) (by omega) (by omega) $$ HB
  unfold binAt
  icases Hbk with ⟨%h, %l, Hbin, Hfl⟩
  rw [ptsN_eq_bytes 8 _ h]
  have hba : G2[0]! <<< 3#2 + 4442112#64 = binsAddr + BitVec.ofNat 64 (8 * mclass n) := by
    rw [h02]; exact bins_slot hk
  by_cases hsm : mclass n ≤ 64
  · have hja : ∀ x : BitVec 64, x ≤ 64#64 → ¬(BitVec.ofBool (x.usubOverflow 64#64) = 0#1 ∧
        BitVec.ofBool (x - 64#64 == 0) = 0#1) := by intro x; bv_decide
    rw [if_neg (hja _ (by rw [h02]; bv_omega))] at hrip
    xstep Hc
    xstep Hc with Hbin (v := h)
    all_goals try rw [hba]
    all_goals try mside
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have hsh : G2[0]! <<< (4#8 &&& 63#8) = BitVec.ofNat 64 (mcap n) := by
      rw [h02, show ∀ x : BitVec 64, x <<< (4#8 &&& 63#8) = x <<< (4 : Nat) from fun _ => rfl,
        BitVec.shiftLeft_eq_mul_twoPow]
      simp only [mcap, ccap, if_pos hsm]
      change _ * 16#64 = _
      bv_omega
    have hfr3 : MFr Gr sp (f2 .GPR) := by
      rw [hgpr]
      exact MFr_set _ (MFr_set _ (MFr_set _ (MFr_set _ hfr2 (by decide)) (by decide)) (by decide))
        (by decide)
    have h53 : (f2 .GPR)[5]! = BitVec.ofNat 64 (mcap n + 16) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsh]; bv_omega
    have h33 : (f2 .GPR)[3]! = BitVec.ofNat 64 n := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h32]
    have h63 : (f2 .GPR)[6]! = BitVec.ofNat 64 (mcap n) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsh]
    have h03 : (f2 .GPR)[0]! = BitVec.ofNat 64 (mclass n) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h02]
    have h23 : (f2 .GPR)[2]! = h := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    ihave Hbin := ptsN_of_bytes $$ Hbin
    rcases l with _ | ⟨p, l⟩
    · simp only [freeL]
      icases Hfl with %hh
      subst hh
      rw [if_pos (by decide)] at hrip
      iapply (m_bump hpr' hn hcfg hrip hfr3 h53 h33 (by simp only [mcap, ccap, if_pos hsm]; omega))
        $$ Hc Hm HAr [HBw Hbin] Hos He Hs H3 H5 Hr K
      iapply HBw; iexists 0, []; iframe Hbin; simp only [freeL]; ipureintro; trivial
    simp only [freeL]
    icases Hfl with ⟨%⟨rfl, hp⟩, %nx, Hh, H8, Hz, Hfl⟩
    rw [if_neg (by have : (h == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; bv_omega
                   rw [this]; decide)] at hrip
    iapply (m_reuse hpr' hn hcfg hrip hfr3 h23 h03 h63 h33 hp) $$ Hc Hbin Hh H8 Hz Hs H3 H5 Hr
    iintro %f' %hret Hb Hbin Hs Hr
    iapply K $$ %f' %h %hret [Hb] [HAr HBw Hbin Hfl] Hs Hos He Hr
    · iright; iexact Hb
    unfold allocInv
    iframe HAr; iapply HBw; iexists nx, l; iframe Hbin; iexact Hfl
  have hja : ∀ x : BitVec 64, 64#64 < x → (BitVec.ofBool (x.usubOverflow 64#64) = 0#1 ∧
      BitVec.ofBool (x - 64#64 == 0) = 0#1) := by intro x; bv_decide
  rw [if_pos (hja _ (by rw [h02]; bv_omega))] at hrip
  xstep Hc with Hbin (v := h)
  all_goals try rw [hba]
  all_goals try mside
  iterate 5 xstep Hc
  have hsh : 2048#64 <<< (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
      (G2[0]! + 18446744073709551551#64))) &&& 63#8) = BitVec.ofNat 64 (mcap n) := by
    rw [h02]; exact big_shift_x86 (by omega) hk
  rw [hsh] at hgpr
  have hfr3 : MFr Gr sp (f2 .GPR) := by
    rw [hgpr]
    exact MFr_set _ (MFr_set _ (MFr_set _ hfr2 (by decide)) (by decide)) (by decide)
  have h33 : (f2 .GPR)[3]! = BitVec.ofNat 64 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h32]
  have h63 : (f2 .GPR)[6]! = BitVec.ofNat 64 (mcap n) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have h03 : (f2 .GPR)[0]! = BitVec.ofNat 64 (mclass n) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h02]
  have h23 : (f2 .GPR)[2]! = h := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  ihave Hbin := ptsN_of_bytes $$ Hbin
  rcases l with _ | ⟨p, l⟩
  rotate_left
  · simp only [freeL]
    icases Hfl with ⟨%⟨rfl, hp⟩, %nx, Hh, H8, Hz, Hfl⟩
    rw [if_pos (by have : (h == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; bv_omega
                   rw [this]; decide)] at hrip
    iapply (m_reuse hpr' hn hcfg hrip hfr3 h23 h03 h63 h33 hp) $$ Hc Hbin Hh H8 Hz Hs H3 H5 Hr
    iintro %f' %hret Hb Hbin Hs Hr
    iapply K $$ %f' %h %hret [Hb] [HAr HBw Hbin Hfl] Hs Hos He Hr
    · iright; iexact Hb
    unfold allocInv
    iframe HAr; iapply HBw; iexists nx, l; iframe Hbin; iexact Hfl
  simp only [freeL]
  icases Hfl with %hh
  subst hh
  rw [if_neg (by decide)] at hrip
  ihave HB := HBw $$ [Hbin]
  · iexists 0, []; iframe Hbin; simp only [freeL]; ipureintro; trivial
  clear h03 h23
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc; xstep Hc; xstep Hc
  have hfr4 : MFr Gr sp (f2 .GPR) := by rw [hgpr]; exact MFr_set _ hfr3 (by decide)
  have h54 : (f2 .GPR)[5]! = BitVec.ofNat 64 (mcap n + 16) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h63]; bv_omega
  have h34 : (f2 .GPR)[3]! = BitVec.ofNat 64 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h33]
  have h64 : (f2 .GPR)[6]! = BitVec.ofNat 64 (mcap n) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h63]
  by_cases hch : mcap n + 16 ≤ 67108864
  · have hbe : ∀ x : BitVec 64, x ≤ 67108848#64 →
        (BitVec.ofBool ((x + 16#64).usubOverflow 67108864#64) = 1#1 ∨
          BitVec.ofBool (x + 16#64 - 67108864#64 == 0) = 1#1) := by intro x; bv_decide
    rw [if_pos (hbe _ (by rw [h63]; bv_omega))] at hrip
    iapply (m_bump hpr' hn hcfg hrip hfr4 h54 h34 hch) $$ Hc Hm HAr HB Hos He Hs H3 H5 Hr K
  have hbe : ∀ x : BitVec 64, 67108848#64 < x → x ≤ 1099511627776#64 →
      ¬(BitVec.ofBool ((x + 16#64).usubOverflow 67108864#64) = 1#1 ∨
        BitVec.ofBool (x + 16#64 - 67108864#64 == 0) = 1#1) := by intro x; bv_decide
  rw [if_neg (hbe _ (by rw [h63]; bv_omega) (by rw [h63]; bv_omega))] at hrip
  iapply (m_huge hpr' hn hcfg hrip hfr4 h64 h54 h34) $$ Hc Hm [HAr HB] Hos He Hs H3 H5 Hr K
  unfold allocInv; iframe HAr; iexact HB
end SafeJIT.X86.Sep
