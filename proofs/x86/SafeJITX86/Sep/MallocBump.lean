import SafeJITX86.Sep.MallocReuse

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem curAddr_x86 : (curAddr : Addr) = 0x43cb00#64 := rfl
theorem endAddr_x86 : (endAddr : Addr) = 0x43caf8#64 := rfl

variable [G : EngineGS]

variable [SafeJIT.Holds SafeJIT.X86.Sep.mmap_spec.Stmt]

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 4000000 in
/-- Carving a block off the zeros at `c` (`0x40f939`): bump `cur` to `c + cap + 16` and
return `c + 16`. -/
theorem m_carve (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} {n : Nat}
    {c : Addr} {L : Nat} (w : BitVec (8 * 8)) (hn : n ≤ 2 ^ 40) (hcfg : Cfg f)
    (hrip : f .RIP = 0x40f939#64) (hfr : MFr Gr sp (f .GPR)) (h2 : (f .GPR)[2]! = c)
    (h7 : (f .GPR)[7]! = c) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (mcap n + 16))
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 n)
    (hc : c.toNat % 16 = 0) (hL : mcap n + 16 ≤ L) (hcL : c.toNat + L < 2 ^ 64) :
    ⊢ codeAt 0x40f7f0#64 mallocCode -∗ ptsN curAddr (.own 1) rwPerm 8 w -∗
      bytesAt c rwPerm (List.replicate L 0) -∗
      slots (sp - 32) 2 -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜MRet Gr sp ra f' (c + 16)⌝ -∗ mblock (c + 16) n (List.replicate n 0) -∗
        ptsN curAddr (.own 1) rwPerm 8 (c + BitVec.ofNat 64 (mcap n + 16)) -∗
        bytesAt (c + BitVec.ofNat 64 (mcap n + 16)) rwPerm
          (List.replicate (L - (mcap n + 16)) 0) -∗
        slots (sp - 32) 4 -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨-, hnc, hcap, hc16⟩ := mclass_spec hn
  have hfr' := hfr
  obtain ⟨h4, hcs⟩ := hfr
  generalize hG : f .GPR = G at *
  iintro #Hc Hcur Hb Hs Hb3 Hb5 Hr K
  ihave ⟨Hh, H8, Hb, -, Hrest⟩ := carve c (mcap n) (mcap n) L (le_refl _) hL $$ Hb
  rw [ptsN_eq_bytes 8 curAddr w]
  xstep Hc
  rw [h5, h2, BitVec.add_comm] at hgpr
  xstep Hc with Hcur writes (bytesOf 8 (c + BitVec.ofNat 64 (mcap n + 16)))
  all_goals try (simp only [curAddr_x86] at hdat hfit ⊢; mside)
  xstep Hc
  ihave Hcur := ptsN_of_bytes $$ Hcur
  have hfr2 : MFr Gr sp (f .GPR) := by
    rw [hgpr]; exact MFr_set _ (MFr_set _ hfr' (by decide)) (by decide)
  iapply (m_exit hpr' hcfg hrip hfr2 0) $$ Hc [Hh] Hs Hb3 Hb5 Hr
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]; iexact Hh
  iintro %f' %hret Hh Hs Hr
  have e2 : (f .GPR)[2]! = c + 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h2]
    rfl
  have e7 : (f .GPR)[7]! = c + 16 - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]; bv_omega
  have e3 : (f .GPR)[3]! = BitVec.ofNat 64 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  rw [e2] at hret
  rw [e7, e3]
  iapply K $$ %f' %hret [Hh H8 Hb] Hcur Hrest Hs Hr
  iapply (mblock_mk (c + 16) n _ rfl ⟨by bv_omega, by bv_omega, hn, by bv_omega⟩)
  rw [show c + 16 - 8 = c + 8 by bv_omega]
  iframe Hh H8
  iapply zeros_mblock (c + 16) n hn $$ Hb

theorem allocInv_mk {c e a : Addr} {L : Nat} (ha : a = c) (hL : L = e.toNat - c.toNat)
    (hle : c.toNat ≤ e.toNat) (hal : c.toNat % 16 = 0) :
    ⊢ ptsN curAddr (.own 1) rwPerm 8 c -∗ ptsN endAddr (.own 1) rwPerm 8 e -∗
      bytesAt a rwPerm (List.replicate L 0) -∗ binsFrom 0 95 -∗ allocInv := by
  iintro Hc He Hb HB
  unfold allocInv
  iframe HB
  iapply (arenaInv_intro ha hL hle hal)
  iframe Hc He Hb

theorem slots2_close {a : Addr} {w : BitVec 64} :
    ⊢ bytesQ a (.own 1) rwPerm (qword w) -∗ slots (a + 8) 1 -∗ slots a 2 := by
  iintro H0 H1
  rw [← bytesOf_qword]
  ihave H0 := ptsN_of_bytes $$ H0
  ihave H0 := slots_of_ptsN $$ H0
  iapply (slots_cat 1 1 (by simp)) $$ H0 H1

set_option maxHeartbeats 8000000 in
/-- Mapping a new 64 MiB chunk (`0x40f958`) and carving the block off it. -/
theorem m_chunk (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} {n : Nat} {os : OS}
    {c e : Addr} (hn : n ≤ 2 ^ 40) (hcfg : Cfg f) (hrip : f .RIP = 0x40f958#64)
    (hfr : MFr Gr sp (f .GPR))
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (mcap n + 16)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 n)
    (hsm : mcap n + 16 ≤ 67108864) (hce : c.toNat ≤ e.toNat ∧ c.toNat % 16 = 0) :
    ⊢ codeAt 0x40f7f0#64 mallocCode -∗ codeAt 0x411080#64 mmapCode -∗
      ptsN curAddr (.own 1) rwPerm 8 c -∗ ptsN endAddr (.own 1) rwPerm 8 e -∗
      bytesAt c rwPerm (List.replicate (e.toNat - c.toNat) 0) -∗
      binsFrom 0 95 -∗ osIs os -∗ errno -∗
      slots (sp - 32) 2 -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗ bytesQ sp dq' pm' (qword ra) -∗
      mallocK E Φ sp ra n os dq' pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨-, hnc, hcap, hc16⟩ := mclass_spec hn
  have hfr' := hfr
  obtain ⟨h4, hcs⟩ := hfr
  generalize hG : f .GPR = G at *
  iintro #Hc #Hm Hcur Hend Har HB Hos He Hs Hb3 Hb5 Hr K
  iterate 6 xstep Hc
  ihave Hs := slots_succ.1 $$ Hs
  icases Hs with ⟨⟨%w0, H0⟩, Hs1⟩
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  have hsp : G[4]! - 8 = sp - 32 := by rw [h4]; bv_omega
  obtain ⟨ra', hra'⟩ : ∃ v : BitVec 64, v = 0x40f977#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra')
  all_goals try (rw [hsp])
  all_goals try (subst hra'; mside)
  rw [bytesOf_qword]
  have hsp' : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), hsp]
  iapply (mmap_spec (dq' := DFrac.own 1) (pm' := rwPerm) hcfg hrip hsp'
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide)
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
  have h51 : (f1 .GPR)[5]! = BitVec.ofNat 64 (mcap n + 16) := by
    rw [hk1 5 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
  have h31 : (f1 .GPR)[3]! = BitVec.ofNat 64 n := by
    rw [hk1 3 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have hpm : Perm.ofProt (BitVec.signExtend 64 (BitVec.setWidth 32 (f .GPR)[2]!)) = rwPerm := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hl6 : (f .GPR)[6]!.toNat = 67108864 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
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
      $$ Hc Hs Hb3 Hb5 Hr [Hcur Hend Har HB] Hos He K
    iapply (allocInv_mk rfl rfl hce.1 hce.2) $$ Hcur Hend Har HB
  have hL' : L = 67108864 := by rw [hL]; rfl
  subst hL'
  have hvt := hok.2
  have hva : v.toNat % 4096 = 0 := by
    have := hok.1; simpa [SafeJIT.Proc.Sys.pageAligned, SafeJIT.Proc.pageSize] using this
  simp only [Sys.userTop, Proc.pageSize] at hvt
  have hb1 : (v - 18446744073709551615#64 == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; bv_omega
  rw [if_neg (by rw [h01, hb1]; decide)] at hrip
  xstep Hc; xstep Hc; xstep Hc
  by_cases hv0 : v = 0
  · subst hv0
    rw [if_pos (by rw [h01]; decide)] at hrip
    iclear Hmm
    iapply (m_fail hpr' hcfg hrip (by
        rw [hgpr]; exact MFr_set _ (MFr_set _ hfr1 (by decide)) (by decide)))
      $$ Hc Hs Hb3 Hb5 Hr [Hcur Hend Har HB] Hos He K
    iapply (allocInv_mk rfl rfl hce.1 hce.2) $$ Hcur Hend Har HB
  have hb0 : (v == 0) = false := by simpa using hv0
  rw [if_neg (by rw [h01, hb0]; decide)] at hrip
  xstep Hc
  rw [ptsN_eq_bytes 8 endAddr e]
  obtain ⟨ve, hve⟩ : ∃ x : BitVec 64, x = v + 0x4000000#64 := ⟨_, rfl⟩
  xstep Hc with Hend writes (bytesOf 8 ve)
  all_goals try (simp only [h01, endAddr_x86] at hdat hfit ⊢; subst hve; mside)
  xstep Hc
  iclear Har
  iapply (m_carve hpr' c hn hcfg hrip
    (by rw [hgpr]; exact MFr_set _ (MFr_set _ (MFr_set _ hfr1 (by decide)) (by decide)) (by decide))
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h01])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h01])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h51])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h31])
    (by omega) hsm (by omega)) $$ Hc Hcur Hmm Hs Hb3 Hb5 Hr
  iintro %f' %hret Hb Hcur Har Hs Hr
  ihave Hend := ptsN_of_bytes $$ Hend
  iapply K $$ %f' %(v + 16) %hret [Hb] [Hcur Hend Har HB] Hs Hos He Hr
  · iright; iexact Hb
  · iapply (allocInv_mk (c := v + BitVec.ofNat 64 (mcap n + 16)) (e := ve)
      (L := 67108864 - (mcap n + 16)) rfl
      (by subst hve; bv_omega) (by subst hve; bv_omega) (by bv_omega)) $$ Hcur Hend Har HB

set_option maxHeartbeats 8000000 in
/-- A fresh block of at most a chunk (`0x40f920`): carve it off the arena, after mapping
a new chunk if it doesn't fit. -/
theorem m_bump (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} {n : Nat} {os : OS}
    (hn : n ≤ 2 ^ 40) (hcfg : Cfg f) (hrip : f .RIP = 0x40f920#64) (hfr : MFr Gr sp (f .GPR))
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (mcap n + 16)) (h3 : (f .GPR)[3]! = BitVec.ofNat 64 n)
    (hsm : mcap n + 16 ≤ 67108864) :
    ⊢ codeAt 0x40f7f0#64 mallocCode -∗ codeAt 0x411080#64 mmapCode -∗ arenaInv -∗
      binsFrom 0 95 -∗ osIs os -∗ errno -∗
      slots (sp - 32) 2 -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗ bytesQ sp dq' pm' (qword ra) -∗
      mallocK E Φ sp ra n os dq' pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨-, hnc, hcap, hc16⟩ := mclass_spec hn
  have hfr' := hfr
  obtain ⟨h4, hcs⟩ := hfr
  generalize hG : f .GPR = G at *
  iintro #Hc #Hm HA HB Hos He Hs Hb3 Hb5 Hr K
  ihave HA := arenaInv_open $$ HA
  icases HA with ⟨%c, %e, Hcur, Hend, %hce, Har⟩
  rw [ptsN_eq_bytes 8 curAddr c, ptsN_eq_bytes 8 endAddr e]
  xstep Hc with Hcur (v := c)
  all_goals try (simp only [curAddr_x86] at hdat hfit ⊢; mside)
  xstep Hc with Hend (v := e)
  all_goals try (simp only [endAddr_x86] at hdat hfit ⊢; mside)
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have hcf : ∀ G' : Vector (BitVec 64) 16, (G'.set! 7 c)[7]! = c := fun _ =>
    vector_set!_getElem!_self _ _ _ (by decide)
  by_cases hfit : mcap n + 16 ≤ e.toNat - c.toNat
  · have hu : (e - c).usubOverflow G[5]! = false := by
      rw [h5]; simp only [BitVec.usubOverflow, decide_eq_false_iff_not]; bv_omega
    rw [hu, if_neg (by decide)] at hrip
    ihave Hcur := ptsN_of_bytes $$ Hcur
    ihave Hend := ptsN_of_bytes $$ Hend
    iapply (m_carve hpr' c hn hcfg hrip
      (by rw [hgpr]; exact MFr_set _ (MFr_set _ (MFr_set _ hfr' (by decide)) (by decide)) (by decide))
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3])
      hce.2 hfit (by omega)) $$ Hc Hcur Har Hs Hb3 Hb5 Hr
    iintro %f' %hret Hb Hcur Har Hs Hr
    iapply K $$ %f' %(c + 16) %hret [Hb] [Hcur Hend Har HB] Hs Hos He Hr
    · iright; iexact Hb
    · iapply (allocInv_mk (c := c + BitVec.ofNat 64 (mcap n + 16)) (e := e)
        (L := e.toNat - c.toNat - (mcap n + 16)) rfl
        (by bv_omega) (by bv_omega) (by bv_omega)) $$ Hcur Hend Har HB
  have hu : (e - c).usubOverflow G[5]! = true := by
    rw [h5]; simp only [BitVec.usubOverflow, decide_eq_true_eq]; bv_omega
  rw [hu, if_pos (by decide)] at hrip
  ihave Hcur := ptsN_of_bytes $$ Hcur
  ihave Hend := ptsN_of_bytes $$ Hend
  iapply (m_chunk hpr' hn hcfg hrip
    (by rw [hgpr]; exact MFr_set _ (MFr_set _ (MFr_set _ hfr' (by decide)) (by decide)) (by decide))
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3])
    hsm hce) $$ Hc Hm Hcur Hend Har HB Hos He Hs Hb3 Hb5 Hr K
end
end SafeJIT.X86.Sep