/-
`install_code`, `0x40bb86`–`0x40bbad` (and `0x40bc10`): copy the code into the mapping,
`mprotect` it read/execute, or `munmap` it on failure.
-/
import SafeJIT.X86.Jit.XG.InstallCodeS1

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds mprotect_spec.Stmt] [SafeJIT.Holds munmap_spec.Stmt]

macro "xics" : tactic => `(tactic| (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

set_option maxHeartbeats 8000000 in
theorem xic_s2 {E : CoPset} {Φ : Byte → IP} {g : Regs} {S j v b : Addr} {n : Nat} {bs : List Byte} {os : OS}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40bb86#64) (h4 : (g .GPR)[4]! = S) (h0 : (g .GPR)[0]! = v)
    (h3 : (g .GPR)[3]! = j) (h5 : (g .GPR)[5]! = BitVec.ofNat 64 (pageUp n)) (hmo : MmapOk v (pageUp n))
    (hn : n < 2 ^ 29) (hbl : bs.length = n) :
    ⊢ codeAt 0x40bb40#64 xicCode -∗ textCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      bytesAt b rwPerm bs -∗ bytesAt v rwPerm (List.replicate (pageUp n) 0) -∗ slots (S - 8) 1 -∗
      osIs os -∗ errno -∗
      ((∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40bc1b#64 ∧ (g' .GPR)[4]! = S ∧
          (g' .GPR)[14]! = (g .GPR)[14]! ∧ (g' .GPR)[15]! = (g .GPR)[15]!⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        bytesAt b rwPerm bs -∗ slots (S - 8) 1 -∗ osIs os -∗ errno -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) ∧
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40bbad#64 ∧ (g' .GPR)[4]! = S ∧
          (g' .GPR)[14]! = (g .GPR)[14]! ∧ (g' .GPR)[15]! = (g .GPR)[15]! ∧ (g' .GPR)[3]! = j ∧
          (g' .GPR)[5]! = BitVec.ofNat 64 (pageUp n) ∧ (g' .GPR)[12]! = v⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        bytesAt b rwPerm bs -∗ bytesAt v ⟨true, false, true⟩ (bs ++ List.replicate (pageUp n - n) 0) -∗
        slots (S - 8) 1 -∗ osIs os -∗ errno -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht Hl Hb0 Hbs Hv Hr Hos Her KK
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 n)]
  xstep Hc with Hl (v := BitVec.ofNat 32 n)
  all_goals try (rw [h3])
  all_goals try pside
  rw [← ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 n)]
  have r3 : (f .GPR)[3]! = j := by xicr; exact h3
  rw [ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hb0 (v := b)
  all_goals try (rw [r3])
  all_goals try (rw [h3])
  all_goals try mside
  rw [← ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc
  xstep Hc
  have e2 : (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := cs_sext_ofNat (by omega)
  rw [e2] at hgpr
  have r4 : (f .GPR)[4]! = S := by xicr; exact h4
  clear hzf hsf hpf hcf hof hzmm
  have hgprA := hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨⟨%w8, HW⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (S - 8) w8]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40bb99#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra1)
  all_goals try (rw [r4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  rw [xic_rep_split n]
  ihave ⟨Hv1, Hv2⟩ := (bytesQ_append _ _ v).1 $$ Hv
  have k4 : (f .GPR)[4]! = S - 8 := by xicr; rw [r4]
  have k6 : (f .GPR)[6]! = b := by xicr; rw [hgprA]; xics
  have k7 : (f .GPR)[7]! = v := by xicr; rw [hgprA]; xics; exact h0
  have M := memcpy_spec (E := E) (Φ := Φ) (bs := bs) (ds := List.replicate n 0) (ra := ra1) (dq := .own 1)
    (dq' := .own 1) (pm := rwPerm) (pd := rwPerm) (pm' := rwPerm) hcfg (by rw [hrip])
    (by xicr; rw [hgprA]; xics; rw [hbl]; simp; omega) (by simp [hbl]) rfl ⟨rfl, rfl⟩ rfl
  rw [k4, k6, k7] at M
  iapply M $$ Ht Hbs Hv1 HW
  iintro %f3 %⟨hc3, hr3, r1, r8, hg3⟩ Hbs Hv1 HW
  rw [k6, k7]
  have q : ∀ i, i ≠ 0 → i ≠ 8 → i ≠ 1 → i ≠ 4 → i ≠ 6 → i ≠ 2 → i ≠ 7 → i ≠ 12 → (f3 .GPR)[i]! = G0[i]! := by
    intro i a0 a8 a1 a4 a6 a2 a7 a12
    rw [hg3, vector_set!_getElem!_ne _ _ _ _ (Ne.symm a4), vector_set!_getElem!_ne _ _ _ _ (Ne.symm a1),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm a8), vector_set!_getElem!_ne _ _ _ _ (Ne.symm a0), hgpr,
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm a4), hgprA]
    simp (disch := omega) only [vector_set!_getElem!_ne]
  have q4 : (f3 .GPR)[4]! = S := by rw [hg3]; xics; bv_omega
  have q3 := q 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q5 := q 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q14 := q 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q15 := q 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q12 : (f3 .GPR)[12]! = v := by
    rw [hg3]; xics; rw [hgpr]; xics; rw [hgprA]; xics; exact h0
  rw [h3] at q3; rw [h5] at q5
  rw [hra1] at hr3
  clear q hg3 hgpr hgprA hcfg hrip k4 k6 k7 hra1 M
  xstep Hc
  xstep Hc
  xstep Hc
  have r4 : (f .GPR)[4]! = S := by xicr; exact q4
  clear hzf hsf hpf hcf hof hzmm
  have hgprA := hgpr
  generalize hG4 : f .GPR = G4 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40bba9#64 := ⟨_, rfl⟩
  rw [← bytesOf_qword]
  xstep Hc with HW writes (bytesOf 8 ra2)
  all_goals try (rw [r4])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have e : (List.replicate n (0 : Byte)).length = bs.length := by simp [hbl]
  rw [e]
  ihave Hv := (bytesQ_append _ _ v).2 $$ [Hv1 Hv2]
  · iframe
  have k4 : (f .GPR)[4]! = S - 8 := by xicr; rw [r4]
  have k2 : (f .GPR)[2]! = 5#64 := by xicr; rw [hgprA]; xics
  have k7 : (f .GPR)[7]! = v := by xicr; rw [hgprA]; xics; exact q12
  have hpg := xic_pageUp_mod n
  have M := mprotect_spec (E := E) (Φ := Φ) (os := os) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    (p := rwPerm) (bs := bs ++ List.replicate (pageUp n - n) 0) hcfg (by rw [hrip])
    (by xicr; rw [hgprA]; xics; rw [q12]; exact hmo.1)
    (by xicr; rw [hgprA]; xics; rw [q5]; simp [hbl]; have := xic_pageUp_lt n hn; have := xic_pageUp_ge n; omega)
    (by simp [hbl]; have := xic_pageUp_ge n; rw [show n + (pageUp n - n) = pageUp n by omega]; exact hpg) rfl
  rw [k4, k7] at M
  iapply M $$ Ht Hos Her Hv HW
  rw [k2, xic_ofProt5]
  iintro %f5 %⟨hc5, hr5, h45, hk5⟩ ⟨%p', %hp, Hv, Hos, Her⟩ HW
  have u : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = (f3 .GPR)[i]! := by
    intro i hi; rw [hk5 i hi, hgpr, hgprA]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xics
  have u4 : (f5 .GPR)[4]! = S := by rw [h45]; bv_omega
  have u3 := (u 3 (by decide)).trans q3
  have u5 := (u 5 (by decide)).trans q5
  have u12 := (u 12 (by decide)).trans q12
  have u14 := (u 14 (by decide)).trans q14
  have u15 := (u 15 (by decide)).trans q15
  rw [hra2] at hr5
  clear u hk5 h45 q3 q5 q12 q14 q15 q4 hgpr hgprA hcfg hrip k4 k2 k7 M hra2 hc3 hr3
  xstep Hc
  xstep Hc
  rcases hp with ⟨he, rfl⟩ | ⟨he, rfl⟩
  · rw [if_pos (by simp only [gpr32]; rw [he]; decide)] at hrip
    clear hzf hsf hpf hcf hof hzmm
    xstep Hc
    xstep Hc
    have r4 : (f .GPR)[4]! = S := by rw [hgpr]; xics; exact u4
    have hgprA := hgpr
    clear hzf hsf hpf hcf hof hzmm
    generalize hG6 : f .GPR = G6 at *
    obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40bc1b#64 := ⟨_, rfl⟩
    rw [← bytesOf_qword]
    xstep Hc with HW writes (bytesOf 8 ra3)
    all_goals try (rw [r4])
    all_goals try (subst hra3; mside)
    rw [bytesOf_qword ra3]
    have k4 : (f .GPR)[4]! = S - 8 := by xicr; rw [r4]
    have k7 : (f .GPR)[7]! = v := by xicr; rw [hgprA]; xics; exact u12
    have M := munmap_spec (E := E) (Φ := Φ) (os := os) (ra := ra3) (dq' := .own 1) (pm' := rwPerm)
      (p := rwPerm) (bs := bs ++ List.replicate (pageUp n - n) 0) hcfg (by rw [hrip])
      (by xicr; rw [hgprA]; xics; rw [u12]; exact hmo.1)
      (by xicr; rw [hgprA]; xics; rw [u5]; simp [hbl]; have := xic_pageUp_lt n hn; have := xic_pageUp_ge n; omega)
      (by simp [hbl]; have := xic_pageUp_ge n; rw [show n + (pageUp n - n) = pageUp n by omega]; exact hpg) rfl
    rw [k4, k7] at M
    iapply M $$ Ht Hos Her Hv HW
    iintro %f7 %⟨hc7, hr7, h47, hk7⟩ ⟨%bs', %-, -, Hos, Her⟩ HW
    have w : ∀ i ∈ calleeSaved, (f7 .GPR)[i]! = (f5 .GPR)[i]! := by
      intro i hi; rw [hk7 i hi, hgpr, hgprA]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xics
    have w4 : (f7 .GPR)[4]! = S := by rw [h47]; bv_omega
    have w14 := (w 14 (by decide)).trans u14
    have w15 := (w 15 (by decide)).trans u15
    rw [hra3] at hr7
    rw [← bytesOf_qword, ← ptsN_eq_bytes 8 (S - 8) ra3]
    ihave Hr := xic_ps $$ HW
    icases KK with ⟨Kf, -⟩
    iapply Kf $$ %f7 %⟨hc7, hr7, w4, w14, w15⟩ Hl Hb0 Hbs Hr Hos Her
  · rw [if_neg (by simp only [gpr32]; rw [he]; decide)] at hrip
    rw [← bytesOf_qword, ← ptsN_eq_bytes 8 (S - 8) ra2]
    ihave Hr := xic_ps $$ HW
    icases KK with ⟨-, Ko⟩
    iapply Ko $$ %f %⟨hcfg, hrip, by rw [hgpr]; exact u4, by rw [hgpr]; exact u14,
      by rw [hgpr]; exact u15, by rw [hgpr]; exact u3, by rw [hgpr]; exact u5, by rw [hgpr]; exact u12⟩
      Hl Hb0 Hbs Hv Hr Hos Her

end SafeJIT.X86.Sep
