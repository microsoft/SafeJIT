/-
`install_code`, `0x40bb40`–`0x40bb86`: the frame, `mmap(NULL, pageUp len, RW, …)` and the
test of its result.
-/
import SafeJIT.X86.Jit.XG.InstallCodeBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The callee-saved registers `install_code` pushes. -/
def xicFr (sp : Addr) (G : Vector (BitVec 64) 16) : IP :=
  iprop(ptsN (sp - 8) (.own 1) rwPerm 8 G[13]! ∗ ptsN (sp - 16) (.own 1) rwPerm 8 G[12]! ∗
    ptsN (sp - 24) (.own 1) rwPerm 8 G[5]! ∗ ptsN (sp - 32) (.own 1) rwPerm 8 G[3]!)

variable [SafeJIT.Holds mmap_spec.Stmt]

set_option hygiene false in
macro "xicr" : tactic => `(tactic| (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

set_option maxHeartbeats 8000000 in
theorem xic_s1 {E : CoPset} {Φ : Byte → IP} {g : Regs} {sp j : Addr} {n : Nat} {os : OS}
    {w1 w2 w3 w4 : BitVec 64}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40bb40#64) (h4 : (g .GPR)[4]! = sp) (h7 : (g .GPR)[7]! = j)
    (hn : n < 2 ^ 29) (hn0 : 0 < n) :
    ⊢ codeAt 0x40bb40#64 xicCode -∗ textCode -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 w1 -∗ ptsN (sp - 16) (.own 1) rwPerm 8 w2 -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 w3 -∗ ptsN (sp - 32) (.own 1) rwPerm 8 w4 -∗
      slots (sp - 48) 1 -∗ osIs os -∗ errno -∗
      ((∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40bc1b#64 ∧ (g' .GPR)[4]! = sp - 40 ∧
          (g' .GPR)[14]! = (g .GPR)[14]! ∧ (g' .GPR)[15]! = (g .GPR)[15]!⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ xicFr sp (g .GPR) -∗
        slots (sp - 48) 1 -∗ osIs os -∗ errno -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) ∧
      (∀ g' v, ⌜Cfg g' ∧ g' .RIP = 0x40bb86#64 ∧ (g' .GPR)[4]! = sp - 40 ∧
          (g' .GPR)[14]! = (g .GPR)[14]! ∧ (g' .GPR)[15]! = (g .GPR)[15]! ∧ (g' .GPR)[3]! = j ∧
          (g' .GPR)[0]! = v ∧ (g' .GPR)[5]! = BitVec.ofNat 64 (pageUp n) ∧ MmapOk v (pageUp n)⌝ -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ xicFr sp (g .GPR) -∗
        slots (sp - 48) 1 -∗ osIs os -∗ errno -∗ bytesAt v rwPerm (List.replicate (pageUp n) 0) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }})) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht Hl P1 P2 P3 P4 Hr Hos Her KK
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (sp - 8) w1]
  xstep Hc with P1 writes (bytesOf 8 G0[13]!)
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 16) w2]
  xstep Hc with P2 writes (bytesOf 8 G0[12]!)
  all_goals try (rw [h4])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24) w3]
  xstep Hc with P3 writes (bytesOf 8 G0[5]!)
  all_goals try (rw [h4])
  all_goals try (rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) w4]
  xstep Hc with P4 writes (bytesOf 8 G0[3]!)
  all_goals try (rw [h4])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  have r7 : (f .GPR)[7]! = j := by xicr; exact h7
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 n)]
  xstep Hc with Hl (v := BitVec.ofNat 32 n)
  all_goals try (rw [r7])
  all_goals try (rw [h7])
  all_goals try pside
  rw [← ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 n)]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e5 : (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := cs_sext_ofNat (by omega)
  rw [e5, xic_pageUp n hn] at hgpr
  have r4 : (f .GPR)[4]! = sp - 40 := by xicr; rw [h4]; bv_omega
  clear hzf hsf hpf hcf hof hzmm
  have hgprA := hgpr
  generalize hG2 : f .GPR = G2 at *
  ihave ⟨⟨%w8, HW⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 48) w8]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40bb7c#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra1)
  all_goals try (rw [r4])
  all_goals try (rw [show sp - 40 - 8 = sp - 48 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have M := mmap_spec (E := E) (Φ := Φ) (os := os) (sp := sp - 48) (ra := ra1) (dq' := .own 1)
    (pm' := rwPerm) hcfg (by rw [hrip]) (by xicr; rw [r4]; bv_omega)
    (by xicr; rw [hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try decide)
    (by
      xicr; rw [hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      simp; have := xic_pageUp_pos n hn0; have := xic_pageUp_lt n hn; omega)
    (by xicr; rw [hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try decide)
    (by xicr; rw [hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try decide)
    (by xicr; rw [hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try decide)
    rfl
  iapply M $$ Ht Hos Her HW
  have e2 : (f .GPR)[2]! = 3#64 := by
    xicr; rw [hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try decide
  have e6 : (f .GPR)[6]!.toNat = pageUp n := by
    xicr; rw [hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have := xic_pageUp_lt n hn; simp; omega
  rw [e6, e2, xic_ofProt3]
  iintro %f' %v %L %⟨hc', hr', h0', h4', hk', hres⟩ Hb Hos Her HW
  have kk : ∀ i ∈ mmapKept, (f' .GPR)[i]! = G2[i]! := by
    intro i hi; rw [hk' i hi, hgpr]
    simp only [mmapKept, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have k3 : (f' .GPR)[3]! = j := by
    rw [kk 3 (by decide), hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h7
  have k5 : (f' .GPR)[5]! = BitVec.ofNat 64 (pageUp n) := by
    rw [kk 5 (by decide), hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k14 : (f' .GPR)[14]! = G0[14]! := by
    rw [kk 14 (by decide), hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k15 : (f' .GPR)[15]! = G0[15]! := by
    rw [kk 15 (by decide), hgprA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k4 : (f' .GPR)[4]! = sp - 40 := by rw [h4']; bv_omega
  rw [hra1] at hr'
  clear kk hk' hgpr hgprA hrip hcfg hra1 M e2 e6 r4 r7
  clear hzf hsf hpf hcf hof hzmm
  generalize hG3 : f' .GPR = G3 at *
  xstep Hc
  xstep Hc
  simp only [h0'] at hrip
  rw [← bytesOf_qword, ← ptsN_eq_bytes 8 (sp - 48) ra1]
  ihave Hr := xic_ps $$ HW
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave Hfr : xicFr sp G0 $$ [P1 P2 P3 P4]
  · unfold xicFr; iframe
  rcases hres with ⟨rfl, rfl⟩ | ⟨hmo, rfl⟩
  · rw [if_pos (by decide)] at hrip
    icases KK with ⟨Kf, -⟩
    iapply Kf $$ %f %⟨hcfg, hrip, by rw [hgpr]; exact k4, by rw [hgpr]; exact k14,
      by rw [hgpr]; exact k15⟩ Hl Hfr Hr Hos Her
  · have hne : v ≠ -1 := by
      intro h; subst h; have h2 := hmo.2; have h3 : (-1 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
      simp only [SafeJIT.X86.Sys.userTop, SafeJIT.Proc.pageSize] at h2; omega
    have hz : (v - 18446744073709551615#64 == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hne; bv_omega
    rw [hz, if_neg (by decide)] at hrip
    icases KK with ⟨-, Ko⟩
    rw [xic_pageUp_idem] at hmo ⊢
    iapply Ko $$ %f %v %⟨hcfg, hrip, by rw [hgpr]; exact k4, by rw [hgpr]; exact k14,
      by rw [hgpr]; exact k15, by rw [hgpr]; exact k3, by rw [hgpr]; exact h0', by rw [hgpr]; exact k5, hmo⟩
      Hl Hfr Hr Hos Her Hb

end SafeJIT.X86.Sep
