/-
`gen_binop`, `S_DOUBLE` path: the two `load_double` calls (`0x40da20` to `0x40da3d`).
-/
import SafeJITX86.Jit.XhGenBinopDS

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- A `call load_double` at `a` with an empty pool. -/
theorem xgbd_ldc [SafeJIT.Holds xh_load_double_spec.Stmt] {f : Regs} {pm : Perm} {sp j p pmp : Addr} {dq : DFrac}
    {os : OS} {fi : FnInfo} {i : Jit.JIn} {s : Jit.JS} {a : BitVec 64} {x k : Nat}
    (ha : (a, 0x40d490#64) ∈ xgboCS) (hR : xgboR sp j 0 f) (hrip : f .RIP = a)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 x)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 k) (hfc : i.fc = fi.fc) (hx : x < 16)
    (hk : k < s.stype.length) (hnl : fi.fc.nlocals + k < 2 ^ 20)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = a + 5#64 ∧ ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xgboF sp j p pmp dq os [] (Jit.jexec (Jit.loadDouble x (k : Int)) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  unfold xgboF
  iintro #Hc #HR #HΦ #Hfn ⟨Hp, Pj, Hos, HS⟩ K
  iapply xgbo_cl (l := []) (a := a) (t := 0x40d490#64) 42 ha
    ⟨hcfg, by rw [h4]; simp, h3⟩ hrip (by simp) $$ Hc Hp
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hra Kp
  simp only [List.length_nil, Nat.zero_add, Nat.mul_one, BitVec.ofNat_eq_ofNat] at h42
  have M := xh_load_double_spec (os := os) (E := E) (Φ := Φ) (ra := a + 5#64) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (j := j) (p := p) (pmp := pmp) (dq := dq) (fi := fi) (i := i) (s := s) (x := x) (k := k)
    hcfg2 hrip2 rfl (by rw [h42]; bv_omega) (by rw [h42]; bv_omega)
    (by rw [hk2 7 (by decide)]; exact h7) (by rw [hk2 6 (by decide)]; exact h6)
    (by rw [hk2 2 (by decide)]; exact h2) hfc hx hk hnl hl
  rw [show BitVec.ofNat 64 (8 * 42) = 336#64 by rfl]
  iapply M $$ HR HΦ Hfn Hs Pj Hos HS Hra
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs, Pj, Hos, HS⟩ Hra
  ihave Hra := xeb_slot $$ Hra
  ihave Hp := Kp $$ Hs Hra
  have hk' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = (f .GPR)[i]! := by
    intro i hi
    have : i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, hk2 i this]
  iapply K $$ %f3 %⟨⟨hcfg3, by rw [h43, h42]; simp; bv_omega, by rw [hk' 3 (by decide), h3]⟩, hrip3, hk'⟩
  iframe

set_option maxHeartbeats 8000000 in
/-- Both loads: `0x40da20` to the dispatch at `0x40da3d`. -/
theorem xgbd_lds [SafeJIT.Holds xh_load_double_spec.Stmt] {f : Regs} {pm : Perm} {sp j p pmp : Addr}
    {dq : DFrac} {os : OS} {fi : FnInfo} {i : Jit.JIn} {s : Jit.JS} {d : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40da20#64)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (d - 2))
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (d - 1))
    (hfc : i.fc = fi.fc) (hd : 2 ≤ d) (hds : d ≤ s.stype.length) (hnl : fi.fc.nlocals + d < 2 ^ 20)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40da3d#64 ∧ ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xgboF sp j p pmp dq os [] (xgbdS2 i s d) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ #Hfn HF K
  xstep Hc
  clear hzf hsf hpf hcf hof
  have hx12 : gpr32 f 12 = BitVec.ofNat 32 (d - 2) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  xstep Hc
  rw [hx12] at hgpr
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have hg : ∀ i, i ≠ 2 → i ≠ 6 → i ≠ 7 → G1[i]! = G0[i]! := by
    intro i h2 h6 h7; rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  obtain ⟨L1, -, -, -, -⟩ := xgbd_ld 0 (d - 2) i s
  iapply xgbd_ldc (a := 0x40da28#64) (x := 0) (k := d - 2) (i := i) (by simp [xgboCS])
    ⟨hcfg, by rw [hG1, hg 4 (by decide) (by decide) (by decide), h4], by rw [hG1, hg 3 (by decide) (by decide) (by decide), h3]⟩
    hrip (by rw [hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h3)
    (by rw [hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp)
    hfc (by decide) (by omega) (by omega) hal hsl (by omega) $$ Hc HR HΦ Hfn HF
  iintro %f2 %⟨⟨hcfg2, h42, h32⟩, hrip2, hk2⟩ HF
  obtain ⟨-, -, T1, -, B1⟩ := xgbd_ld 0 (d - 2) i s
  unfold xgbdS2
  generalize (Jit.jexec (Jit.loadDouble 0 ((d - 2 : Nat) : Int)) i s).2 = r1 at T1 B1 ⊢
  rw [hG1] at hk2
  have g3 : (f2 .GPR)[3]! = j := by rw [hk2 3 (by decide), hg 3 (by decide) (by decide) (by decide), h3]
  have g15 : (f2 .GPR)[15]! = G0[15]! := by rw [hk2 15 (by decide), hg 15 (by decide) (by decide) (by decide)]
  clear hrip hgpr e1 hcfg
  generalize hGa : f2 .GPR = Ga at *
  have hx15 : gpr32 f2 15 = BitVec.ofNat 32 (d - 1) := by simp only [gpr32]; rw [hGa, g15]; exact h15
  simp only [BitVec.reduceAdd] at hrip2
  xstep Hc
  rw [hx15] at hgpr
  xstep Hc
  xstep Hc
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have hg2 : ∀ i, i ≠ 2 → i ≠ 6 → i ≠ 7 → G2[i]! = Ga[i]! := by
    intro i h2 h6 h7; rw [e2]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply xgbd_ldc (a := 0x40da38#64) (x := 1) (k := d - 1) (i := i) (s := r1) (by simp [xgboCS])
    ⟨hcfg, by rw [hG2, hg2 4 (by decide) (by decide) (by decide), h42],
      by rw [hG2, hg2 3 (by decide) (by decide) (by decide), g3]⟩
    hrip (by rw [hG2, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g3)
    (by rw [hG2, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hG2, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp)
    hfc (by decide) (by rw [T1]; omega) (by omega) hal hsl (by omega) $$ Hc HR HΦ Hfn HF
  iintro %f3 %⟨hR3, hrip3, hk3⟩ HF
  rw [hG2] at hk3
  have hk' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, hg2 i this.1 this.2.1 this.2.2, hk2 i hi, hg i this.1 this.2.1 this.2.2]
  iapply K $$ %f3 %⟨hR3, hrip3, hk'⟩ HF

end SafeJIT.X86.Sep
