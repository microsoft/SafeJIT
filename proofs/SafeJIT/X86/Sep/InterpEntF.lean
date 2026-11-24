/-
The interpreter's prologue, part 6: the arguments become locals, the rest of the locals are
filled with `undefined` (`0x405455`).
-/
import SafeJIT.X86.Sep.InterpEntE

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

variable [SafeJIT.Holds jit_enter_spec.Stmt] [SafeJIT.Holds jit_compile_spec.Stmt] [SafeJIT.Holds fprintf_spec.Stmt]

set_option maxRecDepth 100000

omit G J in
theorem vb_ofNat_mul16 (k : Nat) : BitVec.ofNat 64 (16 * k) = 16#64 * BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

omit G J in
theorem vb_par_even (k : Nat) : (BitVec.setWidth 32 (BitVec.ofNat 64 (8 * (2 * k))) &&& 8#32) = 0 := by
  rw [show 8 * (2 * k) = 16 * k by omega, vb_ofNat_mul16]
  generalize BitVec.ofNat 64 k = x
  bv_decide

omit G J in
theorem vb_par_odd (k : Nat) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 (8 * (2 * k + 1))) &&& 8#32) = 8#32 := by
  rw [show 8 * (2 * k + 1) = 16 * k + 8 by omega, BitVec.ofNat_add, vb_ofNat_mul16]
  generalize BitVec.ofNat 64 k = x
  bv_decide

omit G J in
theorem vb_vset_same {G : Vector (BitVec 64) 16} {i : Nat} {x : BitVec 64} (h : G[i]! = x)
    (hi : i < 16) : G.set! i x = G := by
  subst h
  ext j hj; by_cases e : i = j
  · subst e; simp [hi]
  · simp [e]

omit G J in
theorem vb_shl3 (x : BitVec 64) : x <<< 3#2 = 8#64 * x := by bv_decide

omit G J in
theorem vb_ofNat_mul8 (k : Nat) : BitVec.ofNat 64 (8 * k) = 8#64 * BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

section
variable [HG : HeapGS]

set_option maxHeartbeats 8000000 in
/-- `0x40548c`: an odd number `N` of locals to fill: fill one, then run the loop. -/
theorem vb_fill_odd {E : CoPset} {Φ : Byte → IP} {Gl : Vector (BitVec 64) 16} {b u : Addr} {j : Nat}
    (hn : b.toNat + 8 * (2 * j + 1) < 2 ^ 64) (l0 : Gl[0]! = b)
    (l1 : Gl[1]! = b + BitVec.ofNat 64 (8 * (2 * j + 1))) (l2 : Gl[2]! = u) {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40548c#64) (hgpr : f .GPR = Gl) :
    ⊢ codeAt 0x4053c0#64 vcbCode -∗ □ valOk u -∗ slots b (2 * j + 1) -∗
      vbFillK E Φ Gl b (2 * j + 1) u -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hu HsN HK
  ihave ⟨⟨%w0, H0⟩, Hz⟩ := (slots_succ (a := b) (k := 2 * j)).1 $$ HsN
  rw [ptsN_eq_bytes 8 b w0]
  generalize hG : f .GPR = Gr at *
  subst hgpr
  xstep Hc with H0 writes (bytesOf 8 u)
  all_goals vc_side (try rw [l0])
  all_goals vc_side (try rw [l2])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  xstep Hc
  have hd : Gr[0]! + 8#64 - Gr[1]! =
      BitVec.ofNat 64 (8 * 1) - BitVec.ofNat 64 (8 * (2 * j + 1)) := by
    rw [l0, l1]
    generalize BitVec.ofNat 64 (8 * (2 * j + 1)) = y
    rw [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl]
    bv_omega
  rw [hd] at hrip
  try simp only [bytesAt]
  rw [← ptsN_eq_bytes 8 b u]
  ihave Hw0 : vstk b (List.replicate 0 u) $$ []
  · simp only [List.replicate_zero, vstk]; iempintro
  ihave Hw := vb_vstk_snoc (b := b) (u := u) (i := 0) (c := b) (by simp) $$ [Hw0 H0]
  · iframe; iexact Hu
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos (by decide)] at hrip
    iclear Hz
    unfold vbFillK
    iapply HK $$ %f %⟨hcfg, hrip, by rw [hgpr, l0]; try rfl⟩ Hw
  · rw [if_neg fun h => absurd ((ofBool_sub_eq_zero (a := 8 * 1) (b := 8 * (2 * j + 1)) (by omega)
      (by omega)).2 (by omega)) (by rw [h]; decide)] at hrip
    xstep Hc
    have hg : f .GPR = vbFG Gr b 1 := by rw [hgpr, l0]; try rfl
    iapply (vb_fill_loop (E := E) (Φ := Φ) hn l1 l2 (j - 1) 1 (by omega) f hcfg hrip hg)
      $$ Hc Hu Hw [Hz] HK
    iapply slots_mvk rfl (by omega) $$ Hz

end

set_option maxHeartbeats 64000000 in
/-- `0x405463`: fill the locals `c .. nl` (past the `c` arguments `ls`) with `undefined`. -/
theorem vb_pfill {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {ls : List (BitVec 64)} {k : Nat}
    (hcfg : Cfg f) (h4 : (f .GPR)[4]! = A.S - 0x78) (h7 : (f .GPR)[7]! = BitVec.ofNat 64 A.d)
    (h11 : (f .GPR)[11]! = BitVec.ofNat 64 fi.fc.nlocals) (h15 : (f .GPR)[15]! = p)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 fi.fc.nlocals) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 ls.length)
    (hrip : f .RIP = 0x405463#64) (hc : ls.length < fi.fc.nlocals) (hk : ls.length + k = A.m) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ slots (A.S - 0x48) 3 -∗
      vstk (HG := HG1) A.a ls -∗ slots (A.a + BitVec.ofNat 64 (8 * ls.length)) k -∗
      rtWorld (HG := HG1) -∗
      vbFrI (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hnl := hfx.fx.wf.2.2.1
  have hfits := hfx.fx.fits
  have htop := hfx.fx.top
  have hE := hfx.fx.E47
  have hal := hfx.fx.al
  iintro #HX #IH H48 Hv Hsl HW Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  unfold vbFrI
  icases Hfr with ⟨Ht0, Hrs, #Ho, #Hcs, Ha, H70, H58, Hsv, Hst, HGl, HJ, HD, Hra, K⟩
  rw [ptsN_eq_bytes 8 (A.S - 0x78)]
  generalize hG : f .GPR = Gr at *
  have e6 : gpr32 f 6 = BitVec.ofNat 32 ls.length := by
    show (f .GPR)[6]!.setWidth 32 = _
    rw [hG, h6]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  simp only [e6, vb_sx32_ofNat (show ls.length < 2 ^ 31 by omega)] at hgpr
  have e6b : gpr32 f 6 = BitVec.ofNat 32 ls.length := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, h6]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have e2b : gpr32 f 2 = BitVec.ofNat 32 fi.fc.nlocals := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, h2]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  have q2 : BitVec.setWidth 64 (BitVec.ofNat 32 fi.fc.nlocals - BitVec.ofNat 32 ls.length) =
      BitVec.ofNat 64 (fi.fc.nlocals - ls.length) := by
    obtain ⟨N, hN⟩ : ∃ N, fi.fc.nlocals = N + ls.length := ⟨_, (Nat.sub_add_cancel (Nat.le_of_lt hc)).symm⟩
    rw [hN, Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_sub_cancel]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  simp only [e6b, e2b, q2] at hgpr
  xstep Hc with Ha (v := A.a)
  all_goals vc_side (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]))
  all_goals vc_side (try rw [show A.S - 120 = A.S - 0x78 by bv_omega])
  all_goals vc_side (try pside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [← BitVec.ofNat_add, Nat.sub_add_cancel (Nat.le_of_lt hc), vb_shl3, vb_shl3, ← vb_ofNat_mul8,
    ← vb_ofNat_mul8] at hgpr
  xstep Hc
  have hr6 : A.a + BitVec.ofNat 64 (8 * fi.fc.nlocals) - (A.a + BitVec.ofNat 64 (8 * ls.length)) =
      BitVec.ofNat 64 (8 * (fi.fc.nlocals - ls.length)) := by
    rw [show 8 * fi.fc.nlocals = 8 * ls.length + 8 * (fi.fc.nlocals - ls.length) by omega,
      BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (8 * ls.length) = x
    generalize BitVec.ofNat 64 (8 * (fi.fc.nlocals - ls.length)) = y
    bv_omega
  rw [hr6] at hgpr
  have e6c : gpr32 f 6 = BitVec.setWidth 32 (BitVec.ofNat 64 (8 * (fi.fc.nlocals - ls.length))) := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self]
  xstep Hc
  simp only [e6c] at hgpr
  xstep Hc
  simp only [e6c] at hrip
  have hm := hfx.fx.fits
  clear e6 e6b e2b e6c
  generalize hGl : f .GPR = Gl at *
  generalize hb : A.a + BitVec.ofNat 64 (8 * ls.length) = b at hgpr ⊢
  have l0 : Gl[0]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have l1 : Gl[1]! = b + BitVec.ofNat 64 (8 * (fi.fc.nlocals - ls.length)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [← hb, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have l2 : Gl[2]! = undefV := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have l4 : Gl[4]! = A.S - 0x78 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have l7 : Gl[7]! = BitVec.ofNat 64 A.d := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have l11 : Gl[11]! = BitVec.ofNat 64 fi.fc.nlocals := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h11]
  have l15 : Gl[15]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  clear hgpr
  have hbn : b.toNat = A.a.toNat + 8 * ls.length := by
    rw [← hb, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * ls.length) (by omega)]
    omega
  generalize hN : fi.fc.nlocals - ls.length = N at l1 hrip
  have hn : b.toNat + 8 * N < 2 ^ 64 := by omega
  have hNk : N ≤ k := by omega
  have hU : ⊢ valOk (HG := HG1) undefV := vb_undef_ok
  ihave #Hu := hU
  ihave ⟨HsN, Hsr⟩ := (slots_split (a := b) (b := b + BitVec.ofNat 64 (8 * N)) N (k - N) rfl).1 $$
    [Hsl]
  · iapply slots_mvk rfl (by omega) $$ Hsl
  try simp only [bytesAt]
  rw [← ptsN_eq_bytes 8 (A.S - 0x78)]
  ihave HK : vbFillK E Φ Gl b N undefV $$ [Hv Hsr H48 HW Ht0 Hrs Ha H70 H58 Hsv Hst HGl HJ HD Hra K]
  · unfold vbFillK
    iintro %f' %⟨hcfg', hrip', hgpr'⟩ Hw
    ihave Hv := (vstk_add ls (List.replicate N undefV) A.a).2 $$ [Hv Hw]
    · rw [hb]; iframe
    have hl : (ls ++ List.replicate N undefV).length = fi.fc.nlocals := by simp; omega
    iapply vb_pinit (HG1 := HG1) hfx hcfg'
      (by rw [hgpr']; simp (disch := decide) only [vector_set!_getElem!_ne, l4])
      (by rw [hgpr']; simp (disch := decide) only [vector_set!_getElem!_ne, l7])
      (by rw [hgpr', hl]; simp (disch := decide) only [vector_set!_getElem!_ne, l11])
      (by rw [hgpr']; simp (disch := decide) only [vector_set!_getElem!_ne, l15])
      hrip' hl (n := k - N) (by omega) $$ HX IH H48 Hv [Hsr] HW
    · iapply slots_mv (by rw [hl, ← hN, ← hb, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega)
        $$ Hsr
    unfold vbFrI
    iframe
    isplitl []; · iexact Ho
    iexact Hcs
  obtain ⟨j, hj | hj⟩ : ∃ j, N = 2 * j ∨ N = 2 * j + 1 := ⟨N / 2, by omega⟩
  · rw [hj, vb_par_even, if_pos (by decide)] at hrip
    have hg : f .GPR = vbFG Gl b 0 := by
      rw [hGl, vbFG, show b + BitVec.ofNat 64 (8 * 0) = b by simp, vb_vset_same l0 (by decide)]
    ihave Hw0 : vstk (HG := HG1) b (List.replicate 0 undefV) $$ []
    · simp only [List.replicate_zero, vstk]; iempintro
    iapply (vb_fill_loop (HG := HG1) (E := E) (Φ := Φ) hn l1 l2 (j - 1) 0 (by omega) f hcfg hrip hg)
      $$ Hc Hu Hw0 [HsN] HK
    rw [show b + BitVec.ofNat 64 (8 * 0) = b by simp, Nat.sub_zero]
    iexact HsN
  · subst hj
    rw [vb_par_odd, if_neg (by decide)] at hrip
    iapply (vb_fill_odd (HG := HG1) (E := E) (Φ := Φ) hn l0 l1 l2 hcfg hrip hGl) $$ Hc Hu HsN HK

end SafeJIT.X86.Sep
