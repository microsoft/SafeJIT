/-
The interpreter's prologue, part 7: `c = min(argc, nparams)` arguments become locals
(`0x405455`).
-/
import SafeJIT.X86.Sep.InterpEntF

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

set_option maxRecDepth 100000

section
variable [HG : HeapGS]

/-- A live function's `nparams` field. -/
theorem vb_fn_np {p : Addr} {fi : FnInfo} :
    objAt (HG := HG) p (.fn fi) ⊢ ptsN (p + 16#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.nparams) := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, Hn, -⟩, -⟩
  iexact Hn

theorem vb_vstk_args {b : Addr} (vs : List (BitVec 64)) (c n : Nat) (hc : c ≤ vs.length) :
    vstk (HG := HG) b vs ∗ slots (b + BitVec.ofNat 64 (8 * vs.length)) n ⊢
      vstk (HG := HG) b (vs.take c) ∗ slots (b + BitVec.ofNat 64 (8 * c)) (vs.length - c + n) := by
  have e := vstk_add (HG := HG) (vs.take c) (vs.drop c) b
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hc] at e
  iintro ⟨Hv, Hs⟩
  ihave ⟨H1, H2⟩ := e.1 $$ Hv
  ihave H2 := vstk_slots _ _ $$ H2
  iframe H1
  iapply (slots_split (a := b + BitVec.ofNat 64 (8 * c)) (b := b + BitVec.ofNat 64 (8 * vs.length))
    (vs.length - c) n (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega)).2
  iframe Hs
  iapply slots_mvk rfl (by simp) $$ H2

theorem vbFrI_fn {HG0 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo} :
    vbFrI (HG := HG) HG0 E Φ A p fi ⊢ □ objAt (HG := HG) p (.fn fi) ∗ vbFrI (HG := HG) HG0 E Φ A p fi := by
  unfold vbFrI
  iintro ⟨Ht0, Hrs, #Ho, H⟩
  isplitl []
  · iexact Ho
  · iframe
    iexact Ho

end

omit G J in
theorem vb_cmovg {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (if BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 0#1 ∧
        BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb =
          BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b)) then
      BitVec.ofNat 32 b else BitVec.ofNat 32 a) = BitVec.ofNat 32 (min a b) := by
  have h2 : BitVec.ofNat 32 b < 0x80000000#32 := by rw [BitVec.lt_def]; simp; omega
  have h3 : BitVec.ofNat 32 a < 0x80000000#32 := by rw [BitVec.lt_def]; simp; omega
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h]
    have h1 : BitVec.ofNat 32 a ≤ BitVec.ofNat 32 b := by rw [BitVec.le_def]; simp; omega
    generalize BitVec.ofNat 32 a = x at *
    generalize BitVec.ofNat 32 b = y at *
    rw [if_neg]; bv_decide
  · rw [Nat.min_eq_right (by omega)]
    have h1 : BitVec.ofNat 32 b < BitVec.ofNat 32 a := by rw [BitVec.lt_def]; simp; omega
    generalize BitVec.ofNat 32 a = x at *
    generalize BitVec.ofNat 32 b = y at *
    rw [if_pos]; bv_decide

omit G J in
theorem vb_jle {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 b))) ↔ a ≤ b := by
  have h2 : BitVec.ofNat 32 b < 0x80000000#32 := by rw [BitVec.lt_def]; simp; omega
  have h3 : BitVec.ofNat 32 a < 0x80000000#32 := by rw [BitVec.lt_def]; simp; omega
  have e : a ≤ b ↔ BitVec.ofNat 32 a ≤ BitVec.ofNat 32 b := by rw [BitVec.le_def]; simp; omega
  rw [e]
  generalize BitVec.ofNat 32 a = x at *
  generalize BitVec.ofNat 32 b = y at *
  bv_decide

variable [SafeJIT.Holds jit_enter_spec.Stmt] [SafeJIT.Holds jit_compile_spec.Stmt] [SafeJIT.Holds fprintf_spec.Stmt]

set_option maxHeartbeats 64000000 in
/-- `0x405455`: `c = min(argc, nparams)`; the first `c` arguments are the first locals. -/
theorem vb_pargs {HG0 HG1 : HeapGS} {E : CoPset} {Φ : Byte → IP} {A : VbAct} {p : Addr} {fi : FnInfo}
    (hfx : VbFx A p fi) {f : Regs} {vs : List (BitVec 64)} {n : Nat}
    (hcfg : Cfg f) (h4 : (f .GPR)[4]! = A.S - 0x78) (h7 : (f .GPR)[7]! = BitVec.ofNat 64 A.d)
    (h11 : (f .GPR)[11]! = BitVec.ofNat 64 fi.fc.nlocals) (h15 : (f .GPR)[15]! = p)
    (h10 : (f .GPR)[10]! = p)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 fi.fc.nlocals) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 vs.length)
    (hrip : f .RIP = 0x405455#64) (hv : vs.length < 2 ^ 31) (hm : vs.length + n = A.m) :
    ⊢ vbCx Φ A -∗ □ vbLoop HG0 E Φ A p fi -∗ slots (A.S - 0x48) 3 -∗
      vstk (HG := HG1) A.a vs -∗ slots (A.a + BitVec.ofNat 64 (8 * vs.length)) n -∗
      rtWorld (HG := HG1) -∗
      vbFrI (HG := HG1) HG0 E Φ A p fi -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hnl := hfx.fx.wf.2.2.1
  iintro #HX #IH H48 Hv Hsl HW Hfr
  ihave #HC := vbCx_C $$ HX
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := vcb_code $$ Ht
  ihave ⟨#Ho, Hfr⟩ := vbFrI_fn (HG := HG1) $$ Hfr
  ihave %hw := objAt_fn (HG := HG1) $$ Ho
  ihave #Hn := vb_fn_np (HG := HG1) $$ Ho
  have hnp := hw.2.1
  rw [ptsN_eq_bytes 4 (p + 16#64)]
  generalize hG : f .GPR = Gr at *
  xstep Hc with Hn (v := BitVec.ofNat 32 fi.nparams)
  all_goals vc_side (try rw [h10])
  all_goals vc_side (try pside)
  have e6 : gpr32 f 6 = BitVec.ofNat 32 vs.length := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, h6]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have e0 : gpr32 f 0 = BitVec.ofNat 32 fi.nparams := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  simp only [e6, e0] at hof hsf hzf hcf hpf
  have e6b : gpr32 f 6 = BitVec.ofNat 32 vs.length := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, h6]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have e0b : gpr32 f 0 = BitVec.ofNat 32 fi.nparams := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  clear e6 e0
  xstep Hc
  simp only [e6b, e0b, hzf, hsf, hof, vb_cmovg hv (show fi.nparams < 2 ^ 31 by omega)] at hgpr
  have e11 : gpr32 f 11 = BitVec.ofNat 32 fi.fc.nlocals := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, h11]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have e6' : gpr32 f 6 = BitVec.ofNat 32 (min vs.length fi.nparams) := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  simp only [e11, e6'] at hof hsf hzf hcf hpf
  xstep Hc
  have hcv : min vs.length fi.nparams ≤ vs.length := Nat.min_le_left _ _
  have hlt : (vs.take (min vs.length fi.nparams)).length = min vs.length fi.nparams := by
    simp
  ihave ⟨Hv, Hsl⟩ := vb_vstk_args (HG := HG1) vs (min vs.length fi.nparams) n hcv $$ [Hv Hsl]
  · isplitl [Hv]; iexact Hv; iexact Hsl
  ihave Hsl := slots_mvk (b := A.a + BitVec.ofNat 64 (8 * (vs.take (min vs.length fi.nparams)).length))
    (by rw [hlt]) rfl $$ Hsl
  have r4 : (f .GPR)[4]! = A.S - 0x78 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
  have r7 : (f .GPR)[7]! = BitVec.ofNat 64 A.d := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7]
  have r15 : (f .GPR)[15]! = p := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h15]
  have r11 : (f .GPR)[11]! = BitVec.ofNat 64 fi.fc.nlocals := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h11]
  have r2 : (f .GPR)[2]! = BitVec.ofNat 64 fi.fc.nlocals := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h2]
  have r6 : (f .GPR)[6]! = BitVec.ofNat 64 (vs.take (min vs.length fi.nparams)).length := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_self, hlt]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hm' : (vs.take (min vs.length fi.nparams)).length + (vs.length - min vs.length fi.nparams + n) = A.m := by
    rw [hlt]; omega
  split at hrip
  · rename_i hle
    rw [vb_jle (by omega) (by omega)] at hle
    have hl : (vs.take (min vs.length fi.nparams)).length = fi.fc.nlocals := by rw [hlt]; omega
    have r11' : (f .GPR)[11]! = BitVec.ofNat 64 (vs.take (min vs.length fi.nparams)).length := by
      rw [r11, hl]
    iapply vb_pinit hfx hcfg r4 r7 r11' r15 hrip hl hm' $$ HX IH H48 Hv Hsl HW Hfr
  · rename_i hle
    rw [vb_jle (by omega) (by omega)] at hle
    have hl : (vs.take (min vs.length fi.nparams)).length < fi.fc.nlocals := by rw [hlt]; omega
    iapply vb_pfill hfx hcfg r4 r7 r11 r15 r2 r6 hrip hl hm' $$ HX IH H48 Hv Hsl HW Hfr

end SafeJIT.X86.Sep
