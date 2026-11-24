import SafeJIT.X86.Sep.ToStrNum11

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s number path: the entry at `0x406430`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- A double with a clear exponent bit is finite. -/
theorem tsn_fin (x : BitVec 64) (h : ¬ (~~~x &&& 0x7ff0000000000000#64 = 0#64)) :
    x >>> 52#6 &&& 2047#64 ≠ 2047#64 := by
  have hm : ∀ i, i < 64 → (0x7ff0000000000000#64).getLsbD i = decide (52 ≤ i ∧ i < 63) := by
    decide +kernel
  have h2 : ∀ j, j < 64 → (2047#64).getLsbD j = decide (j < 11) := by decide +kernel
  intro h'
  apply h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hm i hi, hi]
  by_cases hr : 52 ≤ i ∧ i < 63
  · have := congrArg (fun v => v.getLsbD (i - 52)) h'
    simp only [BitVec.getLsbD_and, h2 (i - 52) (by omega)] at this
    simp [show i - 52 < 11 by omega, show 52 + (i - 52) = i by omega] at this
    simp [this]
  · simp [hr]

theorem tsn_ob1 (b : Bool) : (BitVec.ofBool b = 1#1) = (b = true) := by cases b <;> decide

theorem tsn_loc (a : Addr) : slots a 12 ⊢ ∃ L : List Byte, ⌜L.length = 96⌝ ∗ bytesAt a rwPerm L :=
  (slots_any 12 a).trans (by unfold anyBytes; exact .rfl)

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
variable [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds sprintf_spec.Stmt]
  [SafeJIT.Holds atoi_spec.Stmt] [SafeJIT.Holds snprintf_spec.Stmt] [SafeJIT.Holds strtod_spec.Stmt]
  [SafeJIT.Holds strcpy_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- Numbers (`0x406430`): non-finite, zero, or the shortest round-tripping `%.*e`. -/
theorem tn_430 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406430#64) (h4 : (f .GPR)[4]! = sp - 216) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ HB
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  iterate 5 xstep Hc
  by_cases hi : ~~~G0[7]! &&& 0x7ff0000000000000#64 = 0#64
  · rw [if_pos (by simp only [tsn_ob1, beq_iff_eq]; exact hi)] at hrip
    iapply ts_inf hpr' hsl hcfg hrip (by tsrfact [h4]) $$ HC HΦ HB
  rw [if_neg (by simp only [tsn_ob1, beq_iff_eq]; exact hi)] at hrip
  have hx := tsn_fin _ hi
  have a4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have a7 : (f .GPR)[7]! = G0[7]! := by tsrfact []
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  iterate 3 xstep Hc
  rw [a7] at hrip
  by_cases hz : G0[7]! + G0[7]! = 0#64
  · rw [if_pos (by simp only [tsn_ob1, beq_iff_eq]; exact hz)] at hrip
    iapply ts_zero hpr' hsl hcfg hrip (by tsrfact [a4]) $$ HC HΦ HB
  rw [if_neg (by simp only [tsn_ob1, beq_iff_eq]; exact hz)] at hrip
  have b4 : (f .GPR)[4]! = sp - 216 := by tsrfact [a4]
  have b7 : (f .GPR)[7]! = G0[7]! := by tsrfact [a7]
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  iterate 3 xstep Hc
  icases HB with ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%L, %hL, Hl⟩ := tsn_loc _ $$ Hl
  ihave ⟨%B, %hB, Hb⟩ := ts_buf _ $$ Hb
  iapply tn_prec (ra := ra) (dq' := dq') (Gr := Gr) G0[7]! hpr' hsl hal hx 16 0 rfl f L B
    hcfg hrip (by tsrfact [b4]) (by tsrfact [b7])
    (by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl) hL hB $$ HC HΦ
  unfold nmS; iframe

end heap
end SafeJIT.X86.Sep
