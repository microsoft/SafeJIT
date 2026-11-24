/-
`__fmt`: conversions outside the jump table (`0x409b03`): `%e`/`%E`, `%%` and verbatim.
-/
import SafeJIT.X86.Sep.PrintfE
import SafeJIT.X86.Sep.PrintfPct

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.out_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.stdio_write_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.fmt_e_spec.Stmt]

/-- The conversions not dispatched through the jump table. -/
def CDflt (cv : Byte) : Prop :=
  ¬(cv = 88 ∨ cv = 117 ∨ cv = 120 ∨ cv = 99 ∨ cv = 100 ∨ cv = 105 ∨ cv = 115)

set_option maxHeartbeats 4000000 in
/-- `0x409b03`: `%e`/`%E`, `%%`, else verbatim. -/
theorem f_dflt {P : FP} (hP : FOk P) {i : Nat} (hIH : fIH P i) : fHd P i 0x409b03#64 CDflt := by
  intro k js out c c' s1 ss' b m' os' f hD hos hcfg hrip hF h7 h13 h0 hC
  generalize hcv : (parseDir (P.fs.drop (i + 1))).conv = cv at *
  generalize hG : f .GPR = G1 at *
  iintro #Ht #Hc #HR HB Hres
  have r0 : G1[Functions.RAX]! = BitVec.setWidth 64 cv := h0
  xstep Hc
  have a0 : gpr32 f 0 = BitVec.setWidth 32 cv := by unfold gpr32; rw [hgpr, h0]; bv_decide
  xstep Hc
  rw [a0] at hgpr
  xstep Hc
  have a2 : gpr32 f 2 = BitVec.setWidth 32 cv := by unfold gpr32; pfxreg; bv_decide
  xstep Hc; xstep Hc
  rw [a2] at hzf
  rw [r0] at hgpr
  xstep Hc
  by_cases he : cv = 69 ∨ cv = 101
  · rw [if_pos (by rcases he with rfl | rfl <;> decide)] at hrip
    have hce : (parseDir (P.fs.drop (i + 1))).conv = 101 ∨ (parseDir (P.fs.drop (i + 1))).conv = 69 := by
      rw [hcv]; exact he.symm
    iapply (f_e hP hD hos hIH hcfg hrip (by xfr) (by pfxreg; exact h13) hce
      (by rw [hcv]; pfxreg; generalize gprAt _ 1 = y; bv_decide)) $$ Ht Hc HR HB Hres
  · have key : ∀ x : BitVec 8, ¬(x = 69 ∨ x = 101) → ¬(BitVec.ofBool (BitVec.setWidth 8
        (BitVec.setWidth 64 (BitVec.setWidth 32 x &&& 4294967263#32)) - 69#8 == 0) = 1#1) := by
      intro x; bv_decide
    rw [if_neg (key _ he)] at hrip
    xstep Hc
    xstep Hc
    rw [r0, show BitVec.setWidth 8 (BitVec.setWidth 64 cv) = cv by bv_decide] at hrip
    by_cases h37 : cv = 37
    · subst h37
      rw [if_neg (by decide)] at hrip
      iapply (f_pct hP hD hos hIH hcfg hrip (by xfr) (by pfxreg; exact h13) hcv) $$ Ht Hc HR HB Hres
    · rw [if_pos (by revert h37; generalize cv = x; intro h; bv_decide)] at hrip
      have hna : (parseDir (P.fs.drop (i + 1))).hasArg = false := by
        simp only [CDflt, not_or] at hC he
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hC
        simp [Dir.hasArg, Dir.isInt, hcv]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨c5, c6⟩, c2⟩, c3⟩, c1⟩, c4⟩, c7⟩, he.2⟩, he.1⟩
      iapply (f_verb hP hD hos hIH hcfg hrip (by xfr) (by pfxreg; exact h7) (by pfxreg; exact h13) hna
        (by rw [hcv]; exact h37)) $$ Ht Hc HR HB Hres

end SafeJIT.X86.Sep
