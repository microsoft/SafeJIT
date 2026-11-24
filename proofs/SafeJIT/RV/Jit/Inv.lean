import SafeJIT.RV.Jit.Intf.Inv
import SafeJIT.RV.Jit.Intf.Prologue
import SafeJIT.RV.Sep.Intf.InterpRun

set_option linter.unusedSectionVars false

/-!
# The invariant of JIT code

While the JIT code of a call runs, the registers hold the pinned values set up by the prologue,
and the first `NLREG` locals live in the registers `locRegs` (`LocOk`). Apart from the register
locals, whose slots may be stale, the VM frame in memory is a consistent interpreter state
(`jRes`); spilling the register locals makes it fully consistent (`jResM`), which is what the
runtime functions and the deopt exit see. On top of that, the compiler's type facts hold of the
values (`tyOk`); the code relies on `AT_ARRAY` and `AT_BOOL` facts to omit guards.

`SS ε m` is the specification of the code of the `m`-th step of the main loop.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Facts about the trajectory -/

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Jit.wp_deopt.Stmt]
variable [Holds SafeJIT.Jit.wp_epi.Stmt]

/-! ## Leaving JIT code -/

spec_holds wp_exit := by
  iintro #Hj R
  ihave %hc : ⌜(compile ε.i).failed = false ∧ ε.i.fc = ε.fi.fc⌝ $$ [Hj]
  · unfold jCtx; icases Hj with ⟨%h, -⟩; ipureintro; exact ⟨h.1, h.2.1⟩
  ihave H := (wp_spill (f := f) hr (hc.2 ▸ hls) (seg_spill hc.1)) $$ Hj R
  iapply H
  iintro R
  unfold jCtx jResM savedW
  icases Hj with ⟨%hc, #Hc, #Hp, -, -, -⟩
  icases R with ⟨%hN, ⟨Hw, Hpad⟩, Hstk, F0, F8, F16, F24, Hv, Hsl, HW, HK⟩
  obtain ⟨hok, -, -, -, -, -, -, -, -, hfr, hsp0, hk, -⟩ := hc
  obtain ⟨hx0, hsp, -, -, -, -, hS5, -, -, hxo, -⟩ := hr
  ihave %hfn := objAt_fn $$ Hp
  have hms : st.length ≤ ε.fi.fc.maxStack := by
    have := (hfn.1.2.2.2.2.2 pc (by omega)).2.2.2.1
    rw [hd] at this; simpa using this
  ihave ⟨F16, -⟩ := anyBytes_succ8 0 $$ F16
  ihave ⟨F16, F20⟩ := (word8_split _).1 $$ F16
  icases F16 with ⟨%w1, F16⟩
  icases F20 with ⟨%w2, F20⟩
  have e20 : ε.fr + 16 + 4 = ε.fr + 20 := by bv_omega
  rw [e20]
  have hd' := wp_deopt (E := ⊤) (B := ε.B) hok (x := x) (f := f) (w1 := w1) (w2 := w2) (Φ := Φ) hx0
    (by rw [hS5]; exact hfr)
  rw [hS5, h0, h1] at hd'
  iapply hd' $$ Hc F16 F20
  iintro !> F16 F20
  have he := wp_epi (E := ⊤) (B := ε.B) hok (x := updX x A0 1) (x0 := ε.x0) (f := f) (Φ := Φ)
    (by rw [updX_ne _ _ _ _ (by decide), hsp]; bv_omega)
    (by rw [updX_ne _ _ _ _ (by decide), hsp]; bv_omega)
    (fun j h1 h2 h3 => by
      rw [updX_ne _ _ _ _ (by intro e; subst e; exact h1 (by decide))]; exact hxo j h1 h2 h3)
  rw [updX_ne _ _ _ _ (by decide), hsp] at he
  iapply he $$ Hc Hw
  iintro %x' %⟨hcl, ha0⟩ Hw
  ihave Hs := jStk_close hk $$ [Hstk Hw Hpad]
  · unfold savedW; iframe
  unfold jKontR jKont
  icases HK with ⟨-, HL, HK⟩
  iapply HK $$ %HG %x' %f %⟨hcl, hf⟩ [] HL Hs HW
  · iapply epT_refl
  iright
  isplitr
  · ipureintro; exact ha0.trans (updX_same _ _ _ (by decide))
  iexists pc, ls, st, ε.N - (ls.length + st.length)
  isplitr
  · ipureintro; exact ⟨by omega, by omega, hR⟩
  unfold frameAt
  iframe
  ipureintro; exact ⟨hls, hd, hms⟩

end

end SafeJIT.Jit
