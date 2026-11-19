/-
`gen_binop`, integer path, DIV (`op = 11`): `spec_holds xgbi11_div_spec`, from `0x40aa18` to the
shared tail `0x40a791`.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIDivR

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xgbi10_jd_ge (c : Nat) (i : Jit.JIn) (s : Jit.JS) :
    s.buf.length ≤ (Jit.jexec (Jit.deoptIf (some c)) i s).2.buf.length := by
  by_cases h : s.guards.length = 64
  · rw [xgbi15_jdf c i s h]; simp
  · rw [xgbi15_jds c i s h]; simp

theorem xgbi10_sG_eq (i : Jit.JIn) (s : Jit.JS) :
    xgbi10sG i s = (Jit.jexec (Jit.deoptIf (some 5)) i
      { ({ s with buf := s.buf ++ Jit.emitB 0 1 0x63 11 false 0 0 } : Jit.JS) with
        buf := ({ s with buf := s.buf ++ Jit.emitB 0 1 0x63 11 false 0 0 } : Jit.JS).buf ++
          Jit.emitB 0 1 0x39 0 false 0xb 0 }).2 := rfl

section main
variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds xgbi11_div_spec := by
  have eL : ∀ (r : Nat), r < 8 → (Jit.emitB 0 1 0x85 r false r 0).length = 3 := by
    intro r hr; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have eF7 : (Jit.emitB 0 1 0xf7 7 false 1 0).length = 3 := by decide
  have e63 : (Jit.emitB 0 1 0x63 11 false 0 0).length = 3 := by decide
  have e39 : (Jit.emitB 0 1 0x39 0 false 0xb 0).length = 3 := by decide
  have eBF : (Jit.branchFwdB (some 5)).length = 6 := by decide
  rw [xgbi10_model]
  generalize hsA : xgbi10sA i s = sA
  have lA1 : sA.buf.length ≤ s.buf.length + 9 := by
    rw [← hsA]; have := xgbi15_jd_len 4 i { s with buf := s.buf ++ xgbi10T 1 }
    simp only [List.length_append, xgbi10T, eL 1 (by decide)] at this; exact this
  have lA2 : s.buf.length + 3 ≤ sA.buf.length := by
    rw [← hsA]; have := xgbi10_jd_ge 4 i { s with buf := s.buf ++ xgbi10T 1 }
    simp only [List.length_append, xgbi10T, eL 1 (by decide)] at this; exact this
  generalize hsB : xgbi10sB i sA = sB
  have lB1 : sB.buf.length ≤ sA.buf.length + 18 := by
    rw [← hsB]; unfold xgbi10sB; have := xgbi15_jd_len 8 i { sA with buf := sA.buf ++ xgbi10T 0 ++ Jit.branchFwdB (some 5) ++ xgbi10T 1 }
    simp only [List.length_append, xgbi10T, eL 1 (by decide), eL 0 (by decide), eBF] at this ⊢; omega
  have lB2 : sA.buf.length + 12 ≤ sB.buf.length := by
    rw [← hsB]; unfold xgbi10sB; have := xgbi10_jd_ge 8 i { sA with buf := sA.buf ++ xgbi10T 0 ++ Jit.branchFwdB (some 5) ++ xgbi10T 1 }
    simp only [List.length_append, xgbi10T, eL 1 (by decide), eL 0 (by decide), eBF] at this ⊢; omega
  generalize hsC : xgbi10sC (sA.buf.length + 5) sB = sC
  have lC : sC.buf.length = sB.buf.length := by
    rw [← hsC]; simp [xgbi10sC, xgbi10Set4]
  generalize hsF : xgbi10sF i sC = sF
  have lF : sF.buf.length ≤ sC.buf.length + 16 := by
    rw [← hsF]; unfold xgbi10sF
    have := xgbi15_jd_len 5 i { sC with buf := sC.buf ++ [0x48] ++ [0x99] ++ Jit.emitB 0 1 0xf7 7 false 1 0 ++ xgbi10T 2 }
    simp only [List.length_append, xgbi10T, eL 2 (by decide), eF7, List.length_cons, List.length_nil] at this ⊢; omega
  iintro #Hc #HR #HΦ HF K
  -- A
  iapply xgbi10_eA (E := E) (Φ := Φ) (pm := pm) (s := s) hR hrip hal hsl (by omega) $$ Hc HR HΦ HF
  iintro %f1 %⟨hR1, rip1, hk1⟩ HF
  iapply xgbi10_dP (E := E) (Φ := Φ) (pm := pm) (i := i) hR1 rip1 hal hsl
    (by simp only [List.length_append, eL 1 (by decide)]; omega) $$ Hc HR HΦ HF
  iintro %f2 %⟨hR2, rip2, hk2⟩ HF
  rw [show (Jit.jexec (Jit.deoptIf (some 4)) i { s with buf := s.buf ++ Jit.emitB 0 1 0x85 1 false 1 0 }).2 = sA by
    rw [← hsA]; rfl]
  -- B
  iapply xgbi10_eB1 (E := E) (Φ := Φ) (pm := pm) (s := sA) hR2 rip2 hal hsl (by omega) $$ Hc HR HΦ HF
  iintro %f3 %⟨hR3, rip3, hk3⟩ HF
  iapply xgbi10_bf (E := E) (Φ := Φ) (pm := pm) hR3 rip3 hal hsl
    (by simp only [List.length_append, eL 0 (by decide)]; omega) $$ Hc HR HΦ HF
  iintro %f4 %⟨hR4, rip4, hk4, hax⟩ HF
  iapply xgbi10_eB2 (E := E) (Φ := Φ) (pm := pm) (nz := sA.buf.length + 5) hR4 rip4
    (by rw [hax]; simp only [List.length_append, eL 0 (by decide)]) hal hsl
    (by simp only [List.length_append, eL 0 (by decide), eBF]; omega) $$ Hc HR HΦ HF
  iintro %f5 %⟨hR5, rip5, hk5, h55⟩ HF
  iapply xgbi10_dA (E := E) (Φ := Φ) (pm := pm) (i := i) (a0 := 0x40aabc#64) (a := 0x40aac7#64) (r := 13)
    (c := 8) (ca := 0x40aae3#64) (e := 0x40aaf4#64) (by decide) hR5 rip5 hal hsl
    (by simp only [List.length_append, eL 0 (by decide), eL 1 (by decide), eBF]; omega) $$ Hc HR HΦ HF
  iintro %f6 %⟨hR6, rip6, hk6⟩ HF
  rw [show (Jit.jexec (Jit.deoptIf (some 8)) i { sA with buf := (sA.buf ++ Jit.emitB 0 1 0x85 0 false 0 0 ++
      Jit.branchFwdB (some 5) ++ Jit.emitB 0 1 0x85 1 false 1 0) }).2 = sB by rw [← hsB]; rfl]
  -- C
  iapply xgbi10_C (E := E) (Φ := Φ) (nz := sA.buf.length + 5) hR6 rip6
    (by rw [hk6 5 (by decide) (by decide)]; exact h55) (by omega) $$ Hc HF
  iintro %f7 %⟨hR7, rip7, hk7⟩ HF
  rw [hsC]
  -- D, E
  iapply xgbi10_D (E := E) (Φ := Φ) (pm := pm) hR7 rip7 (by omega) $$ Hc HR HΦ HF
  iintro %f8 %⟨hR8, rip8, hk8⟩ HF
  iapply xgbi10_E (E := E) (Φ := Φ) (pm := pm) hR8 rip8 hal hsl (by simp; omega) $$ Hc HR HΦ HF
  iintro %f9 %⟨hR9, rip9, hk9⟩ HF
  -- F
  iapply xgbi10_eF (E := E) (Φ := Φ) (pm := pm) hR9 rip9 hal hsl
    (by simp only [List.length_append, eF7, List.length_cons, List.length_nil]; omega) $$ Hc HR HΦ HF
  iintro %f10 %⟨hR10, rip10, hk10⟩ HF
  iapply xgbi10_dA (E := E) (Φ := Φ) (pm := pm) (i := i) (a0 := 0x40abb0#64) (a := 0x40abbb#64) (r := 5)
    (c := 5) (ca := 0x40abd5#64) (e := 0x40abe5#64) (by decide) hR10 rip10 hal hsl
    (by simp only [List.length_append, eF7, eL 2 (by decide), List.length_cons, List.length_nil]; omega)
    $$ Hc HR HΦ HF
  iintro %f11 %⟨hR11, rip11, hk11⟩ HF
  rw [show (Jit.jexec (Jit.deoptIf (some 5)) i { sC with buf := (sC.buf ++ [0x48#8] ++ [0x99#8] ++
      Jit.emitB 0 1 0xf7 7 false 1 0 ++ Jit.emitB 0 1 0x85 2 false 2 0) }).2 = sF by rw [← hsF]; rfl]
  -- G
  iapply xgbi10_eG1 (E := E) (Φ := Φ) (pm := pm) (s := sF) hR11 rip11 hal hsl (by omega) $$ Hc HR HΦ HF
  iintro %f12 %⟨hR12, rip12, hk12⟩ HF
  iapply xgbi10_eG2 (E := E) (Φ := Φ) (pm := pm) hR12 rip12 hal hsl
    (by simp only [List.length_append, e63]; omega) $$ Hc HR HΦ HF
  iintro %f13 %⟨hR13, rip13, hk13⟩ HF
  iapply xgbi10_dA (E := E) (Φ := Φ) (pm := pm) (i := i) (a0 := 0x40ac24#64) (a := 0x40ac2f#64) (r := 5)
    (c := 5) (ca := 0x40ac49#64) (e := 0x40a791#64) (by decide) hR13 rip13 hal hsl
    (by simp only [List.length_append, e63, e39]; omega) $$ Hc HR HΦ HF
  iintro %f14 %⟨hR14, rip14, hk14⟩ HF
  have c12 : (f14 .GPR)[12]! = (f .GPR)[12]! := by
    rw [hk14 12 (by decide) (by decide), hk13 12 (by decide), hk12 12 (by decide), hk11 12 (by decide) (by decide),
      hk10 12 (by decide), hk9 12 (by decide), hk8 12 (by decide),
      hk7 12 (by decide) (by decide) (by decide) (by decide) (by decide), hk6 12 (by decide) (by decide),
      hk5 12 (by decide) (by decide), hk4 12 (by decide), hk3 12 (by decide), hk2 12 (by decide) (by decide),
      hk1 12 (by decide)]
  rw [xgbi10_sG_eq]
  iapply K $$ %f14 %⟨hR14, rip14, c12⟩
  iexact HF

end main

end SafeJIT.X86.Sep
