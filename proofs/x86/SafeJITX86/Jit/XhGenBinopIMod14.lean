/-
`gen_binop`, integer path, MOD (`op = 12`): `spec_holds xgbi11_mod_spec`, from `0x40dd73` to the
shared tail `0x40dc91`.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIMod14a
import SafeJITX86.Jit.XhGenBinopIH4

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section main
variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds xgbi11_mod_spec := by
  have e3 : ∀ (w opc reg rm : Nat), (w, opc, reg, rm) ∈ [(1, 0x85, 1, 1), (1, 0x89, 0, 0xb), (1, 0xf7, 7, 1),
      (1, 0x85, 2, 2), (1, 0x85, 0xb, 0xb), (1, 0x89, 2, 0)] → (Jit.emitB 0 w opc reg false rm 0).length = 3 := by
    intro w opc reg rm h
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, _root_.or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have l1 := e3 1 0x85 1 1 (by simp)
  have l2 := e3 1 0x89 0 0xb (by simp)
  have l3 := e3 1 0xf7 7 1 (by simp)
  have l4 := e3 1 0x85 2 2 (by simp)
  have l5 := e3 1 0x85 0xb 0xb (by simp)
  have l6 := e3 1 0x89 2 0 (by simp)
  have eBF : (Jit.branchFwdB (some 5)).length = 6 := by decide
  rw [xgbi11_mmod]
  dsimp only
  generalize hsA : xgbi11dA i s = sA
  have lA1 : sA.buf.length ≤ s.buf.length + 9 := by
    rw [← hsA]; have := xgbi15_jd_len 4 i { s with buf := s.buf ++ Jit.emitB 0 1 0x85 1 false 1 0 }
    simp only [List.length_append, l1] at this; exact this
  have lA2 : s.buf.length + 3 ≤ sA.buf.length := by
    rw [← hsA]; have := xgbi11_dlen 4 i { s with buf := s.buf ++ Jit.emitB 0 1 0x85 1 false 1 0 }
    simp only [List.length_append, l1] at this; exact this
  generalize hL1 : sA.buf ++ Jit.emitB 0 1 0x89 0 false 0xb 0 ++ [0x48] ++ [0x99] ++
    Jit.emitB 0 1 0xf7 7 false 1 0 ++ Jit.emitB 0 1 0x85 2 false 2 0 = L1
  have lL1 : L1.length = sA.buf.length + 11 := by
    rw [← hL1]; simp only [List.length_append, l2, l3, l4, List.length_cons, List.length_nil]
  generalize hsB : xgbi11dB i { sA with buf := L1 } = sB
  have lB1 : L1.length + 9 ≤ sB.buf.length := by
    rw [← hsB]; unfold xgbi11dB
    have := xgbi11_dlen 8 i { sA with buf := L1 ++ Jit.branchFwdB (some 5) ++ Jit.emitB 0 1 0x85 0xb false 0xb 0 }
    simp only [List.length_append, l5, eBF] at this ⊢; omega
  have lB2 : sB.buf.length ≤ L1.length + 15 := by
    rw [← hsB]; unfold xgbi11dB
    have := xgbi15_jd_len 8 i { sA with buf := L1 ++ Jit.branchFwdB (some 5) ++ Jit.emitB 0 1 0x85 0xb false 0xb 0 }
    simp only [List.length_append, l5, eBF] at this ⊢; omega
  have lC : (xgbi11sC (L1.length + 2) sB).buf.length = sB.buf.length := by
    simp [xgbi11sC, xgbi11Set4]
  iintro #Hc #HR #HΦ HF K
  -- deoptIf S on `TEST RCX RCX`
  iapply xgbi11_eb (E := E) (Φ := Φ) (pm := pm) (s := s) (l := []) (a := 0x40dd73#64) (c := 0x40dd8f#64)
    (rm := 1) (w := 1) (opc := 0x85) (reg := 1) (mb := false)
    (by simp [xgbi11EB]) hR hrip (by simp) hal hsl (by omega) $$ Hc HR HΦ HF
  iintro %f1 %⟨hR1, rip1, hk1, -⟩ HF
  iapply xgbi11_gl (E := E) (Φ := Φ) (a := 0x40dd94#64) (r := 5) (p1 := 7) (p2 := 8) (e := 0x40dd9e#64)
    (by simp [xgbi11GL]) hR1 (by rw [rip1]; rfl) hsl $$ Hc HF
  iintro %f2 %⟨hR2, rip2, hk2, h52⟩ HF
  iapply xgbi15_dc (E := E) (Φ := Φ) (pm := pm) (i := i) (a0 := 0x40dd94#64) (a := 0x40dd9e#64) (r := 5)
    (c := 4) (ca := 0x40ddb8#64) (e := 0x40ddc8#64) (by decide) hR2 rip2 h52 hal hsl
    (by simp only [List.length_append, l1]; omega) $$ Hc HR HΦ HF
  iintro %f3 %⟨hR3, rip3, hk3⟩ HF
  rw [show (Jit.jexec (Jit.deoptIf (some 4)) i { s with buf := s.buf ++ Jit.emitB 0 1 0x85 1 false 1 0 }).2 = sA by
    rw [← hsA]; rfl]
  -- `MOV R11 RAX`, `CQO`, `IDIV RCX`, `TEST RDX RDX`
  iapply xgbi11_eb (E := E) (Φ := Φ) (pm := pm) (s := sA) (l := []) (a := 0x40ddc8#64) (c := 0x40dde1#64)
    (rm := 0xb) (w := 1) (opc := 0x89) (reg := 0) (mb := false)
    (by simp [xgbi11EB]) hR3 rip3 (by simp) hal hsl (by omega) $$ Hc HR HΦ HF
  iintro %f4 %⟨hR4, rip4, hk4, -⟩ HF
  iapply xgbi14m_seg (E := E) (Φ := Φ) (pm := pm) (s := { sA with buf := sA.buf ++ Jit.emitB 0 1 0x89 0 false 0xb 0 })
    hR4 (by rw [rip4]; rfl) hal hsl (by simp only [List.length_append, l2]; omega) $$ Hc HR HΦ HF
  iintro %f5 %⟨hR5, rip5, hk5⟩ HF
  iapply xgbi11_eb (E := E) (Φ := Φ) (pm := pm)
    (s := { sA with buf := (sA.buf ++ Jit.emitB 0 1 0x89 0 false 0xb 0 ++ [0x48] ++ [0x99] ++
        Jit.emitB 0 1 0xf7 7 false 1 0) }) (l := [1#64, 0#64]) (a := 0x40de3f#64) (c := 0x40de5b#64)
    (rm := 2) (w := 1) (opc := 0x85) (reg := 2) (mb := false)
    (by simp [xgbi11EB]) hR5 rip5 (by simp) hal hsl
    (by simp only [List.length_append, l2, l3, List.length_cons, List.length_nil]; omega) $$ Hc HR HΦ HF
  iintro %f6 %⟨hR6, rip6, hk6, -⟩ HF
  iapply xgbi11_ad (E := E) (Φ := Φ) (s := { sA with buf := L1 }) (a := 0x40de60#64) (e := 0x40de64#64)
    (by simp [xgbi11AD]) hR6 (by rw [rip6]; rfl) $$ Hc [HF]
  · rw [← hL1]; iexact HF
  iintro %f7 %⟨hR7, rip7, hk7⟩ HF
  -- `branchFwd NE`, `TEST R11 R11`, deoptIf S
  iapply xgbi11_bf (E := E) (Φ := Φ) (pm := pm) (s := { sA with buf := L1 }) (l := []) (a := 0x40de64#64)
    (c := 0x40de6c#64) (e := 0x40de71#64) (by simp [xgbi11BF]) hR7 rip7 (by simp) hal hsl
    (by simp only [List.length_append]; omega) $$ Hc HR HΦ HF
  iintro %f8 %⟨hR8, rip8, hk8, h08⟩ HF
  iapply xgbi11_eb (E := E) (Φ := Φ) (pm := pm) (s := { sA with buf := L1 ++ Jit.branchFwdB (some 5) })
    (l := []) (a := 0x40de71#64) (c := 0x40de8f#64)
    (rm := 0xb) (w := 1) (opc := 0x85) (reg := 0xb) (mb := true) (by simp [xgbi11EB]) hR8 rip8 (by simp) hal hsl
    (by simp only [List.length_append, eBF]; omega) $$ Hc HR HΦ HF
  iintro %f9 %⟨hR9, rip9, hk9, h59⟩ HF
  simp only [↓reduceIte] at h59
  iapply xgbi11_gl (E := E) (Φ := Φ) (a := 0x40de94#64) (r := 13) (p1 := 0) (p2 := 2) (e := 0x40de9d#64)
    (by simp [xgbi11GL]) hR9 (by rw [rip9]; rfl) hsl $$ Hc HF
  iintro %f10 %⟨hR10, rip10, hk10, h1310⟩ HF
  iapply xgbi15_dc (E := E) (Φ := Φ) (pm := pm) (i := i) (a0 := 0x40de94#64) (a := 0x40de9d#64) (r := 13)
    (c := 8) (ca := 0x40deb9#64) (e := 0x40deca#64) (by decide) hR10 rip10 h1310 hal hsl
    (by simp only [List.length_append, eBF, l5]; omega) $$ Hc HR HΦ HF
  iintro %f11 %⟨hR11, rip11, hk11⟩ HF
  -- patch the forward branch
  iapply xgbi11_C (E := E) (Φ := Φ) (s := sB) (nz := L1.length + 2) (a0 := 0x40deca#64) (L := 0x40ded7#64)
    (e := 0x40deef#64) (by simp [xgbi11PL]) hR11 rip11
    (by rw [hk11 5 (by decide), hk10 5 (by decide) (by decide) (by decide) (by decide), h59, h08])
    (by omega) $$ Hc [HF]
  · rw [← hsB]; unfold xgbi11dB; iexact HF
  iintro %f12 %⟨hR12, rip12, hk12⟩ HF
  iapply xgbi11_fin (E := E) (Φ := Φ) (pm := pm) (s := xgbi11sC (L1.length + 2) sB) hR12 rip12 hal hsl
    (by omega) $$ Hc HR HΦ HF
  iintro %f13 %⟨hR13, rip13, hk13⟩ HF
  have c12 : (f13 .GPR)[12]! = (f .GPR)[12]! := by
    rw [hk13 12 (by decide) (by decide), hk12 12 (by decide) (by decide) (by decide) (by decide) (by decide),
      hk11 12 (by decide), hk10 12 (by decide) (by decide) (by decide) (by decide),
      hk9 12 (by decide) (by decide), hk8 12 (by decide), hk7 12 (by decide), hk6 12 (by decide) (by decide),
      hk5 12 (by decide), hk4 12 (by decide) (by decide), hk3 12 (by decide),
      hk2 12 (by decide) (by decide) (by decide) (by decide), hk1 12 (by decide) (by decide)]
  iapply K $$ %f13 %⟨hR13, rip13, c12⟩
  iexact HF

end main

end SafeJIT.X86.Sep
