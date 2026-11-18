/-
`gen_binop`, integer path, MUL (`op = 10`): `spec_holds xgbi11_mul_spec`.
-/
import SafeJITX86.Jit.XhGenBinopIH4

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section lens
variable [G : EngineGS]

theorem xgbi11_cv {P Q : IP} (h : P = Q) : P ⊢ Q := h ▸ .rfl

theorem xgbi11_lA (i : Jit.JIn) (s : Jit.JS) : (xgbi11mA i s).buf.length ≤ s.buf.length + 26 := by
  unfold xgbi11mA
  have h1 := xgbi15_jd_len 0 i
    { s with buf := s.buf ++ Jit.emitB 0 1 0x89 0 false 2 0 ++ Jit.emitB 0 0 0xfaf 2 false 1 0 }
  have := xp_emitB_len 0 1 0x89 0 false 2 0
  have := xp_emitB_len 0 0 0xfaf 2 false 1 0
  simp only [List.length_append] at h1; omega

theorem xgbi11_lB (i : Jit.JIn) (t : Jit.JS) :
    t.buf.length + 6 ≤ (xgbi11mB i t).buf.length ∧ (xgbi11mB i t).buf.length ≤ t.buf.length + 32 := by
  unfold xgbi11mB
  have h1 := xgbi15_jd_len 8 i
    { t with buf := t.buf ++ Jit.branchFwdB (some 5) ++ Jit.emitB 0 1 0x89 0 false 0xb 0 ++
      Jit.emitB 0 0 9 1 false 0xb 0 }
  have h2 := xgbi11_dlen 8 i
    { t with buf := t.buf ++ Jit.branchFwdB (some 5) ++ Jit.emitB 0 1 0x89 0 false 0xb 0 ++
      Jit.emitB 0 0 9 1 false 0xb 0 }
  have := xp_emitB_len 0 1 0x89 0 false 0xb 0
  have := xp_emitB_len 0 0 9 1 false 0xb 0
  have h6 : (Jit.branchFwdB (some 5)).length = 6 := by simp [Jit.branchFwdB, Jit.le32]
  simp only [List.length_append] at h1 h2; omega

theorem xgbi11_bfl : (Jit.branchFwdB (some 5)).length = 6 := by simp [Jit.branchFwdB, Jit.le32]

end lens

set_option hygiene false in
/-- The membership side goal of an emit block / `deopt_if` site, found by `a`. -/
macro "xgbi11_mem" : tactic => `(tactic| (
  simp only [xgbi11EB, xgbiDP, xgbiDA, xgbi11BF, xgbi11AD, xgbi11GL, xgbi11PL, List.cons_append, List.nil_append]
  repeat (first | exact List.mem_cons_self | refine List.mem_cons_of_mem _ ?_)))

set_option hygiene false in
/-- A buffer length side goal. -/
macro "xgbi11_ln" : tactic => `(tactic| (
  simp only [List.length_append, List.length_cons, List.length_nil, xgbi11_bfl] at *
  have := xp_emitB_len 0 1 0x89 0 false 2 0
  have := xp_emitB_len 0 0 0xfaf 2 false 1 0
  have := xp_emitB_len 0 0 0x85 2 false 2 0
  have := xp_emitB_len 0 1 0x89 0 false 0xb 0
  have := xp_emitB_len 0 0 9 1 false 0xb 0
  have := xp_emitB_len 0 1 0x85 1 false 1 0
  have := xp_emitB_len 0 1 0xf7 7 false 1 0
  have := xp_emitB_len 0 1 0x85 2 false 2 0
  have := xp_emitB_len 0 1 0x85 0xb false 0xb 0
  omega))

section main
variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
spec_holds xgbi11_mul_spec := by
  rw [xgbi11_mmul]
  simp only []
  have lA := xgbi11_lA i s
  have hR0 := hR
  iintro #Hc #HR #HΦ HF K
  -- MOV RDX RAX; IMUL RDX RCX
  iapply (xgbi11_eb (l := []) ?ha hR hrip (by simp) hal hsl (by omega)) $$ Hc HR HΦ HF
  case ha => xgbi11_mem
  iintro %f1 %⟨hR1, hrip1, hk1, -⟩ HF
  simp only [BitVec.reduceAdd] at hrip1
  iapply (xgbi11_eb ?ha hR1 hrip1 (by simp) hal hsl (by xgbi11_ln)) $$ Hc HR HΦ HF
  case ha => xgbi11_mem
  iintro %f2 %⟨hR2, hrip2, hk2, -⟩ HF
  simp only [BitVec.reduceAdd] at hrip2
  -- deoptIf O
  iapply (xgbi11_gl4 hR2 hrip2 hsl) $$ Hc HF
  iintro %f3 %⟨hR3, hrip3, hk3, hr3⟩ HF
  iapply (xgbi15_dc (i := i) ?ha hR3 hrip3 hr3 hal hsl (by xgbi11_ln)) $$ Hc HR HΦ HF
  case ha => xgbi11_mem
  iintro %f4 %⟨hR4, hrip4, hk4⟩ HF
  ihave HF := xgbi11_cv (P := xgboF sp j p pmp dq os [] (Jit.jexec (Jit.deoptIf (some 0)) i
    { s with buf := s.buf ++ Jit.emitB 0 1 0x89 0 false 2 0 ++ Jit.emitB 0 0 0xfaf 2 false 1 0 }).2)
    (Q := xgboF sp j p pmp dq os [] (xgbi11mA i s)) rfl $$ HF
  -- TEST RDX RDX; nz ← branchFwd NE
  iapply (xgbi11_eb (l := []) ?ha hR4 hrip4 (by simp) hal hsl (by omega)) $$ Hc HR HΦ HF
  case ha => xgbi11_mem
  iintro %f5 %⟨hR5, hrip5, hk5, -⟩ HF
  simp only [BitVec.reduceAdd] at hrip5
  iapply (xgbi11_bf ?ha hR5 hrip5 (by simp) hal hsl (by xgbi11_ln)) $$ Hc HR HΦ HF
  case ha => xgbi11_mem
  iintro %f6 %⟨hR6, hrip6, hk6, hax⟩ HF
  -- MOV T0 RAX (mov ebp, eax); add rsp, 0x20; OR T0 RCX
  iapply (xgbi11_eb ?ha hR6 hrip6 (by simp) hal hsl (by xgbi11_ln)) $$ Hc HR HΦ HF
  case ha => xgbi11_mem
  iintro %f7 %⟨hR7, hrip7, hk7, hm7⟩ HF
  simp only [BitVec.reduceAdd] at hrip7
  simp only [ite_true, ite_false, Bool.false_eq_true, ↓reduceIte] at hm7
  iapply (xgbi11_ad ?ha hR7 hrip7) $$ Hc HF
  case ha => xgbi11_mem
  iintro %f8 %⟨hR8, hrip8, hk8⟩ HF
  iapply (xgbi11_eb (l := []) ?ha hR8 hrip8 (by simp) hal hsl (by xgbi11_ln)) $$ Hc HR HΦ HF
  case ha => xgbi11_mem
  iintro %f9 %⟨hR9, hrip9, hk9, hm9⟩ HF
  simp only [BitVec.reduceAdd] at hrip9
  simp only [ite_true, ite_false, Bool.false_eq_true, ↓reduceIte] at hm9
  -- deoptIf S
  iapply (xgbi11_gl ?ha hR9 hrip9 hsl) $$ Hc HF
  case ha => xgbi11_mem
  iintro %f10 %⟨hR10, hrip10, hk10, hr10⟩ HF
  iapply (xgbi15_dc (i := i) ?ha hR10 hrip10 hr10 hal hsl (by xgbi11_ln)) $$ Hc HR HΦ HF
  case ha => xgbi11_mem
  iintro %f11 %⟨hR11, hrip11, hk11⟩ HF
  ihave HF := xgbi11_cv (P := xgboF sp j p pmp dq os [] (Jit.jexec (Jit.deoptIf (some 8)) i
    { (xgbi11mA i s) with buf := ((xgbi11mA i s).buf ++ Jit.emitB 0 0 0x85 2 false 2 0 ++ Jit.branchFwdB (some 5) ++
      Jit.emitB 0 1 0x89 0 false 0xb 0 ++ Jit.emitB 0 0 9 1 false 0xb 0) }).2) (Q := xgboF sp j p pmp dq os []
    (xgbi11mB i { (xgbi11mA i s) with buf := (xgbi11mA i s).buf ++ Jit.emitB 0 0 0x85 2 false 2 0 })) rfl $$ HF
  -- patchHere nz
  have lB := xgbi11_lB i { (xgbi11mA i s) with buf := (xgbi11mA i s).buf ++ Jit.emitB 0 0 0x85 2 false 2 0 }
  iapply (xgbi11_C (nz := ((xgbi11mA i s).buf ++ Jit.emitB 0 0 0x85 2 false 2 0).length + 2)
    ?hL hR11 hrip11
    (by
      rw [hk11 5 (by decide), hk10 5 (by decide) (by decide) (by decide) (by decide), hm9,
        hk8 5 (by decide), hm7, hax])
    (by simp only [List.length_append] at lB ⊢; omega)) $$ Hc HF
  case hL => xgbi11_mem
  iintro %f12 %⟨⟨hcfg, h4c, h3c⟩, hrip, hk12⟩ HF
  xstep Hc
  -- MOV RAX RDX; pop r11; pop rbp; jmp 0x40a791
  iapply (xgbi11_fin ⟨hcfg, by rw [hgpr]; exact h4c, by rw [hgpr]; exact h3c⟩ hrip hal hsl
    (by simp only [xgbi11sC, xgbi11Set4, List.length_set, List.length_append] at lB ⊢; xgbi11_ln)) $$ Hc HR HΦ HF
  iintro %f14 %⟨hR14, hrip14, hk14⟩ HF
  iapply K $$ %f14 %⟨hR14, hrip14, by
    rw [hk14 12 (by decide) (by decide), hgpr, hk12 12 (by decide) (by decide) (by decide) (by decide) (by decide),
      hk11 12 (by decide), hk10 12 (by decide) (by decide) (by decide) (by decide),
      hk9 12 (by decide) (by decide), hk8 12 (by decide), hk7 12 (by decide) (by decide), hk6 12 (by decide),
      hk5 12 (by decide) (by decide), hk4 12 (by decide), hk3 12 (by decide) (by decide),
      hk2 12 (by decide) (by decide), hk1 12 (by decide) (by decide)]⟩
  iexact HF

end main

end SafeJIT.X86.Sep
