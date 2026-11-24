/-
`primary_postfix` (`0x402620`): the token's fields into registers (`0x402631`) and the dispatch
on its kind: number, string, or the chain keyword constants / `(` / `[` / `{` / identifier.
-/
import SafeJIT.X86.Sep.CompPPN

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

set_option hygiene false in
/-- The side goals of a load from the current token. -/
macro "ppo_ld" : tactic => `(tactic| all_goals first
  | (refine (?_ : Canonical _); simpa using (huser 0 (by simp)).canonical)
  | (refine (?_ : Mem.readable _ _ _); simpa using hdat.readable hfit rfl (off := 0) (by simp))
  | (refine (?_ : Mem.load _ _ _ = _); exact hdat.loadW hfit)
  | (refine (?_ : Mem.load _ _ _ = _); exact hdat.load4 hfit)
  | (refine (?_ : Mem.load _ _ _ = _); exact hdat.load8 hfit)
  | skip)

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.memcpy_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.global_index_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.mk_number_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.str_value_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.object_literal_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402631`: load the current token's fields and dispatch on its kind. -/
theorem ppo_body (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402631#64) (h3 : (f .GPR)[3]! = G0[7]!)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = G0[7]!) :
    ⊢ ppB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hG : f .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, S1, Q1, P21, #D1⟩ := tokAtX_eq.1 $$ T1
  have q40 : G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 := by bv_omega
  have q48 : G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 := by bv_omega
  have q56 : G0[7]! + 32#64 + 24#64 = G0[7]! + 56#64 := by bv_omega
  have q64 : G0[7]! + 32#64 + 32#64 = G0[7]! + 64#64 := by bv_omega
  have q72 : G0[7]! + 32#64 + 40#64 = G0[7]! + 72#64 := by bv_omega
  rw [q40, q48, q56, q64, q72, ptsN_eq_bytes 4 (G0[7]! + 32#64), ptsN_eq_bytes 8 (G0[7]! + 40#64),
    ptsN_eq_bytes 4 (G0[7]! + 48#64), ptsN_eq_bytes 8 (G0[7]! + 56#64),
    ptsN_eq_bytes 8 (G0[7]! + 64#64), ptsN_eq_bytes 4 (G0[7]! + 72#64)]
  xstep Hc with K1 (v := t1.kind)
  all_goals try rw [h7]
  ppo_ld
  xstep Hc with X1 (v := src + BitVec.ofNat 64 t1.off)
  all_goals try rw [h7]
  ppo_ld
  xstep Hc with N1 (v := BitVec.ofNat 32 t1.len)
  all_goals try rw [h7]
  ppo_ld
  xstep Hc with M1 (v := t1.num)
  all_goals try rw [h7]
  ppo_ld
  xstep Hc with S1 (v := t1.str)
  all_goals try rw [h7]
  ppo_ld
  xstep Hc with Q1 (v := BitVec.ofNat 32 t1.sb.length)
  all_goals try rw [h7]
  ppo_ld
  ihave K1 := ptsN_of_bytes $$ K1
  ihave X1 := ptsN_of_bytes $$ X1
  ihave N1 := ptsN_of_bytes $$ N1
  ihave M1 := ptsN_of_bytes $$ M1
  ihave S1 := ptsN_of_bytes $$ S1
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [← q40, ← q48, ← q56, ← q64, ← q72]
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 S1 Q1 P21 D1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  have k3 : (f .GPR)[3]! = G0[7]! := by ppm_r h3
  have k4 : (f .GPR)[4]! = G0[4]! - 120 := by ppm_r h4
  have k7 : (f .GPR)[7]! = G0[7]! := by ppm_r h7
  have w13 : BitVec.setWidth 64 (BitVec.ofNat 32 t1.len) = BitVec.ofNat 64 t1.len := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have w12 : BitVec.setWidth 64 (BitVec.ofNat 32 t1.sb.length) = BitVec.ofNat 64 t1.sb.length := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (ppm_num hal hn hsl hbs hinv hcfg hrip (by ppm_r k3) (by ppm_r k4) (by ppm_r k7))
      $$ HP HF Lo HW HGl HV HPs HN
  have s1 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i h1 h2
    have hk2 : t1.kind = 2#32 := by
      simp (disch := decide) only [gpr32, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self] at h2
      bv_decide
    icases D1 with (%hne | #Hb)
    · exact absurd hk2 hne
    iapply (ppn_str hal hn hsl hbs hinv (sb := t1.sb) (by omega) hcfg hrip (by ppm_r k3) (by ppm_r k4)
      (by ppm_r k7) (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, w12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])) $$ Hb HP HF Lo HW HGl HV HPs HN
  have c3 : (f .GPR)[3]! = G0[7]! := by ppm_r h3
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by ppm_r h4
  have c7 : (f .GPR)[7]! = G0[7]! := by ppm_r h7
  have c13 : (f .GPR)[13]! = BitVec.ofNat 64 t1.len := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, w13]
  have c14 : (f .GPR)[14]! = src + BitVec.ofNat 64 t1.off := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  iapply (pp_st_true hal hn hsl hbs hinv hcfg hrip c3 c4 c7) $$ HP HF Lo HW HGl HV HPs HN
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HF Lo HW HGl HV HPs HN
  iapply (pp_st_paren hal hn hsl hbs hsrc hinv hcfg2 hrip2 (by rw [hk2 3 (by decide), c3]) h42)
    $$ HP HF Lo HW HGl HV HPs HN
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ HF Lo HW HGl HV HPs HN
  iapply (pp_st_arr hal hn hsl hbs hsrc hinv hcfg3 hrip3
    (by rw [hk3 3 (by decide), hk2 3 (by decide), c3]) h43) $$ HP HF Lo HW HGl HV HPs HN
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ HF Lo HW HGl HV HPs HN
  have d : ∀ j ∈ calleeSaved, j ≠ 12 → (f4 .GPR)[j]! = (f .GPR)[j]! := by
    intro j hj h12
    rw [hk4 j hj, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h12), hk3 j hj, hk2 j hj]
  iapply (pp_st_obj hal hn hsl hbs hsrc hinv hcfg4 hrip4
    (by rw [d 3 (by decide) (by decide), c3]) h44) $$ HP HF Lo HW HGl HV HPs HN
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ HF Lo HW HGl HV HPs HN
  iapply (pp_st_kw hb1.1 hbs hsrc hn hal hsl (ppl_id hb1.1 hbs hn hal hsl hinv) hcfg5 hrip5
    (by rw [hk5 3 (by decide), d 3 (by decide) (by decide), c3]) h45
    (by rw [hk5 13 (by decide), d 13 (by decide) (by decide), c13])
    (by rw [hk5 14 (by decide), d 14 (by decide) (by decide), c14])) $$ HP HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
