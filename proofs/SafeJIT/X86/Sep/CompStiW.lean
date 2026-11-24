/-
`statement_inner` (`0x404080`): `for`: the skip loop's head (`0x4046bd`), by Löb induction.
-/
import SafeJIT.X86.Sep.CompStiV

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

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_pop_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.parse_prec_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.vd_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.free_rt.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.patch_jump_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_jump_back_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lb_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4046bd`: the skip loop: at depth 0 on the closing `)`, on to `0x404719`; else
`0x4046ce`. -/
theorem xfor_skip (hx : XsE pm' G0 src bs n tb) {e3 : Em} {cj : Option Nat} {tg : Nat}
    {qS : XLs} (hX : e.Ext e3) (hs3 : e3.sp = e.sp)
    (hI : e3.Inv (cj.toList.map (·, e.sp) ++ (B ++ chOpn L e.sp))) (hJ : e3.JT0 tg e.sp)
    (hC : ChCt e L) :
    ⊢ □ STIX -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ xlsOk src bs qS -∗ xforSkH E Φ ra dq' pm' fa src bs s e B L ls n tb G0 e3 cj tg qS := by
  iintro #HS #PP #HC #HΦ #Hsrc #HO
  iloeb as IH
  iintro %f %d %⟨hcfg, hrip, hR, -⟩ HR H6 ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c4 $$ HC
  unfold pStX
  icases HP with ⟨HT, HPr⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, H1t, H2t⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%ht1, K0, P1, K2, K3, K4, K5, K6, K7, P2, KD⟩ := tokAtX_eq.1 $$ H1t
  have h13 := hR.1.2
  generalize hG' : f .GPR = Gr at *
  have q14 : gpr32 f 14 = Gr[14]!.setWidth 32 := by simp only [gpr32, hG']
  xstep Hc
  ihave K : ∀ f', ⌜Cfg f' ∧ XfRg G0 qS tg cj (f' .GPR) ∧
        (f' .RIP = 0x4046ce#64 ∨ (f' .RIP = 0x404719#64 ∧ (f' .GPR)[14]!.setWidth 32 = 0))⌝ -∗
      ptsN (G0[7]! + 32#64) (.own 1) rwPerm 4 t1.kind -∗
      ptsN (G0[7]! + 32#64 + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t1.off) -∗
      ptsN (G0[7]! + 32#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t1.len) -∗
      WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}
    $$ [HR H6 HW HGl HV HN HTl HLp HX HL H2t HPr P1 K4 K5 K6 K7 P2 KD]
  · iintro %f' %⟨hc', hg', hr'⟩ K0 K2 K3
    ihave H1t := tkX_close ht1 $$ K0 P1 K2 K3 K4 K5 K6 K7 P2 KD
    ihave HT := cTkX_intro $$ HL H1t H2t
    ihave HSt : xstSt fa G0[7]! src bs s e3 ls L n tb $$ [HW HGl HV HT HPr HN HTl HLp HX]
    · simp only [xstSt, pStX]; iframe
    rcases hr' with hr' | ⟨hr', h14'⟩
    · iapply xfor_ce hx hc' hr' hg' $$ HC HΦ Hsrc IH HR H6 HSt
    · icases HR with ⟨HF, Lo, H1, HsS, HsT, W8, H56, H561⟩
      iapply xfor_body hx hX hs3 hI hJ hC hc' hr' hg'.1 hg'.2.1 hg'.2.2.1 hg'.2.2.2.1
        hg'.2.2.2.2 h14' $$ HS PP HC HΦ Hsrc HF Lo H1 HO HsS HsT W8 H6 H56 H561 HSt
  rw [show G0[7]! + 32#64 + 16#64 = G0[7]! + 48#64 by bv_omega,
    show G0[7]! + 32#64 + 8#64 = G0[7]! + 40#64 by bv_omega]
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64), ptsN_eq_bytes 4 (G0[7]! + 48#64),
    ptsN_eq_bytes 8 (G0[7]! + 40#64)]
  xstep Hc
  have hR1 : XfRg G0 qS tg cj (f .GPR) := by xfrg
  split at hrip
  · iapply K $$ %f %⟨hcfg, hR1, Or.inl hrip⟩ K0 K2 K3
  rename_i hz
  simp only [q14] at hz
  have hz0 : Gr[14]!.setWidth 32 = 0 := by revert hz; generalize Gr[14]! = x; bv_decide
  clear hz q14
  xstep Hc with K0 (v := t1.kind)
  all_goals try (rw [h13])
  all_goals try pside4
  xstep Hc
  xstep Hc
  xstep Hc
  have hR2 : XfRg G0 qS tg cj (f .GPR) := by xfrg
  have k14 : (f .GPR)[14]!.setWidth 32 = 0 := by xsreg; exact hz0
  split at hrip
  rotate_left
  · iapply K $$ %f %⟨hcfg, hR2, Or.inl hrip⟩ K0 K2 K3
  clear hR1 hgpr hz0
  have m13 := hR2.1.2
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with K3 (v := BitVec.ofNat 32 t1.len)
  all_goals try (rw [m13])
  all_goals try pside4
  xstep Hc
  have hR3 : XfRg G0 qS tg cj (f .GPR) := by xfrg
  have k14b : (f .GPR)[14]!.setWidth 32 = 0 := by rw [hgpr]; exact k14
  split at hrip
  · iapply K $$ %f %⟨hcfg, hR3, Or.inl hrip⟩ K0 K2 K3
  clear hR2 hgpr k14
  have n13 := hR3.1.2
  generalize hG3 : f .GPR = G3 at *
  xstep Hc with K2 (v := src + BitVec.ofNat 64 t1.off)
  all_goals try (rw [n13])
  all_goals try mside
  have h0 : (f .GPR)[0]! = src + BitVec.ofNat 64 t1.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  ihave Hs := lx_cstr $$ Hsrc
  xstep Hc with Hs (v := (bs ++ [0]).getD t1.off 0)
  all_goals try rw [h0]
  · exact (huser t1.off (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit rfl (by simp; omega)
  xstep Hc
  have hR4 : XfRg G0 qS tg cj (f .GPR) := by xfrg
  have k14' : (f .GPR)[14]!.setWidth 32 = 0 := by xsreg; exact k14b
  split at hrip
  · iapply K $$ %f %⟨hcfg, hR4, Or.inl hrip⟩ K0 K2 K3
  · iapply K $$ %f %⟨hcfg, hR4, Or.inr ⟨hrip, k14'⟩⟩ K0 K2 K3

end

end SafeJIT.X86.Sep
