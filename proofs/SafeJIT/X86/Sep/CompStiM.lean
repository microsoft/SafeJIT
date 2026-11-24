/-
`statement_inner` (`0x404080`): `if (cond) then ...` after the condition's `JMP_IF_FALSE`
(`0x40432d`): `++c->nest` and the `then` branch.
-/
import SafeJIT.X86.Sep.CompStiL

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40432d`: `p = c->fs->len - 2`, `++c->nest > 1000` (a syntax error), and the `then`
branch, with the condition's jump operand at `p` open. -/
theorem xst_if_body (hx : XsE pm' G0 src bs n tb) {e2 : Em} {p : Nat}
    (hX : e.Ext e2) (hs : e2.sp = e.sp) (hI : e2.Inv ((p, e.sp) :: (B ++ chOpn L e.sp)))
    (hl : e2.len = p + 2) (hC : ChCt e L)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40432d#64) (hG : XsG G0 (f .GPR)) :
    ⊢ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      xstFr E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗
      xstSt fa G0[7]! src bs s e2 ls L n tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hx' := hx
  obtain ⟨hpr', hal, hsl, hn, hbs, hsrc⟩ := hx'
  iintro #HS #HC #HΦ #Hsrc ⟨HF, Lo, H1, H39⟩ ⟨HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := xst_c2 $$ HC
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%hl', Hlen, KE⟩ := emAt_len $$ HE
  have h4 := hG.1
  have h13 := hG.2
  generalize hG' : f .GPR = Gr at *
  ihave Hfs : bytesAt (G0[7]! + 128#64) rwPerm (bytesOf 8 s) $$ [Hfs]
  · rw [ptsN_eq_bytes]; iexact Hfs
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h13]; first | pside | mside)
  have s1 := hgpr
  have t0 : (f .GPR)[0]! = s := by xsreg
  ihave Hlen : bytesAt (s + 24#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 e2.len)) $$ [Hlen]
  · rw [ptsN_eq_bytes]; iexact Hlen
  xstep Hc with Hlen (v := BitVec.ofNat 32 e2.len)
  all_goals try (rw [t0])
  all_goals try pside4
  have s2 := hgpr
  have r13 : (f .GPR)[13]! = G0[7]! := by
    simp (disch := decide) only [s2, s1, vector_set!_getElem!_ne]; exact h13
  have h1 : BitVec.ofNat 32 (n + 1) ≤ 1001#32 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; show n + 1 ≤ 1001; omega
  unfold nestAt
  rw [ptsN_eq_bytes 4 (G0[7]! + 136#64)]
  xstep Hc with HN (v := BitVec.ofNat 32 n)
  all_goals try (rw [h13])
  all_goals try pside4
  have s3 := hgpr
  xstep Hc
  have s4 := hgpr
  xstep Hc
  have s5 := hgpr
  have r13' : (f .GPR)[13]! = G0[7]! := by
    simp (disch := decide) only [s5, s4, s3, vector_set!_getElem!_ne]; exact h13
  xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 (n + 1)))
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, h13])
  all_goals try pside4
  · simp (disch := decide) only [gpr32, s5, s4, s3, vector_set!_getElem!_self,
      vector_set!_getElem!_ne]
    rw [ppr_inc]
    pside4
  have s6 := hgpr
  xstep Hc
  have s7 := hgpr
  xstep Hc
  have kk : ∀ i, i ≠ 0 → i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi hi3
    simp (disch := omega) only [hgpr, s7, s6, s5, s4, s3, s2, s1, vector_set!_getElem!_ne]
  have hG2 : XsG G0 (f .GPR) := ⟨(kk 4 (by decide) (by decide)).trans h4,
    (kk 13 (by decide) (by decide)).trans h13⟩
  split at hrip <;> rename_i hz <;>
    simp (disch := decide) only [gpr32, s6, s5, s4, s3, vector_set!_getElem!_self,
      vector_set!_getElem!_ne, Functions.RAX, ppr_inc] at hz
  · iapply xst_err hx hcfg (Or.inl hrip) hG2 $$ HC HΦ HV Lo H1 HW
  have hn1 : n + 1 ≤ 1000 := by
    have := ppr_le h1 hz; rw [BitVec.le_def] at this; simp at this; omega
  have q3 : (f .GPR)[3]! = BitVec.ofNat 64 p := by
    simp (disch := decide) only [hgpr, s7, s6, s5, s4, s3, s2, gpr32, vector_set!_getElem!_self,
      vector_set!_getElem!_ne]
    apply BitVec.eq_of_toNat_eq; simp; omega
  ihave HN := ptsN_of_bytes $$ HN
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hfs := ptsN_of_bytes $$ Hfs
  ihave HE := KE $$ Hlen
  clear s1 s2 s3 s4 s5 s6 s7 t0 r13 r13' kk
  -- `statement_inner(c)`
  ihave ⟨%w0, S0⟩ := xst_slot _ $$ H1
  clear hG'
  generalize hG3 : f .GPR = G3 at *
  have hs8 : G3[4]! - (8 : BitVec 64) = G0[4]! - 368 := by rw [hG2.1]; bv_omega
  xstep Hc
  have u1 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40435a#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [u1]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have c4 : (f .GPR)[4]! = G0[4]! - 368 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, u1]
    exact hs8
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, u1]
    exact hG2.2
  have c13 : (f .GPR)[13]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, u1]; exact hG2.2
  have c3 : (f .GPR)[3]! = BitVec.ofNat 64 p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, u1]; exact q3
  have hC2 : ChCt e2 L := hC.ext hX hs rfl
  rw [bytesOf_qword ra1]
  iapply xsc_sti (e := e2) (B := (p, e.sp) :: B) (L := L) (ls := ls) hx hcfg hrip c4 c7 hn1
    (by rw [hs]; exact hI) hC2 $$ HS HC HΦ Hsrc Lo S0 [HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX]
  · simp only [xstSt, pStX, nestAt]
    iframe
  iintro %f5 %⟨hX5, -⟩ Lo H1 HQ
  subst hra1
  unfold stPost
  icases HQ with ⟨%e3, %ls3, %L', %⟨X3, hs3, I3, hL3⟩, HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  rw [hs] at I3
  iapply xst_if_then (e3 := e3) (L' := L') (ls := ls3) hx (hX.trans X3) (hs3.trans hs) I3 hL3 hC
    hX5.1 hX5.2.1 (XsG.of_ret c13 hX5) ((hX5.2.2.2 3 (by decide)).trans c3)
    $$ HS HC HΦ Hsrc [HF Lo H1 H39] [HW HGl HV HP HN HTl HLp HX]
  · isplitl [HF]; · iexact HF
    isplitl [Lo]; · iexact Lo
    isplitl [H1]; · iexact H1
    iexact H39
  simp only [xstSt]
  iframe

end

end SafeJIT.X86.Sep
