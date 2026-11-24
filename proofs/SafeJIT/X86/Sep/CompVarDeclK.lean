/-
`var_declaration` (`0x4038d0`): after the name, `=` starts an initializer (`0x4038fb`); otherwise
the variable is declared (`0x40390a`).
-/
import SafeJIT.X86.Sep.CompVarDeclJ
import SafeJIT.X86.Sep.CompVarDeclC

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
  {opn : List (Nat × Nat)} {ls0 : List Loc} {n : Nat} {tb : BitVec 8} {G0 : Vector (BitVec 64) 16}
  {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.declare_local_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.global_index_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x40390a`: a declaration without initializer, as a local or a global. -/
theorem xvd_disp (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * vdS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    {e : Em} {ls : List Loc} {p : Addr} {nm : List Byte} (hnm : nm.length < 2 ^ 31)
    (hok : StOk e0 e opn) (hls : ls0 <+: ls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40390a#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 88) (hG : VdG G0 (f .GPR)) (h5 : (f .GPR)[5]! = p) :
    ⊢ codeAt 0x4038d0#64 xvdCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ xvdH E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ □ cstrQ p .discard rwPerm nm -∗
      xvdFr E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ xvdLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗ tlAt s tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #IH #Hnm HF Lo HW HGl HV HP HN HTl
  generalize hG0 : f .GPR = Gr at *
  have h3 : Gr[3]! = G0[7]! := hG.1
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h3])
  all_goals try mside
  have hG1 : VdG G0 (f .GPR) := by xvdg
  have g4 : (f .GPR)[4]! = G0[4]! - 88 := by xvdreg; exact h4
  have g5 : (f .GPR)[5]! = p := by xvdreg; exact h5
  have g0 : (f .GPR)[0]! = s := by xvdreg
  clear hgpr
  generalize hG1' : f .GPR = G1 at *
  unfold tlAt
  rw [ptsN_eq_bytes 1 (s + 24668#64)]
  xstep Hc with HTl (v := tb)
  all_goals try rw [g0]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simpa [bytesOf] using (hdat.load1 (i := 0) (by simp [bytesOf])))
  all_goals try (simpa using hdat.readable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  rw [← ptsN_eq_bytes]
  xstep Hc
  have hG2 : VdG G0 (f .GPR) := by first | (rw [hgpr]; exact hG1) | exact hG1 | xvdg
  have k4 : (f .GPR)[4]! = G0[4]! - 88 := by
    first | (rw [hgpr]; exact g4) | exact g4 | (xvdreg; exact g4)
  have k5 : (f .GPR)[5]! = p := by
    first | (rw [hgpr]; exact g5) | exact g5 | (xvdreg; exact g5)
  have k0 : (f .GPR)[0]! = s := by
    first | (rw [hgpr]; exact g0) | exact g0 | (xvdreg; exact g0)
  rw [← ptsN_eq_bytes]
  ihave HP : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  split at hrip
  · iapply xvd_glob hpr' hal hsl hbs hnm hok hls hcfg hrip k4 hG2 k5 k0
      $$ Hc HC HΦ Hsrc IH Hnm HF Lo HW HGl HV HP HN HTl
  · iapply xvd_ec hpr' hal hsl hbs hnm hok hls hcfg hrip k4 hG2 k5
      $$ Hc HC HΦ Hsrc IH Hnm HF Lo HW HGl HV HP HN HTl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x4038fb` (RBP = the name): `=` starts an initializer. -/
theorem xvd_chk (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * vdS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) (hn : n ≤ 1000)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
    {e : Em} {ls : List Loc} {p : Addr} {nm : List Byte} (hnm : nm.length < 2 ^ 31)
    (hok : StOk e0 e opn) (hls : ls0 <+: ls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4038fb#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 88) (hG : VdG G0 (f .GPR)) (h5 : (f .GPR)[5]! = p) :
    ⊢ codeAt 0x4038d0#64 xvdCode -∗ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗
      □ xvdH E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ □ cstrQ p .discard rwPerm nm -∗
      xvdFr E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ xvdLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗ tlAt s tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #PP #HC #HΦ #Hsrc #IH #Hnm HF Lo HW HGl HV HP HN HTl
  generalize hG0 : f .GPR = Gr at *
  have h3 : Gr[3]! = G0[7]! := hG.1
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iunfold cTkX at HT
  icases HT with ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩
  ihave ⟨%hb, K1, X1, N1, T1⟩ := xvd_tk $$ T1
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64), ptsN_eq_bytes 4 (G0[7]! + 48#64),
    ptsN_eq_bytes 8 (G0[7]! + 40#64)]
  xstep Hc with K1 (v := t1.kind)
  all_goals try rw [h3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  xstep Hc
  xstep Hc
  xstep Hc
  have hG1 : VdG G0 (f .GPR) := by xvdg
  have g4 : (f .GPR)[4]! = G0[4]! - 88 := by xvdreg; exact h4
  have g3 : (f .GPR)[3]! = G0[7]! := by xvdreg; exact h3
  have g5 : (f .GPR)[5]! = p := by xvdreg; exact h5
  clear hgpr
  -- the shared exit: put the token back and return
  have hexit : ∀ f1 : Regs, Cfg f1 → f1 .RIP = 0x40390a#64 → (f1 .GPR)[4]! = G0[4]! - 88 →
      VdG G0 (f1 .GPR) → (f1 .GPR)[5]! = p →
      ⊢ codeAt 0x4038d0#64 xvdCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
        □ xvdH E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ □ cstrQ p .discard rwPerm nm -∗ ptsN (G0[7]! + 32#64) (.own 1) rwPerm 4 t1.kind -∗
        ptsN (G0[7]! + 40#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t1.off) -∗
        ptsN (G0[7]! + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t1.len) -∗
        (ptsN (G0[7]! + 32#64) (.own 1) rwPerm 4 t1.kind -∗
          ptsN (G0[7]! + 40#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t1.off) -∗
          ptsN (G0[7]! + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t1.len) -∗
          tokAtX (G0[7]! + 32#64) src bs t1) -∗
        lxAt G0[7]! src bs o ln -∗ tokAtX (G0[7]! + 80#64) src bs t2 -∗
        ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗ lcAt s ls e.nlocals -∗
        xvdFr E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ xvdLo G0 n -∗ rtWorld -∗
        globalsInv -∗ cpVarsF fa -∗ nestAt G0[7]! n -∗ tlAt s tb -∗
        WP (AExpr.run f1) @ Stuckness.NotStuck; E {{ Φ }} := by
    intro f1 hcfg1 hrip1 h41 hG1 h51
    iintro #Hc #HC #HΦ #Hsrc #IH #Hnm K1 X1 N1 T1 HL T2 Hfs HE Hcs Hlc HF Lo HW HGl HV HN HTl
    ihave T1 := T1 $$ K1 X1 N1
    ihave HT := cTkX_intro $$ HL T1 T2
    ihave HP : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX; iframe
    iapply xvd_disp hpr' hal hsl hbs hnm hok hls hcfg1 hrip1 h41 hG1 h51 $$ Hc HC HΦ Hsrc IH Hnm HF Lo
      HW HGl HV HP HN HTl
  split at hrip
  rotate_left
  · rw [← ptsN_eq_bytes, ← ptsN_eq_bytes, ← ptsN_eq_bytes]
    iapply hexit f hcfg hrip g4 hG1 g5 $$ Hc HC HΦ Hsrc IH Hnm K1 X1 N1 T1 HL T2 Hfs HE Hcs Hlc HF Lo HW HGl HV HN HTl
  generalize hG1' : f .GPR = G1 at *
  xstep Hc with N1 (v := BitVec.ofNat 32 t1.len)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  xstep Hc
  have hG2 : VdG G0 (f .GPR) := by first | (rw [hgpr]; exact hG1) | exact hG1 | xvdg
  have k4 : (f .GPR)[4]! = G0[4]! - 88 := by
    first | (rw [hgpr]; exact g4) | exact g4 | (xvdreg; exact g4)
  have k5 : (f .GPR)[5]! = p := by
    first | (rw [hgpr]; exact g5) | exact g5 | (xvdreg; exact g5)
  split at hrip
  · rw [← ptsN_eq_bytes, ← ptsN_eq_bytes, ← ptsN_eq_bytes]
    iapply hexit f hcfg hrip k4 hG2 k5 $$ Hc HC HΦ Hsrc IH Hnm K1 X1 N1 T1 HL T2 Hfs HE Hcs Hlc HF Lo HW HGl HV HN HTl
  xstep Hc with X1 (v := src + BitVec.ofNat 64 t1.off)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (simp only [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  have c0 : (f .GPR)[0]! = src + BitVec.ofNat 64 t1.off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  ihave Hs' := lx_cstr $$ Hsrc
  xstep Hc with Hs' (v := (bs ++ [0]).getD t1.off 0)
  all_goals try (simp (disch := decide) only [BitVec.add_zero]; rw [c0])
  all_goals try rw [BitVec.add_zero, c0]
  all_goals try rw [c0]
  all_goals try rw [BitVec.add_zero]
  all_goals try exact (huser t1.off (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  iclear Hs'
  xstep Hc
  have hG3 : VdG G0 (f .GPR) := by xvdg
  have m4 : (f .GPR)[4]! = G0[4]! - 88 := by xvdreg; first | exact k4 | exact g4
  have m5 : (f .GPR)[5]! = p := by xvdreg; first | exact k5 | exact g5
  rw [← ptsN_eq_bytes, ← ptsN_eq_bytes, ← ptsN_eq_bytes]
  split at hrip
  · iapply hexit f hcfg hrip m4 hG3 m5 $$ Hc HC HΦ Hsrc IH Hnm K1 X1 N1 T1 HL T2 Hfs HE Hcs Hlc HF Lo HW HGl HV HN HTl
  ihave T1 := T1 $$ K1 X1 N1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HP : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  iapply xvd_init hpr' hal hsl hbs hn hsrc hnm hok hls hcfg hrip m4 hG3 m5 $$ Hc PP HC HΦ Hsrc IH Hnm HF Lo
    HW HGl HV HP HN HTl


end

end SafeJIT.X86.Sep
