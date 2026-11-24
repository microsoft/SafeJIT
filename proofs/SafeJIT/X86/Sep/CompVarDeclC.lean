/-
`var_declaration` (`0x4038d0`): after a declaration, `,` goes on with the next one (`0x40396f`).
-/
import SafeJIT.X86.Sep.CompVarDeclB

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

/-- `cur`'s kind, start and length (what the punctuator checks read). -/
theorem xvd_tk {c src : Addr} {bs : List Byte} {t : Tok} : tokAtX (c + 32#64) src bs t ⊢
    ⌜t.off + t.len ≤ bs.length⌝ ∗ ptsN (c + 32#64) (.own 1) rwPerm 4 t.kind ∗
      ptsN (c + 40#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) ∗
      ptsN (c + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.len) ∗
      (ptsN (c + 32#64) (.own 1) rwPerm 4 t.kind -∗
        ptsN (c + 40#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) -∗
        ptsN (c + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.len) -∗ tokAtX (c + 32#64) src bs t) := by
  iintro H
  ihave ⟨%hb, K, P1, X, N, L, M, S, Q, P2, #D⟩ := tokAtX_eq.1 $$ H
  rw [show c + 32#64 + 8#64 = c + 40#64 by bv_omega, show c + 32#64 + 16#64 = c + 48#64 by bv_omega]
  isplitr; · ipureintro; exact hb.1
  iframe K X N
  iintro K X N
  iapply tokAtX_eq.2
  rw [show c + 32#64 + 8#64 = c + 40#64 by bv_omega, show c + 32#64 + 16#64 = c + 48#64 by bv_omega]
  isplitr; · ipureintro; exact hb
  iframe K P1 X N L M S Q P2
  iexact D

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls0 : List Loc} {n : Nat} {tb : BitVec 8} {G0 : Vector (BitVec 64) 16}
  {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `0x40396f`: a `,` goes on with the next declaration, anything else returns. -/
theorem xvd_more (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * vdS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) {e : Em} {ls : List Loc}
    (hok : StOk e0 e opn) (hls : ls0 <+: ls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40396f#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 88) (hG : VdG G0 (f .GPR)) :
    ⊢ codeAt 0x4038d0#64 xvdCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ xvdH E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗
      xvdFr E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ xvdLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗ tlAt s tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc #IH HF Lo HW HGl HV HP HN HTl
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
  clear hgpr
  -- the shared exit: put the token back and return
  have hexit : ∀ f1 : Regs, Cfg f1 → f1 .RIP = 0x40397e#64 → (f1 .GPR)[4]! = G0[4]! - 88 →
      VdG G0 (f1 .GPR) →
      ⊢ codeAt 0x4038d0#64 xvdCode -∗ ptsN (G0[7]! + 32#64) (.own 1) rwPerm 4 t1.kind -∗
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
    intro f1 hcfg1 hrip1 h41 hG1
    iintro #Hc K1 X1 N1 T1 HL T2 Hfs HE Hcs Hlc HF Lo HW HGl HV HN HTl
    ihave T1 := T1 $$ K1 X1 N1
    ihave HT := cTkX_intro $$ HL T1 T2
    ihave HP : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX; iframe
    iapply xvd_exit hpr' hsl hok hls hcfg1 hrip1 h41 hG1 $$ Hc HF Lo HW HGl HV HP HN HTl
  split at hrip
  rotate_left
  · rw [← ptsN_eq_bytes, ← ptsN_eq_bytes, ← ptsN_eq_bytes]
    iapply hexit f hcfg hrip g4 hG1 $$ Hc K1 X1 N1 T1 HL T2 Hfs HE Hcs Hlc HF Lo HW HGl HV HN HTl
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
  split at hrip
  · rw [← ptsN_eq_bytes, ← ptsN_eq_bytes, ← ptsN_eq_bytes]
    iapply hexit f hcfg hrip k4 hG2 $$ Hc K1 X1 N1 T1 HL T2 Hfs HE Hcs Hlc HF Lo HW HGl HV HN HTl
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
  rw [← ptsN_eq_bytes, ← ptsN_eq_bytes, ← ptsN_eq_bytes]
  split at hrip
  · iapply hexit f hcfg hrip m4 hG3 $$ Hc K1 X1 N1 T1 HL T2 Hfs HE Hcs Hlc HF Lo HW HGl HV HN HTl
  ihave T1 := T1 $$ K1 X1 N1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HP : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  iapply xvd_comma hal hsl hbs hok hls hcfg hrip m4 hG3 $$ Hc HC HΦ Hsrc IH HF Lo HW HGl HV HP HN HTl

end

end SafeJIT.X86.Sep
