/-
`function_declaration` (`0x403df0`): after a parameter (`0x403f07`): a `,` continues the parameter
list, anything else ends it.
-/
import SafeJIT.X86.Sep.CompFDC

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403f07`: after the `k`-th parameter, a `,` continues the list, anything else ends it. -/
theorem xfd_next (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * stS n tb + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hI : e.Inv (B ++ chOpn L e.sp))
    (htb : tb ≠ 0) (hn : n ≤ 1000) {p nm : Addr} {ig k : Nat} {ls' : List Loc}
    (hig : ig < 4096) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403f07#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24808) (hG : FdG G0 (f .GPR) ig nm) :
    ⊢ codeAt 0x403df0#64 xfdCode -∗ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ □ xfdPH E Φ ra dq' pm' fa src bs s e B L ls n tb G0 p nm ig -∗
      xfdR E Φ ra dq' pm' fa src bs s e B L ls n tb G0 p nm k -∗
      pStX G0[7]! src bs (xfdS G0) (e0 k) ls' -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HS #HC #HΦ #Hsrc #IH HR HP
  generalize hG0 : f .GPR = Gr at *
  have h3 : Gr[3]! = G0[7]! := hG.1
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iunfold cTkX at HT
  icases HT with ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩
  ihave ⟨%hb, K1, X1, N1, T1⟩ := xvd_tk $$ T1
  have hexit : ∀ f1 : Regs, Cfg f1 → (f1 .RIP = 0x403f16#64 ∨ f1 .RIP = 0x404017#64) →
      (f1 .GPR)[4]! = G0[4]! - 24808 → FdG G0 (f1 .GPR) ig nm →
      ⊢ codeAt 0x403df0#64 xfdCode -∗ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
        □ cstrQ src .discard rwPerm bs -∗
        □ xfdPH E Φ ra dq' pm' fa src bs s e B L ls n tb G0 p nm ig -∗
        ptsN (G0[7]! + 32#64) (.own 1) rwPerm 4 t1.kind -∗
        ptsN (G0[7]! + 40#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t1.off) -∗
        ptsN (G0[7]! + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t1.len) -∗
        (ptsN (G0[7]! + 32#64) (.own 1) rwPerm 4 t1.kind -∗
          ptsN (G0[7]! + 40#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t1.off) -∗
          ptsN (G0[7]! + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t1.len) -∗
          tokAtX (G0[7]! + 32#64) src bs t1) -∗
        lxAt G0[7]! src bs o ln -∗ tokAtX (G0[7]! + 80#64) src bs t2 -∗
        ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 (xfdS G0) -∗ emAt (xfdS G0) (e0 k) -∗
        lvCs (xfdS G0) (e0 k) -∗ lcAt (xfdS G0) ls' (e0 k).nlocals -∗
        xfdR E Φ ra dq' pm' fa src bs s e B L ls n tb G0 p nm k -∗
        WP (AExpr.run f1) @ Stuckness.NotStuck; E {{ Φ }} := by
    intro f1 hcfg1 hrip1 h41 hG1
    iintro #Hc #HS #HC #HΦ #Hsrc #IH K1 X1 N1 T1 HL T2 Hfs HE Hcs Hlc HR
    ihave T1 := T1 $$ K1 X1 N1
    ihave HT := cTkX_intro $$ HL T1 T2
    ihave HP : pStX G0[7]! src bs (xfdS G0) (e0 k) ls' $$ [HT Hfs HE Hcs Hlc]
    · unfold pStX; iframe
    rcases hrip1 with hrip1 | hrip1
    · iapply xfd_open (np := k) (p := p) hpr' hal hsl hbs hsrc hI htb hn (e0_inv k)
        (Nat.le_refl k) hig hcfg1 hrip1
        h41 hG1 $$ Hc HS HC HΦ Hsrc HR HP
    · iapply xfd_comma hal hsl hbs htb hn hcfg1 hrip1 h41 hG1 $$ Hc HC HΦ Hsrc IH HR HP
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
  split at hrip
  rotate_left
  · -- `0x403f16`: not a punctuator
    have hG1 : FdG G0 (f .GPR) ig nm := by xfdg
    have g4 : (f .GPR)[4]! = G0[4]! - 24808 := by xfdreg; exact h4
    rw [← ptsN_eq_bytes, ← ptsN_eq_bytes, ← ptsN_eq_bytes]
    iapply hexit f hcfg (Or.inl hrip) g4 hG1 $$ Hc HS HC HΦ Hsrc IH K1 X1 N1 T1 HL T2 Hfs HE Hcs
      Hlc HR
  -- `0x404000`: a `,` continues the list
  have g3 : (f .GPR)[3]! = G0[7]! := by xfdreg; exact h3
  have hG1 : FdG G0 (f .GPR) ig nm := by xfdg
  have g4 : (f .GPR)[4]! = G0[4]! - 24808 := by xfdreg; exact h4
  clear hgpr
  generalize hG1' : f .GPR = G1 at *
  xstep Hc with N1 (v := BitVec.ofNat 32 t1.len)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  xstep Hc
  have hG2 : FdG G0 (f .GPR) ig nm := by first | (rw [hgpr]; exact hG1) | exact hG1 | xfdg
  have k4 : (f .GPR)[4]! = G0[4]! - 24808 := by
    first | (rw [hgpr]; exact g4) | exact g4 | (xfdreg; exact g4)
  split at hrip
  · rw [← ptsN_eq_bytes, ← ptsN_eq_bytes, ← ptsN_eq_bytes]
    iapply hexit f hcfg (Or.inl hrip) k4 hG2 $$ Hc HS HC HΦ Hsrc IH K1 X1 N1 T1 HL T2 Hfs HE Hcs
      Hlc HR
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
  have hG3 : FdG G0 (f .GPR) ig nm := by xfdg
  have m4 : (f .GPR)[4]! = G0[4]! - 24808 := by xfdreg; first | exact k4 | exact g4
  rw [← ptsN_eq_bytes, ← ptsN_eq_bytes, ← ptsN_eq_bytes]
  split at hrip
  · iapply hexit f hcfg (Or.inl hrip) m4 hG3 $$ Hc HS HC HΦ Hsrc IH K1 X1 N1 T1 HL T2 Hfs HE Hcs
      Hlc HR
  · iapply hexit f hcfg (Or.inr hrip) m4 hG3 $$ Hc HS HC HΦ Hsrc IH K1 X1 N1 T1 HL T2 Hfs HE Hcs
      Hlc HR

end

end SafeJIT.X86.Sep
