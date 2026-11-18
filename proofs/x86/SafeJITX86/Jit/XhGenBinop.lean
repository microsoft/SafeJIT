/-
`gen_binop.constprop.0` (`0x40a3d0`): `xh_gen_binop_spec`, by dispatch on the strategy. The
generic path is `xgbo_gp`; the `S_INT` (`0x40a610`) and `S_DOUBLE` (`0x40a520`) paths are the
branch specifications `xgbo_int_spec` / `xgbo_dbl_spec`, assumed via `Holds`.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopN

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section main
variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The integer path of `gen_binop` (`0x40a610`, `strategy = S_INT`), after the prologue and the
`strategy` call, to the epilogue or the tail call of `jump_to_pc_if`. -/
spec_theorem xgbo_int_spec {E : CoPset} {Φ : Byte → IP} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp ra j p pmp : Addr}
    {dq dq' : DFrac} {pm' : Perm} {os : OS} {i : Jit.JIn} {s : Jit.JS} {pc op d : Nat} {br : Option (Nat × Nat)}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a610#64) (h8 : (f .GPR)[8]! = p)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (d - 2))
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (d - 1))
    (h13 : match br with
      | none => (f .GPR)[13]!.setWidth 32 = 0xffffffff#32
      | some (o, t) => (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 o ∧
          (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 t)
    (hst : Jit.strategy i pc = Jit.S_INT) (hop : Jit.isBinop op = true)
    (hd : 2 ≤ d) (hds : d ≤ s.stype.length) (hnl : i.fc.nlocals + d < 2 ^ 20)
    (hbr : ∀ o t, br = some (o, t) → Jit.isCompare op = true ∧ (o = 34 ∨ o = 35) ∧ t < s.pcMap.length ∧ t < 2 ^ 31)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗ xgboF sp j p pmp dq os [] s -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp (Jit.jexec (Jit.genBinop pc op (d : Int) br) i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- The double path of `gen_binop` (`0x40a520`, `strategy = S_DOUBLE`). -/
spec_theorem xgbo_dbl_spec {E : CoPset} {Φ : Byte → IP} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp ra j p pmp : Addr}
    {dq dq' : DFrac} {pm' : Perm} {os : OS} {i : Jit.JIn} {s : Jit.JS} {pc op d : Nat} {br : Option (Nat × Nat)}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a520#64) (h8 : (f .GPR)[8]! = p)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (d - 2))
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (d - 1))
    (h13 : match br with
      | none => (f .GPR)[13]!.setWidth 32 = 0xffffffff#32
      | some (o, t) => (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 o ∧
          (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 t)
    (hst : Jit.strategy i pc = Jit.S_DOUBLE) (hop : Jit.isBinop op = true)
    (hd : 2 ≤ d) (hds : d ≤ s.stype.length) (hnl : i.fc.nlocals + d < 2 ^ 20)
    (hbr : ∀ o t, br = some (o, t) → Jit.isCompare op = true ∧ (o = 34 ∨ o = 35) ∧ t < s.pcMap.length ∧ t < 2 ^ 31)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗ xgboF sp j p pmp dq os [] s -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp (Jit.jexec (Jit.genBinop pc op (d : Int) br) i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- The branch argument registers. -/
def xgboBrR (br : Option (Nat × Nat)) (a b : BitVec 64) : Prop :=
  match br with
  | none => a.setWidth 32 = 0xffffffff#32
  | some (o, t) => a.setWidth 32 = BitVec.ofNat 32 o ∧ b.setWidth 32 = BitVec.ofNat 32 t

theorem xgbo_h13 {br : Option (Nat × Nat)} {x y a b : BitVec 64}
    (hx : x.setWidth 32 = a.setWidth 32) (hy : y.setWidth 32 = b.setWidth 32) (h : xgboBrR br a b) :
    xgboBrR br x y := by
  unfold xgboBrR at *
  rcases br with _ | ⟨o, t⟩
  · rw [hx]; exact h
  · rw [hx, hy]; exact h

theorem xgbo_fnnl {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.nlocals) := by
  unfold fnRo; iintro ⟨-, -, H, -⟩; iexact H

theorem xgbo_mkFr {sp ra : Addr} {Gr : Vector (BitVec 64) 16} {dq' : DFrac} {pm' : Perm} :
    ⊢ xgboSv sp Gr -∗ slots (sp - 56) 1 -∗ bytesQ sp dq' pm' (qword ra) -∗ xgboFr sp Gr ra dq' pm' := by
  iintro H1 H2 H3; unfold xgboFr; iframe

theorem xgbo_mkF {sp j p pmp : Addr} {dq : DFrac} {os : OS} {s : Jit.JS} :
    ⊢ xgboPool sp [] -∗ ptsN j dq rwPerm 8 p -∗ xjOs os -∗ xjSt j pmp s -∗ xgboF sp j p pmp dq os [] s := by
  iintro H1 H2 H3 H4; unfold xgboF; iframe

theorem xgbo_mkK {E : CoPset} {Φ : Byte → IP} {sp ra j p pmp a : Addr} {dq dq' dqf : DFrac} {pm' : Perm}
    {Gr : Vector (BitVec 64) 16} {os : OS} {fb : List Byte} {s : Jit.JS} :
    ⊢ bytesQ a dqf rwPerm fb -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(
        slots (sp - 432) 54 ∗ ptsN j dq rwPerm 8 p ∗ bytesQ a dqf rwPerm fb ∗ xjOs os ∗ xjSt j pmp s)) -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp s := by
  iintro Hfb K %f' %hr ⟨Hs, Pj, Hos, HS⟩ Hra
  iapply K $$ %f' %hr [Hs Pj Hfb Hos HS] Hra
  dsimp only; iframe

variable [SafeJIT.Holds li_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds xh_jump_to_pc_if_spec.Stmt]
variable [SafeJIT.Holds xgbo_int_spec.Stmt] [SafeJIT.Holds xgbo_dbl_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
spec_holds xh_gen_binop_spec := by
  replace hrip : f .RIP = 0x40a3d0#64 := hrip
  have hop' : op < 2 ^ 31 := by simp [Jit.isBinop, Sep.Op.SNE] at hop; omega
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HR #HΦ #Hfn Hs Pj Hfb Hos HS Hra K
  ihave #Hc := (rtCtx_text.trans xgbo_code) $$ HR
  ihave #Pnl := xgbo_fnnl $$ Hfn
  rw [← hfc]
  ihave ⟨Hp, H7⟩ := (slots_split (a := sp - 432) (b := sp - 56) 47 7 (by bv_omega)).1 $$ Hs
  ihave Hp := (xgbo_pool_nil sp).2 $$ Hp
  iapply xgbo_pro (E := E) (Φ := Φ) (i := i) hcfg hrip hG hsp h7 h6 h2 h1 hfc hfb hpc hpf hpc' hd
    $$ Hc HR HΦ Hfn H7 Hp Pj Hfb
  iintro %f1 %⟨hR1, hrip1, q8, q12, q15, q5, q13, q14⟩ Sv Pd Hp Pj Hfb
  have h13 := xgbo_h13 (br := br) q13 q14 h8
  have hbr' : ∀ o t, br = some (o, t) → Jit.isCompare op = true ∧ (o = 34 ∨ o = 35) ∧
      t < s.pcMap.length ∧ t < 2 ^ 31 := by
    intro o t h
    obtain ⟨a, b, c, e⟩ := hbr o t h
    exact ⟨a, by simpa [Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE] using b, c, e⟩
  have hnl' : i.fc.nlocals + d < 2 ^ 20 := by rw [hfc]; exact hnl
  ihave Fr := xgbo_mkFr $$ Sv Pd Hra
  ihave HF := xgbo_mkF $$ Hp Pj Hos HS
  ihave K' := xgbo_mkK $$ Hfb K
  have hst := xgbo_st_lt i pc
  by_cases h1 : Jit.strategy i pc = 1
  · rw [show xgboDisp (Jit.strategy i pc) = 0x40a610#64 by simp [xgboDisp, h1]] at hrip1
    iapply xgbo_int_spec hR1 hrip1 q8 q5 q12 q15 h13 h1 hop hd hds hnl' hbr'
      hal hsl hpr' hF (by omega) $$ Hc HR HΦ Pnl HF Fr K'
  by_cases h2 : Jit.strategy i pc = 2
  · rw [show xgboDisp (Jit.strategy i pc) = 0x40a520#64 by simp [xgboDisp, h2]] at hrip1
    iapply xgbo_dbl_spec hR1 hrip1 q8 q5 q12 q15 h13 h2 hop hd hds hnl' hbr'
      hal hsl hpr' hF (by omega) $$ Hc HR HΦ Pnl HF Fr K'
  rw [show xgboDisp (Jit.strategy i pc) = 0x40a415#64 by simp [xgboDisp, h1, h2]] at hrip1
  iapply xgbo_gp (i := i) (s := s) (br := br) hR1 hrip1 q5 q12 q15 h13 ⟨h1, h2⟩ hop' hd hds hnl'
    (fun o t h => (hbr' o t h).2) hal hsl hpr' hF (by omega) $$ Hc HR HΦ Pnl HF Fr K'

end main

end SafeJIT.X86.Sep
