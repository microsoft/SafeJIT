/-
`gen_binop`: the generic path (strategy neither `S_INT` nor `S_DOUBLE`), from the dispatch at
`0x40a415`.
-/
import SafeJITX86.Jit.XhGenBinopF

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xgbo_jexec_pre {op d : Nat} {i : Jit.JIn} {s : Jit.JS} (hd : 2 ≤ d) :
    (Jit.jexec (do Jit.xbGenPre op (d : Int); Jit.callHelper Jit.H_BINOP) i s).2 =
      { s with buf := s.buf ++ xgboPreB op i.fc.nlocals (d - 2) (d - 1) } := by
  have e1 : ((i.fc.nlocals : Int) + ((d : Int) - 2)) * 8 = (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int) := by
    push_cast; omega
  have e2 : ((i.fc.nlocals : Int) + ((d : Int) - 1)) * 8 = (((i.fc.nlocals + (d - 1)) * 8 : Nat) : Int) := by
    push_cast; omega
  simp only [Jit.xbGenPre, Jit.jexec_bind, Jit.jexec_LI, Jit.loadStack, Jit.stackOff, Jit.LOAD, Jit.jexec_emit,
    Jit.jexec_read, Jit.jexec_pure, Jit.callHelper, Jit.CALL_M, e1, e2, xgboPreB, List.append_assoc]
  rfl

theorem xgbo_jexec_gen {pc op d : Nat} {i : Jit.JIn} {s : Jit.JS}
    (hst : Jit.strategy i pc ≠ Jit.S_INT ∧ Jit.strategy i pc ≠ Jit.S_DOUBLE) (hd : 2 ≤ d) :
    (Jit.jexec (Jit.genBinop pc op (d : Int) none) i s).2 =
      { s with buf := s.buf ++ xgboPreB op i.fc.nlocals (d - 2) (d - 1) ++ xgboStB i.fc.nlocals (d - 2),
               stype := s.stype.set (d - 2) (if Jit.isCompare op then 3 else 0),
               ssrc := s.ssrc.set (d - 2) (-1) } := by
  rw [Jit.jexec_genBinop_gen hst]
  have e1 : ((i.fc.nlocals : Int) + ((d : Int) - 2)) * 8 = (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int) := by
    push_cast; omega
  have e2 : ((i.fc.nlocals : Int) + ((d : Int) - 1)) * 8 = (((i.fc.nlocals + (d - 1)) * 8 : Nat) : Int) := by
    push_cast; omega
  have e3 : ((d : Int) - 2).toNat = d - 2 := by omega
  have hm : ∀ (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS), Jit.jexec (modify g : Jit.JM PUnit) i s = ((), g s) :=
    fun _ _ _ => rfl
  simp only [Jit.xbGenPre, Jit.jexec_bind, Jit.jexec_LI, Jit.loadStack, Jit.stackOff, Jit.LOAD, Jit.jexec_emit,
    Jit.jexec_read, Jit.jexec_pure, Jit.callHelper, Jit.CALL_M, e1, e2, e3, xgboPreB, xgboStB, List.append_assoc,
    Jit.storeStack, Jit.STORE, hm]
  split <;> rfl

theorem xgbo_jexec_genF {pc op d b t : Nat} {i : Jit.JIn} {s : Jit.JS}
    (hst : Jit.strategy i pc ≠ Jit.S_INT ∧ Jit.strategy i pc ≠ Jit.S_DOUBLE) (hd : 2 ≤ d) :
    (Jit.jexec (Jit.genBinop pc op (d : Int) (some (b, t))) i s).2 =
      (Jit.jexec (Jit.jumpToPcIf (some (if b = 35 then 5 else 4)) t) i
        { s with buf := s.buf ++ xgboPreB op i.fc.nlocals (d - 2) (d - 1) ++ xgboCmpB }).2 := by
  rw [Jit.jexec_genBinop_genF hst]
  have e1 : ((i.fc.nlocals : Int) + ((d : Int) - 2)) * 8 = (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int) := by
    push_cast; omega
  have e2 : ((i.fc.nlocals : Int) + ((d : Int) - 1)) * 8 = (((i.fc.nlocals + (d - 1)) * 8 : Nat) : Int) := by
    push_cast; omega
  simp only [Jit.xbGenPre, Jit.jexec_bind, Jit.jexec_LI, Jit.loadStack, Jit.stackOff, Jit.LOAD, Jit.jexec_emit,
    Jit.jexec_read, Jit.jexec_pure, Jit.callHelper, Jit.CALL_M, e1, e2, xgboPreB, xgboCmpB, List.append_assoc,
    Jit.ALU, Jit.ALU_CMP, Jit.R_FALSE]
  rfl

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- The generic path from the dispatch (`0x40a415`) to the epilogue or the tail call of
`jump_to_pc_if`. -/
theorem xgbo_gp [SafeJIT.Holds li_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
    [SafeJIT.Holds xh_jump_to_pc_if_spec.Stmt]
    {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp ra j p pmp : Addr} {dq dq' : DFrac} {pm' : Perm}
    {os : OS} {i : Jit.JIn} {s : Jit.JS} {pc op d : Nat} {br : Option (Nat × Nat)}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a415#64) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (d - 2))
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (d - 1))
    (h13 : match br with
      | none => (f .GPR)[13]!.setWidth 32 = 0xffffffff#32
      | some (o, t) => (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 o ∧ (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 t)
    (hst : Jit.strategy i pc ≠ Jit.S_INT ∧ Jit.strategy i pc ≠ Jit.S_DOUBLE)
    (hop : op < 2 ^ 31) (hd : 2 ≤ d) (hds : d ≤ s.stype.length) (hnl : i.fc.nlocals + d < 2 ^ 20)
    (hbr : ∀ o t, br = some (o, t) → (o = 34 ∨ o = 35) ∧ t < s.pcMap.length ∧ t < 2 ^ 31)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 1100 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗ xgboF sp j p pmp dq os [] s -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp (Jit.jexec (Jit.genBinop pc op (d : Int) br) i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have L1 := xgbo_liB_len 7 op
  have L2 := xp_emitB_len 0 1 0x8b 6 true 3 (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int)
  have L3 := xp_emitB_len 0 1 0x8b 2 true 3 (((i.fc.nlocals + (d - 1)) * 8 : Nat) : Int)
  have L4 := xp_emitB_len 0 0 0xff 2 true 13 0
  iintro #Hc #HR #HΦ #Pnl HF Fr K
  iapply xgbo_pre (nl := i.fc.nlocals) (k1 := d - 2) (k2 := d - 1) hR hrip h5 h12 h15 hop (by omega) (by omega)
    hal hsl (by omega) $$ Hc HR HΦ Pnl HF
  iintro %f1 %⟨hR1, hrip1, hc1⟩ HF
  rcases br with _ | ⟨o, t⟩
  · rw [xgbo_jexec_gen hst hd]
    iapply xgbo_gu (k := d - 2) (op := op) hR1 hrip1 (by rw [hc1 13 (by decide)]; exact h13)
      (by rw [hc1 5 (by decide)]; exact h5) (by rw [hc1 12 (by decide)]; exact h12) (by omega) hop
      (by simp only; omega) hal hsl hpr' (by simp only [List.length_append, xgboPreB] at *; omega)
      $$ Hc HR HΦ Pnl HF Fr K
  · obtain ⟨ho, ht, ht'⟩ := hbr o t rfl
    rw [xgbo_jexec_genF hst hd]
    iapply xgbo_fu (o := o) (t := t) (i := i)
      (s := { s with buf := s.buf ++ xgboPreB op i.fc.nlocals (d - 2) (d - 1) }) hR1 hrip1 (by rw [hc1 13 (by decide)]; exact h13.1) ho
      (by rw [hc1 14 (by decide)]; exact h13.2) hal hsl hpr' ht ht' hF
      (by simp only [List.length_append, xgboPreB] at *; omega) $$ Hc HR HΦ HF Fr K

end SafeJIT.X86.Sep
