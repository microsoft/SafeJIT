import SafeJIT.X86.Jit.XG.BinopDblA
import SafeJIT.X86.Jit.XG.BinopDblC
import SafeJIT.X86.Jit.XG.BinopDblG
import SafeJIT.X86.Jit.XG.BinopDblE

/-! `gen_binop_double`: the dispatch on the operation, and the spec. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `Jit.genBinopDouble` after the loads of the operands. -/
def xbdBody (op : Nat) (d : Int) (branch : Option (Nat × Nat)) : Jit.JM Unit := do
  if op = Op.ADD ∨ op = Jit.Op.SUB ∨ op = Jit.Op.MUL ∨ op = Jit.Op.DIV then
    if op = Op.ADD then Jit.ADDSD Jit.XMM0 Jit.XMM1
    else if op = Jit.Op.SUB then Jit.SUBSD Jit.XMM0 Jit.XMM1
    else if op = Jit.Op.MUL then Jit.MULSD Jit.XMM0 Jit.XMM1
    else Jit.DIVSD Jit.XMM0 Jit.XMM1
    Jit.MOVQ_RX Jit.RAX Jit.XMM0
    Jit.canonNan Jit.RAX
    Jit.storeStack Jit.RAX (d - 2) Jit.AT_DOUBLE
  else
    Jit.genDblCompare op
    Jit.MOVZX8 Jit.RAX Jit.RAX
    xbdRest branch (op = Jit.Op.NE ∨ op = Op.SNE) d

theorem xbd_body (op : Nat) (d : Int) (br : Option (Nat × Nat)) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genBinopDouble op d br) i s = Jit.jexec (xbdBody op d br) i
      (Jit.jexec (Jit.loadDouble Jit.XMM1 (d - 1)) i (Jit.jexec (Jit.loadDouble Jit.XMM0 (d - 2)) i s).2).2 := by
  cases br <;> rfl


theorem xbdR_set' {e : XGEnv} {d : Int} {bop tgt : BitVec 32} {G : Vector (BitVec 64) 16} {i : Nat}
    {v : BitVec 64} (hi : i ≠ 3 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14) (h : XbdR e d bop tgt G) :
    XbdR e d bop tgt (G.set! i v) := by
  obtain ⟨h3, h12, h13, h14⟩ := hi
  exact ⟨by simp (disch := omega) only [vector_set!_getElem!_ne]; exact h.r3,
    by simp (disch := omega) only [vector_set!_getElem!_ne]; exact h.r12,
    by simp (disch := omega) only [vector_set!_getElem!_ne]; exact h.r13,
    by simp (disch := omega) only [vector_set!_getElem!_ne]; exact h.r14⟩

theorem xbd_opeq {op k : Nat} (hop : op < 256) (h : BitVec.ofNat 32 op = BitVec.ofNat 32 k) (hk : k < 256) :
    op = k := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem xbd_opne {op k : Nat} (h : BitVec.ofNat 32 op ≠ BitVec.ofNat 32 k) : op ≠ k := by
  rintro rfl; exact h rfl

theorem xbd_ng {op : Nat} (hop : op < 256) :
    (op = Jit.Op.NE ∨ op = Op.SNE) ↔ BitVec.ofNat 32 op &&& 4294967293#32 = 0x18#32 := by
  have h : ∀ o : Fin 256, ((o : Nat) = 24 ∨ (o : Nat) = 26) ↔
      BitVec.ofNat 32 (o : Nat) &&& 4294967293#32 = 0x18#32 := by decide +kernel
  exact h ⟨op, hop⟩

theorem xbd_bodyE {op : Nat} {d : Int} {br : Option (Nat × Nat)} {i : Jit.JIn} {s : Jit.JS}
    (h8 : op ≠ 8) (h9 : op ≠ 9) (h10 : op ≠ 10) (h11 : op ≠ 11) (h19 : op ≠ 19) (h20 : op ≠ 20)
    (h21 : op ≠ 21) (h22 : op ≠ 22) :
    Jit.jexec (xbdBody op d br) i s = Jit.jexec (Jit.UCOMISD 0 1 >>= fun _ => Jit.SETCC Jit.CC_E Jit.RAX >>= fun _ =>
      Jit.SETCC Jit.CC_NP Jit.RCX >>= fun _ => Jit.ALU Jit.ALU_AND 0 Jit.RAX Jit.RCX >>= fun _ =>
      Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br (op = Jit.Op.NE ∨ op = Op.SNE) d) i s := by
  have c1 : ¬(op = Op.ADD ∨ op = Jit.Op.SUB ∨ op = Jit.Op.MUL ∨ op = Jit.Op.DIV) := by
    simp only [Op.ADD, Jit.Op.SUB, Jit.Op.MUL, Jit.Op.DIV]; omega
  have c2 : ¬op = Jit.Op.LT := h19
  have c3 : ¬op = Jit.Op.GT := h21
  have c4 : ¬op = Jit.Op.LE := h20
  have c5 : ¬op = Jit.Op.GE := h22
  simp only [xbdBody, Jit.genDblCompare, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5]
  rfl

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]
  [SafeJIT.Holds box_bool_spec.Stmt] [SafeJIT.Holds xrealloc_spec.Stmt] [SafeJIT.Holds jump_to_pc_if_spec.Stmt]
  [SafeJIT.Holds canon_nan_spec.Stmt]

set_option hygiene false in
/-- One step of the dispatch of `gen_binop_double`, up to the entries of the cases. -/
macro "xbdstep" : tactic => `(tactic| first
  | split at hrip
  | ((fail_if_success first
        | guard_hyp hrip : f .RIP = 0x410600#64 | guard_hyp hrip : f .RIP = 0x410618#64
        | guard_hyp hrip : f .RIP = 0x41056a#64 | guard_hyp hrip : f .RIP = 0x41058a#64
        | guard_hyp hrip : f .RIP = 0x410640#64 | guard_hyp hrip : f .RIP = 0x41084a#64
        | guard_hyp hrip : f .RIP = 0x410890#64 | guard_hyp hrip : f .RIP = 0x4107de#64
        | guard_hyp hrip : f .RIP = 0x4106df#64)
     have hq := hgpr
     xstep Hc
     try simp (disch := decide) only [gpr32, hq, vector_set!_getElem!_self, vector_set!_getElem!_ne, h15]
       at hgpr hzf hcf hsf hof hpf
     clear hq))

set_option maxHeartbeats 16000000 in
theorem xbd_disp {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {bop tgt : BitVec 32} {br : Option (Nat × Nat)} {op : Nat}
    (hn : 56 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x41054a#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbdR e d bop tgt (f .GPR)) (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op) (hop : op < 256)
    (hbop : bop = match br with | none => 0xffffffff#32 | some b => BitVec.ofNat 32 b.1)
    (htgt : ∀ b, br = some b → tgt = BitVec.ofNat 32 b.2) (hbr' : XBrOk e.fi.fc.len br)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 1088 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410510#64 xbdCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (xbdBody op d br) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
  generalize hG : f .GPR = G0 at *
  have hgpr : f .GPR = G0 := hG
  clear hG
  repeat' xbdstep
  clear h15
  all_goals (
  have h4' : (f .GPR)[4]! = sp - 56 := by
    rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact h4
  have hR' : XbdR e d bop tgt (f .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set'
    all_goals first | decide | exact hR
  try
    have h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op &&& 4294967293#32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
        BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]; done
  first
  | (guard_hyp hrip : f .RIP = 0x41056a#64
     have hx : BitVec.ofNat 32 op = BitVec.ofNat 32 9 := by bv_decide
     obtain rfl : op = 9 := xbd_opeq hop hx (by decide)
     rw [show Jit.jexec (xbdBody 9 d br) e.i s = Jit.jexec (Jit.emit 0xf2 0 0xf5c 0 false 1 0 >>= fun _ => Jit.MOVQ_RX Jit.RAX Jit.XMM0 >>= fun _ => Jit.canonNan Jit.RAX >>= fun _ => Jit.storeStack Jit.RAX (d - 2) Jit.AT_DOUBLE) e.i s from rfl]
     iapply (xbd_arE (e := e) (s := s) (a := 0x41056a#64) (opc := 0xf5c) (by decide) hn hcfg hrip h4' hsp hal hs8 hR'
       hd0 hd (by omega) hpm) $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk)
  | (guard_hyp hrip : f .RIP = 0x41058a#64
     have hx : BitVec.ofNat 32 op = BitVec.ofNat 32 11 := by bv_decide
     obtain rfl : op = 11 := xbd_opeq hop hx (by decide)
     rw [show Jit.jexec (xbdBody 11 d br) e.i s = Jit.jexec (Jit.emit 0xf2 0 0xf5e 0 false 1 0 >>= fun _ => Jit.MOVQ_RX Jit.RAX Jit.XMM0 >>= fun _ => Jit.canonNan Jit.RAX >>= fun _ => Jit.storeStack Jit.RAX (d - 2) Jit.AT_DOUBLE) e.i s from rfl]
     iapply (xbd_arE (e := e) (s := s) (a := 0x41058a#64) (opc := 0xf5e) (by decide) hn hcfg hrip h4' hsp hal hs8 hR'
       hd0 hd (by omega) hpm) $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk)
  | (guard_hyp hrip : f .RIP = 0x410600#64
     have hx : BitVec.ofNat 32 op = BitVec.ofNat 32 10 := by bv_decide
     obtain rfl : op = 10 := xbd_opeq hop hx (by decide)
     rw [show Jit.jexec (xbdBody 10 d br) e.i s = Jit.jexec (Jit.emit 0xf2 0 0xf59 0 false 1 0 >>= fun _ => Jit.MOVQ_RX Jit.RAX Jit.XMM0 >>= fun _ => Jit.canonNan Jit.RAX >>= fun _ => Jit.storeStack Jit.RAX (d - 2) Jit.AT_DOUBLE) e.i s from rfl]
     iapply (xbd_arE (e := e) (s := s) (a := 0x410600#64) (opc := 0xf59) (by decide) hn hcfg hrip h4' hsp hal hs8 hR'
       hd0 hd (by omega) hpm) $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk)
  | (guard_hyp hrip : f .RIP = 0x410618#64
     have hx : BitVec.ofNat 32 op = BitVec.ofNat 32 8 := by bv_decide
     obtain rfl : op = 8 := xbd_opeq hop hx (by decide)
     rw [show Jit.jexec (xbdBody 8 d br) e.i s = Jit.jexec (Jit.emit 0xf2 0 0xf58 0 false 1 0 >>= fun _ => Jit.MOVQ_RX Jit.RAX Jit.XMM0 >>= fun _ => Jit.canonNan Jit.RAX >>= fun _ => Jit.storeStack Jit.RAX (d - 2) Jit.AT_DOUBLE) e.i s from rfl]
     iapply (xbd_arE (e := e) (s := s) (a := 0x410618#64) (opc := 0xf58) (by decide) hn hcfg hrip h4' hsp hal hs8 hR'
       hd0 hd (by omega) hpm) $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk)
  | (guard_hyp hrip : f .RIP = 0x410640#64
     have hx : BitVec.ofNat 32 op = BitVec.ofNat 32 21 := by bv_decide
     obtain rfl : op = 21 := xbd_opeq hop hx (by decide)
     rw [show Jit.jexec (xbdBody 21 d br) e.i s = Jit.jexec (Jit.UCOMISD 0 1 >>= fun _ => Jit.SETCC Jit.CC_A Jit.RAX >>= fun _ =>
       Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br (21 = Jit.Op.NE ∨ 21 = Op.SNE) d) e.i s from rfl]
     iapply (xbd_gt (e := e) (s := s) hn hcfg hrip h4' hsp hal hs8 hR' hbop htgt hbr' (by decide) hd0 hd (by omega) hF hpm) $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk)
  | (guard_hyp hrip : f .RIP = 0x410890#64
     have hx : BitVec.ofNat 32 op = BitVec.ofNat 32 19 := by bv_decide
     obtain rfl : op = 19 := xbd_opeq hop hx (by decide)
     rw [show Jit.jexec (xbdBody 19 d br) e.i s = Jit.jexec (Jit.UCOMISD 1 0 >>= fun _ => Jit.SETCC Jit.CC_A Jit.RAX >>= fun _ =>
       Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br (19 = Jit.Op.NE ∨ 19 = Op.SNE) d) e.i s from rfl]
     iapply (xbd_lt (e := e) (s := s) hn hcfg hrip h4' hsp hal hs8 hR' h5 hbop htgt hbr' (xbd_ng hop) (by decide) hd0 hd (by omega) hF hpm) $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk)
  | (guard_hyp hrip : f .RIP = 0x4107de#64
     have hx : BitVec.ofNat 32 op = BitVec.ofNat 32 20 := by bv_decide
     obtain rfl : op = 20 := xbd_opeq hop hx (by decide)
     rw [show Jit.jexec (xbdBody 20 d br) e.i s = Jit.jexec (Jit.UCOMISD 1 0 >>= fun _ => Jit.SETCC Jit.CC_AE Jit.RAX >>= fun _ =>
       Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br (20 = Jit.Op.NE ∨ 20 = Op.SNE) d) e.i s from rfl]
     iapply (xbd_le (e := e) (s := s) hn hcfg hrip h4' hsp hal hs8 hR' h5 hbop htgt hbr' (xbd_ng hop) (by decide) hd0 hd (by omega) hF hpm) $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk)
  | (guard_hyp hrip : f .RIP = 0x41084a#64
     have hx : BitVec.ofNat 32 op = BitVec.ofNat 32 22 := by bv_decide
     obtain rfl : op = 22 := xbd_opeq hop hx (by decide)
     rw [show Jit.jexec (xbdBody 22 d br) e.i s = Jit.jexec (Jit.UCOMISD 0 1 >>= fun _ => Jit.SETCC Jit.CC_AE Jit.RAX >>= fun _ =>
       Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br (22 = Jit.Op.NE ∨ 22 = Op.SNE) d) e.i s from rfl]
     iapply (xbd_ge (e := e) (s := s) hn hcfg hrip h4' hsp hal hs8 hR' h5 hbop htgt hbr' (xbd_ng hop) (by decide) hd0 hd (by omega) hF hpm) $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk)
  | (guard_hyp hrip : f .RIP = 0x4106df#64
     have n8 : op ≠ 8 := xbd_opne (by bv_decide)
     have n9 : op ≠ 9 := xbd_opne (by bv_decide)
     have n10 : op ≠ 10 := xbd_opne (by bv_decide)
     have n11 : op ≠ 11 := xbd_opne (by bv_decide)
     have n19 : op ≠ 19 := xbd_opne (by bv_decide)
     have n20 : op ≠ 20 := xbd_opne (by bv_decide)
     have n21 : op ≠ 21 := xbd_opne (by bv_decide)
     have n22 : op ≠ 22 := xbd_opne (by bv_decide)
     rw [xbd_bodyE n8 n9 n10 n11 n19 n20 n21 n22]
     iapply (xbd_eqA (e := e) (s := s) hn hcfg hrip h4' hsp hal hs8 hR' h5 hbop htgt hbr' (xbd_ng hop)
       hd0 hd (by omega) hF hpm) $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk))

end SafeJIT.X86.Sep
