import SafeJIT.X86.Jit.XG.BinopIntR
import SafeJIT.X86.Jit.XG.BinopIntA
import SafeJIT.X86.BridgeJmpIndRex

/-! `gen_binop_int`: the dispatch of the arithmetic operations through the jump table (`0x4109d0`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds deopt_if_spec.Stmt]
  [SafeJIT.Holds branch_fwd_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

theorem xbi_ar_dflt (op : Nat) (hop : op < 256) (h : op < 8 ∨ 18 < op) :
    BitVec.ofBool ((BitVec.ofNat 32 op - 8#32).usubOverflow 10#32) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 op - 8#32 - 10#32 == 0) = 0#1 := by
  have hx : (BitVec.ofNat 32 op).toNat = op := by simp; omega
  generalize BitVec.ofNat 32 op = x at hx ⊢
  have h' : x < 8#32 ∨ 18#32 < x ∧ x < 256#32 := by bv_omega
  bv_decide

theorem xbi_gia_dflt (op : Nat) (h : op < 8 ∨ 18 < op) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.genIntArith op) i s).2 = s := by
  rw [Jit.genIntArith, if_neg (show ¬op = Op.ADD by simp only [Op.ADD]; omega),
    if_neg (show ¬op = Jit.Op.SUB by simp only [Jit.Op.SUB]; omega),
    if_neg (show ¬op = Jit.Op.MUL by simp only [Jit.Op.MUL]; omega),
    if_neg (show ¬op = Jit.Op.DIV by simp only [Jit.Op.DIV]; omega),
    if_neg (show ¬op = Jit.Op.MOD by simp only [Jit.Op.MOD]; omega),
    if_neg (show ¬op = Jit.Op.BAND by simp only [Jit.Op.BAND]; omega),
    if_neg (show ¬op = Jit.Op.BOR by simp only [Jit.Op.BOR]; omega),
    if_neg (show ¬op = Jit.Op.BXOR by simp only [Jit.Op.BXOR]; omega),
    if_neg (show ¬op = Jit.Op.SHL by simp only [Jit.Op.SHL]; omega),
    if_neg (show ¬op = Jit.Op.SHR by simp only [Jit.Op.SHR]; omega),
    if_neg (show ¬op = Jit.Op.USHR by simp only [Jit.Op.USHR]; omega)]
  rfl

set_option maxHeartbeats 16000000 in
/-- From `0x4109d0` (an arithmetic `op` in `r15d`): the jump table, then the code of `op`. -/
theorem xbi_ar {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int} {op : Nat}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x4109d0#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op) (hop : op < 256) (hnc : op < 19 ∨ 26 < op)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410a08#64 (Jit.jexec (Jit.genIntArith op) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  ihave #HR := gP_ctx $$ HP
  ihave %hpr := rtCtx_pm $$ HR
  have g3 := hR.r3
  have g13 := hR.r13
  clear hR
  generalize hG : f .GPR = G0 at *
  have e15 : gpr32 f 15 = BitVec.ofNat 32 op := by simp only [gpr32]; rw [hG]; exact h15
  xstep Hc
  rw [e15] at hgpr
  have hx : gpr32 f 15 = BitVec.ofNat 32 op - 8#32 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  xstep Hc
  xstep Hc
  rw [hx] at hrip
  clear hzf hsf hpf hcf hof
  have h4' : (f .GPR)[4]! = c := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have hR' : XbiR e d (f .GPR) := by rw [hgpr]; exact xbiR_set (by decide) (by decide) ⟨g3, g13⟩
  by_cases hin : 8 ≤ op ∧ op ≤ 18
  · have hops : op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11 ∨ op = 12 ∨ op = 13 ∨ op = 14 ∨ op = 15 ∨ op = 16 ∨
        op = 17 ∨ op = 18 := by omega
    rw [if_neg (by rcases hops with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)] at hrip
    have hz : (f .GPR)[15]! = BitVec.ofNat 64 (op - 8) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      rcases hops with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have had : BitVec.ofNat 64 (op - 8) <<< 3#2 + 4299352#64 = BitVec.ofNat 64 (4299352 + 8 * (op - 8)) := by
      rcases hops with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    ihave #Hj := xbi_jt (pm := e.pm) (k := op - 8) (by omega) $$ HR
    clear hgpr
    generalize hG2 : f .GPR = G2 at *
    xstep Hc with Hj (v := BitVec.ofNat 64 (xbiJt.getD (op - 8) 0))
    all_goals try rw [hz, had]
    all_goals try (simpa using (huser 0 (by simp [qword])).canonical)
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpr (n := 8) (off := 0) (by simp [qword]))
    have h4'' : (f .GPR)[4]! = c := by rw [hgpr]; exact h4'
    have hR'' : XbiR e d (f .GPR) := by rw [hgpr]; exact hR'
    clear hgpr h4' hR' hz had hG2
    rcases hops with h|h|h|h|h|h|h|h|h|h|h
    · obtain rfl : op = Op.ADD := h
      iapply (xbi_addsub (Or.inl rfl) (by omega) hcfg (by rw [hrip]; decide) h4'' hal hs8 hR'' (by omega)) $$ Hc HP HW K
    · obtain rfl : op = Jit.Op.SUB := h
      iapply (xbi_addsub (Or.inr rfl) (by omega) hcfg (by rw [hrip]; decide) h4'' hal hs8 hR'' (by omega)) $$ Hc HP HW K
    · obtain rfl : op = Jit.Op.MUL := h
      iapply (xbi_mul (by omega) hcfg (by rw [hrip]; decide) h4'' hal hs8 hR'' (by omega)) $$ Hc HP HW K
    · obtain rfl : op = Jit.Op.DIV := h
      iapply (xbi_div (by omega) hcfg (by rw [hrip]; decide) h4'' hal hs8 hR'' (by omega)) $$ Hc HP HW K
    · obtain rfl : op = Jit.Op.MOD := h
      iapply (xbi_mod (by omega) hcfg (by rw [hrip]; decide) h4'' hal hs8 hR'' (by omega)) $$ Hc HP HW K
    · obtain rfl : op = Jit.Op.BAND := h
      iapply (xbi_bw (a := 0x410f20#64) (opc := 0x21) (by decide) (by omega) hcfg (by rw [hrip]; decide) h4'' hal hs8 hR'' (by omega)) $$ Hc HP HW K
    · obtain rfl : op = Jit.Op.BOR := h
      iapply (xbi_bw (a := 0x410f40#64) (opc := 0x09) (by decide) (by omega) hcfg (by rw [hrip]; decide) h4'' hal hs8 hR'' (by omega)) $$ Hc HP HW K
    · obtain rfl : op = Jit.Op.BXOR := h
      iapply (xbi_bw (a := 0x410f60#64) (opc := 0x31) (by decide) (by omega) hcfg (by rw [hrip]; decide) h4'' hal hs8 hR'' (by omega)) $$ Hc HP HW K
    · obtain rfl : op = Jit.Op.SHL := h
      iapply (xbi_shl (by omega) hcfg (by rw [hrip]; decide) h4'' hal hs8 hR'' (by omega)) $$ Hc HP HW K
    · obtain rfl : op = Jit.Op.SHR := h
      iapply (xbi_shr (by omega) hcfg (by rw [hrip]; decide) h4'' hal hs8 hR'' (by omega)) $$ Hc HP HW K
    · obtain rfl : op = Jit.Op.USHR := h
      iapply (xbi_ushr (by omega) hcfg (by rw [hrip]; decide) h4'' hal hs8 hR'' (by omega)) $$ Hc HP HW K
  · rw [if_pos (xbi_ar_dflt op hop (by omega))] at hrip
    rw [xbi_gia_dflt op (by omega)]
    iapply K $$ %f %⟨hcfg, hrip, h4', hR'⟩ HW

end SafeJIT.X86.Sep
