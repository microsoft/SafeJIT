import SafeJITX86.SpecParam
import SafeJITX86.Jit.Intf.XBinOps
import SafeJITX86.Jit.XBinDblB
import SafeJITX86.Jit.XPcMap

/-! # x86 JIT: the per-opcode proofs of the arithmetic instructions

Dispatches `genInsn` at a binary or unary operator on the strategy, as `genInsn`/`genBinop`/
`genUnop` do, to the per-strategy proofs (`xwp_binInt`, `xwp_binDbl`, `xwp_binGen`, …), and
proves the leading `deoptIf none` of an instruction without feedback. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xb_opSize_bin {op : Nat} (hb : isBinop op) : opSize op = 1 := by
  unfold isBinop at hb; simp only [Sep.Op.ADD, Sep.Op.SNE, decide_eq_true_eq] at hb
  unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]

/-- The code offsets of bytecode pcs are within the code. -/
theorem xb_lab_lt (i : JIn) (hl : (compile i).buf.length < 2 ^ 31) (t : Nat) : xjLab i t < 2 ^ 31 := by
  unfold xjLab
  rw [List.getD_eq_getElem?_getD]
  by_cases ht : t < i.fc.len
  · obtain ⟨v, hv, -, h2⟩ := xjLoopEnd_pcMap i ht
    rw [hv, Option.getD_some]
    by_cases h0 : 0 ≤ v
    · obtain ⟨m, -, -, rfl⟩ := h2 h0
      have := xj_traj_buf_le i m; simp; omega
    · omega
  · have hlen : (xjLoopEnd i).pcMap.length = i.fc.len := by
      rw [xjLoopEnd_eq]; exact (xjtraj_pcMapOK i i.fc.len).1
    rw [List.getElem?_eq_none (by omega)]; simp

theorem jexec_genInsn_nofb {pc op : Nat} {d : Int} {i : JIn} {s : JS}
    (h : collectsFeedback op ∧ fbAt i pc = 0) :
    jexec (genInsn pc op d) i s = (0, (jexec (deoptIf none) i s).2) := by
  unfold genInsn; simp only [jexec_bind, jexec_read]; rw [if_pos h]; simp [jexec_map]

theorem jexec_deoptIf_none (i : JIn) (s : JS) (h : s.guards.length ≠ 64) :
    (jexec (deoptIf none) i s).2 = { s with buf := s.buf ++ [0xe9, 0, 0, 0, 0], guards := s.guards ++ [s.buf.length + 1], nguardsTotal := s.nguardsTotal + 1 } := by
  simp [deoptIf, branchFwd, jexec_bind, h, put8, len, le32]

theorem jexec_deoptIf_none_fail (i : JIn) (s : JS) (h : s.guards.length = 64) :
    (jexec (deoptIf none) i s).2.failed = true := by
  simp [deoptIf, jexec_bind, h, fail]

theorem xb_seg_jmpG {i : JIn} {q : Nat} {s : JS} {g : Nat}
    (hc : XCF i q s { s with buf := s.buf ++ [0xe9, 0, 0, 0, 0], guards := s.guards ++ [s.buf.length + 1], nguardsTotal := g })
    (hs : XStB s) : JSeg (compile i).buf s.buf.length ([0xe9] ++ le32 (relTo (s.buf.length + 1) q)) := by
  refine xb_jseg_of_getD ?_ fun k hk => ?_
  · have := (hc.2 (s.buf.length + 4) (by omega) (by simp)).1; simp [le32]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil, le32] at hk
    have c := hc.2 (s.buf.length + k) (by omega) (by simp; omega)
    have nf : ∀ a t, (a, t) ∈ s.fix → ¬ xjIn32 a (s.buf.length + k) := fun a t hm h => by
      have := hs.1 _ hm; simp at this; omega
    by_cases h1 : k < 1
    · rw [c.2.2.2 nf (fun g hm h => by
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · have := hs.2.1 _ hm; omega
        · omega)]
      rw [xb_getD_app_r (by omega), Nat.add_sub_cancel_left]
      rcases (by omega : k = 0) with rfl; rfl
    · rw [c.2.2.1 nf (s.buf.length + 1) (by simp) (by omega)]
      have : s.buf.length + k - (s.buf.length + 1) = k - 1 := by omega
      rw [this]
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;> rfl

section
variable [G : EngineGS] [HG : HeapGS]
variable [SafeJIT.Holds xwp_rtCall.Stmt] [SafeJIT.Holds rt_binop_spec.Stmt]
variable [SafeJIT.Holds rt_unop_spec.Stmt]
set_option maxRecDepth 100000

theorem xb_kf_pcMap {ε : XJEnv} {Φ : Byte → IP} (S : JS) (p : List Int) (n : Nat) :
    xjKF ε Φ { S with pcMap := p } n = xjKF ε Φ S n := rfl

theorem xb_kd_pcMap {ε : XJEnv} {Φ : Byte → IP} (S : JS) (p : List Int) (q : Nat) (ls st : List (BitVec 64)) :
    xjKD ε Φ q { S with pcMap := p } ls st = xjKD ε Φ q S ls st := rfl


spec_holds xwp_NOFB := by
  rw [jexec_genInsn_nofb h] at hc ⊢
  have hg64 : s.guards.length ≠ 64 := fun h => by
    have := hc.1; rw [jexec_deoptIf_none_fail _ _ h] at this; cases this
  rw [jexec_deoptIf_none _ _ hg64] at hc ⊢
  have hj := xb_seg_jmpG hc hs.stB
  have hcfg := hr.1
  have hlt := (hc.2 (s.buf.length + 4) (by omega) (by simp)).1
  iintro #Hx HKD HR
  ihave ⟨%hx, #Hc⟩ := xb_ctx $$ Hx
  obtain ⟨hin, hfit, -, -⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  xjstep Hc hj
  have hr' := xb_regs_same hr hcfg hgpr
  unfold xjKD
  iapply HKD $$ %(by simp) %f %⟨hr', by
    rw [hrip, show s.buf.length + 5 = s.buf.length + 1 + 4 by omega, xb_jpc_rel _ (by omega) hq]⟩ HR

spec_holds xwp_BinN := by
  rw [jexec_genInsn_binN hb hfb hn] at hc ⊢
  have e : ((st.length : Int)).toNat = st.length := by simp
  by_cases hI : strategy ε.i pc = S_INT
  · have T := xwp_binInt (Φ := Φ) (ls := ls) (st := st) (op := op) hI (by omega) e.symm hq hr hrip hls hs hc
    rw [e] at T; exact T
  by_cases hD : strategy ε.i pc = S_DOUBLE
  · have T := xwp_binDbl (Φ := Φ) (ls := ls) (st := st) (op := op) hD (by omega) e.symm hq hr hrip hls hs hc
    rw [e] at T; exact T
  · have T := xwp_binGen (Φ := Φ) (ls := ls) (st := st) ⟨hI, hD⟩ hb (by omega) e.symm hq hr hrip hls hs hc
    rw [e] at T; exact T

spec_holds xwp_BinF := by
  have h1 := xb_opSize_bin hb
  rw [jexec_genInsn_binF hb hfb hu] at hc ⊢
  rw [xb_kf_pcMap, xb_kd_pcMap]
  simp only [h1] at hc ⊢
  replace hc := (hc : XCF ε.i q s (jexec (genBinop pc op (st.length : Int)
    (some (ε.i.fc.byte (pc + 1), ε.i.fc.u16 (pc + 1 + 1)))) ε.i s).2)
  have e : ((st.length : Int)).toNat = st.length := by simp
  have e2 : pc + 1 + 1 = pc + 2 := rfl
  rw [e2] at hc ⊢
  iintro #Hx
  ihave ⟨%hx, -⟩ := xb_ctx $$ Hx
  have hlab := xb_lab_lt ε.i hx.1.2.2.2.2.2.2.2 (ε.i.fc.u16 (pc + 2))
  have hdep' : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 2)) = (st.length : Int).toNat - 2 := by
    rw [hdep, e]; omega
  by_cases hI : strategy ε.i pc = S_INT
  · have T := xwp_binIntF (Φ := Φ) (ls := ls) (st := st) hI hu.1 (by omega) e.symm hq hdep' hlab
      hr hrip hls hs hc
    rw [e] at T; iapply T $$ Hx
  by_cases hD : strategy ε.i pc = S_DOUBLE
  · have T := xwp_binDblF (Φ := Φ) (ls := ls) (st := st) hD hu.1 (by omega) e.symm hq hdep' hlab
      hr hrip hls hs hc
    rw [e] at T; iapply T $$ Hx
  · have T := xwp_binGenF (Φ := Φ) (ls := ls) (st := st) ⟨hI, hD⟩ hb (by omega) e.symm hq hdep' hlab
      hr hrip hls hs hc
    rw [e] at T; iapply T $$ Hx

spec_holds xwp_Un := by
  rw [jexec_genInsn_un ho1 ho2 hfb] at hc ⊢
  have e : ((st.length : Int)).toNat = st.length := by simp
  by_cases hI : strategy ε.i pc = S_INT
  · have T := xwp_unInt (Φ := Φ) (ls := ls) (st := st) (op := op) hI (by omega) e.symm hq hr hrip hls hs hc
    rw [e] at T; exact T
  by_cases hB : strategy ε.i pc = S_BOOL
  · have T := xwp_unBool (Φ := Φ) (ls := ls) (st := st) (op := op) hB (by omega) e.symm hq hr hrip hls hs hc
    rw [e] at T; exact T
  by_cases hD : strategy ε.i pc = S_DOUBLE
  · have T := xwp_unDbl (Φ := Φ) (ls := ls) (st := st) (op := op) hD (by omega) e.symm hq hr hrip hls hs hc
    rw [e] at T; exact T
  · simp only [Sep.Op.DEC] at ho2
    have T := xwp_unGen (Φ := Φ) (ls := ls) (st := st) ⟨hI, hB, hD⟩ (by omega) (by omega) e.symm hq
      hr hrip hls hs hc
    rw [e] at T; exact T

end

end SafeJIT.X86.Jit
