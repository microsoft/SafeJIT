import SafeJITX86.Jit.XOpSimple

set_option linter.unusedSectionVars false

/-! # x86 JIT: the code of `DUP`

The per-opcode rule of `DUP` (same shape as `xwp_DUP2`), used by the dispatch. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xj_ex_DUP (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (jexec (genInsn pc Sep.Op.DUP d) i s).2 = { s with
      buf := s.buf ++ ldB T0 R_SLOTS ((i.fc.nlocals + (d - 1)) * 8) ++ stB R_SLOTS ((i.fc.nlocals + d) * 8) T0,
      stype := s.stype.set d.toNat (s.stype.getD (d - 1).toNat 0),
      ssrc := s.ssrc.set d.toNat (s.ssrc.getD (d - 1).toNat (-1)) } := by
  simp +decide [genInsn, genDup, jexec_bind, jexec_map, stackOff, loadStack]

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

/-- **`DUP`**. -/
theorem xj_wp_DUP (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hn : 1 ≤ st.length) (hms : st.length < ε.i.fc.maxStack)
    (hs : XStW s) (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.DUP (st.length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKF ε Φ (jexec (genInsn pc Sep.Op.DUP (st.length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls st -∗ xjRes ε Φ ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  have he := xj_ex_DUP pc st.length ε.i s
  iintro #Hx HK Hty HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  have hJ := hc.seg (bs := ldB T0 R_SLOTS ((ε.i.fc.nlocals + ((st.length : Int) - 1)) * 8) ++
      stB R_SLOTS ((ε.i.fc.nlocals + (st.length : Int)) * 8) T0) (by rw [he]; simp) (by rw [he])
      (by rw [he]) hs.stB (by simp [emitB])
  have hfc : ε.i.fc = ε.fi.fc := hin.1
  have hlt : ls.length + st.length < ε.N := by rw [hfc] at hls hms; omega
  iapply (xo_wp_ldstk (k := st.length - 1) (by omega) hls hN (by omega) hJ.left hfit hr hrip) $$ Hc HR
  iintro %f1 %⟨hr1, hrip1, hg1⟩ #Hv1 HR
  iapply (xo_wp_push (r := T0) (by decide) hls hN (by omega) rfl hJ.right hfit hr1 hrip1) $$ Hc [] HR
  · rw [xo_regs_T0 hg1]; iexact Hv1
  iintro %g %⟨hrg, hripg, -⟩ HR
  rw [xo_regs_T0 hg1]
  have t0 : ((st.length : Int)).toNat = st.length := by omega
  have t1 : ((st.length : Int) - 1).toNat = st.length - 1 := by omega
  ihave Hty := xo_ty_dup (s' := (jexec (genInsn pc Sep.Op.DUP (st.length : Int)) ε.i s).2)
    (k := st.length - 1) (by omega) (by rw [he]; simp only [t0, t1])
    (by rw [he]; simp only [t0, t1]) (by rw [he]) $$ Hty
  unfold xjKF
  iapply HK $$ %g %ls %_ %⟨hrg, by rw [hripg, he]; exact xb_jpc_eq _ (by simp; omega), hls, by simp⟩ Hty HR HVC

end

end SafeJIT.X86.Jit
