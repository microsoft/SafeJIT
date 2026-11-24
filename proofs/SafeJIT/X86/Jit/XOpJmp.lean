import SafeJIT.X86.Jit.XOpSimple
import SafeJIT.X86.Jit.XExit

set_option linter.unusedSectionVars false

/-! # x86 JIT: jumps, deoptimization without feedback, `RETURN`

`jmp rel32` (to a bytecode's code, to the deopt stub, to the epilogue) and the `spec_holds`
proofs of `xwp_JMP` and `xwp_RETURN` (interfaces in `Jit/Intf/XOps.lean`). -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xo_ex_NOFB {pc op : Nat} {d : Int} {i : JIn} {s : JS} (h : collectsFeedback op ∧ fbAt i pc = 0) :
    (jexec (genInsn pc op d) i s).2 = (jexec (deoptIf none) i s).2 := by
  have hrd : jexec (read : JM JIn) i s = (i, s) := rfl
  simp only [genInsn, jexec_bind, hrd]
  rw [if_pos h]; simp [jexec_bind, jexec_map]

theorem xo_ex_deopt0 (i : JIn) (s : JS) (h : s.guards.length ≠ 64) :
    (jexec (deoptIf none) i s).2 = { s with buf := s.buf ++ [0xe9, 0, 0, 0, 0], guards := s.guards ++ [s.buf.length + 1], nguardsTotal := s.nguardsTotal + 1 } := by
  simp [deoptIf, jexec_bind, h, branchFwd, put8, len, le32, jexec_map]

theorem xo_ex_deopt0_fail (i : JIn) (s : JS) (h : s.guards.length = 64) :
    (jexec (deoptIf none) i s).2.failed = true := by
  simp [deoptIf, jexec_bind, h, fail]

theorem xo_set4_jmp (l : List Byte) (r : BitVec 32) :
    ((((l ++ [0xe9, 0, 0, 0, 0]).set (l.length + 1) (r.extractLsb' 0 8)).set (l.length + 1 + 1)
      (r.extractLsb' 8 8)).set (l.length + 1 + 2) (r.extractLsb' 16 8)).set (l.length + 1 + 3)
      (r.extractLsb' 24 8) = l ++ ([0xe9] ++ le32 r) := by
  simp only [Nat.add_assoc, Nat.reduceAdd, xb_set_app]
  simp [le32]

theorem xo_ex_JMP (pc : Nat) (d : Int) (i : JIn) (s : JS) (hj : ¬ xjHead i s (i.fc.u16 (pc + 1))) :
    (jexec (genInsn pc Sep.Op.JMP d) i s).2 = { s with buf := s.buf ++ [0xe9, 0, 0, 0, 0], fix := s.fix ++ [(s.buf.length + 1, i.fc.u16 (pc + 1))] } := by
  have e : (jexec (genInsn pc Sep.Op.JMP d) i s).2 = (jexec (jumpToPcIf none (i.fc.u16 (pc + 1))) i s).2 := by
    simp +decide [genInsn, jexec_bind, jexec_map]
  unfold xjHead at hj
  rw [e]; simp only [jumpToPcIf, jexec_bind, jexec_get, jexec_read]
  rw [if_neg hj]
  simp [jexec_bind, branchFwd, put8, len, le32, jexec_map]

theorem xo_ex_JMP_head (pc : Nat) (d : Int) (i : JIn) (s : JS) (hj : xjHead i s (i.fc.u16 (pc + 1))) :
    (jexec (genInsn pc Sep.Op.JMP d) i s).2 = { s with buf := s.buf ++
      ([0xe9] ++ le32 (relTo (s.buf.length + 1) (s.head.getD (i.fc.u16 (pc + 1)) (-1)).toNat)) } := by
  have e : (jexec (genInsn pc Sep.Op.JMP d) i s).2 = (jexec (jumpToPcIf none (i.fc.u16 (pc + 1))) i s).2 := by
    simp +decide [genInsn, jexec_bind, jexec_map]
  unfold xjHead at hj
  rw [e]; simp only [jumpToPcIf, jexec_bind, jexec_get, jexec_read]
  rw [if_pos hj]
  simp only [jexec_bind, patchTo, jexec_modify]
  rw [jexec_branchFwd]
  dsimp only [xjBrOp]
  congr 1
  rw [← xo_set4_jmp]
  simp [le32]

/-- The code of `RETURN` after the load of the result. -/
def xoRetB (o : Nat) (ep : Nat) : List Byte :=
  stB R_FRAME F_RET RAX ++ [49, 192] ++ ([0xe9] ++ le32 (relTo (o + (stB R_FRAME F_RET RAX).length + 3) ep))

theorem xo_ex_RETURN (pc : Nat) (d : Int) (i : JIn) (s : JS) (hvf : s.virt = false) :
    (jexec (genInsn pc Sep.Op.RETURN d) i s).2 = { s with buf := (s.buf ++ ldB RAX R_SLOTS ((i.fc.nlocals + (d - 1)) * 8) ++
      xoRetB (s.buf ++ ldB RAX R_SLOTS ((i.fc.nlocals + (d - 1)) * 8)).length s.epilogue) } := by
  simp +decide [genInsn, genReturn, jexec_bind, jexec_map, stackOff, loadStack, hvf, jumpBack, jumpFwd, branchFwd, put8, len, patchTo, ALU, jexec_emit, ALU_XOR, RAX]
  generalize ldB 0 R_SLOTS _ = L1
  have hE : emitB 0 0 49 0 false 0 0 = [49, 192] := by decide
  rw [hE, show le32 0#32 = [0, 0, 0, 0] from rfl]
  unfold xoRetB
  rw [show RAX = 0 from rfl]
  generalize stB R_FRAME F_RET 0 = L2
  have e : s.buf.length + (L1.length + (L2.length + (([49, 192] : List Byte).length +
      (([0, 0, 0, 0] : List Byte).length + 1)))) - 4 = (s.buf ++ L1 ++ L2 ++ [49, 192]).length + 1 := by
    simp; omega
  rw [e, show s.buf ++ (L1 ++ (L2 ++ ([49, 192] ++ [233#8, 0, 0, 0, 0]))) =
    (s.buf ++ L1 ++ L2 ++ [49, 192]) ++ [0xe9, 0, 0, 0, 0] by simp, xo_set4_jmp]
  have e2 : (s.buf ++ L1 ++ L2 ++ [49, 192]).length + 1 = s.buf.length + L1.length + L2.length + 3 := by
    simp; omega
  rw [e2]; simp

theorem xo_seg_jmpg {i : JIn} {q : Nat} {s : JS} {g : Nat}
    (hc : XCF i q s { s with buf := s.buf ++ [0xe9, 0, 0, 0, 0], guards := s.guards ++ [s.buf.length + 1], nguardsTotal := g })
    (hs : XStB s) : JSeg (compile i).buf s.buf.length ([0xe9] ++ le32 (relTo (s.buf.length + 1) q)) := by
  refine xb_jseg_of_getD ?_ fun k hk => ?_
  · have := (hc.2 (s.buf.length + 4) (by omega) (by simp)).1; simp [le32]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil, le32] at hk
    have c := hc.2 (s.buf.length + k) (by omega) (by simp; omega)
    have nf : ∀ a t, (a, t) ∈ s.fix → ¬ xjIn32 a (s.buf.length + k) := fun a t hm h => by
      have := hs.1 _ hm; simp at this; omega
    by_cases h2 : k < 1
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

theorem xo_seg_jmpf {i : JIn} {q : Nat} {s : JS} {t : Nat}
    (hc : XCF i q s { s with buf := s.buf ++ [0xe9, 0, 0, 0, 0], fix := s.fix ++ [(s.buf.length + 1, t)] })
    (hs : XStB s) : 0 ≤ (xjLoopEnd i).pcMap.getD t (-1) ∧
      JSeg (compile i).buf s.buf.length ([0xe9] ++ le32 (relTo (s.buf.length + 1) (xjLab i t))) := by
  refine ⟨((hc.2 (s.buf.length + 1) (by omega) (by simp)).2.1 (s.buf.length + 1) t (by simp) (by omega)).1,
    xb_jseg_of_getD ?_ fun k hk => ?_⟩
  · have := (hc.2 (s.buf.length + 4) (by omega) (by simp)).1; simp [le32]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil, le32] at hk
    have c := hc.2 (s.buf.length + k) (by omega) (by simp; omega)
    by_cases h2 : k < 1
    · rw [c.2.2.2 (fun a t' hm h => by
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hm
          · have := hs.1 _ hm; simp at this; omega
          · cases hm; omega)
        (fun g hm h => by have := hs.2.1 _ hm; omega)]
      rw [xb_getD_app_r (by omega), Nat.add_sub_cancel_left]
      rcases (by omega : k = 0) with rfl; rfl
    · rw [(c.2.1 (s.buf.length + 1) t (by simp) (by omega)).2]
      have : s.buf.length + k - (s.buf.length + 1) = k - 1 := by omega
      rw [this]
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;> rfl

section
variable [G : EngineGS]
set_option maxRecDepth 100000

/-- **`jmp rel32`** to the code offset `t`. -/
theorem xo_wp_jmp {E : CoPset} {Φ : Byte → IP} {B : Addr} {C : List Byte} {n t : Nat} {f : Regs}
    (hfit : x86JitFits B C.length) (hs : JSeg C n ([0xe9] ++ le32 (relTo (n + 1) t))) (hcfg : Cfg f)
    (hrip : f .RIP = jpc B n) (hn : n + 5 < 2 ^ 31) (ht : t < 2 ^ 31) :
    ⊢ codeAt B C -∗ ▷ (∀ g, ⌜Cfg g ∧ g .GPR = f .GPR ∧ g .RIP = jpc B t⌝ -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HK
  xjstep Hc hs
  iapply HK $$ %f %⟨hcfg, hgpr, by rw [hrip, show n + 5 = n + 1 + 4 by omega, xb_jpc_rel _ (by omega) ht]⟩

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}
set_option maxRecDepth 100000

theorem xo_regs_same {ε : XJEnv} {f g : Regs} {ls : List (BitVec 64)} (hr : XRegsOk ε f ls) (hc : Cfg g)
    (hg : g .GPR = f .GPR) : XRegsOk ε g ls :=
  xo_regs_agree hr hc (fun r _ => by rw [hg])

spec_holds xwp_JMP := by
  iintro #Hx HK #Ht HR HVC
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, -, -⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  ihave #L := xtyOk_ltV $$ Ht
  unfold xjKJ
  by_cases hjh : xjHead ε.i s (ε.i.fc.u16 (pc + 1))
  · rw [xo_ex_JMP_head _ _ _ _ hjh] at hc
    have hj := XCF.seg hc rfl rfl rfl hs.stB (by simp)
    have hlt := (hc.2 (s.buf.length + 4) (by omega) (by simp [le32])).1
    have hhb := hs.2.2 (ε.i.fc.u16 (pc + 1))
    have hh0 := hjh.1
    have hdst : xjDest ε.i s (ε.i.fc.u16 (pc + 1)) = (s.head.getD (ε.i.fc.u16 (pc + 1)) (-1)).toNat :=
      if_pos hjh
    iapply xo_wp_jmp hfit hj hr.1.1 hrip (by omega) (by omega) $$ Hc
    iintro !> %g %⟨hcfg, hgpr, hripg⟩
    iapply HK $$ %s %g %ls %st %⟨rfl, xo_regs_same hr hcfg hgpr, by rw [hripg, hdst], hls, hd,
      fun h => absurd hjh h⟩ L HR HVC
  · rw [xo_ex_JMP _ _ _ _ hjh] at hc
    obtain ⟨hpm, hj⟩ := xo_seg_jmpf hc hs.stB
    have hlt := (hc.2 (s.buf.length + 4) (by omega) (by simp)).1
    have hdst : xjDest ε.i s (ε.i.fc.u16 (pc + 1)) = xjLab ε.i (ε.i.fc.u16 (pc + 1)) := if_neg hjh
    iapply xo_wp_jmp hfit hj hr.1.1 hrip (by omega) hlab $$ Hc
    iintro !> %g %⟨hcfg, hgpr, hripg⟩
    iapply HK $$ %s %g %ls %st %⟨rfl, xo_regs_same hr hcfg hgpr, by rw [hripg, hdst], hls, hd,
      fun _ => hpm⟩ L HR HVC

set_option maxHeartbeats 1000000 in
spec_holds xwp_RETURN := by
  rw [xo_ex_RETURN _ _ _ _ hvf] at hc
  generalize hO : ((ε.i.fc.nlocals : Int) + (((st ++ [v]).length : Int) - 1)) * 8 = O at hc
  have hJ := hc.seg (bs := ldB RAX R_SLOTS O ++ xoRetB (s.buf ++ ldB RAX R_SLOTS O).length s.epilogue)
    (by simp) rfl rfl hs.stB (by simp [xoRetB])
  have hlt := hJ.le
  have hJ2 := hJ.right
  unfold xoRetB at hJ2
  have hS := hJ2.left.left
  have hX := hJ2.left.right
  have hJ3 := hJ2.right
  simp only [List.length_append, xoRetB, le32, List.length_cons, List.length_nil] at hlt
  simp only [List.length_append, List.length_cons, List.length_nil] at hJ3 hX hS
  generalize hnL : (ldB RAX R_SLOTS O).length = nL at hlt hJ3 hX hS
  iintro #Hx HR
  ihave ⟨%hx, #Hc⟩ := xo_ctx $$ Hx
  obtain ⟨hin, hfit, hNN, hEe⟩ := hx
  have hlen := hin.2.2.2.2.2.2.2
  ihave ⟨%hN, HR⟩ := xb_res_hN hEe $$ HR
  have hk : st.length < (st ++ [v]).length := by simp
  ihave ⟨#Hv, HR⟩ := xb_res_val hk $$ HR
  iapply (xv_wp_ldSlot (rd := RAX) (j := ε.i.fc.nlocals + st.length) (v := v) (by decide)
    (by rw [← hO]; simp) (by simp; omega)
    (fun lm h1 _ => by rw [List.getElem?_append_right (by omega)]; simp [h1, hls])
    hN hJ.left hfit hr.1 hrip) $$ Hc HR
  iintro %f1 %⟨hc1, hrip1, hg1⟩ HR
  have hr1 : XRegsOk ε f1 ls := xo_regs_agree hr hc1 (fun r h => by
    rw [hg1, vector_set!_getElem!_ne _ _ _ _ (by rw [show RAX = 0 from rfl]; omega)])
  simp only [List.getElem_concat_length]
  unfold xjRes xjResM
  icases HR with ⟨%lm, %hlm, ⟨HR, HA⟩, #Hok⟩
  ihave ⟨%w, Hp⟩ := SafeJIT.X86.Sep.anyBytes_word8 $$ HA
  have hv1 : (f1 .GPR)[RAX]! = v := by rw [hg1]; exact xb_set_self _ _ _ (by decide)
  have L := wp_jstore (E := ε.msk) (Φ := Φ) (r := RAX) (base := R_FRAME) (off := F_RET) (p := rwPerm) (w := w)
    (a := ε.fr + 24) (by decide) (by decide) (by decide) (by decide) (by decide) hS hfit hr1.1.1
    (by rw [hrip1, hnL])
    (by rw [hr1.1.2.2.2]; rfl) rfl rfl
  iapply L $$ Hc Hp
  iintro !> Hp %f2 %h2
  obtain ⟨hcfg2, hrip2, hg2, -⟩ := h2
  have hr2 := xo_regs_same hr1 hcfg2 hg2
  rw [hv1]
  clear hcfg2
  have hcfg := hr2.1.1
  xjstep Hc hX
  iapply xo_wp_jmp hfit hJ3 hcfg (by rw [hrip]; exact xb_jpc_eq _ (by omega)) (by omega) hep2 $$ Hc
  iintro !> %g %⟨hcfg3, hgpr3, hrip3⟩
  have h0 : (g .GPR)[RAX]!.setWidth 32 = 0 := by
    rw [hgpr3, hgpr]; simp only [RAX]; rw [xb_set_self _ _ _ (by decide)]; rfl
  have hp3 : XPin ε g := hr2.1.agree hcfg3 (fun r h => by
    rw [hgpr3, hgpr, vector_set!_getElem!_ne _ _ _ _ (by omega), hg2])
  iapply xwp_return (r := v) hp3 (by rw [hrip3, hep]) h0 $$ Hx Hp Hv HR

end

end SafeJIT.X86.Jit
