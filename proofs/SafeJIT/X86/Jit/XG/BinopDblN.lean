import SafeJIT.X86.Jit.XG.BinopDblT
import SafeJIT.X86.Jit.XG.BinopDblP

/-! `gen_binop_double`: the negated compare (`NE`, `SNE`) without a fused branch, from
`0x410785`: `ALUI(j, ALU_XOR, 0, RAX, 1)` (`emit` and an inlined `put8`), then `box_bool` and the
store. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]
  [SafeJIT.Holds box_bool_spec.Stmt] [SafeJIT.Holds xrealloc_spec.Stmt] [SafeJIT.Holds jump_to_pc_if_spec.Stmt]

set_option maxHeartbeats 16000000 in
theorem xbd_neg {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {bop tgt : BitVec 32}
    (hn : 56 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410785#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbdR e d bop tgt (f .GPR)) (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 512 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x410510#64 xbdCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (do Jit.ALUI Jit.ALU_XOR 0 Jit.RAX 1; Jit.boxBool Jit.RAX; Jit.storeStack Jit.RAX (d - 2) Jit.AT_BOOL) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  -- push $0; mov $0x83,%ecx; xor %edx,%edx; xor %esi,%esi; push $0; xor %r9d; mov $6,%r8d; mov %rbx,%rdi
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%v0, Q0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%v1, Q1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega, show sp - 72 + 8 = sp - 64 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 64) v1, show sp - 64 = sp - 56 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72) v0, show sp - 72 = sp - 56 - 8 - 8 by bv_omega]
  xstep Hc with Q0 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show n - 7 - 2 = n - 10 + 1 by omega, show sp - 56 - 8 - 8 = sp - 72 by bv_omega,
    show sp - 56 - 8 = sp - 72 + 8#64 by bv_omega]
  iapply (xbd_ecs (e := e) (Φ := Φ) (E := E) (k := n - 10) (s := s) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0x83) (reg := 6) (rm := 0) (mem := false) (disp := 0)
    (c := sp - 72) (by decide) hcfg hrip (by xreg; rw [h4]; bv_omega) (by bv_omega) (by bv_omega)
    (by xreg; exact g3)
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW Q0 Q1
  have hR2 : XbdR e d bop tgt (f2 .GPR) := by
    refine xbdR_ret hk2 ?_
    rw [hgpr]
    repeat' apply xbdR_set
    all_goals first | decide | exact hR
  have hm : Jit.jexec (do Jit.ALUI Jit.ALU_XOR 0 Jit.RAX 1; Jit.boxBool Jit.RAX; Jit.storeStack Jit.RAX (d - 2) Jit.AT_BOOL) e.i s =
      Jit.jexec (do Jit.boxBool Jit.RAX; Jit.storeStack Jit.RAX (d - 2) Jit.AT_BOOL) e.i
        (Jit.jexec (Jit.put8 0x01#8) e.i (Jit.jexec (Jit.emit 0 0 0x83 6 false 0 0) e.i s).2).2 := by
    simp only [Jit.ALUI]; rw [if_pos (by decide)]; rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 0 0x83 6 false 0 0).h e.i s
  clear hgpr hcfg hrip hk2 hm g3 hR
  have hrip : f2 .RIP = 0x4107a3#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0x83 6 false 0 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- pop %rcx
  rw [ptsN_eq_bytes 8 (sp - 72) 0]
  xstep Hc with Q0 (v := (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  ihave Q0 := ptsN_of_bytes $$ Q0
  rw [show n - 10 + 1 = n - 7 - 2 by omega, show sp - 72 = sp - 56 - BitVec.ofNat 64 (8 * 2) by bv_omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 56) (n := n - 7) (s := s1) 2 (by omega) (by bv_omega) $$ [HW Q0 Q1]
  · iframe HW
    iapply slots_succ.2
    isplitl [Q0]
    · iexists _; iexact Q0
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    iapply slots_zero
  ihave ⟨Hs, Hos, Hb, Hcl⟩ := xgW_buf 19 (by omega) $$ HW
  rw [show sp - 56 - BitVec.ofNat 64 (8 * 19) = sp - 56 - 152 by bv_omega]
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  iapply (xbp_s1 (os := e.os) (Gr := f2 .GPR) (s := sp - 56) (j := e.j) (pm := e.pm) (bs := s1.buf) hcfg hrip
    (by xreg; rw [h42]; bv_omega) (by xreg; exact hR2.r3) (fun _ _ => rfl) (by omega)) $$ Hc HR HΦ Hs Hos Hb
  iintro %f3 %⟨hc3, hr3, h43, hk3⟩ Hs Hos Hb
  ihave HW := Hcl $$ %(s1.buf ++ [0x01#8]) %(by simp) Hs Hos Hb
  have hR3 : XbdR e d bop tgt (f3 .GPR) := by
    refine xbdR_ret hk3 ?_
    rw [hgpr]
    repeat' apply xbdR_set
    all_goals first | decide | exact hR2
  rw [show (Jit.jexec (Jit.put8 0x01#8) e.i s1).2 = { s1 with buf := s1.buf ++ [0x01#8] } from rfl]
  iapply (xbd_bb (e := e) (s := { s1 with buf := s1.buf ++ [0x01#8] }) hn hc3 hr3 h43 hsp hal hs8 hR3 hd0 hd
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hpm)
    $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk

end SafeJIT.X86.Sep
