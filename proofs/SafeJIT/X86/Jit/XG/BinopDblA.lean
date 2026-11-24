import SafeJIT.X86.Jit.XG.BinopDblT

/-! `gen_binop_double`: the arithmetic (`ADDSD`, …, `MOVQ_RX`, `canon_nan`, the store). -/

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
  [SafeJIT.Holds jump_to_pc_if_spec.Stmt] [SafeJIT.Holds box_bool_spec.Stmt]
  [SafeJIT.Holds canon_nan_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- The shared arithmetic code at `0x410599` (the stack arguments `1`, `0` of the `emit` of the
operation pushed): `emit(j, 0xf2, 0, opc, XMM0, 0, XMM1, 0)`, `MOVQ_RX(j, RAX, XMM0)`,
`canon_nan(j, RAX)`, and the store. -/
theorem xbd_ar0 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {bop tgt : BitVec 32} {opc : Nat}
    (hn : 56 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410599#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbdR e d bop tgt (f .GPR)) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0)
    (h9 : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8) (hopc : opc < 65536)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 512 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x410510#64 xbdCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s -∗
      ptsN (sp - 72) (.own 1) rwPerm 8 (1 : BitVec 64) -∗ ptsN (sp - 64) (.own 1) rwPerm 8 (0 : BitVec 64) -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.emit 0xf2 0 opc 0 false 1 0 >>= fun _ => Jit.MOVQ_RX Jit.RAX Jit.XMM0 >>= fun _ =>
          Jit.canonNan Jit.RAX >>= fun _ => Jit.storeStack Jit.RAX (d - 2) Jit.AT_DOUBLE) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Q0 Q1 P7 P6 P5 P4 P3 P2 P1 Hr Hk
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  -- mov %rbx,%rdi; xor %edx,%edx; mov $0xf2,%esi; call emit
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  have hR1 : XbdR e d bop tgt (f .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR
  rw [show n - 9 = n - 10 + 1 by omega, show sp - 64 = sp - 72 + 8#64 by bv_omega]
  iapply (xbd_ecs (e := e) (Φ := Φ) (E := E) (k := n - 10) (s := s) (va := 1) (vd := 0)
    (pfx := 0xf2) (w := 0) (opc := opc) (reg := 0) (rm := 1) (mem := false) (disp := 0)
    (c := sp - 72) (by decide) hcfg hrip (by xreg; exact h4) (by bv_omega) (by bv_omega)
    (by xreg; exact g3)
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; exact h1) (by xreg; exact h8) (by xreg; exact h9)
    (by decide) (by decide) (by decide) (by decide) hopc (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW Q0 Q1
  have hR2 : XbdR e d bop tgt (f2 .GPR) := xbdR_ret hk2 hR1
  have hm : Jit.jexec (Jit.emit 0xf2 0 opc 0 false 1 0 >>= fun _ => Jit.MOVQ_RX Jit.RAX Jit.XMM0 >>= fun _ =>
      Jit.canonNan Jit.RAX >>= fun _ => Jit.storeStack Jit.RAX (d - 2) Jit.AT_DOUBLE) e.i s =
      Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0 >>= fun _ =>
      Jit.canonNan Jit.RAX >>= fun _ => Jit.storeStack Jit.RAX (d - 2) Jit.AT_DOUBLE) e.i
        (Jit.jexec (Jit.emit 0xf2 0 opc 0 false 1 0) e.i s).2 := by
    rw [Jit.jexec_bind]; rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0xf2 0 opc 0 false 1 0).h e.i s
  clear hgpr hcfg hrip hk2 hm g3 hR hR1 h1 h8 h9
  have hrip : f2 .RIP = 0x4105a8#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize hs1 : (Jit.jexec (Jit.emit 0xf2 0 opc 0 false 1 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- pop %r9; pop %r10
  rw [ptsN_eq_bytes 8 (sp - 72) 1]
  xstep Hc with Q0 (v := (1 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 72 + 8#64) 0]
  xstep Hc with Q1 (v := (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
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
  have h43 : (f2 .GPR)[4]! = sp - 56 := by xreg; rw [h42]; bv_omega
  have hR3 : XbdR e d bop tgt (f2 .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR2
  clear hgpr hR2 h42
  generalize hG3 : f2 .GPR = G3 at *
  -- push $0; push $0; mov $0xf7e,%ecx; mov $1,%edx; mov %rbx,%rdi; xor %r9d; xor %r8d; mov $0x66,%esi
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%v0, Q0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%v1, Q1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega, show sp - 72 + 8 = sp - 64 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 64) v1, show sp - 64 = sp - 56 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h43])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 72) v0, show sp - 72 = sp - 56 - 8 - 8 by bv_omega]
  xstep Hc with Q0 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h43])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  have hR4 : XbdR e d bop tgt (f2 .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR3
  rw [show n - 7 - 2 = n - 10 + 1 by omega, show sp - 56 - 8 - 8 = sp - 72 by bv_omega,
    show sp - 56 - 8 = sp - 72 + 8#64 by bv_omega]
  iapply (xbd_ecs (e := e) (Φ := Φ) (E := E) (k := n - 10) (s := s1) (va := 0) (vd := 0)
    (pfx := 0x66) (w := 1) (opc := 0xf7e) (reg := 0) (rm := 0) (mem := false) (disp := 0)
    (c := sp - 72) (by decide) hcfg hrip (by xreg; rw [h43]; bv_omega) (by bv_omega) (by bv_omega)
    (by xreg; exact hR3.r3)
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f3 %⟨hcfg3, hrip3, h44, hk3⟩ HW Q0 Q1
  have hR5 : XbdR e d bop tgt (f3 .GPR) := xbdR_ret hk3 hR4
  have hm : Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0 >>= fun _ =>
      Jit.canonNan Jit.RAX >>= fun _ => Jit.storeStack Jit.RAX (d - 2) Jit.AT_DOUBLE) e.i s1 =
      Jit.jexec (Jit.canonNan Jit.RAX >>= fun _ => Jit.storeStack Jit.RAX (d - 2) Jit.AT_DOUBLE) e.i
        (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) e.i s1).2 := by
    rw [Jit.jexec_bind]
  rw [hm]
  have hlen2 := (Jit.jgr_emit 0x66 1 0xf7e 0 false 0 0).h e.i s1
  clear hgpr hcfg hrip hk3 hm hR3 hR4 h43
  have hrip : f3 .RIP = 0x4105cd#64 := by rw [hrip3]; decide
  have hcfg := hcfg3
  clear hrip3 hcfg3
  generalize hs2 : (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) e.i s1).2 = s2 at *
  generalize hG4 : f3 .GPR = G4 at *
  -- mov %rbx,%rdi; xor %esi,%esi; call canon_nan
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  have y4 : (f3 .GPR)[4]! = sp - 72 := by xreg; exact h44
  have y7 : (f3 .GPR)[7]! = e.j := by xreg; exact hR5.r3
  have y6 : (f3 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have hR6 : XbdR e d bop tgt (f3 .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR5
  clear hgpr hR5 h44
  generalize hG5 : f3 .GPR = G5 at *
  iapply (xbd_cs (e := e) (Φ := Φ) (E := E) (k := n - 10) (s := s2) (m := Jit.canonNan Jit.RAX) (r := noRes)
    (a := 0x4105d2#64) (t := 0x40cb50#64) (c := sp - 72) (by decide) hcfg hrip (by rw [hG5, y4]) (by bv_omega)
    (fun f' hc' hr' hg' => canon_nan_spec (by
      refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG5] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · bv_omega
      · exact y7) (by omega)
      (by rw [hg', hG5]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact y6)
      (by decide) (by omega))) $$ Hc HP HW
  iintro %f4 %⟨hcfg4, hrip4, h45, hk4⟩ HW
  have hR7 : XbdR e d bop tgt (f4 .GPR) := xbdR_ret hk4 (hG5 ▸ hR6)
  have hlen3 := (Jit.jgr_canonNan Jit.RAX).h e.i s2
  rw [Jit.jexec_bind]
  clear hk4 hR6 y4 y6 y7
  have hrip : f4 .RIP = 0x4105d7#64 := by rw [hrip4]; decide
  have hcfg := hcfg4
  clear hrip4 hcfg4
  generalize hs3 : (Jit.jexec (Jit.canonNan Jit.RAX) e.i s2).2 = s3 at *
  generalize hG6 : f4 .GPR = G6 at *
  -- add $0x18,%rsp
  xstep Hc
  clear hzf hsf hpf hcf hof
  rw [show n - 10 + 1 = n - 7 - 2 by omega, show sp - 72 = sp - 56 - BitVec.ofNat 64 (8 * 2) by bv_omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 56) (n := n - 7) (s := s3) 2 (by omega) (by bv_omega) $$ [HW Q0 Q1]
  · iframe HW
    iapply slots_succ.2
    isplitl [Q0]
    · iexists _; iexact Q0
    rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) + 8 = sp - 56 - BitVec.ofNat 64 (8 * 2) + 8#64 by rfl]
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    iapply slots_zero
  have hR8 : XbdR e d bop tgt (f4 .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR7
  have h46 : (f4 .GPR)[4]! = sp - 48 := by xreg; rw [h45]; bv_omega
  rw [show Jit.storeStack Jit.RAX (d - 2) Jit.AT_DOUBLE = Jit.storeStack 0 (d - 2) 2 from rfl]
  iapply (xbd_st (e := e) (s := s3) (t := 2) (by decide) hn hcfg hrip h46 hsp hal hs8 hR8 hd0 hd
    (by omega) hpm) $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk


set_option maxHeartbeats 16000000 in
/-- The four entries of the arithmetic (`SUB`, `DIV`, `MUL`, `ADD`): push the stack arguments of
the `emit`, load the opcode, and jump to `0x410599` (`xbd_ar0`). -/
theorem xbd_arE {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {bop tgt : BitVec 32} {a : Addr} {opc : Nat}
    (ha : (a, opc) ∈ [(0x41056a#64, 0xf5c), (0x41058a#64, 0xf5e), (0x410600#64, 0xf59), (0x410618#64, 0xf58)])
    (hn : 56 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbdR e d bop tgt (f .GPR))
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 512 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x410510#64 xbdCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.emit 0xf2 0 opc 0 false 1 0 >>= fun _ => Jit.MOVQ_RX Jit.RAX Jit.XMM0 >>= fun _ =>
          Jit.canonNan Jit.RAX >>= fun _ => Jit.storeStack Jit.RAX (d - 2) Jit.AT_DOUBLE) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
  have hopc : opc < 65536 := by
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at ha
    omega
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%v0, Q0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%v1, Q1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega, show sp - 72 + 8 = sp - 64 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 64) v1, show sp - 64 = sp - 56 - 8 by bv_omega]
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at ha
  -- push $0; xor %r9d; xor %r8d; mov $opc,%ecx; push $1; jmp 0x410599
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72) v0, show sp - 72 = sp - 56 - 8 - 8 by bv_omega]
  xstep Hc with Q0 writes (bytesOf 8 (1 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  first | (have _ : f .RIP = 0x410599#64 := hrip) | xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show n - 7 - 2 = n - 9 by omega, show sp - 56 - 8 - 8 = sp - 72 by bv_omega,
    show sp - 56 - 8 = sp - 64 by bv_omega]
  iapply (xbd_ar0 (e := e) (s := s) hn hcfg hrip (by xreg; rw [h4]; bv_omega) hsp hal hs8
    (by rw [hgpr]; repeat' apply xbdR_set
        all_goals first | decide | exact hR)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) hopc hd0 hd hl hpm)
    $$ Hc HP HW Q0 Q1 P7 P6 P5 P4 P3 P2 P1 Hr Hk)

end SafeJIT.X86.Sep
