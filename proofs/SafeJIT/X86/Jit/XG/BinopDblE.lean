import SafeJIT.X86.Jit.XG.BinopDblM

/-! `gen_binop_double`: the default comparison (`EQ`, `NE`, …: `UCOMISD`, `SETCC(E)`, `SETCC(NP)`,
`AND`), up to `MOVZX8` (`xbd_mzB`). -/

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
/-- The default comparison from `0x41071c`: `SETCC(j, CC_NP, RCX)`, `ALU(j, ALU_AND, 0, RAX, RCX)`. -/
theorem xbd_eqB {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {bop tgt v5 : BitVec 32} {br : Option (Nat × Nat)} {negate : Prop} [Decidable negate]
    (hn : 56 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x41071c#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbdR e d bop tgt (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = v5)
    (hbop : bop = match br with | none => 0xffffffff#32 | some b => BitVec.ofNat 32 b.1)
    (htgt : ∀ b, br = some b → tgt = BitVec.ofNat 32 b.2) (hbr' : XBrOk e.fi.fc.len br)
    (hng : negate ↔ v5 = 0x18#32)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 1056 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410510#64 xbdCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.SETCC Jit.CC_NP Jit.RCX >>= fun _ => Jit.ALU Jit.ALU_AND 0 Jit.RAX Jit.RCX >>= fun _ =>
          Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  -- xor %r9d; xor %r8d; push $0; mov $0xf9b,%ecx; xor %edx; xor %esi; push $1; mov %rbx,%rdi
  xstep Hc
  xstep Hc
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
  xstep Hc with Q0 writes (bytesOf 8 (1 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  have a4 : (f .GPR)[4]! = sp - 72 := by xreg; rw [h4]; bv_omega
  have a7 : (f .GPR)[7]! = e.j := by xreg; exact g3
  have a6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have a2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have a1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xf9b := by xreg; rfl
  have a8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have h5 : (f .GPR)[5]!.setWidth 32 = v5 := by xreg; exact h5
  have hR1 : XbdR e d bop tgt (f .GPR) :=
    ⟨by xreg; exact hR.r3, by xreg; exact hR.r12, by xreg; exact hR.r13, by xreg; exact hR.r14⟩
  have a9 : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by xreg; rfl
  rw [show n - 7 - 2 = n - 10 + 1 by omega, show sp - 56 - 8 - 8 = sp - 72 by bv_omega,
    show sp - 56 - 8 = sp - 72 + 8#64 by bv_omega]
  iapply (xbd_ecs (e := e) (Φ := Φ) (E := E) (k := n - 10) (s := s) (va := 1) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0xf9b) (reg := 0) (rm := 1) (mem := false) (disp := 0)
    (c := sp - 72) (by decide) hcfg hrip a4 (by bv_omega) (by bv_omega) a7
    (by omega) a6 a2 a1 a8 a9 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW Q0 Q1
  have hR2 : XbdR e d bop tgt (f2 .GPR) := xbdR_ret hk2 hR1
  have h52 : (f2 .GPR)[5]!.setWidth 32 = v5 := by rw [hk2 5 (by decide)]; exact h5
  have hm : Jit.jexec (Jit.SETCC Jit.CC_NP Jit.RCX >>= fun _ => Jit.ALU Jit.ALU_AND 0 Jit.RAX Jit.RCX >>= fun _ =>
      Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i s =
      Jit.jexec (Jit.ALU Jit.ALU_AND 0 Jit.RAX Jit.RCX >>= fun _ => Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i
        (Jit.jexec (Jit.emit 0 0 0xf9b 0 false 1 0) e.i s).2 := by
    rw [Jit.jexec_bind]; rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 0 0xf9b 0 false 1 0).h e.i s
  clear hgpr hcfg hrip hk2 hm g3 hR h5
  have hrip : f2 .RIP = 0x410737#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0xf9b 0 false 1 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- push $0; xor %r9d,%r9d; mov $1,%r8d; push $0; mov $0x21,%ecx; xor %edx; xor %esi; mov %rbx,%rdi
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%v0, Q2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%v1, Q3⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 72 - BitVec.ofNat 64 (8 * 2) = sp - 88 by bv_omega, show sp - 88 + 8 = sp - 80 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 80) v1, show sp - 80 = sp - 72 - 8 by bv_omega]
  xstep Hc with Q3 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 88) v0, show sp - 88 = sp - 72 - 8 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q2 := ptsN_of_bytes $$ Q2
  ihave Q3 := ptsN_of_bytes $$ Q3
  rw [show n - 10 + 1 - 2 = n - 12 + 1 by omega, show sp - 72 - 8 - 8 = sp - 88 by bv_omega,
    show sp - 72 - 8 = sp - 88 + 8#64 by bv_omega, show sp - 72 + 8#64 = sp - 64 by bv_omega]
  have b4 : (f2 .GPR)[4]! = sp - 88 := by xreg; rw [h42]; bv_omega
  have b7 : (f2 .GPR)[7]! = e.j := by xreg; exact hR2.r3
  have b6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have b2 : (f2 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have b1 : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x21 := by xreg; rfl
  have b8 : (f2 .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 1 := by xreg; rfl
  have b9 : (f2 .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by xreg; rfl
  have hR3 : XbdR e d bop tgt (f2 .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR2
  have h53 : (f2 .GPR)[5]!.setWidth 32 = v5 := by xreg; exact h52
  clear hgpr
  iapply (xbd_ecs (e := e) (Φ := Φ) (E := E) (k := n - 12) (s := s1) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0x21) (reg := 1) (rm := 0) (mem := false) (disp := 0)
    (c := sp - 88) (by decide) hcfg hrip b4 (by bv_omega) (by bv_omega) b7
    (by omega) b6 b2 b1 b8 b9 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)) $$ Hc HP HW Q2 Q3
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ HW Q2 Q3
  have hR4 : XbdR e d bop tgt (f3 .GPR) := xbdR_ret hk3 hR3
  have h54 : (f3 .GPR)[5]!.setWidth 32 = v5 := by rw [hk3 5 (by decide)]; exact h53
  have hm : Jit.jexec (Jit.ALU Jit.ALU_AND 0 Jit.RAX Jit.RCX >>= fun _ => Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ =>
      xbdRest br negate d) e.i s1 = Jit.jexec (Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i
        (Jit.jexec (Jit.emit 0 0 0x21 1 false 0 0) e.i s1).2 := by
    rw [Jit.jexec_bind]; rfl
  rw [hm]
  have hlen2 := (Jit.jgr_emit 0 0 0x21 1 false 0 0).h e.i s1
  clear hcfg hrip hk3 hm hR3 h53 hR2 h52 b4 b7 b6 b2 b1 b8 b9
  have hrip : f3 .RIP = 0x410755#64 := by rw [hrip3]; decide
  have hcfg := hcfg3
  clear hrip3 hcfg3
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0x21 1 false 0 0) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  -- add $0x20,%rsp; (then 0x410759)
  xstep Hc
  clear hzf hsf hpf hcf hof
  rw [show n - 12 + 1 = n - 7 - 4 by omega, show sp - 88 = sp - 56 - BitVec.ofNat 64 (8 * 4) by bv_omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 56) (n := n - 7) (s := s2) 4 (by omega) (by bv_omega) $$ [HW Q0 Q1 Q2 Q3]
  · iframe HW
    rw [show sp - 56 - BitVec.ofNat 64 (8 * 4) + 8#64 = sp - 80 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    rw [show sp - 56 - BitVec.ofNat 64 (8 * 4) + 8 = sp - 80 by bv_omega]
    iapply slots_succ.2
    isplitl [Q3]
    · iexists _; iexact Q3
    rw [show sp - 80 + 8 = sp - 72 by bv_omega]
    iapply slots_succ.2
    isplitl [Q0]
    · iexists _; iexact Q0
    rw [show sp - 72 + 8 = sp - 64 by bv_omega]
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    iapply slots_zero
  have hR5 : XbdR e d bop tgt (f3 .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR4
  have h55 : (f3 .GPR)[5]!.setWidth 32 = v5 := by xreg; exact h54
  have h45 : (f3 .GPR)[4]! = sp - 56 := by xreg; rw [h43]; bv_omega
  iapply (xbd_mzB (e := e) (s := s2) hn hcfg hrip h45 hsp hal hs8 hR5 h55 hbop htgt hbr' hng hd0 hd
    (by omega) (by rw [hlen2.2, hlen.2]; exact hF) hpm) $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk

set_option maxHeartbeats 16000000 in
/-- The default comparison at `0x4106df`: `UCOMISD(j, XMM0, XMM1)`, `SETCC(j, CC_E, RAX)`. -/
theorem xbd_eqA {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {bop tgt v5 : BitVec 32} {br : Option (Nat × Nat)} {negate : Prop} [Decidable negate]
    (hn : 56 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4106df#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbdR e d bop tgt (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = v5)
    (hbop : bop = match br with | none => 0xffffffff#32 | some b => BitVec.ofNat 32 b.1)
    (htgt : ∀ b, br = some b → tgt = BitVec.ofNat 32 b.2) (hbr' : XBrOk e.fi.fc.len br)
    (hng : negate ↔ v5 = 0x18#32)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 1088 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410510#64 xbdCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.UCOMISD 0 1 >>= fun _ => Jit.SETCC Jit.CC_E Jit.RAX >>= fun _ =>
          Jit.SETCC Jit.CC_NP Jit.RCX >>= fun _ => Jit.ALU Jit.ALU_AND 0 Jit.RAX Jit.RCX >>= fun _ =>
          Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  -- push $0; xor %r9d; xor %r8d; mov $0xf2e,%ecx; push $1; xor %edx; mov $0x66,%esi; mov %rbx,%rdi; mov $0x15,%ebp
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
  xstep Hc with Q0 writes (bytesOf 8 (1 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  have a4 : (f .GPR)[4]! = sp - 72 := by xreg; rw [h4]; bv_omega
  have a7 : (f .GPR)[7]! = e.j := by xreg; exact g3
  have a6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0x66 := by xreg; rfl
  have a2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have a1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xf2e := by xreg; rfl
  have a8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have h5 : (f .GPR)[5]!.setWidth 32 = v5 := by xreg; exact h5
  have hR1 : XbdR e d bop tgt (f .GPR) :=
    ⟨by xreg; exact hR.r3, by xreg; exact hR.r12, by xreg; exact hR.r13, by xreg; exact hR.r14⟩
  have a9 : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by xreg; rfl
  rw [show n - 7 - 2 = n - 10 + 1 by omega, show sp - 56 - 8 - 8 = sp - 72 by bv_omega,
    show sp - 56 - 8 = sp - 72 + 8#64 by bv_omega]
  iapply (xbd_ecs (e := e) (Φ := Φ) (E := E) (k := n - 10) (s := s) (va := 1) (vd := 0)
    (pfx := 0x66) (w := 0) (opc := 0xf2e) (reg := 0) (rm := 1) (mem := false) (disp := 0)
    (c := sp - 72) (by decide) hcfg hrip a4 (by bv_omega) (by bv_omega) a7
    (by omega) a6 a2 a1 a8 a9 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW Q0 Q1
  have hR2 : XbdR e d bop tgt (f2 .GPR) := xbdR_ret hk2 hR1
  have h52 : (f2 .GPR)[5]!.setWidth 32 = v5 := by rw [hk2 5 (by decide)]; exact h5
  have hm : Jit.jexec (Jit.UCOMISD 0 1 >>= fun _ => Jit.SETCC Jit.CC_E Jit.RAX >>= fun _ =>
      Jit.SETCC Jit.CC_NP Jit.RCX >>= fun _ => Jit.ALU Jit.ALU_AND 0 Jit.RAX Jit.RCX >>= fun _ =>
      Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i s =
      Jit.jexec (Jit.SETCC Jit.CC_E Jit.RAX >>= fun _ =>
      Jit.SETCC Jit.CC_NP Jit.RCX >>= fun _ => Jit.ALU Jit.ALU_AND 0 Jit.RAX Jit.RCX >>= fun _ => Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i
        (Jit.jexec (Jit.emit 0x66 0 0xf2e 0 false 1 0) e.i s).2 := by
    rw [Jit.jexec_bind]; rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0x66 0 0xf2e 0 false 1 0).h e.i s
  clear hgpr hcfg hrip hk2 hm g3 hR h5
  have hrip : f2 .RIP = 0x4106fd#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize hs1 : (Jit.jexec (Jit.emit 0x66 0 0xf2e 0 false 1 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- push $0; xor %r9d,%r9d; xor %r8d,%r8d; push $0; mov $0xf94,%ecx; xor %edx; xor %esi; mov %rbx,%rdi
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%v0, Q2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%v1, Q3⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 72 - BitVec.ofNat 64 (8 * 2) = sp - 88 by bv_omega, show sp - 88 + 8 = sp - 80 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 80) v1, show sp - 80 = sp - 72 - 8 by bv_omega]
  xstep Hc with Q3 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 88) v0, show sp - 88 = sp - 72 - 8 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q2 := ptsN_of_bytes $$ Q2
  ihave Q3 := ptsN_of_bytes $$ Q3
  rw [show n - 10 + 1 - 2 = n - 12 + 1 by omega, show sp - 72 - 8 - 8 = sp - 88 by bv_omega,
    show sp - 72 - 8 = sp - 88 + 8#64 by bv_omega, show sp - 72 + 8#64 = sp - 64 by bv_omega]
  have b4 : (f2 .GPR)[4]! = sp - 88 := by xreg; rw [h42]; bv_omega
  have b7 : (f2 .GPR)[7]! = e.j := by xreg; exact hR2.r3
  have b6 : (f2 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have b2 : (f2 .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have b1 : (f2 .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xf94 := by xreg; rfl
  have b8 : (f2 .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have b9 : (f2 .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by xreg; rfl
  have hR3 : XbdR e d bop tgt (f2 .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR2
  have h53 : (f2 .GPR)[5]!.setWidth 32 = v5 := by xreg; exact h52
  clear hgpr
  iapply (xbd_ecs (e := e) (Φ := Φ) (E := E) (k := n - 12) (s := s1) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0xf94) (reg := 0) (rm := 0) (mem := false) (disp := 0)
    (c := sp - 88) (by decide) hcfg hrip b4 (by bv_omega) (by bv_omega) b7
    (by omega) b6 b2 b1 b8 b9 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)) $$ Hc HP HW Q2 Q3
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ HW Q2 Q3
  have hR4 : XbdR e d bop tgt (f3 .GPR) := xbdR_ret hk3 hR3
  have h54 : (f3 .GPR)[5]!.setWidth 32 = v5 := by rw [hk3 5 (by decide)]; exact h53
  have hm : Jit.jexec (Jit.SETCC Jit.CC_E Jit.RAX >>= fun _ =>
      Jit.SETCC Jit.CC_NP Jit.RCX >>= fun _ => Jit.ALU Jit.ALU_AND 0 Jit.RAX Jit.RCX >>= fun _ =>
      Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ =>
      xbdRest br negate d) e.i s1 = Jit.jexec (Jit.SETCC Jit.CC_NP Jit.RCX >>= fun _ =>
      Jit.ALU Jit.ALU_AND 0 Jit.RAX Jit.RCX >>= fun _ => Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i
        (Jit.jexec (Jit.emit 0 0 0xf94 0 false 0 0) e.i s1).2 := by
    rw [Jit.jexec_bind]; rfl
  rw [hm]
  have hlen2 := (Jit.jgr_emit 0 0 0xf94 0 false 0 0).h e.i s1
  clear hcfg hrip hk3 hm hR3 h53 hR2 h52 b4 b7 b6 b2 b1 b8 b9
  have hrip : f3 .RIP = 0x410718#64 := by rw [hrip3]; decide
  have hcfg := hcfg3
  clear hrip3 hcfg3
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0xf94 0 false 0 0) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  -- add $0x20,%rsp
  xstep Hc
  clear hzf hsf hpf hcf hof
  rw [show n - 12 + 1 = n - 7 - 4 by omega, show sp - 88 = sp - 56 - BitVec.ofNat 64 (8 * 4) by bv_omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 56) (n := n - 7) (s := s2) 4 (by omega) (by bv_omega) $$ [HW Q0 Q1 Q2 Q3]
  · iframe HW
    rw [show sp - 56 - BitVec.ofNat 64 (8 * 4) + 8#64 = sp - 80 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    rw [show sp - 56 - BitVec.ofNat 64 (8 * 4) + 8 = sp - 80 by bv_omega]
    iapply slots_succ.2
    isplitl [Q3]
    · iexists _; iexact Q3
    rw [show sp - 80 + 8 = sp - 72 by bv_omega]
    iapply slots_succ.2
    isplitl [Q0]
    · iexists _; iexact Q0
    rw [show sp - 72 + 8 = sp - 64 by bv_omega]
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    iapply slots_zero
  have hR5 : XbdR e d bop tgt (f3 .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR4
  have h55 : (f3 .GPR)[5]!.setWidth 32 = v5 := by xreg; exact h54
  have h45 : (f3 .GPR)[4]! = sp - 56 := by xreg; rw [h43]; bv_omega
  iapply (xbd_eqB (e := e) (s := s2) hn hcfg hrip h45 hsp hal hs8 hR5 h55 hbop htgt hbr'
    hng hd0 hd
    (by omega) (by rw [hlen2.2, hlen.2]; exact hF) hpm) $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk

end SafeJIT.X86.Sep
