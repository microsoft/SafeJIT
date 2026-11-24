import SafeJIT.X86.Jit.XG.BinopDblBase

/-! `gen_binop_double`: the fused compare and branch tail at `0x4107f0`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds jump_to_pc_if_spec.Stmt]

theorem xbd_cc_aux {b1 : Nat} {v5 : BitVec 32} (x y : BitVec 64)
    (hb1 : b1 = Op.JMP_IF_FALSE ∨ b1 = Op.JMP_IF_TRUE) :
    BitVec.setWidth 32 (0#64 &&& ~~~255#64 |||
      if BitVec.ofBool (BitVec.setWidth 8 (x &&& ~~~255#64 |||
          if BitVec.ofBool (BitVec.ofNat 32 b1 - 35#32 == 0) = 1#1 then 1 else 0) -
        BitVec.setWidth 8 (y &&& ~~~255#64 ||| if BitVec.ofBool (v5 - 24#32 == 0) = 1#1 then 1 else 0) == 0) = 0#1
      then 1 else 0) = if (b1 = Op.JMP_IF_TRUE) ≠ (v5 = 24#32) then 1#32 else 0#32 := by
  rcases hb1 with rfl | rfl <;> by_cases hv : v5 = 24#32 <;>
    simp only [hv, if_true, if_false, ne_eq, Op.JMP_IF_TRUE, Op.JMP_IF_FALSE] <;> bv_decide

set_option maxHeartbeats 16000000 in
/-- From `0x4107f0` (all of the frame pushed, `ebp = v5`, `r12d = b1`, `r13d = b2`): `test`, then
`jump_to_pc_if(j, (b1 == JMP_IF_TRUE) != (v5 == 0x18) ? CC_NE : CC_E, b2)`. -/
theorem xbd_fu {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {b1 b2 : Nat} {v5 : BitVec 32}
    (hn : 56 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4107f0#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbdR e d (BitVec.ofNat 32 b1) (BitVec.ofNat 32 b2) (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = v5)
    (hb1 : b1 = Op.JMP_IF_FALSE ∨ b1 = Op.JMP_IF_TRUE) (hb2 : b2 < e.fi.fc.len)
    (hl : s.buf.length + 256 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410510#64 xbdCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.TEST 0 Jit.RAX Jit.RAX >>= fun _ =>
          Jit.jumpToPcIf (some (if (b1 = Op.JMP_IF_TRUE) ≠ (v5 = 0x18#32) then Jit.CC_NE else Jit.CC_E)) b2)
          e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
  have g3 := hR.r3
  have g12 := hR.r12
  have g13 := hR.r13
  clear hR
  generalize hG : f .GPR = G0 at *
  -- push $0; xor %edx,%edx; xor %esi,%esi; mov %rbx,%rdi; push $0; xor %r9d; xor %r8d; mov $0x85,%ecx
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
    (pfx := 0) (w := 0) (opc := 0x85) (reg := 0) (rm := 0) (mem := false) (disp := 0)
    (c := sp - 72) (by decide) hcfg hrip (by xreg; rw [h4]; bv_omega) (by bv_omega) (by bv_omega) (by xreg; exact g3)
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW Q0 Q1
  have k3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact g3
  have k12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 b1 := by rw [hk2 12 (by decide)]; xreg; exact g12
  have k13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 b2 := by rw [hk2 13 (by decide)]; xreg; exact g13
  have k5 : (f2 .GPR)[5]!.setWidth 32 = v5 := by rw [hk2 5 (by decide)]; xreg; exact h5
  have k5' : (f2 .GPR)[5]! = G0[5]! := by rw [hk2 5 (by decide)]; xreg
  have k14 : (f2 .GPR)[14]! = G0[14]! := by rw [hk2 14 (by decide)]; xreg
  have k15 : (f2 .GPR)[15]! = G0[15]! := by rw [hk2 15 (by decide)]; xreg
  have hm : Jit.jexec (Jit.TEST 0 Jit.RAX Jit.RAX >>= fun _ =>
          Jit.jumpToPcIf (some (if (b1 = Op.JMP_IF_TRUE) ≠ (v5 = 0x18#32) then Jit.CC_NE else Jit.CC_E)) b2)
          e.i s = Jit.jexec (Jit.jumpToPcIf (some (if (b1 = Op.JMP_IF_TRUE) ≠ (v5 = 0x18#32) then Jit.CC_NE
            else Jit.CC_E)) b2) e.i (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 0 0x85 0 false 0 0).h e.i s
  clear hgpr hcfg hrip hk2 hm g3 g12 g13 h5
  have hrip : f2 .RIP = 0x41080b#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- cmp $0x23,%r12d; mov %rbx,%rdi; sete %dl; cmp $0x18,%ebp; sete %al; xor %esi,%esi; cmp %al,%dl;
  -- mov %r13d,%edx; setne %sil; add $0x18,%rsp; pop %rbx; add $4,%esi; pop ...
  have e12 : gpr32 f2 12 = BitVec.ofNat 32 b1 := by unfold gpr32; rw [hG2]; exact k12
  xstep Hc
  rw [e12] at hzf
  xstep Hc
  xstep Hc
  have e5 : gpr32 f2 5 = v5 := by unfold gpr32; xreg; exact k5
  xstep Hc
  rw [e5] at hzf
  xstep Hc
  xstep Hc
  xstep Hc
  have e13 : gpr32 f2 13 = BitVec.ofNat 32 b2 := by unfold gpr32; xreg; exact k13
  xstep Hc
  rw [e13] at hgpr
  have z6 : gprAt f2 6 = 0#64 := by unfold gprAt; xreg
  xstep Hc
  rw [z6] at hgpr
  xstep Hc
  clear hsf hpf hcf hof
  rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!, ptsN_eq_bytes 8 (sp - 40) Gr[5]!, ptsN_eq_bytes 8 (sp - 32) Gr[12]!,
    ptsN_eq_bytes 8 (sp - 24) Gr[13]!, ptsN_eq_bytes 8 (sp - 16) Gr[14]!, ptsN_eq_bytes 8 (sp - 8) Gr[15]!]
  xstep Hc with P6 (v := Gr[3]!)
  all_goals try (rw [show G2[4]! + 24#64 = sp - 48 by rw [h42]; bv_omega])
  all_goals try mside
  have e6 : gpr32 f2 6 = if (b1 = Op.JMP_IF_TRUE) ≠ (v5 = 24#32) then 1#32 else 0#32 := by
    unfold gpr32; xreg
    exact xbd_cc_aux _ _ hb1
  xstep Hc
  rw [e6] at hgpr
  clear hzf hsf hpf hcf hof
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (rw [show G2[4]! + 24#64 + 8 = sp - 40 by rw [h42]; bv_omega])
  all_goals try mside
  xstep Hc with P4 (v := Gr[12]!)
  all_goals try (rw [show G2[4]! + 24#64 + 8 + 8 = sp - 32 by rw [h42]; bv_omega])
  all_goals try mside
  xstep Hc with P3 (v := Gr[13]!)
  all_goals try (rw [show G2[4]! + 24#64 + 8 + 8 + 8 = sp - 24 by rw [h42]; bv_omega])
  all_goals try mside
  xstep Hc with P2 (v := Gr[14]!)
  all_goals try (rw [show G2[4]! + 24#64 + 8 + 8 + 8 + 8 = sp - 16 by rw [h42]; bv_omega])
  all_goals try mside
  xstep Hc with P1 (v := Gr[15]!)
  all_goals try (rw [show G2[4]! + 24#64 + 8 + 8 + 8 + 8 + 8 = sp - 8 by rw [h42]; bv_omega])
  all_goals try mside
  xstep Hc
  have hsp4 : (f2 .GPR)[4]! = Gr[4]! := by xreg; rw [h42, hsp]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hcs' : XGC e f2 &jump_to_pc_if#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact k3⟩
  ihave P6 := ptsN_of_bytes $$ P6
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P1 := ptsN_of_bytes $$ P1
  rw [show n - 10 + 1 = n - 7 - 2 by omega, show sp - 72 = sp - 56 - BitVec.ofNat 64 (8 * 2) by bv_omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 56) (n := n - 7) (s := s1) 2 (by omega) (by bv_omega) $$ [HW Q0 Q1]
  · iframe HW
    iapply slots_succ.2
    isplitl [Q0]
    · iexists _; iexact Q0
    rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) + 8#64 = sp - 56 - BitVec.ofNat 64 (8 * 2) + 8 by rfl]
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    iapply slots_zero
  ihave HW := xbg_unframe (e := e) (n := n) (sp := sp) (s := s1) (by omega) (by omega) $$ HW P7 P6 P5 P4 P3 P2 P1
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s1) (G0 := Gr)
    (m := Jit.jumpToPcIf (some (if (b1 = Op.JMP_IF_TRUE) ≠ (v5 = 0x18#32) then Jit.CC_NE else Jit.CC_E)) b2)
    (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.jumpToPcIf
      (some (if (b1 = Op.JMP_IF_TRUE) ≠ (v5 = 0x18#32) then Jit.CC_NE else Jit.CC_E)) b2) e.i s1).2)) hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := jump_to_pc_if_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f2) (s := s1)
    (cc := some (if (b1 = Op.JMP_IF_TRUE) ≠ (v5 = 0x18#32) then Jit.CC_NE else Jit.CC_E)) (t := b2)
    hcs' (by omega) (by xreg; split <;> decide)
    (by xreg; generalize BitVec.ofNat 32 b2 = x; bv_omega)
    (by intro c hc; simp only [Option.some.injEq] at hc; subst hc; split <;> decide) hb2
    (by omega) (by rw [hlen.2]; exact hF)
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

end SafeJIT.X86.Sep
