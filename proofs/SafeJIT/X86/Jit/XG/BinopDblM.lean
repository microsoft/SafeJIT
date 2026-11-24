import SafeJIT.X86.Jit.XG.BinopDblF
import SafeJIT.X86.Jit.XG.BinopDblN

/-! `gen_binop_double`: `MOVZX8(j, RAX, RAX)` after a comparison, then the fused branch
(`xbd_fu`), or the negation (`xbd_neg`) and the boxed store (`xbd_bb`). Two copies:
`0x410682` (`LT`/`LE`/`GT`/`GE`, never negated) and `0x410759` (the default `EQ`/`NE` path). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The model of `gen_binop_double` after `MOVZX8`. -/
def xbdRest (branch : Option (Nat × Nat)) (negate : Prop) [Decidable negate] (d : Int) : Jit.JM Unit := do
  let jumpWhen := branch.map (·.1) = some Op.JMP_IF_TRUE
  match branch with
  | some (_, target) =>
    Jit.TEST 0 Jit.RAX Jit.RAX
    Jit.jumpToPcIf (some (if jumpWhen ≠ negate then Jit.CC_NE else Jit.CC_E)) target
  | none =>
    if negate then Jit.ALUI Jit.ALU_XOR 0 Jit.RAX 1
    Jit.boxBool Jit.RAX
    Jit.storeStack Jit.RAX (d - 2) Jit.AT_BOOL

theorem xbdRest_some {b1 b2 : Nat} {negate : Prop} [Decidable negate] {d : Int} {v5 : BitVec 32}
    (hng : negate ↔ v5 = 0x18#32) :
    xbdRest (some (b1, b2)) negate d = (Jit.TEST 0 Jit.RAX Jit.RAX >>= fun _ =>
      Jit.jumpToPcIf (some (if (b1 = Op.JMP_IF_TRUE) ≠ (v5 = 0x18#32) then Jit.CC_NE else Jit.CC_E)) b2) := by
  simp only [xbdRest, Option.map_some, Option.some.injEq]
  congr 3
  simp only [hng]

theorem xbdRest_none_neg {negate : Prop} [Decidable negate] {d : Int} (h : negate) :
    xbdRest none negate d = (do Jit.ALUI Jit.ALU_XOR 0 Jit.RAX 1; Jit.boxBool Jit.RAX; Jit.storeStack Jit.RAX (d - 2) Jit.AT_BOOL) := by
  simp only [xbdRest, if_pos h]

theorem xbdRest_none_pos {negate : Prop} [Decidable negate] {d : Int} (h : ¬ negate) :
    xbdRest none negate d = (do Jit.boxBool Jit.RAX; Jit.storeStack Jit.RAX (d - 2) Jit.AT_BOOL) := by
  simp only [xbdRest, if_neg h]

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]
  [SafeJIT.Holds box_bool_spec.Stmt] [SafeJIT.Holds xrealloc_spec.Stmt] [SafeJIT.Holds jump_to_pc_if_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `MOVZX8` at `0x410682` (not negated). -/
theorem xbd_mzA {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {bop tgt v5 : BitVec 32} {br : Option (Nat × Nat)} {negate : Prop} [Decidable negate]
    (hn : 56 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410682#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbdR e d bop tgt (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = v5)
    (hbop : bop = match br with | none => 0xffffffff#32 | some b => BitVec.ofNat 32 b.1)
    (htgt : ∀ b, br = some b → tgt = BitVec.ofNat 32 b.2) (hbr' : XBrOk e.fi.fc.len br)
    (hng : negate ↔ v5 = 0x18#32) (hv5 : v5 ≠ 0x18#32)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 1024 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410510#64 xbdCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  -- push $0; xor %edx,%edx; xor %r9d; xor %r8d; push $0; mov $0xfb6,%ecx; xor %esi,%esi; mov %rbx,%rdi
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
    (pfx := 0) (w := 0) (opc := 0xfb6) (reg := 0) (rm := 0) (mem := false) (disp := 0)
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
  have h52 : (f2 .GPR)[5]!.setWidth 32 = v5 := by
    rw [hk2 5 (by decide), hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact h5
  have hm : Jit.jexec (Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i s =
      Jit.jexec (xbdRest br negate d) e.i (Jit.jexec (Jit.emit 0 0 0xfb6 0 false 0 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 0 0xfb6 0 false 0 0).h e.i s
  have hF1 : (Jit.jexec (Jit.emit 0 0 0xfb6 0 false 0 0) e.i s).2.fix = s.fix := rfl
  clear hgpr hcfg hrip hk2 hm g3 hR h5
  have hrip : f2 .RIP = 0x41069d#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0xfb6 0 false 0 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- pop %rax; pop %rdx
  rw [ptsN_eq_bytes 8 (sp - 72) 0]
  xstep Hc with Q0 (v := (0 : BitVec 64))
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
  have e12 : gpr32 f2 12 = bop := by unfold gpr32; xreg; exact hR2.r12
  -- test %r12d,%r12d; jns 0x4107f0
  xstep Hc
  xstep Hc
  rw [e12] at hrip
  clear hzf hsf hpf hcf hof
  have hR3 : XbdR e d bop tgt (f2 .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR2
  have h53 : (f2 .GPR)[5]!.setWidth 32 = v5 := by xreg; exact h52
  have h43 : (f2 .GPR)[4]! = sp - 56 := by xreg; rw [h42]; bv_omega
  have hl1 : s1.buf.length + 512 < 2 ^ 29 := by omega
  have hF1' : s1.fix.length < 2 ^ 26 := by rw [hF1]; exact hF
  clear hgpr
  cases br with
  | none =>
    rw [hbop] at hrip
    rw [if_neg (by decide)] at hrip
    have hrip' : f2 .RIP = 0x4106a8#64 := by rw [hrip]
    rw [xbdRest_none_pos (fun h => hv5 (hng.1 h))]
    iapply (xbd_bb (e := e) (s := s1) hn hcfg hrip' h43 hsp hal hs8 hR3 hd0 hd (by omega) hpm)
      $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
  | some b =>
    obtain ⟨b1, b2⟩ := b
    obtain ⟨hb1v, hb2v⟩ := hbr' (b1, b2) rfl
    have ht := htgt (b1, b2) rfl
    simp only at hbop ht hb1v hb2v
    subst hbop ht
    rw [if_pos (by rcases hb1v with h | h <;> rw [h] <;> decide)] at hrip
    have hrip' : f2 .RIP = 0x4107f0#64 := by rw [hrip]
    rw [xbdRest_some hng]
    iapply (xbd_fu (e := e) (s := s1) hn hcfg hrip' h43 hsp hal hs8 hR3 h53 hb1v hb2v (by omega) hF1' hpm)
      $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk

set_option maxHeartbeats 16000000 in
/-- `MOVZX8` at `0x410759` (the default path, possibly negated). -/
theorem xbd_mzB {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {bop tgt v5 : BitVec 32} {br : Option (Nat × Nat)} {negate : Prop} [Decidable negate]
    (hn : 56 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410759#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbdR e d bop tgt (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = v5)
    (hbop : bop = match br with | none => 0xffffffff#32 | some b => BitVec.ofNat 32 b.1)
    (htgt : ∀ b, br = some b → tgt = BitVec.ofNat 32 b.2) (hbr' : XBrOk e.fi.fc.len br)
    (hng : negate ↔ v5 = 0x18#32)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 1024 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410510#64 xbdCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  -- xor %r8d,%r8d; mov %rbx,%rdi; push $0; xor %r9d; mov $0xfb6,%ecx; xor %edx,%edx; push $0; xor %esi,%esi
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
  xstep Hc with Q0 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show n - 7 - 2 = n - 10 + 1 by omega, show sp - 56 - 8 - 8 = sp - 72 by bv_omega,
    show sp - 56 - 8 = sp - 72 + 8#64 by bv_omega]
  iapply (xbd_ecs (e := e) (Φ := Φ) (E := E) (k := n - 10) (s := s) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0xfb6) (reg := 0) (rm := 0) (mem := false) (disp := 0)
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
  have h52 : (f2 .GPR)[5]!.setWidth 32 = v5 := by
    rw [hk2 5 (by decide), hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact h5
  have hm : Jit.jexec (Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i s =
      Jit.jexec (xbdRest br negate d) e.i (Jit.jexec (Jit.emit 0 0 0xfb6 0 false 0 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 0 0xfb6 0 false 0 0).h e.i s
  have hF1 : (Jit.jexec (Jit.emit 0 0 0xfb6 0 false 0 0) e.i s).2.fix = s.fix := rfl
  clear hgpr hcfg hrip hk2 hm g3 hR h5
  have hrip : f2 .RIP = 0x410774#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0xfb6 0 false 0 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- pop %rdi; pop %r8
  rw [ptsN_eq_bytes 8 (sp - 72) 0]
  xstep Hc with Q0 (v := (0 : BitVec 64))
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
  have e12 : gpr32 f2 12 = bop := by unfold gpr32; xreg; exact hR2.r12
  -- test %r12d,%r12d; jns 0x4107f0
  xstep Hc
  xstep Hc
  rw [e12] at hrip
  clear hzf hsf hpf hcf hof
  have hR3 : XbdR e d bop tgt (f2 .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR2
  have h53 : (f2 .GPR)[5]!.setWidth 32 = v5 := by xreg; exact h52
  have h43 : (f2 .GPR)[4]! = sp - 56 := by xreg; rw [h42]; bv_omega
  have hl1 : s1.buf.length + 512 < 2 ^ 29 := by omega
  have hF1' : s1.fix.length < 2 ^ 26 := by rw [hF1]; exact hF
  clear hgpr
  cases br with
  | none =>
    rw [hbop] at hrip
    rw [if_neg (by decide)] at hrip
    have e5 : gpr32 f2 5 = v5 := by unfold gpr32; exact h53
    -- cmp $0x18,%ebp; jne 0x4106a8
    xstep Hc
    rw [e5] at hzf
    xstep Hc
    have hR4 : XbdR e d bop tgt (f2 .GPR) := by rw [hgpr]; exact hR3
    have h44 : (f2 .GPR)[4]! = sp - 56 := by rw [hgpr]; exact h43
    by_cases hv : v5 = 0x18#32
    · have hrip' : f2 .RIP = 0x410785#64 := by rw [hrip, hv]; decide
      rw [xbdRest_none_neg (hng.2 hv)]
      iapply (xbd_neg (e := e) (s := s1) hn hcfg hrip' h44 hsp hal hs8 hR4 hd0 hd (by omega) hpm)
        $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
    · have hz : (v5 - 24#32 == 0) = false := by
        have : v5 - 24#32 ≠ 0 := fun h => hv (by bv_omega)
        simpa using this
      have hrip' : f2 .RIP = 0x4106a8#64 := by rw [hrip, hz]; decide
      rw [xbdRest_none_pos (fun h => hv (hng.1 h))]
      iapply (xbd_bb (e := e) (s := s1) hn hcfg hrip' h44 hsp hal hs8 hR4 hd0 hd (by omega) hpm)
        $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
  | some b =>
    obtain ⟨b1, b2⟩ := b
    obtain ⟨hb1v, hb2v⟩ := hbr' (b1, b2) rfl
    have ht := htgt (b1, b2) rfl
    simp only at hbop ht hb1v hb2v
    subst hbop ht
    rw [if_pos (by rcases hb1v with h | h <;> rw [h] <;> decide)] at hrip
    have hrip' : f2 .RIP = 0x4107f0#64 := by rw [hrip]
    rw [xbdRest_some hng]
    iapply (xbd_fu (e := e) (s := s1) hn hcfg hrip' h43 hsp hal hs8 hR3 h53 hb1v hb2v (by omega) hF1' hpm)
      $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk

end SafeJIT.X86.Sep
