import SafeJIT.X86.Jit.XG.BinopDblM

/-! `gen_binop_double`: the comparisons `LT`, `LE`, `GT`, `GE` (`UCOMISD` and `SETCC`), up to
`MOVZX8` (`xbd_mzA`). -/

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
/-- The `SETCC` join at `0x410877` (four stack arguments pushed): `SETCC(j, cc, RAX)`, then
`MOVZX8`. -/
theorem xbd_sj {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 u0 u1 : BitVec 64}
    {d : Int} {bop tgt v5 : BitVec 32} {br : Option (Nat × Nat)} {negate : Prop} [Decidable negate]
    {cc : Nat} (hcc : cc = Jit.CC_AE ∨ cc = Jit.CC_A)
    (hn : 56 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410877#64) (h4 : (f .GPR)[4]! = sp - 88)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 (0xf90 ||| cc))
    (h8 : (f .GPR)[8]!.setWidth 32 = 0#32) (h9 : (f .GPR)[9]!.setWidth 8 = 0#8)
    (hR : XbdR e d bop tgt (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = v5)
    (hbop : bop = match br with | none => 0xffffffff#32 | some b => BitVec.ofNat 32 b.1)
    (htgt : ∀ b, br = some b → tgt = BitVec.ofNat 32 b.2) (hbr' : XBrOk e.fi.fc.len br)
    (hng : negate ↔ v5 = 0x18#32) (hv5 : v5 ≠ 0x18#32)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 1040 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410510#64 xbdCode -∗ gP e Φ -∗ xgW e (n - 11) (sp - 88) s -∗
      ptsN (sp - 88) (.own 1) rwPerm 8 0 -∗ ptsN (sp - 80) (.own 1) rwPerm 8 0 -∗
      ptsN (sp - 72) (.own 1) rwPerm 8 u0 -∗ ptsN (sp - 64) (.own 1) rwPerm 8 u1 -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.SETCC cc Jit.RAX >>= fun _ => Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ =>
          xbdRest br negate d) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Q0 Q1 Q2 Q3 P7 P6 P5 P4 P3 P2 P1 Hr Hk
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  -- xor %edx,%edx; xor %esi,%esi; mov %rbx,%rdi; call emit
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  have hopc : 0xf90 ||| cc < 65536 := by rcases hcc with rfl | rfl <;> decide
  have a4 : (f .GPR)[4]! = sp - 88 := by xreg; rw [h4]
  have a7 : (f .GPR)[7]! = e.j := by xreg; exact g3
  have a6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have a2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have a1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 (0xf90 ||| cc) := by xreg; exact h1
  have a8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; exact h8
  have a9 : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by xreg; exact h9
  rw [show n - 11 = n - 12 + 1 by omega, show sp - 80 = sp - 88 + 8#64 by bv_omega]
  iapply (xbd_ecs (e := e) (Φ := Φ) (E := E) (k := n - 12) (s := s) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0xf90 ||| cc) (reg := 0) (rm := 0) (mem := false) (disp := 0)
    (c := sp - 88) (by decide) hcfg hrip a4 (by bv_omega) (by bv_omega) a7
    (by omega) a6 a2 a1 a8 a9
    (by decide) (by decide) (by decide) (by decide)
    hopc
    (by decide) (by decide) (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW Q0 Q1
  have hR2 : XbdR e d bop tgt (f2 .GPR) := by
    refine xbdR_ret hk2 ?_
    rw [hgpr]
    repeat' apply xbdR_set
    all_goals first | decide | exact hR
  have h52 : (f2 .GPR)[5]!.setWidth 32 = v5 := by
    rw [hk2 5 (by decide), hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact h5
  have hm : Jit.jexec (Jit.SETCC cc Jit.RAX >>= fun _ => Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ =>
      xbdRest br negate d) e.i s = Jit.jexec (Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i
        (Jit.jexec (Jit.emit 0 0 (0xf90 ||| cc) 0 false 0 0) e.i s).2 := by
    rw [Jit.jexec_bind]; rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 0 (0xf90 ||| cc) 0 false 0 0).h e.i s
  have hF1 : (Jit.jexec (Jit.emit 0 0 (0xf90 ||| cc) 0 false 0 0) e.i s).2.fix = s.fix := by
    rcases hcc with rfl | rfl <;> rfl
  clear hgpr hcfg hrip hk2 hm g3 hR h5
  have hrip : f2 .RIP = 0x410883#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 (0xf90 ||| cc) 0 false 0 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- add $0x20,%rsp; jmp 0x410682
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  rw [show n - 12 + 1 = n - 7 - 4 by omega, show sp - 88 = sp - 56 - BitVec.ofNat 64 (8 * 4) by bv_omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 56) (n := n - 7) (s := s1) 4 (by omega) (by bv_omega) $$ [HW Q0 Q1 Q2 Q3]
  · iframe HW
    rw [show sp - 56 - BitVec.ofNat 64 (8 * 4) + 8#64 = sp - 80 by bv_omega]
    iapply slots_succ.2
    isplitl [Q0]
    · iexists _; iexact Q0
    rw [show sp - 56 - BitVec.ofNat 64 (8 * 4) + 8 = sp - 80 by bv_omega]
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show sp - 80 + 8 = sp - 72 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    rw [show sp - 72 + 8 = sp - 64 by bv_omega]
    iapply slots_succ.2
    isplitl [Q3]
    · iexists _; iexact Q3
    iapply slots_zero
  have hR3 : XbdR e d bop tgt (f2 .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR2
  have h53 : (f2 .GPR)[5]!.setWidth 32 = v5 := by xreg; exact h52
  have h43 : (f2 .GPR)[4]! = sp - 56 := by xreg; rw [h42]; bv_omega
  iapply (xbd_mzA (e := e) (s := s1) hn hcfg hrip h43 hsp hal hs8 hR3 h53 hbop htgt hbr' hng hv5 hd0 hd
    (by omega) (by rw [hF1]; exact hF) hpm) $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk

set_option maxHeartbeats 16000000 in
/-- The `UCOMISD` join at `0x410854` (`LE`, `GE`; two stack arguments pushed, `r8` = `a`):
`UCOMISD(j, a, b)`, then `SETCC(j, CC_AE, RAX)`. -/
theorem xbd_uj {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 va : BitVec 64}
    {d : Int} {bop tgt v5 : BitVec 32} {br : Option (Nat × Nat)} {negate : Prop} [Decidable negate]
    {a b : Nat} (ha : a < 16) (hb : b < 16)
    (hn : 56 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410854#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 a) (h9 : (f .GPR)[9]!.setWidth 8 = 0#8)
    (hva : va.setWidth 32 = BitVec.ofNat 32 b)
    (hR : XbdR e d bop tgt (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = v5)
    (hbop : bop = match br with | none => 0xffffffff#32 | some b => BitVec.ofNat 32 b.1)
    (htgt : ∀ b, br = some b → tgt = BitVec.ofNat 32 b.2) (hbr' : XBrOk e.fi.fc.len br)
    (hng : negate ↔ v5 = 0x18#32) (hv5 : v5 ≠ 0x18#32)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 1056 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410510#64 xbdCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s -∗
      ptsN (sp - 72) (.own 1) rwPerm 8 va -∗ ptsN (sp - 64) (.own 1) rwPerm 8 0 -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.UCOMISD a b >>= fun _ => Jit.SETCC Jit.CC_AE Jit.RAX >>= fun _ =>
          Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Q0 Q1 P7 P6 P5 P4 P3 P2 P1 Hr Hk
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  -- mov $0xf2e,%ecx; xor %edx,%edx; mov $0x66,%esi; mov %rbx,%rdi; call emit
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  have a4 : (f .GPR)[4]! = sp - 72 := by xreg; rw [h4]
  have a7 : (f .GPR)[7]! = e.j := by xreg; exact g3
  have a6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0x66 := by xreg; rfl
  have a2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have a1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xf2e := by xreg; rfl
  have a8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 a := by xreg; exact h8
  have a9 : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by xreg; exact h9
  rw [show n - 9 = n - 10 + 1 by omega, show sp - 64 = sp - 72 + 8#64 by bv_omega]
  iapply (xbd_ecs (e := e) (Φ := Φ) (E := E) (k := n - 10) (s := s) (va := va) (vd := 0)
    (pfx := 0x66) (w := 0) (opc := 0xf2e) (reg := a) (rm := b) (mem := false) (disp := 0)
    (c := sp - 72) (by decide) hcfg hrip a4 (by bv_omega) (by bv_omega) a7
    (by omega) a6 a2 a1 a8 a9 hva (by decide)
    (by decide) (by decide) (by decide) ha hb (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW Q0 Q1
  have hR2 : XbdR e d bop tgt (f2 .GPR) := by
    refine xbdR_ret hk2 ?_
    rw [hgpr]
    repeat' apply xbdR_set
    all_goals first | decide | exact hR
  have h52 : (f2 .GPR)[5]!.setWidth 32 = v5 := by
    rw [hk2 5 (by decide), hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact h5
  have hm : Jit.jexec (Jit.UCOMISD a b >>= fun _ => Jit.SETCC Jit.CC_AE Jit.RAX >>= fun _ =>
      Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i s =
      Jit.jexec (Jit.SETCC Jit.CC_AE Jit.RAX >>= fun _ => Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i
        (Jit.jexec (Jit.emit 0x66 0 0xf2e a false b 0) e.i s).2 := by
    rw [Jit.jexec_bind]; rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0x66 0 0xf2e a false b 0).h e.i s
  clear hgpr hcfg hrip hk2 hm g3 hR h5
  have hrip : f2 .RIP = 0x410868#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize hs1 : (Jit.jexec (Jit.emit 0x66 0 0xf2e a false b 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- push $0; xor %r9d,%r9d; xor %r8d,%r8d; push $0; mov $0xf93,%ecx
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
  clear hzf hsf hpf hcf hof
  ihave Q2 := ptsN_of_bytes $$ Q2
  ihave Q3 := ptsN_of_bytes $$ Q3
  rw [show n - 10 + 1 - 2 = n - 11 by omega, show sp - 72 - 8 - 8 = sp - 88 by bv_omega,
    show sp - 72 - 8 = sp - 80 by bv_omega, show sp - 72 + 8#64 = sp - 64 by bv_omega]
  have hR3 : XbdR e d bop tgt (f2 .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR2
  have h53 : (f2 .GPR)[5]!.setWidth 32 = v5 := by xreg; exact h52
  have h43 : (f2 .GPR)[4]! = sp - 88 := by xreg; rw [h42]; bv_omega
  iapply (xbd_sj (e := e) (s := s1) (cc := Jit.CC_AE) (Or.inl rfl) hn hcfg hrip h43 hsp hal hs8
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) hR3 h53 hbop htgt hbr' hng hv5 hd0 hd
    (by omega) (by rw [hlen.2]; exact hF) hpm) $$ Hc HP HW Q2 Q3 Q0 Q1 P7 P6 P5 P4 P3 P2 P1 Hr Hk

set_option maxHeartbeats 16000000 in
/-- `LE` at `0x4107de`: `UCOMISD(j, XMM1, XMM0)`, `SETCC(j, CC_AE, RAX)`. -/
theorem xbd_le {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {bop tgt v5 : BitVec 32} {br : Option (Nat × Nat)} {negate : Prop} [Decidable negate]
    (hn : 56 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4107de#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbdR e d bop tgt (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = v5)
    (hbop : bop = match br with | none => 0xffffffff#32 | some b => BitVec.ofNat 32 b.1)
    (htgt : ∀ b, br = some b → tgt = BitVec.ofNat 32 b.2) (hbr' : XBrOk e.fi.fc.len br)
    (hng : negate ↔ v5 = 0x18#32) (hv5 : v5 ≠ 0x18#32)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 1056 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410510#64 xbdCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.UCOMISD 1 0 >>= fun _ => Jit.SETCC Jit.CC_AE Jit.RAX >>= fun _ =>
          Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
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
  rw [ptsN_eq_bytes 8 (sp - 72) v0, show sp - 72 = sp - 56 - 8 - 8 by bv_omega]
  xstep Hc with Q0 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show n - 7 - 2 = n - 9 by omega, show sp - 56 - 8 - 8 = sp - 72 by bv_omega,
    show sp - 56 - 8 = sp - 64 by bv_omega]
  have hR3 : XbdR e d bop tgt (f .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR
  have h53 : (f .GPR)[5]!.setWidth 32 = v5 := by xreg; exact h5
  have h43 : (f .GPR)[4]! = sp - 72 := by xreg; rw [h4]; bv_omega
  iapply (xbd_uj (e := e) (s := s) (a := 1) (b := 0) (va := 0) (by decide) (by decide) hn hcfg hrip h43 hsp hal hs8
    (by xreg; rfl) (by xreg; rfl) (by decide) hR3 h53 hbop htgt hbr' hng hv5 hd0 hd
    hl hF hpm) $$ Hc HP HW Q0 Q1 P7 P6 P5 P4 P3 P2 P1 Hr Hk

set_option maxHeartbeats 16000000 in
/-- `GE` at `0x41084a`: `UCOMISD(j, XMM0, XMM1)`, `SETCC(j, CC_AE, RAX)`. -/
theorem xbd_ge {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {bop tgt v5 : BitVec 32} {br : Option (Nat × Nat)} {negate : Prop} [Decidable negate]
    (hn : 56 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x41084a#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbdR e d bop tgt (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = v5)
    (hbop : bop = match br with | none => 0xffffffff#32 | some b => BitVec.ofNat 32 b.1)
    (htgt : ∀ b, br = some b → tgt = BitVec.ofNat 32 b.2) (hbr' : XBrOk e.fi.fc.len br)
    (hng : negate ↔ v5 = 0x18#32) (hv5 : v5 ≠ 0x18#32)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 1056 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410510#64 xbdCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.UCOMISD 0 1 >>= fun _ => Jit.SETCC Jit.CC_AE Jit.RAX >>= fun _ =>
          Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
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
  rw [ptsN_eq_bytes 8 (sp - 72) v0, show sp - 72 = sp - 56 - 8 - 8 by bv_omega]
  xstep Hc with Q0 writes (bytesOf 8 (1 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show n - 7 - 2 = n - 9 by omega, show sp - 56 - 8 - 8 = sp - 72 by bv_omega,
    show sp - 56 - 8 = sp - 64 by bv_omega]
  have hR3 : XbdR e d bop tgt (f .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR
  have h53 : (f .GPR)[5]!.setWidth 32 = v5 := by xreg; exact h5
  have h43 : (f .GPR)[4]! = sp - 72 := by xreg; rw [h4]; bv_omega
  iapply (xbd_uj (e := e) (s := s) (a := 0) (b := 1) (va := 1) (by decide) (by decide) hn hcfg hrip h43 hsp hal hs8
    (by xreg; rfl) (by xreg; rfl) (by decide) hR3 h53 hbop htgt hbr' hng hv5 hd0 hd
    hl hF hpm) $$ Hc HP HW Q0 Q1 P7 P6 P5 P4 P3 P2 P1 Hr Hk

set_option maxHeartbeats 16000000 in
/-- `LT` at `0x410890`: `UCOMISD(j, XMM1, XMM0)`, `SETCC(j, CC_A, RAX)`. -/
theorem xbd_lt {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {bop tgt v5 : BitVec 32} {br : Option (Nat × Nat)} {negate : Prop} [Decidable negate]
    (hn : 56 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410890#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbdR e d bop tgt (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = v5)
    (hbop : bop = match br with | none => 0xffffffff#32 | some b => BitVec.ofNat 32 b.1)
    (htgt : ∀ b, br = some b → tgt = BitVec.ofNat 32 b.2) (hbr' : XBrOk e.fi.fc.len br)
    (hng : negate ↔ v5 = 0x18#32) (hv5 : v5 ≠ 0x18#32)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 1056 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410510#64 xbdCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 w7 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[13]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[15]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.UCOMISD 1 0 >>= fun _ => Jit.SETCC Jit.CC_A Jit.RAX >>= fun _ =>
          Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  -- push $0; xor %r9d,%r9d; mov $1,%r8d; mov $0xf2e,%ecx; push $0; xor %edx; mov $0x66,%esi; mov %rbx,%rdi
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
  have a4 : (f .GPR)[4]! = sp - 72 := by xreg; rw [h4]; bv_omega
  have a7 : (f .GPR)[7]! = e.j := by xreg; exact g3
  have a6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0x66 := by xreg; rfl
  have a2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have a1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xf2e := by xreg; rfl
  have a8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 1 := by xreg; rfl
  have a9 : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by xreg; rfl
  rw [show n - 7 - 2 = n - 10 + 1 by omega, show sp - 56 - 8 - 8 = sp - 72 by bv_omega,
    show sp - 56 - 8 = sp - 72 + 8#64 by bv_omega]
  iapply (xbd_ecs (e := e) (Φ := Φ) (E := E) (k := n - 10) (s := s) (va := 0) (vd := 0)
    (pfx := 0x66) (w := 0) (opc := 0xf2e) (reg := 1) (rm := 0) (mem := false) (disp := 0)
    (c := sp - 72) (by decide) hcfg hrip a4 (by bv_omega) (by bv_omega) a7
    (by omega) a6 a2 a1 a8 a9 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW Q0 Q1
  have hR2 : XbdR e d bop tgt (f2 .GPR) := by
    refine xbdR_ret hk2 ?_
    rw [hgpr]
    repeat' apply xbdR_set
    all_goals first | decide | exact hR
  have h52 : (f2 .GPR)[5]!.setWidth 32 = v5 := by
    rw [hk2 5 (by decide), hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact h5
  have hm : Jit.jexec (Jit.UCOMISD 1 0 >>= fun _ => Jit.SETCC Jit.CC_A Jit.RAX >>= fun _ =>
      Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i s =
      Jit.jexec (Jit.SETCC Jit.CC_A Jit.RAX >>= fun _ => Jit.MOVZX8 Jit.RAX Jit.RAX >>= fun _ => xbdRest br negate d) e.i
        (Jit.jexec (Jit.emit 0x66 0 0xf2e 1 false 0 0) e.i s).2 := by
    rw [Jit.jexec_bind]; rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0x66 0 0xf2e 1 false 0 0).h e.i s
  clear hgpr hcfg hrip hk2 hm g3 hR h5
  have hrip : f2 .RIP = 0x4108b1#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize hs1 : (Jit.jexec (Jit.emit 0x66 0 0xf2e 1 false 0 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- push $0; xor %r9d,%r9d; xor %r8d,%r8d; push $0; mov $0xf97,%ecx; jmp 0x410877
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
  clear hzf hsf hpf hcf hof
  ihave Q2 := ptsN_of_bytes $$ Q2
  ihave Q3 := ptsN_of_bytes $$ Q3
  rw [show n - 10 + 1 - 2 = n - 11 by omega, show sp - 72 - 8 - 8 = sp - 88 by bv_omega,
    show sp - 72 - 8 = sp - 80 by bv_omega, show sp - 72 + 8#64 = sp - 64 by bv_omega]
  have hR3 : XbdR e d bop tgt (f2 .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact hR2
  have h53 : (f2 .GPR)[5]!.setWidth 32 = v5 := by xreg; exact h52
  have h43 : (f2 .GPR)[4]! = sp - 88 := by xreg; rw [h42]; bv_omega
  iapply (xbd_sj (e := e) (s := s1) (cc := Jit.CC_A) (Or.inr rfl) hn hcfg hrip h43 hsp hal hs8
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) hR3 h53 hbop htgt hbr' hng hv5 hd0 hd
    (by omega) (by rw [hlen.2]; exact hF) hpm) $$ Hc HP HW Q2 Q3 Q0 Q1 P7 P6 P5 P4 P3 P2 P1 Hr Hk

end SafeJIT.X86.Sep
