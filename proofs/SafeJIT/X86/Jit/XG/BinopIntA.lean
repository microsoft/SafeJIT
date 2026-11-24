import SafeJIT.X86.Jit.XG.BinopIntT

/-! `gen_binop_int`: the arithmetic with a single `emit` (`BAND`, `BOR`, `BXOR`, `SHL`, `SHR`),
and `ADD`, `SUB`, `USHR` (with `deopt_if`). Each segment starts at its jump-table target with
`rsp = c` and ends at `0x410a08` (the `box_int` tail) in the continuation `xbiK`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- From `0x4109fa` (the two zero arguments pushed, `ecx = opc`, `r8d = reg`): `emit(j, 0, 0, opc,
reg, 0, 0, 0)`, pop the arguments. -/
theorem xbi_ea {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int} {opc reg : Nat}
    (hN : 31 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x4109fa#64) (h4 : (f .GPR)[4]! = c - 16)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc) (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = 0#8) (hopc : opc < 65536) (hreg : reg < 16)
    (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e (N - 2) (c - 16) s -∗
      ptsN (c - 16) (.own 1) rwPerm 8 0 -∗ ptsN (c - 8) (.own 1) rwPerm 8 0 -∗
      xbiK E Φ e N c d 0x410a08#64 (Jit.jexec (Jit.emit 0 0 opc reg false 0 0) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Q0 Q1 K
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  -- xor %edx,%edx; xor %esi,%esi; mov %rbx,%rdi; call emit
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  rw [show N - 2 = N - 3 + 1 by omega, show c - 8 = c - 16 + 8#64 by bv_omega]
  iapply (xbi_ecs (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := opc) (reg := reg) (rm := 0) (mem := false) (disp := 0)
    (c := c - 16) (by decide) hcfg hrip (by xreg; exact h4) (by bv_omega) (by bv_omega)
    (by xreg; exact g3)
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; exact h1) (by xreg; exact h8) (by xreg; exact h9)
    (by decide) (by decide) (by decide) (by decide) hopc hreg (by decide)
    (by decide) (by decide) hl) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW Q0 Q1
  have hR2 : XbiR e d (f2 .GPR) := by
    refine xbiR_ret hk2 ?_
    rw [hgpr]
    repeat' apply xbiR_set
    all_goals first | decide | exact hR
  clear hgpr hcfg hrip hk2 g3 hR
  have hrip : f2 .RIP = 0x410a06#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize (Jit.jexec (Jit.emit 0 0 opc reg false 0 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- pop %rax; pop %rdx
  rw [ptsN_eq_bytes 8 (c - 16) 0]
  xstep Hc with Q0 (v := (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (c - 16 + 8#64) 0]
  xstep Hc with Q1 (v := (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show N - 3 + 1 = N - 2 by omega, show c - 16 = c - BitVec.ofNat 64 (8 * 2) by rfl]
  ihave HW := xgW_pop (e := e) (sp := c) (n := N) (s := s1) 2 (by omega) (by bv_omega) $$ [HW Q0 Q1]
  · iframe HW
    iapply slots_succ.2
    isplitl [Q0]
    · iexists _; iexact Q0
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    iapply slots_zero
  iapply K $$ %f2 %⟨hcfg, hrip, by xreg; rw [h42]; bv_omega, by
    rw [hgpr]; repeat' apply xbiR_set
    all_goals first | decide | exact hR2⟩ HW

theorem xbi_gia_bw {op opc : Nat} (h : (op, opc) ∈ [(Jit.Op.BAND, 0x21), (Jit.Op.BOR, 0x09), (Jit.Op.BXOR, 0x31)]) :
    Jit.genIntArith op = Jit.emit 0 0 opc 1 false 0 0 := by
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem xbi_gia_shl : Jit.genIntArith Jit.Op.SHL = Jit.emit 0 0 0xd3 4 false 0 0 := rfl
theorem xbi_gia_shr : Jit.genIntArith Jit.Op.SHR = Jit.emit 0 0 0xd3 7 false 0 0 := rfl

set_option maxHeartbeats 16000000 in
/-- `BAND`, `BOR`, `BXOR` (`0x410f20`, `0x410f40`, `0x410f60`). -/
theorem xbi_bw {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c a : Addr} {d : Int} {op opc : Nat}
    (ha : (a, op, opc) ∈ [(0x410f20#64, Jit.Op.BAND, 0x21), (0x410f40#64, Jit.Op.BOR, 0x09), (0x410f60#64, Jit.Op.BXOR, 0x31)])
    (hN : 31 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410a08#64 (Jit.jexec (Jit.genIntArith op) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have hm : Jit.genIntArith op = Jit.emit 0 0 opc 1 false 0 0 := xbi_gia_bw (by
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at ha ⊢
    rcases ha with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h])
  rw [hm]
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%v0, Q0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%v1, Q1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 by rfl, show c - 16 + 8 = c - 8 by bv_omega]
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at ha
  rw [ptsN_eq_bytes 8 (c - 8) v1, ptsN_eq_bytes 8 (c - 16) v0, show c - 16 = c - 8 - 8 by bv_omega]
  rcases ha with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> (
  -- push $0; xor %r9d,%r9d; mov $1,%r8d; mov $opc,%ecx; push $0; jmp 0x4109fa
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Q0 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show c - 8 - 8 = c - 16 by bv_omega]
  iapply (xbi_ea (e := e) (s := s) hN hcfg hrip (by xreg; rw [h4]; bv_omega) hal hs8
    (by rw [hgpr]; repeat' apply xbiR_set
        all_goals first | decide | exact hR)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by decide) (by decide) hl) $$ Hc HP HW Q0 Q1 K)

set_option maxHeartbeats 16000000 in
/-- `SHL` (`0x410f80`). -/
theorem xbi_shl {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 31 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410f80#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410a08#64 (Jit.jexec (Jit.genIntArith Jit.Op.SHL) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  rw [xbi_gia_shl]
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%v0, Q0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%v1, Q1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 by rfl, show c - 16 + 8 = c - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (c - 8) v1, ptsN_eq_bytes 8 (c - 16) v0, show c - 16 = c - 8 - 8 by bv_omega]
  -- push $0; xor %r9d,%r9d; mov $4,%r8d; push $0; jmp 0x4109f5; mov $0xd3,%ecx
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with Q0 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show c - 8 - 8 = c - 16 by bv_omega]
  iapply (xbi_ea (e := e) (s := s) hN hcfg hrip (by xreg; rw [h4]; bv_omega) hal hs8
    (by rw [hgpr]; repeat' apply xbiR_set
        all_goals first | decide | exact hR)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by decide) (by decide) hl) $$ Hc HP HW Q0 Q1 K

set_option maxHeartbeats 16000000 in
/-- `SHR` (`0x4109e8`). -/
theorem xbi_shr {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 31 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x4109e8#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410a08#64 (Jit.jexec (Jit.genIntArith Jit.Op.SHR) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  rw [xbi_gia_shr]
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%v0, Q0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%v1, Q1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 by rfl, show c - 16 + 8 = c - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (c - 8) v1, ptsN_eq_bytes 8 (c - 16) v0, show c - 16 = c - 8 - 8 by bv_omega]
  -- push $0; xor %r9d,%r9d; mov $7,%r8d; push $0; mov $0xd3,%ecx
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with Q0 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show c - 8 - 8 = c - 16 by bv_omega]
  iapply (xbi_ea (e := e) (s := s) hN hcfg hrip (by xreg; rw [h4]; bv_omega) hal hs8
    (by rw [hgpr]; repeat' apply xbiR_set
        all_goals first | decide | exact hR)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by decide) (by decide) hl) $$ Hc HP HW Q0 Q1 K

variable [SafeJIT.Holds deopt_if_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- From `0x410af2` (`ADD`/`SUB`; two zero arguments pushed, `ecx = opc`, `r8d = 1`): `emit`,
`deopt_if(j, CC_O)`, pop the arguments. -/
theorem xbi_as {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int} {opc : Nat}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410af2#64) (h4 : (f .GPR)[4]! = c - 16)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc) (h8 : (f .GPR)[8]!.setWidth 32 = 1#32)
    (h9 : (f .GPR)[9]!.setWidth 8 = 0#8) (hopc : opc < 65536)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e (N - 2) (c - 16) s -∗
      ptsN (c - 16) (.own 1) rwPerm 8 0 -∗ ptsN (c - 8) (.own 1) rwPerm 8 0 -∗
      xbiK E Φ e N c d 0x410a08#64
        (Jit.jexec (Jit.emit 0 0 opc 1 false 0 0 >>= fun _ => Jit.deoptIf (some 0)) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Q0 Q1 K
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  -- xor %edx,%edx; xor %esi,%esi; mov %rbx,%rdi; call emit
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  rw [show N - 2 = N - 3 + 1 by omega, show c - 8 = c - 16 + 8#64 by bv_omega]
  iapply (xbi_ecs (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := opc) (reg := 1) (rm := 0) (mem := false) (disp := 0)
    (c := c - 16) (by decide) hcfg hrip (by xreg; exact h4) (by bv_omega) (by bv_omega)
    (by xreg; exact g3)
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; exact h1) (by xreg; exact h8) (by xreg; exact h9)
    (by decide) (by decide) (by decide) (by decide) hopc (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW Q0 Q1
  have hR2 : XbiR e d (f2 .GPR) := by
    refine xbiR_ret hk2 ?_
    rw [hgpr]
    repeat' apply xbiR_set
    all_goals first | decide | exact hR
  have hm : Jit.jexec (Jit.emit 0 0 opc 1 false 0 0 >>= fun _ => Jit.deoptIf (some 0)) e.i s =
      Jit.jexec (Jit.deoptIf (some 0)) e.i (Jit.jexec (Jit.emit 0 0 opc 1 false 0 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 0 opc 1 false 0 0).h e.i s
  clear hgpr hcfg hrip hk2 g3 hR hm
  have hrip : f2 .RIP = 0x410afe#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize (Jit.jexec (Jit.emit 0 0 opc 1 false 0 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  have g3 := hR2.r3
  -- xor %esi,%esi; mov %rbx,%rdi; call deopt_if
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  have hS : ∀ f', Cfg f' → f' .RIP = 0x40c1a0#64 → f' .GPR = (f2 .GPR).set! 4 (c - 16 - 8) →
      ⊢ XGSpec e Φ E (N - 3) f' s1 (Jit.deoptIf (some 0)) noRes := fun f' hc' hr' hg' =>
    deopt_if_spec ⟨hc', hr', by
        rw [hg']; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega,
      by rw [hg', hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g3⟩
      (by omega) (by rw [hg', hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
      (by intro c hc; simp only [Option.some.injEq] at hc; omega) (by omega)
  iapply (xbi_cs (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s1) (by decide) hcfg hrip
    (by xreg; exact h42) (by bv_omega) hS) $$ Hc HP HW
  iintro %f3 %⟨hc3, hr3, h43, hk3⟩ HW
  have hR3 : XbiR e d (f3 .GPR) := by
    refine xbiR_ret hk3 ?_
    rw [hgpr]
    repeat' apply xbiR_set
    all_goals first | decide | exact hR2
  generalize (Jit.jexec (Jit.deoptIf (some 0)) e.i s1).2 = s2 at *
  clear hgpr hrip hcfg hR2 hk3
  have hrip : f3 .RIP = 0x410b08#64 := by rw [hr3]; decide
  have hcfg := hc3
  clear hr3 hc3
  generalize hG3 : f3 .GPR = G3 at *
  -- pop %r14; pop %r15; jmp 0x410a08
  rw [ptsN_eq_bytes 8 (c - 16) 0]
  xstep Hc with Q0 (v := (0 : BitVec 64))
  all_goals try (rw [h43])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (c - 16 + 8#64) 0]
  xstep Hc with Q1 (v := (0 : BitVec 64))
  all_goals try (rw [h43])
  all_goals try mside
  xstep Hc
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show N - 3 + 1 = N - 2 by omega, show c - 16 = c - BitVec.ofNat 64 (8 * 2) by rfl]
  ihave HW := xgW_pop (e := e) (sp := c) (n := N) (s := s2) 2 (by omega) (by bv_omega) $$ [HW Q0 Q1]
  · iframe HW
    iapply slots_succ.2
    isplitl [Q0]
    · iexists _; iexact Q0
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    iapply slots_zero
  iapply K $$ %f3 %⟨hcfg, hrip, by xreg; rw [h43]; bv_omega, by
    rw [hgpr]; repeat' apply xbiR_set
    all_goals first | decide | exact hR3⟩ HW

theorem xbi_gia_add : Jit.genIntArith Op.ADD = (Jit.emit 0 0 1 1 false 0 0 >>= fun _ => Jit.deoptIf (some 0)) := rfl
theorem xbi_gia_sub : Jit.genIntArith Jit.Op.SUB = (Jit.emit 0 0 0x29 1 false 0 0 >>= fun _ => Jit.deoptIf (some 0)) := rfl

set_option maxHeartbeats 16000000 in
/-- `ADD` (`0x410ae0`) and `SUB` (`0x410b18`). -/
theorem xbi_addsub {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c a : Addr} {d : Int} {op : Nat}
    (ha : (a, op) = (0x410ae0#64, Op.ADD) ∨ (a, op) = (0x410b18#64, Jit.Op.SUB))
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = a) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410a08#64 (Jit.jexec (Jit.genIntArith op) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%v0, Q0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%v1, Q1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 by rfl, show c - 16 + 8 = c - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (c - 8) v1, ptsN_eq_bytes 8 (c - 16) v0, show c - 16 = c - 8 - 8 by bv_omega]
  simp only [Prod.mk.injEq] at ha
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [xbi_gia_add]
    -- push $0; xor %r9d; mov $1,%r8d; mov $1,%ecx; push $0
    xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
    all_goals try (rw [h4])
    all_goals try mside
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc with Q0 writes (bytesOf 8 (0 : BitVec 64))
    all_goals try (rw [h4])
    all_goals try mside
    clear hzf hsf hpf hcf hof
    ihave Q0 := ptsN_of_bytes $$ Q0
    ihave Q1 := ptsN_of_bytes $$ Q1
    rw [show c - 8 - 8 = c - 16 by bv_omega]
    iapply (xbi_as (e := e) (s := s) hN hcfg hrip (by xreg; rw [h4]; bv_omega) hal hs8
      (by rw [hgpr]; repeat' apply xbiR_set
          all_goals first | decide | exact hR)
      (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by decide) hl) $$ Hc HP HW Q0 Q1 K
  · rw [xbi_gia_sub]
    -- push $0; xor %r9d; mov $1,%r8d; mov $0x29,%ecx; push $0; jmp 0x410af2
    xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
    all_goals try (rw [h4])
    all_goals try mside
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc with Q0 writes (bytesOf 8 (0 : BitVec 64))
    all_goals try (rw [h4])
    all_goals try mside
    xstep Hc
    clear hzf hsf hpf hcf hof
    ihave Q0 := ptsN_of_bytes $$ Q0
    ihave Q1 := ptsN_of_bytes $$ Q1
    rw [show c - 8 - 8 = c - 16 by bv_omega]
    iapply (xbi_as (e := e) (s := s) hN hcfg hrip (by xreg; rw [h4]; bv_omega) hal hs8
      (by rw [hgpr]; repeat' apply xbiR_set
          all_goals first | decide | exact hR)
      (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by decide) hl) $$ Hc HP HW Q0 Q1 K

theorem xbi_gia_ushr : Jit.genIntArith Jit.Op.USHR = (Jit.emit 0 0 0xd3 5 false 0 0 >>= fun _ =>
    Jit.emit 0 0 0x85 0 false 0 0 >>= fun _ => Jit.deoptIf (some 8)) := rfl

set_option maxHeartbeats 16000000 in
/-- `USHR` (`0x410a90`): `SHIFT_CL`, `TEST`, `deopt_if(j, CC_S)`. -/
theorem xbi_ushr {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410a90#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410a08#64 (Jit.jexec (Jit.genIntArith Jit.Op.USHR) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  rw [xbi_gia_ushr]
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  -- push $0; xor %r9d; xor %edx; xor %esi; push $0; mov %rbx,%rdi; mov $5,%r8d; mov $0xd3,%ecx
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%v0, Q0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%v1, Q1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 by rfl, show c - 16 + 8 = c - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (c - 8) v1, ptsN_eq_bytes 8 (c - 16) v0, show c - 16 = c - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Q0 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show N - 2 = N - 3 + 1 by omega, show c - 8 - 8 = c - 16 by bv_omega,
    show c - 8 = c - 16 + 8#64 by bv_omega]
  iapply (xbi_ecs (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0xd3) (reg := 5) (rm := 0) (mem := false) (disp := 0)
    (c := c - 16) (by decide) hcfg hrip (by xreg; rw [h4]; bv_omega) (by bv_omega) (by bv_omega)
    (by xreg; exact g3)
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW Q0 Q1
  have hR2 : XbiR e d (f2 .GPR) := by
    refine xbiR_ret hk2 ?_
    rw [hgpr]
    repeat' apply xbiR_set
    all_goals first | decide | exact hR
  have hm : Jit.jexec (Jit.emit 0 0 0xd3 5 false 0 0 >>= fun _ =>
      Jit.emit 0 0 0x85 0 false 0 0 >>= fun _ => Jit.deoptIf (some 8)) e.i s =
      Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0 >>= fun _ => Jit.deoptIf (some 8)) e.i
        (Jit.jexec (Jit.emit 0 0 0xd3 5 false 0 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 0 0xd3 5 false 0 0).h e.i s
  clear hgpr hcfg hrip hk2 hm g3 hR
  have hrip : f2 .RIP = 0x410aae#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize (Jit.jexec (Jit.emit 0 0 0xd3 5 false 0 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  have g3 := hR2.r3
  -- push $0; xor %esi; mov %rbx,%rdi; push $0; xor %r9d; xor %r8d; mov $0x85,%ecx; xor %edx
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%u0, R0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%u1, R1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - 16 - BitVec.ofNat 64 (8 * 2) = c - 32 by bv_omega, show c - 32 + 8 = c - 24 by bv_omega]
  rw [ptsN_eq_bytes 8 (c - 24) u1, show c - 24 = c - 16 - 8 by bv_omega]
  xstep Hc with R1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 32) u0, show c - 32 = c - 16 - 8 - 8 by bv_omega]
  xstep Hc with R0 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave R0 := ptsN_of_bytes $$ R0
  ihave R1 := ptsN_of_bytes $$ R1
  rw [show N - 3 + 1 - 2 = N - 5 + 1 by omega, show c - 16 - 8 - 8 = c - 32 by bv_omega,
    show c - 16 - 8 = c - 32 + 8#64 by bv_omega]
  iapply (xbi_ecs (e := e) (Φ := Φ) (E := E) (k := N - 5) (s := s1) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0x85) (reg := 0) (rm := 0) (mem := false) (disp := 0)
    (c := c - 32) (by decide) hcfg hrip (by xreg; rw [h42]; bv_omega) (by bv_omega) (by bv_omega)
    (by xreg; exact g3)
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW R0 R1
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ HW R0 R1
  have hR3 : XbiR e d (f3 .GPR) := by
    refine xbiR_ret hk3 ?_
    rw [hgpr]
    repeat' apply xbiR_set
    all_goals first | decide | exact hR2
  have hm : Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0 >>= fun _ => Jit.deoptIf (some 8)) e.i s1 =
      Jit.jexec (Jit.deoptIf (some 8)) e.i (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) e.i s1).2 := rfl
  rw [hm]
  have hlen2 := (Jit.jgr_emit 0 0 0x85 0 false 0 0).h e.i s1
  clear hgpr hcfg hrip hk3 hm g3 hR2
  have hrip : f3 .RIP = 0x410ac9#64 := by rw [hrip3]; decide
  have hcfg := hcfg3
  clear hrip3 hcfg3
  generalize (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  have g3 := hR3.r3
  -- add $0x20,%rsp
  xstep Hc
  clear hzf hsf hpf hcf hof
  rw [show N - 5 + 1 = N - 4 by omega, show c - 32 = c - BitVec.ofNat 64 (8 * 4) by rfl]
  ihave HW := xgW_pop (e := e) (sp := c) (n := N) (s := s2) 4 (by omega) (by bv_omega) $$ [HW R0 R1 Q0 Q1]
  · iframe HW
    rw [show c - BitVec.ofNat 64 (8 * 4) + 8#64 = c - BitVec.ofNat 64 (8 * 4) + 8 by rfl]
    iapply slots_succ.2
    isplitl [R0]
    · iexists _; iexact R0
    iapply slots_succ.2
    isplitl [R1]
    · iexists _; rw [show c - BitVec.ofNat 64 (8 * 4) + 8 = c - 32 + 8#64 by bv_omega]; iexact R1
    iapply slots_succ.2
    isplitl [Q0]
    · iexists _; rw [show c - BitVec.ofNat 64 (8 * 4) + 8 + 8 = c - 16 by bv_omega]; iexact Q0
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; rw [show c - BitVec.ofNat 64 (8 * 4) + 8 + 8 + 8 = c - 16 + 8#64 by bv_omega]; iexact Q1
    iapply slots_zero
  -- mov $8,%esi; mov %rbx,%rdi; call deopt_if
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  have hS : ∀ f', Cfg f' → f' .RIP = 0x40c1a0#64 → f' .GPR = (f3 .GPR).set! 4 (c - 8) →
      ⊢ XGSpec e Φ E (N - 1) f' s2 (Jit.deoptIf (some 8)) noRes := fun f' hc' hr' hg' =>
    deopt_if_spec ⟨hc', hr', by
        rw [hg']; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega,
      by rw [hg', hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g3⟩
      (by omega) (by rw [hg', hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
      (by intro c hc; simp only [Option.some.injEq] at hc; omega) (by omega)
  rw [show N = N - 1 + 1 by omega]
  iapply (xbi_cs (e := e) (Φ := Φ) (E := E) (k := N - 1) (s := s2) (by decide) hcfg hrip
    (by xreg; rw [h43]; bv_omega) (by bv_omega) hS) $$ Hc HP HW
  iintro %f4 %⟨hc4, hr4, h44, hk4⟩ HW
  have hR4 : XbiR e d (f4 .GPR) := by
    refine xbiR_ret hk4 ?_
    rw [hgpr]
    repeat' apply xbiR_set
    all_goals first | decide | exact hR3
  generalize (Jit.jexec (Jit.deoptIf (some 8)) e.i s2).2 = s3 at *
  clear hgpr hrip hcfg hR3 hk4
  have hrip : f4 .RIP = 0x410ada#64 := by rw [hr4]; decide
  have hcfg := hc4
  clear hr4 hc4
  generalize hG4 : f4 .GPR = G4 at *
  -- jmp 0x410a08
  xstep Hc
  rw [show N - 1 + 1 = N by omega]
  iapply K $$ %f4 %⟨hcfg, hrip, by rw [hgpr]; exact h44, by rw [hgpr]; exact hR4⟩ HW

end SafeJIT.X86.Sep
