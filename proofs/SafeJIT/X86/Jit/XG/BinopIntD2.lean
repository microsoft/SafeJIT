import SafeJIT.X86.Jit.XG.BinopIntD

/-! `gen_binop_int`: `DIV` from `CQO` (`0x410d06`) to the end, and the whole `DIV`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds deopt_if_spec.Stmt]
  [SafeJIT.Holds branch_fwd_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

/-- `CQO` of `DIV`: both `put8`s from `0x410d06` to `0x410d54`. -/
theorem xbq_div {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hcfg : Cfg f) (hrip : f .RIP = 0x410d06#64) (h4 : (f .GPR)[4]! = c) (hR : XbiR e d (f .GPR))
    (hN : 19 ≤ N) (hl : s.buf.length + 161 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbqK E Φ e N c d 0x410d54#64 (xbqX e) (Jit.jexec Jit.CQO e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  rw [show (Jit.jexec Jit.CQO e.i s).2 = xbqP (xbqP s 0x48#8) 0x99#8 from rfl]
  iapply (xbq_d1s hcfg hrip h4 hR hN (by omega)) $$ Hc HP HW
  iintro %f2 %⟨hc2, hr2, h42, hR2, -⟩ HW
  iapply (xbq_d2s hc2 hr2 h42 hR2 hN (by show (s.buf ++ [_]).length + 160 < _; simp; omega)) $$ Hc HP HW K

/-- `IDIV ECX; TEST EDX, EDX; deopt_if(NE)`. -/
def xbiDivC1 : Jit.JM Unit := do
  Jit.emit 0 1 0xf7 7 false 1 0
  Jit.emit 0 1 0x85 2 false 2 0
  Jit.deoptIf (some 5)

set_option maxHeartbeats 16000000 in
/-- `DIV` from `0x410d54` (the `emit` arguments of `IDIV` set) to `0x410d8f`. -/
theorem xbi_divC1 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410d54#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR)) (hX : xbqX e f)
    (hl : s.buf.length + 160 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410d8f#64 (Jit.jexec xbiDivC1 e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have g3 := hR.r3
  have g13 := hR.r13
  obtain ⟨x7, x6, x2, x1, x8, x9⟩ := hX
  generalize hG : f .GPR = G0 at *
  ihave ⟨%v0, %v1, Q0, Q1, HW⟩ := xbi_op2 (by omega) $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) v1, ptsN_eq_bytes 8 (c - 16) v0, show c - 16 = c - 8 - 8 by bv_omega]
  -- push $0; push $1
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc with Q0 writes (bytesOf 8 (1 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  try clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show N - 2 = N - 3 + 1 by omega, show c - 8 - 8 = c - 16 by bv_omega,
    show c - 8 = c - 16 + 8#64 by bv_omega]
  iapply (xbi_em (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s) (d := d) (va := 1) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0xf7) (reg := 7) (rm := 1) (mem := false) (disp := 0)
    (c := c - 16) (by decide) hcfg hrip (by xreg; rw [h4]; bv_omega) (by bv_omega) (by bv_omega)
    ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; exact x6) (by xreg; exact x2) (by xreg; exact x1) (by xreg; exact x8)
    (by xreg; exact x9) (by xreg; exact x7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hR2⟩ HW Q0 Q1
  have hm : Jit.jexec xbiDivC1 e.i s = Jit.jexec (Jit.emit 0 1 0x85 2 false 2 0 >>= fun _ =>
      Jit.deoptIf (some 5)) e.i (Jit.jexec (Jit.emit 0 1 0xf7 7 false 1 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 1 0xf7 7 false 1 0).h e.i s
  clear hgpr hcfg hrip hm g3 g13 hR x7 x6 x2 x1 x8 x9
  have hrip : f2 .RIP = 0x410d5d#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize (Jit.jexec (Jit.emit 0 1 0xf7 7 false 1 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  have g3 := hR2.r3
  have g13 := hR2.r13
  -- push $0; xor %r9d; mov $2,%r8d; push $2; mov $0x85,%ecx; mov $1,%edx; xor %esi; mov %rbx,%rdi
  ihave ⟨%u0, %u1, R0, R1, HW⟩ := xbi_op2 (by omega) $$ HW
  rw [show c - 16 - 16 = c - 32 by bv_omega, show c - 16 - 8 = c - 24 by bv_omega]
  rw [ptsN_eq_bytes 8 (c - 24) u1, ptsN_eq_bytes 8 (c - 32) u0, show c - 24 = c - 16 - 8 by bv_omega,
    show c - 32 = c - 16 - 8 - 8 by bv_omega]
  xstep Hc with R1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with R0 writes (bytesOf 8 (2 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  try clear hzf hsf hpf hcf hof
  ihave R0 := ptsN_of_bytes $$ R0
  ihave R1 := ptsN_of_bytes $$ R1
  rw [show N - 3 + 1 - 2 = N - 5 + 1 by omega, show c - 16 - 8 - 8 = c - 32 by bv_omega,
    show c - 16 - 8 = c - 32 + 8#64 by bv_omega]
  iapply (xbi_em (e := e) (Φ := Φ) (E := E) (k := N - 5) (s := s1) (d := d) (va := 2) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x85) (reg := 2) (rm := 2) (mem := false) (disp := 0)
    (c := c - 32) (by decide) hcfg hrip (by xreg; rw [h42]; bv_omega) (by bv_omega) (by bv_omega)
    ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact g3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW R0 R1
  iintro %f3 %⟨hcfg3, hrip3, h43, hR3⟩ HW R0 R1
  have hm : Jit.jexec (Jit.emit 0 1 0x85 2 false 2 0 >>= fun _ => Jit.deoptIf (some 5)) e.i s1 =
      Jit.jexec (Jit.deoptIf (some 5)) e.i (Jit.jexec (Jit.emit 0 1 0x85 2 false 2 0) e.i s1).2 := rfl
  rw [hm]
  have hlen2 := (Jit.jgr_emit 0 1 0x85 2 false 2 0).h e.i s1
  clear hgpr hcfg hrip hm g3 g13 hR2
  have hrip : f3 .RIP = 0x410d7e#64 := by rw [hrip3]; decide
  have hcfg := hcfg3
  clear hrip3 hcfg3
  generalize (Jit.jexec (Jit.emit 0 1 0x85 2 false 2 0) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  have g3 := hR3.r3
  have g13 := hR3.r13
  -- add $0x20,%rsp
  xstep Hc
  try clear hzf hsf hpf hcf hof
  ihave HW := xbi_cl2 (e := e) (N := N - 3 + 1) (c := c - 16) (s := s2) (by omega) (by bv_omega) $$
    [HW] [R0] [R1]
  · rw [show c - 16 - 16 = c - 32 by bv_omega, show N - 3 + 1 - 2 = N - 5 + 1 by omega]; iexact HW
  · rw [show c - 16 - 16 = c - 32 by bv_omega]; iexact R0
  · rw [show c - 16 - 8 = c - 32 + 8#64 by bv_omega]; iexact R1
  ihave HW := xbi_cl2 (e := e) (N := N) (c := c) (s := s2) (by omega) (by bv_omega) $$
    [HW] [Q0] [Q1]
  · rw [show N - 2 = N - 3 + 1 by omega]; iexact HW
  · iexact Q0
  · rw [show c - 8 = c - 16 + 8#64 by bv_omega]; iexact Q1
  -- mov %rbx,%rdi; mov $5,%esi; call deopt_if
  xstep Hc
  xstep Hc
  try clear hzf hsf hpf hcf hof
  rw [show N = N - 1 + 1 by omega]
  iapply (xbi_dp (e := e) (Φ := Φ) (E := E) (k := N - 1) (s := s2) (d := d) (cc := 5) (by decide) hcfg hrip
    (by xreg; rw [h43]; bv_omega) (by bv_omega) hal
    ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; exact g3) (by decide) (by omega)) $$ Hc HP HW
  iintro %f4 %⟨hc4, hr4, h44, hR4⟩ HW
  rw [show N - 1 + 1 = N by omega]
  iapply K $$ %f4 %⟨hc4, by rw [hr4]; decide, h44, hR4⟩ HW

/-- `MOVSXD T0, EAX; CMP T0, RAX; deopt_if(NE)`. -/
def xbiDivC2 : Jit.JM Unit := do
  Jit.emit 0 1 0x63 11 false 0 0
  Jit.emit 0 1 0x39 0 false 11 0
  Jit.deoptIf (some 5)

set_option maxHeartbeats 16000000 in
/-- `DIV` from `0x410d8f` to `0x410a08`. -/
theorem xbi_divC2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410d8f#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 160 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410a08#64 (Jit.jexec xbiDivC2 e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have g3 := hR.r3
  have g13 := hR.r13
  generalize hG : f .GPR = G0 at *
  ihave ⟨%v0, %v1, Q0, Q1, HW⟩ := xbi_op2 (by omega) $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) v1, ptsN_eq_bytes 8 (c - 16) v0, show c - 16 = c - 8 - 8 by bv_omega]
  -- push $0; xor %r9d; xor %esi; push $0; mov %rbx,%rdi; mov $0xb,%r8d; mov $0x63,%ecx; mov $1,%edx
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
  xstep Hc
  xstep Hc
  try clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show N - 2 = N - 3 + 1 by omega, show c - 8 - 8 = c - 16 by bv_omega,
    show c - 8 = c - 16 + 8#64 by bv_omega]
  iapply (xbi_em (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s) (d := d) (va := 0) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x63) (reg := 11) (rm := 0) (mem := false) (disp := 0)
    (c := c - 16) (by decide) hcfg hrip (by xreg; rw [h4]; bv_omega) (by bv_omega) (by bv_omega)
    ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact g3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hR2⟩ HW Q0 Q1
  have hm : Jit.jexec xbiDivC2 e.i s = Jit.jexec (Jit.emit 0 1 0x39 0 false 11 0 >>= fun _ =>
      Jit.deoptIf (some 5)) e.i (Jit.jexec (Jit.emit 0 1 0x63 11 false 0 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 1 0x63 11 false 0 0).h e.i s
  clear hgpr hcfg hrip hm g3 g13 hR
  have hrip : f2 .RIP = 0x410db0#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize (Jit.jexec (Jit.emit 0 1 0x63 11 false 0 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  have g3 := hR2.r3
  have g13 := hR2.r13
  -- push $0; xor %esi; mov %rbx,%rdi; push $0xb; xor %r9d; xor %r8d; mov $0x39,%ecx; mov $1,%edx
  ihave ⟨%u0, %u1, R0, R1, HW⟩ := xbi_op2 (by omega) $$ HW
  rw [show c - 16 - 16 = c - 32 by bv_omega, show c - 16 - 8 = c - 24 by bv_omega]
  rw [ptsN_eq_bytes 8 (c - 24) u1, ptsN_eq_bytes 8 (c - 32) u0, show c - 24 = c - 16 - 8 by bv_omega,
    show c - 32 = c - 16 - 8 - 8 by bv_omega]
  xstep Hc with R1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with R0 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  try clear hzf hsf hpf hcf hof
  ihave R0 := ptsN_of_bytes $$ R0
  ihave R1 := ptsN_of_bytes $$ R1
  rw [show N - 3 + 1 - 2 = N - 5 + 1 by omega, show c - 16 - 8 - 8 = c - 32 by bv_omega,
    show c - 16 - 8 = c - 32 + 8#64 by bv_omega]
  iapply (xbi_em (e := e) (Φ := Φ) (E := E) (k := N - 5) (s := s1) (d := d) (va := 11) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x39) (reg := 0) (rm := 11) (mem := false) (disp := 0)
    (c := c - 32) (by decide) hcfg hrip (by xreg; rw [h42]; bv_omega) (by bv_omega) (by bv_omega)
    ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact g3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW R0 R1
  iintro %f3 %⟨hcfg3, hrip3, h43, hR3⟩ HW R0 R1
  have hm : Jit.jexec (Jit.emit 0 1 0x39 0 false 11 0 >>= fun _ => Jit.deoptIf (some 5)) e.i s1 =
      Jit.jexec (Jit.deoptIf (some 5)) e.i (Jit.jexec (Jit.emit 0 1 0x39 0 false 11 0) e.i s1).2 := rfl
  rw [hm]
  have hlen2 := (Jit.jgr_emit 0 1 0x39 0 false 11 0).h e.i s1
  clear hgpr hcfg hrip hm g3 g13 hR2
  have hrip : f3 .RIP = 0x410dce#64 := by rw [hrip3]; decide
  have hcfg := hcfg3
  clear hrip3 hcfg3
  generalize (Jit.jexec (Jit.emit 0 1 0x39 0 false 11 0) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  have g3 := hR3.r3
  have g13 := hR3.r13
  -- add $0x20,%rsp
  xstep Hc
  try clear hzf hsf hpf hcf hof
  ihave HW := xbi_cl2 (e := e) (N := N - 3 + 1) (c := c - 16) (s := s2) (by omega) (by bv_omega) $$
    [HW] [R0] [R1]
  · rw [show c - 16 - 16 = c - 32 by bv_omega, show N - 3 + 1 - 2 = N - 5 + 1 by omega]; iexact HW
  · rw [show c - 16 - 16 = c - 32 by bv_omega]; iexact R0
  · rw [show c - 16 - 8 = c - 32 + 8#64 by bv_omega]; iexact R1
  ihave HW := xbi_cl2 (e := e) (N := N) (c := c) (s := s2) (by omega) (by bv_omega) $$
    [HW] [Q0] [Q1]
  · rw [show N - 2 = N - 3 + 1 by omega]; iexact HW
  · iexact Q0
  · rw [show c - 8 = c - 16 + 8#64 by bv_omega]; iexact Q1
  -- mov $5,%esi; mov %rbx,%rdi; call deopt_if
  xstep Hc
  xstep Hc
  try clear hzf hsf hpf hcf hof
  rw [show N = N - 1 + 1 by omega]
  iapply (xbi_dp (e := e) (Φ := Φ) (E := E) (k := N - 1) (s := s2) (d := d) (cc := 5) (by decide) hcfg hrip
    (by xreg; rw [h43]; bv_omega) (by bv_omega) hal
    ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; exact g3) (by decide) (by omega)) $$ Hc HP HW
  iintro %f4 %⟨hc4, hr4, h44, hR4⟩ HW
  rw [show N - 1 + 1 = N by omega]
  have g3 := hR4.r3
  have g13 := hR4.r13
  clear hR4
  generalize hG4 : f4 .GPR = G4 at *
  -- jmp 0x410a08
  have hrip : f4 .RIP = 0x410ddf#64 := by rw [hr4]; decide
  have hcfg := hc4
  clear hr4 hc4
  xstep Hc
  iapply K $$ %f4 %⟨hcfg, by rw [hrip], by rw [hgpr]; exact h44,
    ⟨by rw [hgpr]; exact g3, by rw [hgpr]; exact g13⟩⟩ HW

set_option maxHeartbeats 4000000 in
theorem xbi_gia_div : Jit.genIntArith Jit.Op.DIV =
    (xbiDivA >>= fun _ => xbiDivB >>= fun _ => Jit.CQO >>= fun _ => xbiDivC1 >>= fun _ => xbiDivC2) := rfl

set_option maxHeartbeats 16000000 in
/-- `DIV` from `0x410c50`. -/
theorem xbi_div {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410c50#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410a08#64 (Jit.jexec (Jit.genIntArith Jit.Op.DIV) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  rw [xbi_gia_div, show Jit.jexec (xbiDivA >>= fun _ => xbiDivB >>= fun _ => Jit.CQO >>= fun _ =>
      xbiDivC1 >>= fun _ => xbiDivC2) e.i s = Jit.jexec xbiDivC2 e.i (Jit.jexec xbiDivC1 e.i
        (Jit.jexec Jit.CQO e.i (Jit.jexec xbiDivB e.i (Jit.jexec xbiDivA e.i s).2).2).2).2 from rfl]
  have hA := (show Jit.JGr 26 xbiDivA by unfold xbiDivA; jgr).h e.i s
  iapply (xbi_divA hN hcfg hrip h4 hal hs8 hR (by omega)) $$ Hc HP HW
  dsimp only [xbiK]
  iintro %f2 %⟨hc2, hr2, h42, hR2⟩ HW
  have hB2 : ∀ nz, Jit.JGr 16 (xbiDivB2 nz) := fun nz => by unfold xbiDivB2; jgr
  have hB := (show Jit.JGr 22 xbiDivB from Jit.jgr_bind_le (Jit.jgr_branchFwd _) hB2 (by omega)).h e.i
    (Jit.jexec xbiDivA e.i s).2
  iapply (xbi_divB hN hc2 hr2 h42 hal hs8 hR2 (by omega)) $$ Hc HP HW
  dsimp only [xbiK]
  iintro %f3 %⟨hc3, hr3, h43, hR3⟩ HW
  generalize (Jit.jexec xbiDivB e.i (Jit.jexec xbiDivA e.i s).2).2 = s2 at *
  iapply (xbq_div hc3 hr3 h43 hR3 (by omega) (by omega)) $$ Hc HP HW
  dsimp only [xbqK]
  iintro %f4 %⟨hc4, hr4, h44, hR4, hX4⟩ HW
  have hQ : (Jit.jexec Jit.CQO e.i s2).2.buf.length = s2.buf.length + 2 := by
    show (s2.buf ++ [0x48#8] ++ [0x99#8]).length = _; simp
  have hC1 := (show Jit.JGr 26 xbiDivC1 by unfold xbiDivC1; jgr).h e.i (Jit.jexec Jit.CQO e.i s2).2
  iapply (xbi_divC1 hN hc4 hr4 h44 hal hs8 hR4 hX4 (by omega)) $$ Hc HP HW
  dsimp only [xbiK]
  iintro %f5 %⟨hc5, hr5, h45, hR5⟩ HW
  iapply (xbi_divC2 hN hc5 hr5 h45 hal hs8 hR5 (by omega)) $$ Hc HP HW K

end SafeJIT.X86.Sep
