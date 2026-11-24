import SafeJIT.X86.Jit.XG.BinopIntD2

/-! `gen_binop_int`: `MOD` (`0x410de8`). -/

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

/-- `TEST ECX, ECX; deopt_if(E); MOV T0, RAX`. -/
def xbiModA : Jit.JM Unit := do
  Jit.emit 0 1 0x85 1 false 1 0
  Jit.deoptIf (some 4)
  Jit.emit 0 1 0x89 0 false 11 0

set_option maxHeartbeats 16000000 in
/-- `MOD` from `0x410de8` through the `CQO` to `0x410e86`. -/
theorem xbi_modA {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410de8#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 200 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbqK E Φ e N c d 0x410e86#64 (xbqX e) (Jit.jexec Jit.CQO e.i (Jit.jexec xbiModA e.i s).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have g3 := hR.r3
  have g13 := hR.r13
  generalize hG : f .GPR = G0 at *
  ihave ⟨%v0, %v1, Q0, Q1, HW⟩ := xbi_op2 (by omega) $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) v1, ptsN_eq_bytes 8 (c - 16) v0, show c - 16 = c - 8 - 8 by bv_omega]
  -- push $0; xor %r9d; mov $1,%r8d; mov $0x85,%ecx; push $1; mov $1,%edx; xor %esi; mov %rbx,%rdi
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Q0 writes (bytesOf 8 (1 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  try clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show N - 2 = N - 3 + 1 by omega, show c - 8 - 8 = c - 16 by bv_omega,
    show c - 8 = c - 16 + 8#64 by bv_omega]
  iapply (xbi_em (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s) (d := d) (va := 1) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x85) (reg := 1) (rm := 1) (mem := false) (disp := 0)
    (c := c - 16) (by decide) hcfg hrip (by xreg; rw [h4]; bv_omega) (by bv_omega) (by bv_omega)
    ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact g3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hR2⟩ HW Q0 Q1
  have hm : Jit.jexec xbiModA e.i s = Jit.jexec (Jit.deoptIf (some 4) >>= fun _ =>
      Jit.emit 0 1 0x89 0 false 11 0) e.i (Jit.jexec (Jit.emit 0 1 0x85 1 false 1 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 1 0x85 1 false 1 0).h e.i s
  clear hgpr hcfg hrip hm g3 g13 hR
  have hrip : f2 .RIP = 0x410e09#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize (Jit.jexec (Jit.emit 0 1 0x85 1 false 1 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  have g3 := hR2.r3
  have g13 := hR2.r13
  -- mov $4,%esi; mov %rbx,%rdi; call deopt_if
  xstep Hc
  xstep Hc
  try clear hzf hsf hpf hcf hof
  iapply (xbi_dp (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s1) (d := d) (cc := 4) (by decide) hcfg hrip
    (by xreg; rw [h42]) (by bv_omega) (by bv_omega) ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; exact g3) (by decide) (by omega)) $$ Hc HP HW
  iintro %f3 %⟨hcfg3, hrip3, h43, hR3⟩ HW
  have hm : Jit.jexec (Jit.deoptIf (some 4) >>= fun _ => Jit.emit 0 1 0x89 0 false 11 0) e.i s1 =
      Jit.jexec (Jit.emit 0 1 0x89 0 false 11 0) e.i (Jit.jexec (Jit.deoptIf (some 4)) e.i s1).2 := rfl
  rw [hm]
  have hlen2 := (Jit.jgr_deoptIf (some 4)).h e.i s1
  clear hgpr hcfg hrip hm g3 g13 hR2
  have hrip : f3 .RIP = 0x410e16#64 := by rw [hrip3]; decide
  have hcfg := hcfg3
  clear hrip3 hcfg3
  generalize (Jit.jexec (Jit.deoptIf (some 4)) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  have g3 := hR3.r3
  have g13 := hR3.r13
  -- push $0; mov $1,%edx; xor %r9d; push $0xb; xor %r8d; mov $0x89,%ecx; xor %esi; mov %rbx,%rdi
  ihave ⟨%u0, %u1, R0, R1, HW⟩ := xbi_op2 (by omega) $$ HW
  rw [show c - 16 - 16 = c - 32 by bv_omega, show c - 16 - 8 = c - 24 by bv_omega]
  rw [ptsN_eq_bytes 8 (c - 24) u1, ptsN_eq_bytes 8 (c - 32) u0, show c - 24 = c - 16 - 8 by bv_omega,
    show c - 32 = c - 16 - 8 - 8 by bv_omega]
  xstep Hc with R1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h43])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with R0 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (rw [h43])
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
  iapply (xbi_em (e := e) (Φ := Φ) (E := E) (k := N - 5) (s := s2) (d := d) (va := 11) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x89) (reg := 0) (rm := 11) (mem := false) (disp := 0)
    (c := c - 32) (by decide) hcfg hrip (by xreg; rw [h43]; bv_omega) (by bv_omega) (by bv_omega)
    ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact g3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW R0 R1
  iintro %f4 %⟨hcfg4, hrip4, h44, hR4⟩ HW R0 R1
  have hlen3 := (Jit.jgr_emit 0 1 0x89 0 false 11 0).h e.i s2
  generalize (Jit.jexec (Jit.emit 0 1 0x89 0 false 11 0) e.i s2).2 = s3 at *
  ihave HW := xbi_cl2 (e := e) (N := N - 3 + 1) (c := c - 16) (s := s3) (by omega) (by bv_omega) $$
    [HW] [R0] [R1]
  · rw [show c - 16 - 16 = c - 32 by bv_omega, show N - 3 + 1 - 2 = N - 5 + 1 by omega]; iexact HW
  · rw [show c - 16 - 16 = c - 32 by bv_omega]; iexact R0
  · rw [show c - 16 - 8 = c - 32 + 8#64 by bv_omega]; iexact R1
  ihave HW := xbi_cl2 (e := e) (N := N) (c := c) (s := s3) (by omega) (by bv_omega) $$
    [HW] [Q0] [Q1]
  · rw [show N - 2 = N - 3 + 1 by omega]; iexact HW
  · iexact Q0
  · rw [show c - 8 = c - 16 + 8#64 by bv_omega]; iexact Q1
  rw [show (Jit.jexec Jit.CQO e.i s3).2 = xbqP (xbqP s3 0x48#8) 0x99#8 from rfl]
  iapply (xbq_r1s hcfg4 (by rw [hrip4]; decide) (by rw [h44]) hR4 (by omega) (by omega)) $$
    Hc HP HW
  iintro %f5 %⟨hc5, hr5, h45, hR5, -⟩ HW
  iapply (xbq_r2s hc5 hr5 h45 hR5 (by omega) (by show (s3.buf ++ [_]).length + 160 < _; simp; omega))
    $$ Hc HP HW K

/-- `IDIV ECX; TEST EDX, EDX`. -/
def xbiModB1 : Jit.JM Unit := do
  Jit.emit 0 1 0xf7 7 false 1 0
  Jit.emit 0 1 0x85 2 false 2 0

set_option maxHeartbeats 16000000 in
/-- `MOD` from `0x410e86` (the `emit` arguments of `IDIV` set) to `0x410eb4`. -/
theorem xbi_modB1 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410e86#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR)) (hX : xbqX e f)
    (hl : s.buf.length + 160 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410eb4#64 (Jit.jexec xbiModB1 e.i s).2 -∗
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
  have hm : Jit.jexec xbiModB1 e.i s = Jit.jexec (Jit.emit 0 1 0x85 2 false 2 0) e.i
      (Jit.jexec (Jit.emit 0 1 0xf7 7 false 1 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 1 0xf7 7 false 1 0).h e.i s
  clear hgpr hcfg hrip hm g3 g13 hR x7 x6 x2 x1 x8 x9
  have hrip : f2 .RIP = 0x410e8f#64 := by rw [hrip2]; decide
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
  have hlen2 := (Jit.jgr_emit 0 1 0x85 2 false 2 0).h e.i s1
  clear hgpr hcfg hrip g3 g13 hR2
  have hrip : f3 .RIP = 0x410eb0#64 := by rw [hrip3]; decide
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
  iapply K $$ %f3 %⟨hcfg, by rw [hrip], by xreg; rw [h43]; bv_omega, ⟨by xreg; exact g3, by xreg; exact g13⟩⟩ HW

/-- `TEST T0, T0; deopt_if(S); patch_here(nz)`. -/
def xbiModB2 (nz : Nat) : Jit.JM Unit := do
  Jit.emit 0 1 0x85 11 false 11 0
  Jit.deoptIf (some 8)
  Jit.patchHere nz

/-- `nz ← branch_fwd(NE); ...`. -/
def xbiModB : Jit.JM Unit := do
  let nz ← Jit.branchFwd (some 5)
  xbiModB2 nz

set_option maxHeartbeats 32000000 in
/-- `MOD` from `0x410eb4` to `0x410c1c`: `branch_fwd(NE)`, `TEST`, `deopt_if(S)`, `patch_here`. -/
theorem xbi_modB {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410eb4#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 160 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410c1c#64 (Jit.jexec xbiModB e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have g3 := hR.r3
  have g13 := hR.r13
  generalize hG : f .GPR = G0 at *
  -- mov $5,%esi; mov %rbx,%rdi; call branch_fwd
  xstep Hc
  xstep Hc
  try clear hzf hsf hpf hcf hof
  rw [show N = N - 1 + 1 by omega]
  iapply (xbi_bf (e := e) (Φ := Φ) (E := E) (k := N - 1) (s := s) (d := d) (cc := 5) (by decide) hcfg hrip
    (by xreg; rw [h4]) (by bv_omega) hal ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; exact g3) (by decide) (by omega)) $$ Hc HP HW
  iintro %f3 %⟨hcfg3, hrip3, h43, hR3, hres⟩ HW
  rw [show N - 1 + 1 = N by omega]
  have hm : Jit.jexec xbiModB e.i s =
      Jit.jexec (xbiModB2 (Jit.jexec (Jit.branchFwd (some 5)) e.i s).1) e.i
        (Jit.jexec (Jit.branchFwd (some 5)) e.i s).2 := rfl
  rw [hm]
  have hlen2 := (Jit.jgr_branchFwd (some 5)).h e.i s
  have hb := xbi_bflen 5 e.i s
  clear hgpr hcfg hrip hm g3 g13 hR
  have hrip : f3 .RIP = 0x410ec1#64 := by rw [hrip3]; decide
  have hcfg := hcfg3
  clear hrip3 hcfg3
  generalize (Jit.jexec (Jit.branchFwd (some 5)) e.i s).1 = nz at *
  generalize (Jit.jexec (Jit.branchFwd (some 5)) e.i s).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  have g3 := hR3.r3
  have g13 := hR3.r13
  -- push $0; mov $0x85,%ecx; xor %r9d; push $0xb; mov $0xb,%r8d; mov $1,%edx; xor %esi;
  -- mov %rbx,%rdi; mov %eax,%ebp
  ihave ⟨%u0, %u1, R0, R1, HW⟩ := xbi_op2 (by omega) $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) u1, ptsN_eq_bytes 8 (c - 16) u0, show c - 16 = c - 8 - 8 by bv_omega]
  xstep Hc with R1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h43])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with R0 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (rw [h43])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e0 : gpr32 f3 0 = BitVec.ofNat 32 nz := by simp only [gpr32]; xreg; exact hres
  xstep Hc
  rw [e0] at hgpr
  try clear hzf hsf hpf hcf hof
  have h5 : (f3 .GPR)[5]! = BitVec.ofNat 64 nz := by xreg; exact xbi_ebp nz (by omega)
  ihave R0 := ptsN_of_bytes $$ R0
  ihave R1 := ptsN_of_bytes $$ R1
  rw [show N - 2 = N - 3 + 1 by omega, show c - 8 - 8 = c - 16 by bv_omega,
    show c - 8 = c - 16 + 8#64 by bv_omega]
  iapply (xbi_em5 (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s2) (d := d) (va := 11) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x85) (reg := 11) (rm := 11) (mem := false) (disp := 0)
    (c := c - 16) (by decide) hcfg hrip (by xreg; rw [h43]; bv_omega) (by bv_omega) (by bv_omega)
    ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact g3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW R0 R1
  iintro %f4 %⟨hcfg4, hrip4, h44, hR4, h54⟩ HW R0 R1
  have hm : Jit.jexec (xbiModB2 nz) e.i s2 = Jit.jexec (Jit.deoptIf (some 8) >>= fun _ =>
      Jit.patchHere nz) e.i (Jit.jexec (Jit.emit 0 1 0x85 11 false 11 0) e.i s2).2 := rfl
  rw [hm]
  have hlen3 := (Jit.jgr_emit 0 1 0x85 11 false 11 0).h e.i s2
  have hge3 := xbi_emge 0 1 0x85 11 false 11 0 e.i s2
  rw [h5] at h54
  clear hgpr hcfg hrip hm g3 g13 hR3 h5
  have hrip : f4 .RIP = 0x410ee4#64 := by rw [hrip4]; decide
  have hcfg := hcfg4
  clear hrip4 hcfg4
  generalize (Jit.jexec (Jit.emit 0 1 0x85 11 false 11 0) e.i s2).2 = s3 at *
  generalize hG4 : f4 .GPR = G4 at *
  have g3 := hR4.r3
  have g13 := hR4.r13
  -- mov %rbx,%rdi; mov $8,%esi; call deopt_if
  xstep Hc
  xstep Hc
  try clear hzf hsf hpf hcf hof
  iapply (xbi_dp5 (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s3) (d := d) (cc := 8) (by decide) hcfg hrip
    (by xreg; rw [h44]) (by bv_omega) (by bv_omega) ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; exact g3) (by decide) (by omega)) $$ Hc HP HW
  iintro %f6 %⟨hcfg6, hrip6, h46, hR6, h56⟩ HW
  have hm : Jit.jexec (Jit.deoptIf (some 8) >>= fun _ => Jit.patchHere nz) e.i s3 =
      Jit.jexec (Jit.patchHere nz) e.i (Jit.jexec (Jit.deoptIf (some 8)) e.i s3).2 := rfl
  rw [hm]
  have hge5 := xbi_dpge (some 8) e.i s3
  have h5' : (f6 .GPR)[5]! = BitVec.ofNat 64 nz := by rw [h56]; xreg; exact h54
  iapply (xbi_psR (e := e) (Φ := Φ) (E := E) (N := N) (d := d) (nz := nz)
    (s := (Jit.jexec (Jit.deoptIf (some 8)) e.i s3).2) (by omega) hcfg6
    (by rw [hrip6]; decide) h46 (by bv_omega) hR6 h5' (by omega)) $$ Hc [HW] R0 [R1]
  · rw [show N - 3 + 1 = N - 2 by omega]; iexact HW
  · rw [show c - 8 = c - 16 + 8#64 by bv_omega]; iexact R1
  iintro %f7 %⟨hc7, hr7, h47, hR7⟩ HW
  have g3 := hR7.r3
  have g13 := hR7.r13
  clear hR7
  try clear hR6
  try clear hcfg6
  try clear hrip6
  try clear h46
  try clear h56
  try clear h5'
  try clear hcfg
  try clear hrip
  generalize hG7 : f7 .GPR = G7 at *
  have hcfg := hc7
  have hrip := hr7
  clear hc7 hr7
  -- jmp 0x410c1c
  xstep Hc
  iapply K $$ %f7 %⟨hcfg, by rw [hrip], by rw [hgpr]; exact h47,
    ⟨by rw [hgpr]; exact g3, by rw [hgpr]; exact g13⟩⟩ HW

set_option maxHeartbeats 4000000 in
theorem xbi_gia_mod : Jit.genIntArith Jit.Op.MOD =
    (xbiModA >>= fun _ => Jit.CQO >>= fun _ => xbiModB1 >>= fun _ => xbiModB >>= fun _ =>
      Jit.emit 0 1 0x89 2 false 0 0) := by
  rfl

set_option maxHeartbeats 16000000 in
/-- `MOD` from `0x410de8`. -/
theorem xbi_mod {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410de8#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410a08#64 (Jit.jexec (Jit.genIntArith Jit.Op.MOD) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  rw [xbi_gia_mod, show Jit.jexec (xbiModA >>= fun _ => Jit.CQO >>= fun _ => xbiModB1 >>= fun _ =>
      xbiModB >>= fun _ => Jit.emit 0 1 0x89 2 false 0 0) e.i s =
      Jit.jexec (Jit.emit 0 1 0x89 2 false 0 0) e.i (Jit.jexec xbiModB e.i (Jit.jexec xbiModB1 e.i
        (Jit.jexec Jit.CQO e.i (Jit.jexec xbiModA e.i s).2).2).2).2 from rfl]
  have hA := (show Jit.JGr 26 xbiModA by unfold xbiModA; jgr).h e.i s
  iapply (xbi_modA hN hcfg hrip h4 hal hs8 hR (by omega)) $$ Hc HP HW
  dsimp only [xbqK]
  iintro %f2 %⟨hc2, hr2, h42, hR2, hX2⟩ HW
  generalize (Jit.jexec xbiModA e.i s).2 = s1 at *
  have hQ : (Jit.jexec Jit.CQO e.i s1).2.buf.length = s1.buf.length + 2 := by
    show (s1.buf ++ [0x48#8] ++ [0x99#8]).length = _; simp
  generalize (Jit.jexec Jit.CQO e.i s1).2 = s2 at *
  have hB1 := (show Jit.JGr 20 xbiModB1 by unfold xbiModB1; jgr).h e.i s2
  iapply (xbi_modB1 hN hc2 hr2 h42 hal hs8 hR2 hX2 (by omega)) $$ Hc HP HW
  dsimp only [xbiK]
  iintro %f3 %⟨hc3, hr3, h43, hR3⟩ HW
  generalize (Jit.jexec xbiModB1 e.i s2).2 = s3 at *
  have hB2 : ∀ nz, Jit.JGr 16 (xbiModB2 nz) := fun nz => by unfold xbiModB2; jgr
  have hB := (show Jit.JGr 22 xbiModB from Jit.jgr_bind_le (Jit.jgr_branchFwd _) hB2 (by omega)).h e.i s3
  iapply (xbi_modB hN hc3 hr3 h43 hal hs8 hR3 (by omega)) $$ Hc HP HW
  dsimp only [xbiK]
  iintro %f4 %⟨hc4, hr4, h44, hR4⟩ HW
  iapply (xbi_mrd hN hc4 hr4 h44 hal hs8 hR4 (by omega)) $$ Hc HP HW K

end SafeJIT.X86.Sep
