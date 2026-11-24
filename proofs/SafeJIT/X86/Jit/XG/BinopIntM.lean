import SafeJIT.X86.Jit.XG.BinopIntPS

/-! `gen_binop_int`: `MUL` (`0x410b30`), and the final `MOV RAX, RDX` at `0x410c1c` (shared with
`MOD`). -/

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
  [SafeJIT.Holds branch_fwd_spec.Stmt]

/-- `MOV RDX, RAX; IMUL RDX, RCX; deopt_if(O)`. -/
def xbiMulA : Jit.JM Unit := do
  Jit.emit 0 1 0x89 0 false 2 0
  Jit.emit 0 0 0x0faf 2 false 1 0
  Jit.deoptIf (some 0)

set_option maxHeartbeats 16000000 in
/-- `MUL` from `0x410b30` to `0x410b7a`: `MOV RDX, RAX`, `IMUL`, `deopt_if(j, CC_O)`. -/
theorem xbi_mulA {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410b30#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410b7a#64 (Jit.jexec xbiMulA e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  ihave ⟨%v0, %v1, Q0, Q1, HW⟩ := xbi_op2 (by omega) $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) v1, ptsN_eq_bytes 8 (c - 16) v0, show c - 16 = c - 8 - 8 by bv_omega]
  -- push $0; xor %r9d; xor %r8d; mov $0x89,%ecx; push $2; mov $1,%edx; xor %esi; mov %rbx,%rdi
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Q0 writes (bytesOf 8 (2 : BitVec 64))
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
  iapply (xbi_em (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s) (d := d) (va := 2) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x89) (reg := 0) (rm := 2) (mem := false) (disp := 0)
    (c := c - 16) (by decide) hcfg hrip (by xreg; rw [h4]; bv_omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; repeat' apply xbiR_set
        all_goals first | decide | exact hR)
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact g3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hR2⟩ HW Q0 Q1
  have hm : Jit.jexec xbiMulA e.i s = Jit.jexec (Jit.emit 0 0 0x0faf 2 false 1 0 >>= fun _ =>
      Jit.deoptIf (some 0)) e.i (Jit.jexec (Jit.emit 0 1 0x89 0 false 2 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 1 0x89 0 false 2 0).h e.i s
  clear hgpr hcfg hrip hm g3 hR
  have hrip : f2 .RIP = 0x410b4e#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize (Jit.jexec (Jit.emit 0 1 0x89 0 false 2 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  have g3 := hR2.r3
  -- push $0; xor %r9d; mov $2,%r8d; push $1; mov $0xfaf,%ecx; xor %edx; xor %esi; mov %rbx,%rdi
  ihave ⟨%u0, %u1, R0, R1, HW⟩ := xbi_op2 (by omega) $$ HW
  rw [show c - 16 - 16 = c - 32 by bv_omega, show c - 16 - 8 = c - 24 by bv_omega]
  rw [ptsN_eq_bytes 8 (c - 24) u1, ptsN_eq_bytes 8 (c - 32) u0, show c - 24 = c - 16 - 8 by bv_omega,
    show c - 32 = c - 16 - 8 - 8 by bv_omega]
  xstep Hc with R1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with R0 writes (bytesOf 8 (1 : BitVec 64))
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
  iapply (xbi_em (e := e) (Φ := Φ) (E := E) (k := N - 5) (s := s1) (d := d) (va := 1) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0x0faf) (reg := 2) (rm := 1) (mem := false) (disp := 0)
    (c := c - 32) (by decide) hcfg hrip (by xreg; rw [h42]; bv_omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; repeat' apply xbiR_set
        all_goals first | decide | exact hR2)
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact g3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW R0 R1
  iintro %f3 %⟨hcfg3, hrip3, h43, hR3⟩ HW R0 R1
  have hm : Jit.jexec (Jit.emit 0 0 0x0faf 2 false 1 0 >>= fun _ => Jit.deoptIf (some 0)) e.i s1 =
      Jit.jexec (Jit.deoptIf (some 0)) e.i (Jit.jexec (Jit.emit 0 0 0x0faf 2 false 1 0) e.i s1).2 := rfl
  rw [hm]
  have hlen2 := (Jit.jgr_emit 0 0 0x0faf 2 false 1 0).h e.i s1
  clear hgpr hcfg hrip hm g3 hR2
  have hrip : f3 .RIP = 0x410b6c#64 := by rw [hrip3]; decide
  have hcfg := hcfg3
  clear hrip3 hcfg3
  generalize (Jit.jexec (Jit.emit 0 0 0x0faf 2 false 1 0) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  have g3 := hR3.r3
  -- add $0x20,%rsp
  xstep Hc
  clear hzf hsf hpf hcf hof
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
  -- xor %esi,%esi; mov %rbx,%rdi; call deopt_if
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  rw [show N = N - 1 + 1 by omega]
  iapply (xbi_dp (e := e) (Φ := Φ) (E := E) (k := N - 1) (s := s2) (d := d) (cc := 0) (by decide) hcfg hrip
    (by xreg; rw [h43]; bv_omega) (by bv_omega) hal
    (by rw [hgpr]; repeat' apply xbiR_set
        all_goals first | decide | exact hR3)
    (by omega) (by xreg; rfl) (by xreg; exact g3) (by decide) (by omega)) $$ Hc HP HW
  iintro %f4 %⟨hc4, hr4, h44, hR4⟩ HW
  rw [show N - 1 + 1 = N by omega]
  iapply K $$ %f4 %⟨hc4, by rw [hr4]; decide, h44, hR4⟩ HW


theorem xbi_emge (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) (i : Jit.JIn) (s : Jit.JS) :
    s.buf.length ≤ (Jit.jexec (Jit.emit pfx w opc reg mem rm disp) i s).2.buf.length := by
  rw [Jit.jexec_emit]; simp

theorem xbi_dpge (cc : Option Nat) (i : Jit.JIn) (s : Jit.JS) :
    s.buf.length ≤ (Jit.jexec (Jit.deoptIf cc) i s).2.buf.length := by
  unfold Jit.deoptIf Jit.fail
  rw [Jit.jexec_bind]
  simp only [Jit.jexec_get]
  split
  · exact Nat.le_refl _
  · rw [Jit.jexec_bind, Jit.jexec_branchFwdB]
    show _ ≤ (s.buf ++ Jit.branchFwdB cc).length
    simp

theorem xbi_bflen (cc : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.branchFwd (some cc)) i s).2.buf.length = (Jit.jexec (Jit.branchFwd (some cc)) i s).1 + 4 := by
  rw [Jit.jexec_branchFwdB]
  have : (Jit.branchFwdB (some cc)).length = 6 := by simp [Jit.branchFwdB, Jit.le32]
  simp only [List.length_append, this]; omega

theorem xbi_ebp (nz : Nat) (hn : nz < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 nz) = BitVec.ofNat 64 nz := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- `MOV T0, RAX; OR T0, RCX; deopt_if(S); patch_here(nz)`. -/
def xbiMulB2 (nz : Nat) : Jit.JM Unit := do
  Jit.emit 0 1 0x89 0 false 11 0
  Jit.emit 0 0 9 1 false 11 0
  Jit.deoptIf (some 8)
  Jit.patchHere nz

/-- `TEST EDX, EDX; nz ← branch_fwd(NE); ...`. -/
def xbiMulB : Jit.JM Unit := do
  Jit.emit 0 0 0x85 2 false 2 0
  let nz ← Jit.branchFwd (some 5)
  xbiMulB2 nz


set_option maxHeartbeats 32000000 in
/-- `MUL` from `0x410b7a` to `0x410c1c`: `TEST`, `branch_fwd(NE)`, `MOV T0, RAX`, `OR T0, RCX`,
`deopt_if(S)` and `patch_here`. -/
theorem xbi_mulB {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410b7a#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 200 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410c1c#64 (Jit.jexec xbiMulB e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have g3 := hR.r3
  have g13 := hR.r13
  generalize hG : f .GPR = G0 at *
  ihave ⟨%v0, %v1, Q0, Q1, HW⟩ := xbi_op2 (by omega) $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) v1, ptsN_eq_bytes 8 (c - 16) v0, show c - 16 = c - 8 - 8 by bv_omega]
  -- push $0; xor %r9d; mov $2,%r8d; push $2; mov $0x85,%ecx; xor %edx; xor %esi; mov %rbx,%rdi
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with Q0 writes (bytesOf 8 (2 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show N - 2 = N - 3 + 1 by omega, show c - 8 - 8 = c - 16 by bv_omega,
    show c - 8 = c - 16 + 8#64 by bv_omega]
  iapply (xbi_em (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s) (d := d) (va := 2) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0x85) (reg := 2) (rm := 2) (mem := false) (disp := 0)
    (c := c - 16) (by decide) hcfg hrip (by xreg; rw [h4]; bv_omega) (by bv_omega) (by bv_omega)
    ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact g3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hR2⟩ HW Q0 Q1
  have hm : Jit.jexec xbiMulB e.i s = Jit.jexec (Jit.branchFwd (some 5) >>= fun nz => xbiMulB2 nz) e.i
      (Jit.jexec (Jit.emit 0 0 0x85 2 false 2 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 0 0x85 2 false 2 0).h e.i s
  clear hgpr hcfg hrip hm g3 g13 hR
  have hrip : f2 .RIP = 0x410b98#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize (Jit.jexec (Jit.emit 0 0 0x85 2 false 2 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  have g3 := hR2.r3
  have g13 := hR2.r13
  -- mov $5,%esi; mov %rbx,%rdi; call branch_fwd
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  iapply (xbi_bf (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s1) (d := d) (cc := 5) (by decide) hcfg hrip
    (by xreg; rw [h42]) (by bv_omega) (by bv_omega) ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; exact g3) (by decide) (by omega)) $$ Hc HP HW
  iintro %f3 %⟨hcfg3, hrip3, h43, hR3, hres⟩ HW
  have hm : Jit.jexec (Jit.branchFwd (some 5) >>= fun nz => xbiMulB2 nz) e.i s1 =
      Jit.jexec (xbiMulB2 (Jit.jexec (Jit.branchFwd (some 5)) e.i s1).1) e.i
        (Jit.jexec (Jit.branchFwd (some 5)) e.i s1).2 := rfl
  rw [hm]
  have hlen2 := (Jit.jgr_branchFwd (some 5)).h e.i s1
  have hb := xbi_bflen 5 e.i s1
  clear hgpr hcfg hrip hm g3 g13 hR2
  have hrip : f3 .RIP = 0x410ba5#64 := by rw [hrip3]; decide
  have hcfg := hcfg3
  clear hrip3 hcfg3
  generalize (Jit.jexec (Jit.branchFwd (some 5)) e.i s1).1 = nz at *
  generalize (Jit.jexec (Jit.branchFwd (some 5)) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  have g3 := hR3.r3
  have g13 := hR3.r13
  -- push $0; xor %r9d; xor %r8d; push $0xb; mov $0x89,%ecx; mov $1,%edx; xor %esi; mov %rbx,%rdi;
  -- mov %eax,%ebp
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
  have e0 : gpr32 f3 0 = BitVec.ofNat 32 nz := by simp only [gpr32]; xreg; exact hres
  xstep Hc
  rw [e0] at hgpr
  clear hzf hsf hpf hcf hof
  have h5 : (f3 .GPR)[5]! = BitVec.ofNat 64 nz := by xreg; exact xbi_ebp nz (by omega)
  ihave R0 := ptsN_of_bytes $$ R0
  ihave R1 := ptsN_of_bytes $$ R1
  rw [show N - 3 + 1 - 2 = N - 5 + 1 by omega, show c - 16 - 8 - 8 = c - 32 by bv_omega,
    show c - 16 - 8 = c - 32 + 8#64 by bv_omega]
  iapply (xbi_em5 (e := e) (Φ := Φ) (E := E) (k := N - 5) (s := s2) (d := d) (va := 11) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x89) (reg := 0) (rm := 11) (mem := false) (disp := 0)
    (c := c - 32) (by decide) hcfg hrip (by xreg; rw [h43]; bv_omega) (by bv_omega) (by bv_omega)
    ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact g3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW R0 R1
  iintro %f4 %⟨hcfg4, hrip4, h44, hR4, h54⟩ HW R0 R1
  have hm : Jit.jexec (xbiMulB2 nz) e.i s2 = Jit.jexec (Jit.emit 0 0 9 1 false 11 0 >>= fun _ =>
      Jit.deoptIf (some 8) >>= fun _ => Jit.patchHere nz) e.i
        (Jit.jexec (Jit.emit 0 1 0x89 0 false 11 0) e.i s2).2 := rfl
  rw [hm]
  have hlen3 := (Jit.jgr_emit 0 1 0x89 0 false 11 0).h e.i s2
  have hge3 := xbi_emge 0 1 0x89 0 false 11 0 e.i s2
  rw [h5] at h54
  clear hgpr hcfg hrip hm g3 g13 hR3 h5
  have hrip : f4 .RIP = 0x410bc5#64 := by rw [hrip4]; decide
  have hcfg := hcfg4
  clear hrip4 hcfg4
  generalize (Jit.jexec (Jit.emit 0 1 0x89 0 false 11 0) e.i s2).2 = s3 at *
  generalize hG4 : f4 .GPR = G4 at *
  have g3 := hR4.r3
  have g13 := hR4.r13
  -- add $0x20,%rsp
  xstep Hc
  clear hzf hsf hpf hcf hof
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
  -- mov $9,%ecx; xor %edx; push $0; xor %r9d; mov $1,%r8d; xor %esi; push $0xb; mov %rbx,%rdi
  have h4c : (f4 .GPR)[4]! = c := by xreg; rw [h44]; bv_omega
  have g3' : (f4 .GPR)[3]! = e.j := by xreg; exact g3
  have g13' : (f4 .GPR)[13]!.setWidth 32 = BitVec.ofInt 32 (d - 2) := by xreg; exact g13
  have h5' : (f4 .GPR)[5]! = BitVec.ofNat 64 nz := by xreg; exact h54
  clear hgpr g3 g13 h44 hR4 h54
  generalize hG4' : f4 .GPR = G4' at *
  have hR4 : XbiR e d G4' := ⟨g3', g13'⟩
  ihave ⟨%w0, %w1, Q0, Q1, HW⟩ := xbi_op2 (by omega) $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) w1, ptsN_eq_bytes 8 (c - 16) w0, show c - 16 = c - 8 - 8 by bv_omega]
  xstep Hc
  xstep Hc
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h4c] | (xreg; rw [h4c]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Q0 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (first | rw [h4c] | (xreg; rw [h4c]))
  all_goals try mside
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show N - 2 = N - 3 + 1 by omega, show c - 8 - 8 = c - 16 by bv_omega,
    show c - 8 = c - 16 + 8#64 by bv_omega]
  iapply (xbi_em5 (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s3) (d := d) (va := 11) (vd := 0)
    (pfx := 0) (w := 0) (opc := 9) (reg := 1) (rm := 11) (mem := false) (disp := 0)
    (c := c - 16) (by decide) hcfg hrip (by xreg; rw [h4c]; bv_omega) (by bv_omega) (by bv_omega)
    ⟨by xreg; exact g3', by xreg; exact g13'⟩
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact g3')
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f5 %⟨hcfg5, hrip5, h45, hR5, h55⟩ HW Q0 Q1
  have hm : Jit.jexec (Jit.emit 0 0 9 1 false 11 0 >>= fun _ =>
      Jit.deoptIf (some 8) >>= fun _ => Jit.patchHere nz) e.i s3 =
      Jit.jexec (Jit.deoptIf (some 8) >>= fun _ => Jit.patchHere nz) e.i
        (Jit.jexec (Jit.emit 0 0 9 1 false 11 0) e.i s3).2 := rfl
  rw [hm]
  have hlen4 := (Jit.jgr_emit 0 0 9 1 false 11 0).h e.i s3
  have hge4 := xbi_emge 0 0 9 1 false 11 0 e.i s3
  have h5 : (f5 .GPR)[5]! = BitVec.ofNat 64 nz := by
    rw [h55]; xreg; exact h5'
  clear hgpr hcfg hrip hm g3' g13' hR4 h55 h5'
  have hrip : f5 .RIP = 0x410be7#64 := by rw [hrip5]; decide
  have hcfg := hcfg5
  clear hrip5 hcfg5
  generalize (Jit.jexec (Jit.emit 0 0 9 1 false 11 0) e.i s3).2 = s4 at *
  generalize hG5 : f5 .GPR = G5 at *
  have g3 := hR5.r3
  have g13 := hR5.r13
  -- mov %rbx,%rdi; mov $8,%esi; call deopt_if
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  iapply (xbi_dp5 (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s4) (d := d) (cc := 8) (by decide) hcfg hrip
    (by xreg; rw [h45]) (by bv_omega) (by bv_omega) ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; exact g3) (by decide) (by omega)) $$ Hc HP HW
  iintro %f6 %⟨hcfg6, hrip6, h46, hR6, h56⟩ HW
  have hm : Jit.jexec (Jit.deoptIf (some 8) >>= fun _ => Jit.patchHere nz) e.i s4 =
      Jit.jexec (Jit.patchHere nz) e.i (Jit.jexec (Jit.deoptIf (some 8)) e.i s4).2 := rfl
  rw [hm]
  have hge5 := xbi_dpge (some 8) e.i s4
  have h5' : (f6 .GPR)[5]! = BitVec.ofNat 64 nz := by rw [h56]; xreg; exact h5
  iapply (xbi_psM (e := e) (Φ := Φ) (E := E) (N := N) (d := d) (nz := nz)
    (s := (Jit.jexec (Jit.deoptIf (some 8)) e.i s4).2) (by omega) hcfg6
    (by rw [hrip6]; decide) h46 (by bv_omega) hR6 h5' (by omega)) $$ Hc [HW] Q0 [Q1]
  · rw [show N - 3 + 1 = N - 2 by omega]; iexact HW
  · rw [show c - 8 = c - 16 + 8#64 by bv_omega]; iexact Q1
  iexact K


set_option maxHeartbeats 16000000 in
/-- From `0x410c1c` (`MUL`, `MOD`): `MOV RAX, RDX`, then to `0x410a08`. -/
theorem xbi_mrd {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410c1c#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410a08#64 (Jit.jexec (Jit.emit 0 1 0x89 2 false 0 0) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have g3 := hR.r3
  have g13 := hR.r13
  generalize hG : f .GPR = G0 at *
  ihave ⟨%v0, %v1, Q0, Q1, HW⟩ := xbi_op2 (by omega) $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) v1, ptsN_eq_bytes 8 (c - 16) v0, show c - 16 = c - 8 - 8 by bv_omega]
  -- push $0; xor %r9d; mov $2,%r8d; mov $0x89,%ecx; push $0; mov $1,%edx; xor %esi; mov %rbx,%rdi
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
  iapply (xbi_em (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s) (d := d) (va := 0) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x89) (reg := 2) (rm := 0) (mem := false) (disp := 0)
    (c := c - 16) (by decide) hcfg hrip (by xreg; rw [h4]; bv_omega) (by bv_omega) (by bv_omega)
    ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact g3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hR2⟩ HW Q0 Q1
  clear hgpr hcfg hrip g3 g13 hR
  have hrip : f2 .RIP = 0x410c3d#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize (Jit.jexec (Jit.emit 0 1 0x89 2 false 0 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  have g3 := hR2.r3
  have g13 := hR2.r13
  -- pop %r10; pop %r11; jmp 0x410a08
  rw [ptsN_eq_bytes 8 (c - 16) 0]
  xstep Hc with Q0 (v := (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (c - 16 + 8#64) 0]
  xstep Hc with Q1 (v := (0 : BitVec 64))
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try mside
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  ihave HW := xbi_cl2 (e := e) (N := N) (c := c) (s := s1) (by omega) (by bv_omega) $$
    [HW] [Q0] [Q1]
  · rw [show N - 2 = N - 3 + 1 by omega]; iexact HW
  · iexact Q0
  · rw [show c - 8 = c - 16 + 8#64 by bv_omega]; iexact Q1
  iapply K $$ %f2 %⟨hcfg, by rw [hrip], by xreg; rw [h42]; bv_omega,
    ⟨by xreg; exact g3, by xreg; exact g13⟩⟩ HW

theorem xbi_gia_mul : Jit.genIntArith Jit.Op.MUL =
    (xbiMulA >>= fun _ => xbiMulB >>= fun _ => Jit.emit 0 1 0x89 2 false 0 0) := rfl

set_option maxHeartbeats 16000000 in
/-- `MUL` from `0x410b30`. -/
theorem xbi_mul {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410b30#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410a08#64 (Jit.jexec (Jit.genIntArith Jit.Op.MUL) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  rw [xbi_gia_mul, show Jit.jexec (xbiMulA >>= fun _ => xbiMulB >>= fun _ => Jit.emit 0 1 0x89 2 false 0 0) e.i s =
    Jit.jexec (Jit.emit 0 1 0x89 2 false 0 0) e.i (Jit.jexec xbiMulB e.i (Jit.jexec xbiMulA e.i s).2).2 from rfl]
  have hA := (show Jit.JGr 26 xbiMulA by unfold xbiMulA; jgr).h e.i s
  iapply (xbi_mulA hN hcfg hrip h4 hal hs8 hR hl) $$ Hc HP HW
  dsimp only [xbiK]
  iintro %f2 %⟨hc2, hr2, h42, hR2⟩ HW
  have hB2 : ∀ nz, Jit.JGr 26 (xbiMulB2 nz) := fun nz => by unfold xbiMulB2; jgr
  have hB := (show Jit.JGr 42 xbiMulB from Jit.jgr_bind_le (Jit.jgr_emit ..)
    (fun _ => Jit.jgr_bind_le (Jit.jgr_branchFwd _) hB2 (Nat.le_refl _)) (by omega)).h e.i
    (Jit.jexec xbiMulA e.i s).2
  iapply (xbi_mulB hN hc2 hr2 h42 hal hs8 hR2 (by omega)) $$ Hc HP HW
  dsimp only [xbiK]
  iintro %f3 %⟨hc3, hr3, h43, hR3⟩ HW
  iapply (xbi_mrd hN hc3 hr3 h43 hal hs8 hR3 (by omega)) $$ Hc HP HW K

end SafeJIT.X86.Sep
