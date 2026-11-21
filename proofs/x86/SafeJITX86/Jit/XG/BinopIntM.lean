import SafeJITX86.Jit.XG.BinopIntH

/-! `gen_binop_int`: `MUL` (`0x410880`), and the final `MOV RAX, RDX` at `0x41096c` (shared with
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

/-- `MOV RDX, RAX; IMUL RDX, RCX; deopt_if(O)`. -/
def xbiMulA : Jit.JM Unit := do
  Jit.emit 0 1 0x89 0 false 2 0
  Jit.emit 0 0 0x0faf 2 false 1 0
  Jit.deoptIf (some 0)

set_option maxHeartbeats 16000000 in
/-- `MUL` from `0x410880` to `0x4108ca`: `MOV RDX, RAX`, `IMUL`, `deopt_if(j, CC_O)`. -/
theorem xbi_mulA {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410880#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ codeAt 0x410650#64 xbiCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x4108ca#64 (Jit.jexec xbiMulA e.i s).2 -∗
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
  have hrip : f2 .RIP = 0x41089e#64 := by rw [hrip2]; decide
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
  have hrip : f3 .RIP = 0x4108bc#64 := by rw [hrip3]; decide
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

end SafeJIT.X86.Sep
