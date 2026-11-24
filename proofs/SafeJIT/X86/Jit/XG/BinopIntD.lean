import SafeJIT.X86.Jit.XG.BinopIntM
import SafeJIT.X86.Jit.XG.BinopIntCqo

/-! `gen_binop_int`: `DIV` (`0x410c50`). -/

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

/-- `TEST ECX, ECX; deopt_if(E); TEST EAX, EAX`. -/
def xbiDivA : Jit.JM Unit := do
  Jit.emit 0 1 0x85 1 false 1 0
  Jit.deoptIf (some 4)
  Jit.emit 0 1 0x85 0 false 0 0

set_option maxHeartbeats 16000000 in
/-- `DIV` from `0x410c50` to `0x410ca0`. -/
theorem xbi_divA {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410c50#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 160 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410ca0#64 (Jit.jexec xbiDivA e.i s).2 -∗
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
  have hm : Jit.jexec xbiDivA e.i s = Jit.jexec (Jit.deoptIf (some 4) >>= fun _ =>
      Jit.emit 0 1 0x85 0 false 0 0) e.i (Jit.jexec (Jit.emit 0 1 0x85 1 false 1 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 1 0x85 1 false 1 0).h e.i s
  clear hgpr hcfg hrip hm g3 g13 hR
  have hrip : f2 .RIP = 0x410c71#64 := by rw [hrip2]; decide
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
  have hm : Jit.jexec (Jit.deoptIf (some 4) >>= fun _ => Jit.emit 0 1 0x85 0 false 0 0) e.i s1 =
      Jit.jexec (Jit.emit 0 1 0x85 0 false 0 0) e.i (Jit.jexec (Jit.deoptIf (some 4)) e.i s1).2 := rfl
  rw [hm]
  have hlen2 := (Jit.jgr_deoptIf (some 4)).h e.i s1
  clear hgpr hcfg hrip hm g3 g13 hR2
  have hrip : f3 .RIP = 0x410c7e#64 := by rw [hrip3]; decide
  have hcfg := hcfg3
  clear hrip3 hcfg3
  generalize (Jit.jexec (Jit.deoptIf (some 4)) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  have g3 := hR3.r3
  have g13 := hR3.r13
  -- push $0; xor %r9d; xor %r8d; push $0; mov $0x85,%ecx; mov $1,%edx; xor %esi; mov %rbx,%rdi
  ihave ⟨%u0, %u1, R0, R1, HW⟩ := xbi_op2 (by omega) $$ HW
  rw [show c - 16 - 16 = c - 32 by bv_omega, show c - 16 - 8 = c - 24 by bv_omega]
  rw [ptsN_eq_bytes 8 (c - 24) u1, ptsN_eq_bytes 8 (c - 32) u0, show c - 24 = c - 16 - 8 by bv_omega,
    show c - 32 = c - 16 - 8 - 8 by bv_omega]
  xstep Hc with R1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h43])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with R0 writes (bytesOf 8 (0 : BitVec 64))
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
  iapply (xbi_em (e := e) (Φ := Φ) (E := E) (k := N - 5) (s := s2) (d := d) (va := 0) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x85) (reg := 0) (rm := 0) (mem := false) (disp := 0)
    (c := c - 32) (by decide) hcfg hrip (by xreg; rw [h43]; bv_omega) (by bv_omega) (by bv_omega)
    ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact g3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW R0 R1
  iintro %f4 %⟨hcfg4, hrip4, h44, hR4⟩ HW R0 R1
  clear hgpr hcfg hrip g3 g13 hR3
  have hrip : f4 .RIP = 0x410c9c#64 := by rw [hrip4]; decide
  have hcfg := hcfg4
  clear hrip4 hcfg4
  generalize hG4 : f4 .GPR = G4 at *
  have g3 := hR4.r3
  have g13 := hR4.r13
  -- add $0x20,%rsp
  xstep Hc
  try clear hzf hsf hpf hcf hof
  ihave HW := xbi_cl2 (e := e) (N := N - 3 + 1) (c := c - 16)
    (s := (Jit.jexec (Jit.emit 0 1 0x85 0 false 0 0) e.i s2).2) (by omega) (by bv_omega) $$
    [HW] [R0] [R1]
  · rw [show c - 16 - 16 = c - 32 by bv_omega, show N - 3 + 1 - 2 = N - 5 + 1 by omega]; iexact HW
  · rw [show c - 16 - 16 = c - 32 by bv_omega]; iexact R0
  · rw [show c - 16 - 8 = c - 32 + 8#64 by bv_omega]; iexact R1
  ihave HW := xbi_cl2 (e := e) (N := N) (c := c)
    (s := (Jit.jexec (Jit.emit 0 1 0x85 0 false 0 0) e.i s2).2) (by omega) (by bv_omega) $$
    [HW] [Q0] [Q1]
  · rw [show N - 2 = N - 3 + 1 by omega]; iexact HW
  · iexact Q0
  · rw [show c - 8 = c - 16 + 8#64 by bv_omega]; iexact Q1
  iapply K $$ %f4 %⟨hcfg, by rw [hrip], by xreg; rw [h44]; bv_omega, ⟨by xreg; exact g3, by xreg; exact g13⟩⟩ HW

/-- `TEST ECX, ECX; deopt_if(S); patch_here(nz)`. -/
def xbiDivB2 (nz : Nat) : Jit.JM Unit := do
  Jit.emit 0 1 0x85 1 false 1 0
  Jit.deoptIf (some 8)
  Jit.patchHere nz

/-- `nz ← branch_fwd(NE); ...`. -/
def xbiDivB : Jit.JM Unit := do
  let nz ← Jit.branchFwd (some 5)
  xbiDivB2 nz

set_option maxHeartbeats 32000000 in
/-- `DIV` from `0x410ca0` to `0x410d06`: `branch_fwd(NE)`, `TEST`, `deopt_if(S)`, `patch_here`. -/
theorem xbi_divB {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int}
    (hN : 33 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410ca0#64) (h4 : (f .GPR)[4]! = c)
    (hal : c.toNat % 16 = 0) (hs8 : 8 * N ≤ c.toNat) (hR : XbiR e d (f .GPR))
    (hl : s.buf.length + 160 < 2 ^ 29) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e N c s -∗
      xbiK E Φ e N c d 0x410d06#64 (Jit.jexec xbiDivB e.i s).2 -∗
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
  have hm : Jit.jexec xbiDivB e.i s =
      Jit.jexec (xbiDivB2 (Jit.jexec (Jit.branchFwd (some 5)) e.i s).1) e.i
        (Jit.jexec (Jit.branchFwd (some 5)) e.i s).2 := rfl
  rw [hm]
  have hlen2 := (Jit.jgr_branchFwd (some 5)).h e.i s
  have hb := xbi_bflen 5 e.i s
  clear hgpr hcfg hrip hm g3 g13 hR
  have hrip : f3 .RIP = 0x410cad#64 := by rw [hrip3]; decide
  have hcfg := hcfg3
  clear hrip3 hcfg3
  generalize (Jit.jexec (Jit.branchFwd (some 5)) e.i s).1 = nz at *
  generalize (Jit.jexec (Jit.branchFwd (some 5)) e.i s).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  have g3 := hR3.r3
  have g13 := hR3.r13
  -- push $0; xor %r9d; mov $1,%r8d; push $1; mov $0x85,%ecx; mov $1,%edx; xor %esi; mov %rbx,%rdi;
  -- mov %eax,%ebp
  ihave ⟨%u0, %u1, R0, R1, HW⟩ := xbi_op2 (by omega) $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) u1, ptsN_eq_bytes 8 (c - 16) u0, show c - 16 = c - 8 - 8 by bv_omega]
  xstep Hc with R1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h43])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with R0 writes (bytesOf 8 (1 : BitVec 64))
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
  iapply (xbi_em5 (e := e) (Φ := Φ) (E := E) (k := N - 3) (s := s2) (d := d) (va := 1) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x85) (reg := 1) (rm := 1) (mem := false) (disp := 0)
    (c := c - 16) (by decide) hcfg hrip (by xreg; rw [h43]; bv_omega) (by bv_omega) (by bv_omega)
    ⟨by xreg; exact g3, by xreg; exact g13⟩
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact g3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW R0 R1
  iintro %f4 %⟨hcfg4, hrip4, h44, hR4, h54⟩ HW R0 R1
  have hm : Jit.jexec (xbiDivB2 nz) e.i s2 = Jit.jexec (Jit.deoptIf (some 8) >>= fun _ =>
      Jit.patchHere nz) e.i (Jit.jexec (Jit.emit 0 1 0x85 1 false 1 0) e.i s2).2 := rfl
  rw [hm]
  have hlen3 := (Jit.jgr_emit 0 1 0x85 1 false 1 0).h e.i s2
  have hge3 := xbi_emge 0 1 0x85 1 false 1 0 e.i s2
  rw [h5] at h54
  clear hgpr hcfg hrip hm g3 g13 hR3 h5
  have hrip : f4 .RIP = 0x410cd0#64 := by rw [hrip4]; decide
  have hcfg := hcfg4
  clear hrip4 hcfg4
  generalize (Jit.jexec (Jit.emit 0 1 0x85 1 false 1 0) e.i s2).2 = s3 at *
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
  iapply (xbi_psD (e := e) (Φ := Φ) (E := E) (N := N) (d := d) (nz := nz)
    (s := (Jit.jexec (Jit.deoptIf (some 8)) e.i s3).2) (by omega) hcfg6
    (by rw [hrip6]; decide) h46 (by bv_omega) hR6 h5' (by omega)) $$ Hc [HW] R0 [R1]
  · rw [show N - 3 + 1 = N - 2 by omega]; iexact HW
  · rw [show c - 8 = c - 16 + 8#64 by bv_omega]; iexact R1
  iexact K

end SafeJIT.X86.Sep
