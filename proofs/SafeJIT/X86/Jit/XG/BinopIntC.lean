import SafeJIT.X86.Jit.XG.BinopIntT

/-! `gen_binop_int`: the comparisons (`0x410966`): `cmp`, then the fused branch
(`jump_to_pc_if`) or `setcc`, `movzx`, `box_bool` and the store. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The model of a comparison of `gen_binop_int` after the guards. -/
def xbiCmpRest (br : Option (Nat × Nat)) (cc : Nat) (d : Int) : Jit.JM Unit := do
  let jumpWhen := br.map (·.1) = some Op.JMP_IF_TRUE
  match br with
  | some (_, target) => Jit.jumpToPcIf (some (if jumpWhen then cc else cc ^^^ 1)) target
  | none =>
    Jit.setBool cc
    Jit.storeStack Jit.RAX (d - 2) Jit.AT_BOOL

def xbiCmp (br : Option (Nat × Nat)) (cc : Nat) (d : Int) : Jit.JM Unit := do
  Jit.ALU Jit.ALU_CMP 1 Jit.RAX Jit.RCX
  xbiCmpRest br cc d

/-- The value of `bop` (`ecx`, then `r12d`). -/
def xbiBop (br : Option (Nat × Nat)) : BitVec 32 :=
  match br with | none => 0xffffffff#32 | some b => BitVec.ofNat 32 b.1

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds jump_to_pc_if_spec.Stmt]

theorem xbi_ccx (cc : Nat) (hcc : cc < 16) : BitVec.ofNat 32 (cc ^^^ 1) = BitVec.ofNat 32 cc ^^^ 1#32 := by
  have h : ∀ c : Fin 16, BitVec.ofNat 32 ((c : Nat) ^^^ 1) = BitVec.ofNat 32 (c : Nat) ^^^ 1#32 := by decide
  exact h ⟨cc, hcc⟩

theorem xbi_ccx_lt (cc : Nat) (hcc : cc < 16) : cc ^^^ 1 < 16 := by
  have h : ∀ c : Fin 16, (c : Nat) ^^^ 1 < 16 := by decide
  exact h ⟨cc, hcc⟩

set_option maxHeartbeats 16000000 in
/-- From `0x410992` (the fused branch `b1`, `b2`; `ebp = cc`): restore and tail-call
`jump_to_pc_if(j, b1 == JMP_IF_TRUE ? cc : cc ^ 1, b2)`. -/
theorem xbi_fu {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {b1 b2 cc : Nat}
    (hn : 52 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410992#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbiR e d (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 cc) (hcc : cc < 16)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 b1) (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 b2)
    (hb1 : b1 = Op.JMP_IF_FALSE ∨ b1 = Op.JMP_IF_TRUE) (hb2 : b2 < e.fi.fc.len)
    (hl : s.buf.length + 128 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗ xbiFr Gr sp w7 -∗
      xbiRet E Φ e n sp ra dq pm Gr
        (Jit.jexec (Jit.jumpToPcIf (some (if b1 = Op.JMP_IF_TRUE then cc else cc ^^^ 1)) b2) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW ⟨P7, P6, P5, P4, P3, P2, P1⟩ ⟨Hr, Hk⟩
  have g3 := hR.r3
  clear hR
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (sp - 48) Gr[3]!, ptsN_eq_bytes 8 (sp - 40) Gr[5]!, ptsN_eq_bytes 8 (sp - 32) Gr[12]!,
    ptsN_eq_bytes 8 (sp - 24) Gr[13]!, ptsN_eq_bytes 8 (sp - 16) Gr[14]!, ptsN_eq_bytes 8 (sp - 8) Gr[15]!]
  -- mov %ebp,%eax; mov %r14d,%edx; mov %rbx,%rdi; xor $1,%eax
  have e5 : gpr32 f 5 = BitVec.ofNat 32 cc := by unfold gpr32; rw [hG]; exact h5
  xstep Hc
  rw [e5] at hgpr
  have e14 : gpr32 f 14 = BitVec.ofNat 32 b2 := by unfold gpr32; xreg; exact h14
  xstep Hc
  rw [e14] at hgpr
  xstep Hc
  have e0 : gpr32 f 0 = BitVec.ofNat 32 cc := by unfold gpr32; xreg; simp
  xstep Hc
  rw [e0] at hgpr
  clear hzf hsf hpf hcf hof
  -- cmp $0x23,%r12d; cmovne %eax,%ebp
  have e12 : gpr32 f 12 = BitVec.ofNat 32 b1 := by unfold gpr32; xreg; exact h12
  xstep Hc
  rw [e12] at hzf
  have e0' : gpr32 f 0 = BitVec.ofNat 32 cc ^^^ 1#32 := by unfold gpr32; xreg; simp
  have e5' : gpr32 f 5 = BitVec.ofNat 32 cc := by unfold gpr32; xreg; exact h5
  xstep Hc
  rw [e0', e5'] at hgpr
  -- add $8,%rsp; pop %rbx; mov %ebp,%esi; pop %rbp; pop %r12; pop %r13; pop %r14; pop %r15; jmp
  xstep Hc
  clear hzf hsf hpf hcf hof
  have q4 : (f .GPR)[4]! = sp - 48 := by xreg; rw [h4]; bv_omega
  have g3' : (f .GPR)[7]! = e.j := by xreg; exact g3
  have g2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 b2 := by
    xreg; generalize BitVec.ofNat 32 b2 = x; bv_omega
  have g5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (if b1 = Op.JMP_IF_TRUE then cc else cc ^^^ 1) := by
    xreg
    rcases hb1 with rfl | rfl
    · rw [if_neg (show ¬(Op.JMP_IF_FALSE = Op.JMP_IF_TRUE) by decide), xbi_ccx cc hcc,
        if_pos (show BitVec.ofBool (BitVec.ofNat 32 Op.JMP_IF_FALSE - 35#32 == 0) = 0#1 by decide)]
      simp
    · rw [if_pos (show Op.JMP_IF_TRUE = Op.JMP_IF_TRUE from rfl),
        if_neg (show ¬BitVec.ofBool (BitVec.ofNat 32 Op.JMP_IF_TRUE - 35#32 == 0) = 0#1 by decide)]
      simp
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with P6 (v := Gr[3]!)
  all_goals try (rw [q4])
  all_goals try mside
  have e5'' : gpr32 f 5 = BitVec.ofNat 32 (if b1 = Op.JMP_IF_TRUE then cc else cc ^^^ 1) := by
    unfold gpr32; xreg; exact g5
  xstep Hc
  rw [e5''] at hgpr
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (rw [show G1[4]! + 8 = sp - 40 by rw [q4]; bv_omega])
  all_goals try mside
  xstep Hc with P4 (v := Gr[12]!)
  all_goals try (rw [show G1[4]! + 8 + 8 = sp - 32 by rw [q4]; bv_omega])
  all_goals try mside
  xstep Hc with P3 (v := Gr[13]!)
  all_goals try (rw [show G1[4]! + 8 + 8 + 8 = sp - 24 by rw [q4]; bv_omega])
  all_goals try mside
  xstep Hc with P2 (v := Gr[14]!)
  all_goals try (rw [show G1[4]! + 8 + 8 + 8 + 8 = sp - 16 by rw [q4]; bv_omega])
  all_goals try mside
  xstep Hc with P1 (v := Gr[15]!)
  all_goals try (rw [show G1[4]! + 8 + 8 + 8 + 8 + 8 = sp - 8 by rw [q4]; bv_omega])
  all_goals try mside
  xstep Hc
  have hsp4 : (f .GPR)[4]! = Gr[4]! := by xreg; rw [q4, hsp]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hcs' : XGC e f &jump_to_pc_if#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact g3'⟩
  ihave P6 := ptsN_of_bytes $$ P6
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P1 := ptsN_of_bytes $$ P1
  ihave HW := xbg_unframe (e := e) (n := n) (sp := sp) (s := s) (by omega) (by omega) $$ HW P7 P6 P5 P4 P3 P2 P1
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s) (G0 := Gr)
    (m := Jit.jumpToPcIf (some (if b1 = Op.JMP_IF_TRUE then cc else cc ^^^ 1)) b2) (r := noRes) (ra := ra)
    (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
      (Jit.jexec (Jit.jumpToPcIf (some (if b1 = Op.JMP_IF_TRUE then cc else cc ^^^ 1)) b2) e.i s).2))
    hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := jump_to_pc_if_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f) (s := s)
    (cc := some (if b1 = Op.JMP_IF_TRUE then cc else cc ^^^ 1)) (t := b2)
    hcs' (by omega) (by xreg; simp [ccW]) (by xreg; exact g2)
    (by intro c hc; simp only [Option.some.injEq] at hc; subst hc; split; exact hcc; exact xbi_ccx_lt cc hcc)
    hb2 (by omega) hF
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

variable [SafeJIT.Holds store_stack_spec.Stmt] [SafeJIT.Holds box_bool_spec.Stmt]

theorem xbi_or (cc : Nat) (hcc : cc < 16) (x : BitVec 32) (hx : x = BitVec.ofNat 32 cc) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (x ||| 0xf90#32)) = BitVec.ofNat 32 (0xf90 ||| cc) := by
  subst hx
  have h : ∀ c : Fin 16, BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (c : Nat) ||| 0xf90#32)) =
      BitVec.ofNat 32 (0xf90 ||| (c : Nat)) := by decide
  exact h ⟨cc, hcc⟩

theorem xbi_or_lt (cc : Nat) (hcc : cc < 16) : 0xf90 ||| cc < 65536 := by
  have h : ∀ c : Fin 16, 0xf90 ||| (c : Nat) < 65536 := by decide
  exact h ⟨cc, hcc⟩

set_option maxHeartbeats 16000000 in
/-- From `0x410a38` (`ebp = cc`, no fused branch): `SETCC`, `MOVZX8`, `box_bool` and the store. -/
theorem xbi_nf {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {cc : Nat}
    (hn : 52 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410a38#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbiR e d (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 cc) (hcc : cc < 16)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 512 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗ xbiFr Gr sp w7 -∗
      xbiRet E Φ e n sp ra dq pm Gr
        (Jit.jexec (do Jit.setBool cc; Jit.storeStack Jit.RAX (d - 2) Jit.AT_BOOL) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Fr Ret
  have g3 := hR.r3
  generalize hG : f .GPR = G0 at *
  -- push $0; mov %ebp,%ecx; xor %r9d; xor %r8d; push $0; or $0xf90,%ecx; xor %edx; xor %esi; mov %rbx,%rdi
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%v0, Q0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%v1, Q1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega, show sp - 72 + 8 = sp - 64 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 64) v1, show sp - 64 = sp - 56 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  have e5 : gpr32 f 5 = BitVec.ofNat 32 cc := by unfold gpr32; xreg; exact h5
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72) v0, show sp - 72 = sp - 56 - 8 - 8 by bv_omega]
  xstep Hc with Q0 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  have e1 : gpr32 f 1 = BitVec.ofNat 32 cc := by unfold gpr32; xreg; simp
  xstep Hc
  rw [e1] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show n - 7 - 2 = n - 10 + 1 by omega, show sp - 56 - 8 - 8 = sp - 72 by bv_omega,
    show sp - 56 - 8 = sp - 72 + 8#64 by bv_omega]
  iapply (xbi_ecs (e := e) (Φ := Φ) (E := E) (k := n - 10) (s := s) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0xf90 ||| cc) (reg := 0) (rm := 0) (mem := false) (disp := 0)
    (c := sp - 72) (by decide) hcfg hrip (by xreg; rw [h4]; bv_omega) (by bv_omega) (by bv_omega)
    (by xreg; exact g3)
    (by omega) (by xreg; rfl) (by xreg; rfl) (by xreg; exact xbi_or cc hcc _ rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (xbi_or_lt cc hcc) (by decide) (by decide)
    (by decide) (by decide) (by omega)) $$ Hc HP HW Q0 Q1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ HW Q0 Q1
  have hR2 : XbiR e d (f2 .GPR) := by
    refine xbiR_ret hk2 ?_
    rw [hgpr]
    repeat' apply xbiR_set
    all_goals first | decide | exact hR
  have hm : Jit.jexec (do Jit.setBool cc; Jit.storeStack Jit.RAX (d - 2) Jit.AT_BOOL) e.i s =
      Jit.jexec (do Jit.MOVZX8 Jit.RAX Jit.RAX; Jit.boxBool Jit.RAX; Jit.storeStack Jit.RAX (d - 2) Jit.AT_BOOL)
        e.i (Jit.jexec (Jit.emit 0 0 (0xf90 ||| cc) 0 false 0 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 0 (0xf90 ||| cc) 0 false 0 0).h e.i s
  clear hgpr hcfg hrip hk2 hm g3 hR h5
  have hrip : f2 .RIP = 0x410a56#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 (0xf90 ||| cc) 0 false 0 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  have g3 := hR2.r3
  -- push $0; mov $0xfb6,%ecx; xor %r9d; push $0; xor %r8d; xor %edx; xor %esi; mov %rbx,%rdi
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%u0, R0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%u1, R1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 72 - BitVec.ofNat 64 (8 * 2) = sp - 88 by bv_omega, show sp - 88 + 8 = sp - 80 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 80) u1, show sp - 80 = sp - 72 - 8 by bv_omega]
  xstep Hc with R1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 88) u0, show sp - 88 = sp - 72 - 8 - 8 by bv_omega]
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
  rw [show n - 10 + 1 - 2 = n - 12 + 1 by omega, show sp - 72 - 8 - 8 = sp - 88 by bv_omega,
    show sp - 72 - 8 = sp - 88 + 8#64 by bv_omega]
  iapply (xbi_ecs (e := e) (Φ := Φ) (E := E) (k := n - 12) (s := s1) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0xfb6) (reg := 0) (rm := 0) (mem := false) (disp := 0)
    (c := sp - 88) (by decide) hcfg hrip (by xreg; rw [h42]; bv_omega) (by bv_omega) (by bv_omega)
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
  have hm : Jit.jexec (do Jit.MOVZX8 Jit.RAX Jit.RAX; Jit.boxBool Jit.RAX; Jit.storeStack Jit.RAX (d - 2) Jit.AT_BOOL)
        e.i s1 = Jit.jexec (Jit.storeStack 0 (d - 2) 3) e.i
          (Jit.jexec (Jit.boxBool 0) e.i (Jit.jexec (Jit.emit 0 0 0xfb6 0 false 0 0) e.i s1).2).2 := rfl
  rw [hm]
  have hlen2 := (Jit.jgr_emit 0 0 0xfb6 0 false 0 0).h e.i s1
  clear hgpr hcfg hrip hk3 hm g3 hR2
  have hrip : f3 .RIP = 0x410a71#64 := by rw [hrip3]; decide
  have hcfg := hcfg3
  clear hrip3 hcfg3
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0xfb6 0 false 0 0) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  have g3 := hR3.r3
  -- add $0x20,%rsp
  xstep Hc
  clear hzf hsf hpf hcf hof
  rw [show n - 12 + 1 = n - 7 - 4 by omega, show sp - 88 = sp - 56 - BitVec.ofNat 64 (8 * 4) by bv_omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 56) (n := n - 7) (s := s2) 4 (by omega) (by bv_omega) $$ [HW R0 R1 Q0 Q1]
  · iframe HW
    rw [show sp - 56 - BitVec.ofNat 64 (8 * 4) + 8#64 = sp - 56 - BitVec.ofNat 64 (8 * 4) + 8 by rfl]
    iapply slots_succ.2
    isplitl [R0]
    · iexists _; iexact R0
    iapply slots_succ.2
    isplitl [R1]
    · iexists _; rw [show sp - 56 - BitVec.ofNat 64 (8 * 4) + 8 = sp - 88 + 8#64 by bv_omega]; iexact R1
    iapply slots_succ.2
    isplitl [Q0]
    · iexists _; rw [show sp - 56 - BitVec.ofNat 64 (8 * 4) + 8 + 8 = sp - 72 by bv_omega]; iexact Q0
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; rw [show sp - 56 - BitVec.ofNat 64 (8 * 4) + 8 + 8 + 8 = sp - 72 + 8#64 by bv_omega]; iexact Q1
    iapply slots_zero
  -- xor %esi,%esi; mov %rbx,%rdi; call box_bool
  xstep Hc
  xstep Hc
  clear hzf hsf hpf hcf hof
  rw [show n - 7 = (n - 8) + 1 by omega]
  have hS : ∀ f', Cfg f' → f' .RIP = 0x40cb00#64 → f' .GPR = (f3 .GPR).set! 4 (sp - 56 - 8) →
      ⊢ XGSpec e Φ E (n - 8) f' s2 (Jit.boxBool 0) noRes := fun f' hc' hr' hg' =>
    box_bool_spec ⟨hc', hr', by
        rw [hg']; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega,
      by rw [hg', hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g3⟩
      (by omega) (by rw [hg', hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
      (by decide) (by omega)
  iapply (xbi_cs (e := e) (Φ := Φ) (E := E) (k := n - 8) (s := s2) (by decide) hcfg hrip
    (by xreg; rw [h43]; bv_omega) (by bv_omega) hS) $$ Hc HP HW
  iintro %f4 %⟨hc4, hr4, h44, hk4⟩ HW
  have hR4 : XbiR e d (f4 .GPR) := by
    refine xbiR_ret hk4 ?_
    rw [hgpr]
    repeat' apply xbiR_set
    all_goals first | decide | exact hR3
  have hlen3 := (Jit.jgr_boxBool 0).h e.i s2
  generalize (Jit.jexec (Jit.boxBool 0) e.i s2).2 = s3 at *
  clear hgpr hrip hcfg hR3 hk4
  have hrip : f4 .RIP = 0x410a7f#64 := by rw [hr4]; decide
  have hcfg := hc4
  clear hr4 hc4
  generalize hG4 : f4 .GPR = G4 at *
  -- mov $3,%ecx; jmp 0x410a17
  xstep Hc
  xstep Hc
  rw [show n - 8 + 1 = n - 7 by omega]
  iapply (xbi_st (e := e) (t := 3) hn hcfg hrip (by xreg; exact h44) hsp hal hs8
    (by rw [hgpr]; exact xbiR_set (by decide) (by decide) hR4) (by xreg; rfl) (by decide) hd0 hd
    (by omega) hpm) $$ Hc HP HW Fr Ret

set_option maxHeartbeats 16000000 in
/-- From `0x410966` (`ebp = cc`): `CMP`, then the fused branch or the boolean result. -/
theorem xbi_cmp {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {cc : Nat} {br : Option (Nat × Nat)}
    (hn : 52 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410966#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbiR e d (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 cc) (hcc : cc < 16)
    (hbr : XBr f 12 14 br) (hbr' : XBrOk e.fi.fc.len br)
    (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 1024 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗ xbiFr Gr sp w7 -∗
      xbiRet E Φ e n sp ra dq pm Gr (Jit.jexec (xbiCmp br cc d) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Fr Ret
  have g3 := hR.r3
  obtain ⟨h12, h14⟩ := hbr
  replace h12 : (f .GPR)[12]!.setWidth 32 = xbiBop br := h12
  generalize hG : f .GPR = G0 at *
  -- push $0; mov $1,%edx; xor %r9d; mov $1,%r8d; push $0; mov $0x39,%ecx; xor %esi; mov %rbx,%rdi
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
  iapply (xbi_ecs (e := e) (Φ := Φ) (E := E) (k := n - 10) (s := s) (va := 0) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x39) (reg := 1) (rm := 0) (mem := false) (disp := 0)
    (c := sp - 72) (by decide) hcfg hrip (by xreg; rw [h4]; bv_omega) (by bv_omega) (by bv_omega)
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
  have h52 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 cc := by
    rw [hk2 5 (by decide), hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact h5
  have h122 : (f2 .GPR)[12]!.setWidth 32 = xbiBop br := by
    rw [hk2 12 (by decide), hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact h12
  have h142 : ∀ b, br = some b → (f2 .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 b.2 := fun b hb => by
    rw [hk2 14 (by decide), hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact h14 b hb
  have hm : Jit.jexec (xbiCmp br cc d) e.i s = Jit.jexec (xbiCmpRest br cc d) e.i
      (Jit.jexec (Jit.emit 0 1 0x39 1 false 0 0) e.i s).2 := rfl
  rw [hm]
  have hlen := (Jit.jgr_emit 0 1 0x39 1 false 0 0).h e.i s
  have hF1 : (Jit.jexec (Jit.emit 0 1 0x39 1 false 0 0) e.i s).2.fix = s.fix := rfl
  clear hgpr hcfg hrip hk2 hm g3 hR h5 h12 h14
  have hrip : f2 .RIP = 0x410987#64 := by rw [hrip2]; decide
  have hcfg := hcfg2
  clear hrip2 hcfg2
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x39 1 false 0 0) e.i s).2 = s1 at *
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
  have e12 : gpr32 f2 12 = xbiBop br := by
    unfold gpr32; xreg; exact h122
  -- test %r12d,%r12d; js 0x410a38
  xstep Hc
  xstep Hc
  rw [e12] at hrip
  clear hzf hsf hpf hcf hof
  have hR3 : XbiR e d (f2 .GPR) := by
    rw [hgpr]; repeat' apply xbiR_set
    all_goals first | decide | exact hR2
  have h53 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 cc := by xreg; exact h52
  have h43 : (f2 .GPR)[4]! = sp - 56 := by xreg; rw [h42]; bv_omega
  have h123 : (f2 .GPR)[12]!.setWidth 32 = xbiBop br := by
    xreg; exact h122
  have h143 : ∀ b, br = some b → (f2 .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 b.2 := fun b hb => by
    xreg; exact h142 b hb
  have hF1' : s1.fix.length < 2 ^ 26 := by rw [hF1]; exact hF
  clear hgpr
  cases br with
  | none =>
    rw [if_pos (by decide)] at hrip
    rw [show xbiCmpRest none cc d = (do Jit.setBool cc; Jit.storeStack Jit.RAX (d - 2) Jit.AT_BOOL) from rfl]
    iapply (xbi_nf (e := e) (s := s1) hn hcfg hrip h43 hsp hal hs8 hR3 h53 hcc hd0 hd (by omega) hpm)
      $$ Hc HP HW Fr Ret
  | some b =>
    obtain ⟨b1, b2⟩ := b
    obtain ⟨hb1v, hb2v⟩ := hbr' (b1, b2) rfl
    simp only [xbiBop] at hb1v hb2v h123 hrip
    rw [if_neg (by rcases hb1v with h | h <;> rw [h] <;> decide)] at hrip
    have hm : (if (some (b1, b2)).map (·.1) = some Op.JMP_IF_TRUE then cc else cc ^^^ 1) =
        (if b1 = Op.JMP_IF_TRUE then cc else cc ^^^ 1) := by
      simp only [Option.map_some, Option.some.injEq]
    rw [show xbiCmpRest (some (b1, b2)) cc d = Jit.jumpToPcIf
      (some (if (some (b1, b2)).map (·.1) = some Op.JMP_IF_TRUE then cc else cc ^^^ 1)) b2 from rfl]
    rw [hm]
    iapply (xbi_fu (e := e) (s := s1) hn hcfg hrip h43 hsp hal hs8 hR3 h53 hcc h123 (h143 _ rfl) hb1v hb2v
      (by omega) hF1' hpm) $$ Hc HP HW Fr Ret

end SafeJIT.X86.Sep
