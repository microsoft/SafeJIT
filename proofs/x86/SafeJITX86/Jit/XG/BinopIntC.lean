import SafeJITX86.Jit.XG.BinopIntT

/-! `gen_binop_int`: the comparisons (`0x4106b6`): `cmp`, then the fused branch
(`jump_to_pc_if`) or `setcc`, `movzx`, `box_bool` and the store. -/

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

theorem xbi_ccx (cc : Nat) (hcc : cc < 16) : BitVec.ofNat 32 (cc ^^^ 1) = BitVec.ofNat 32 cc ^^^ 1#32 := by
  have h : ∀ c : Fin 16, BitVec.ofNat 32 ((c : Nat) ^^^ 1) = BitVec.ofNat 32 (c : Nat) ^^^ 1#32 := by decide
  exact h ⟨cc, hcc⟩

theorem xbi_ccx_lt (cc : Nat) (hcc : cc < 16) : cc ^^^ 1 < 16 := by
  have h : ∀ c : Fin 16, (c : Nat) ^^^ 1 < 16 := by decide
  exact h ⟨cc, hcc⟩

set_option maxHeartbeats 16000000 in
/-- From `0x4106e2` (the fused branch `b1`, `b2`; `ebp = cc`): restore and tail-call
`jump_to_pc_if(j, b1 == JMP_IF_TRUE ? cc : cc ^ 1, b2)`. -/
theorem xbi_fu {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {w7 : BitVec 64}
    {d : Int} {b1 b2 cc : Nat}
    (hn : 52 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4106e2#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hR : XbiR e d (f .GPR)) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 cc) (hcc : cc < 16)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 b1) (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 b2)
    (hb1 : b1 = Op.JMP_IF_FALSE ∨ b1 = Op.JMP_IF_TRUE) (hb2 : b2 < e.fi.fc.len)
    (hl : s.buf.length + 128 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) (hpm : pm.r = true) :
    ⊢ codeAt 0x410650#64 xbiCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗ xbiFr Gr sp w7 -∗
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

end SafeJIT.X86.Sep
