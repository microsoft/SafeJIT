import SafeJIT.X86.Jit.XG.UnopIntBr

/-! `gen_unop_int` (`src/x86_64/jit.c`): proof of `gen_unop_int_spec`: calls to `load_stack` and
`guard_int`, a dispatch on `op` (`NOT`, `BNOT`, `NEG`, `INC`/`DEC`, others; see `UnopIntBr`), then
`box_int` (or `box_bool`) and a tail call to `store_stack`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds guard_int_spec.Stmt]
  [SafeJIT.Holds store_stack_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
  [SafeJIT.Holds box_int_spec.Stmt] [SafeJIT.Holds box_bool_spec.Stmt] [SafeJIT.Holds deopt_if_spec.Stmt]
  [SafeJIT.Holds emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `INC`/`DEC` (`0x40f03a`, `r12d` = 31 if `b`, else 32): `emit` of `add`/`sub $1,%eax` (`put8 1` in
`xui_s`), `deopt_if(j, CC_O)`, then `xui_box`. -/
theorem xui_incdec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int} (b : Bool)
    (hJ : xuiJ e Gr sp k 0x40f03a#64 f)
    (h12 : (f .GPR)[12]!.setWidth 32 = if b then 31#32 else 32#32)
    (hn : 50 ≤ n) (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 512 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ef70#64 xuiCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_INT) e.i (Jit.jexec (Jit.boxInt Jit.RAX) e.i
          (Jit.jexec (Jit.deoptIf (some 0)) e.i
            (xubP (Jit.jexec (Jit.emit 0 0 0x83 (if b then 0 else 5) false 0 0) e.i s).2 0x01#8)).2).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h42, g3, g5, gk⟩ := hJ
  iintro #Hc #HP HW P1 P2 P3 Hr Hk
  generalize hG : f .GPR = G0 at *
  rw [show n - 3 = n - 5 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 5 + 2 - 2 = n - 6 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega]
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 32) v2, show sp - 32 = sp - 24 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [h42] at hgpr
  -- xor %eax,%eax; cmp $0x1f,%r12d; mov %rbx,%rdi
  xstep Hc
  have e12 : gpr32 f 12 = if b then 31#32 else 32#32 := by unfold gpr32; xreg; exact h12
  xstep Hc
  xstep Hc
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 40) v1, show sp - 40 = sp - 24 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  have e0 : gprAt f 0 = 0#64 := by unfold gprAt; xreg
  -- setne %al; mov $0x83,%ecx; xor %edx,%edx; lea (%rax,%rax,4),%r8d; xor %r9d,%r9d; xor %esi,%esi
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  -- call emit
  rw [ptsN_eq_bytes 8 (sp - 48) v0, show sp - 48 = sp - 24 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40f05f#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s) (va := 0) (vd := 0)
    (pfx := 0) (w := 0) (opc := 0x83) (reg := if b then 0 else 5) (rm := 0) (mem := false) (disp := 0)
    hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rw [e0, e12]; cases b <;> decide) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by split <;> decide)
    (by decide) (by decide) (by decide) (by omega))
  ihave HM := M
  rw [show sp - 24 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega,
    show sp - 24 - 8 - 8 = sp - 40 by bv_omega, show sp - 24 - 8 = sp - 32 by bv_omega]
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] Q0
  · unfold emitArgs
    rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f2 %⟨hcfg2, hrip2, h42', hk2⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  replace h42' : (f2 .GPR)[4]! = sp - 40 := by rw [h42']; bv_omega
  have q3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact g3
  have q5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 5 (by decide)]; xreg; exact g5
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 0 := by
      simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3' h5' h12'
  clear hgpr hk2 hcfg hrip hce h4d M gk g3 g5 h42
  subst hra2
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0x83 (if b then 0 else 5) false 0 0) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 10 := by
    have := xg_emit_len 0 0 0x83 (if b then 0 else 5) false 0 0 e.i s; rw [← hs1]; exact this
  clear hs1
  rw [show n - 6 + 1 = n - 5 by omega]
  iapply (xui_s (f := f2) (Gr := Gr.set! 12 (f2 .GPR)[12]!) (k := k) hcfg2 hrip2 h42' q3 q5
    (fun i hi h3' h5' => by
      by_cases h12' : i = 12
      · subst h12'; exact (vector_set!_getElem!_self _ _ _ (by decide)).symm
      · rw [vector_set!_getElem!_ne _ _ _ _ (by omega)]; exact qk i hi h3' h5' h12')
    (by omega) hs8 (by omega)) $$ Hc HP HW Q1 Q2
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, h33, h53, hk3⟩, h73, h63⟩ HW
  generalize hs2 : xubP s1 0x01#8 = s2 at *
  have hl2 : s2.buf.length ≤ s1.buf.length + 1 := by rw [← hs2]; simp
  clear hs2
  generalize hG3 : f3 .GPR = G3 at *
  -- call deopt_if
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w1, R1⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w1]
  obtain ⟨ra5, hra5⟩ : ∃ v : BitVec 64, v = 0x40f087#64 := ⟨_, rfl⟩
  xstep Hc with R1 writes (bytesOf 8 ra5)
  all_goals try (first | (xreg; rw [h43]; done) | rw [h43])
  all_goals try (subst hra5; mside)
  rw [bytesOf_qword ra5]
  have h4d : (f3 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h43]
  have hce : XGC e f3 &deopt_if#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h73⟩
  ihave HS := deopt_if_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f3) (s := s2)
    (cc := some 0) hce (by omega) (by xreg; rw [h63]; rfl) (by intro c hc; cases hc; omega) (by omega)
  iapply (xgspec_call (ra := ra5) h4d (by bv_omega)) $$ HS HP HW R1
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, -⟩ HW
  have u3 : (f5 .GPR)[3]! = e.j := by rw [hk5 3 (by decide)]; xreg; exact h33
  have u5 : (f5 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk5 5 (by decide)]; xreg; exact h53
  have uk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f5 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hk5 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [hk3 i hi h3' h5', vector_set!_getElem!_ne _ _ _ _ (by omega)]
  replace h45 : (f5 .GPR)[4]! = sp - 24 := by rw [h45]; bv_omega
  subst hra5
  rw [show n - 4 + 1 = n - 3 by omega]
  iapply (xui_box (f := f5) (Gr := Gr) (k := k) ⟨hcfg5, hrip5, h45, u3, u5, uk⟩
    hn hsp hal hs8 hk0 hk
    (by have := ((Jit.qgr_deoptIf (some 0)).h e.i s2).1; omega) hpm) $$ Hc HP HW P1 P2 P3 Hr Hk

set_option hygiene false in
/-- Transport a register fact across register-preserving steps. -/
macro "xuir" h:term : tactic => `(tactic| first
  | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact $h)
  | (rw [hgpr]; exact $h))

/-- The state after `load_stack` and `guard_int`. -/
abbrev xuiS2 (d : Int) (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.guardInt Jit.RAX (d - 1)) i (Jit.jexec (Jit.loadStack Jit.RAX (d - 1)) i s).2).2

set_option maxHeartbeats 4000000 in
theorem xui_m_not (d : Int) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genUnopInt 28 d) i s =
      Jit.jexec (Jit.storeStack Jit.RAX (d - 1) Jit.AT_BOOL) i (Jit.jexec (Jit.boxBool Jit.RAX) i
        (Jit.jexec (Jit.emit 0 0 0xfb6 0 false 0 0) i (Jit.jexec (Jit.emit 0 0 0xf94 0 false 0 0) i
          (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) i (xuiS2 d i s)).2).2).2).2 := by
  simp only [Jit.genUnopInt, show Jit.Op.NOT = 28 from rfl, ite_true, bind_assoc, Jit.jexec_bind]
  rfl

theorem xui_m_bnot (d : Int) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genUnopInt 29 d) i s =
      Jit.jexec (Jit.storeStack Jit.RAX (d - 1) Jit.AT_INT) i (Jit.jexec (Jit.boxInt Jit.RAX) i
        (Jit.jexec (Jit.emit 0 0 0xf7 2 false 0 0) i (xuiS2 d i s)).2).2 := by
  simp only [Jit.genUnopInt, show Jit.Op.NOT = 28 from rfl, show Sep.Op.NEG = 27 from rfl,
    show Jit.Op.INC = 31 from rfl, show Sep.Op.DEC = 32 from rfl, show Jit.Op.BNOT = 29 from rfl,
    Nat.reduceEqDiff, _root_.or_false, ite_true, ite_false, bind_assoc, Jit.jexec_bind]
  rfl

theorem xui_m_neg (d : Int) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genUnopInt 27 d) i s =
      Jit.jexec (Jit.storeStack Jit.RAX (d - 1) Jit.AT_INT) i (Jit.jexec (Jit.boxInt Jit.RAX) i
          (Jit.jexec (Jit.deoptIf (some 0)) i (Jit.jexec (Jit.emit 0 0 0xf7 3 false 0 0) i
            (Jit.jexec (Jit.deoptIf (some 4)) i
              (Jit.jexec (Jit.emit 0 0 0x85 0 false 0 0) i (xuiS2 d i s)).2).2).2).2).2 := by
  simp only [Jit.genUnopInt, show Jit.Op.NOT = 28 from rfl, show Sep.Op.NEG = 27 from rfl,
    Nat.reduceEqDiff, ite_true, ite_false, bind_assoc, Jit.jexec_bind]
  rfl

theorem xui_m_incdec (d : Int) (i : Jit.JIn) (s : Jit.JS) (b : Bool) :
    Jit.jexec (Jit.genUnopInt (if b then 31 else 32) d) i s =
      Jit.jexec (Jit.storeStack Jit.RAX (d - 1) Jit.AT_INT) i (Jit.jexec (Jit.boxInt Jit.RAX) i
          (Jit.jexec (Jit.deoptIf (some 0)) i
            (xubP (Jit.jexec (Jit.emit 0 0 0x83 (if b then 0 else 5) false 0 0) i (xuiS2 d i s)).2
              0x01#8)).2).2 := by
  have hA : ∀ r : Nat, Jit.ALUI r 0 Jit.RAX 1 = (do Jit.emit 0 0 0x83 r false 0 0; Jit.put8 0x01#8) := by
    intro r; simp only [Jit.ALUI]; rw [if_pos (by decide)]; rfl
  cases b <;> simp only [Jit.genUnopInt, show Jit.Op.NOT = 28 from rfl, show Sep.Op.NEG = 27 from rfl,
    show Jit.Op.INC = 31 from rfl, show Sep.Op.DEC = 32 from rfl, show Jit.Op.BNOT = 29 from rfl,
    hA, Jit.ALU_ADD, Jit.ALU_SUB, Jit.CC_O] <;>
    (try simp only [Nat.reduceEqDiff, _root_.or_true, _root_.true_or, _root_.or_false, ite_true, ite_false,
      Bool.false_eq_true]) <;>
    simp only [bind_assoc, Jit.jexec_bind, Jit.jexec_put8] <;> rfl

theorem xui_m_box (op : Nat) (d : Int) (i : Jit.JIn) (s : Jit.JS) (h1 : op ≠ 28) (h2 : op ≠ 27)
    (h3 : op ≠ 31) (h4 : op ≠ 32) (h5 : op ≠ 29) :
    Jit.jexec (Jit.genUnopInt op d) i s =
      Jit.jexec (Jit.storeStack Jit.RAX (d - 1) Jit.AT_INT) i (Jit.jexec (Jit.boxInt Jit.RAX) i
        (xuiS2 d i s)).2 := by
  have a1 : ¬ op = Jit.Op.NOT := h1
  have a2 : ¬ op = Sep.Op.NEG := h2
  have a3 : ¬ (op = Jit.Op.INC ∨ op = Sep.Op.DEC) := by simp only [Jit.Op.INC, Sep.Op.DEC]; omega
  have a5 : ¬ op = Jit.Op.BNOT := h5
  simp only [Jit.genUnopInt, a1, a2, a3, a5, if_false, Jit.jexec_bind]

theorem xui_gt : ∀ op, op < 256 → ((BitVec.ofBool (BitVec.ofNat 32 op - 29#32 == 0) = 0#1 ∧
    BitVec.ofBool (BitVec.ofNat 32 op - 29#32).msb = BitVec.ofBool ((BitVec.ofNat 32 op).ssubOverflow 29#32)) ↔
      29 < op) := by
  decide +kernel

theorem xui_ja : ∀ op, op < 256 →
    ((BitVec.ofBool ((BitVec.ofNat 32 op - 31#32).usubOverflow 1#32) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 op - 31#32 - 1#32 == 0) = 0#1) ↔ ¬(op = 31 ∨ op = 32)) := by
  decide +kernel

theorem xui_ne (op c : Nat) (hop : op < 256) (hc : c < 256) :
    BitVec.ofBool (BitVec.ofNat 32 op - BitVec.ofNat 32 c == 0) = 0#1 ↔ op ≠ c := by
  by_cases h : op = c
  · subst h; simp
  · have : (BitVec.ofNat 32 op - BitVec.ofNat 32 c == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h'
      apply h; have := congrArg BitVec.toNat h'
      simp [BitVec.toNat_sub] at this; omega
    rw [this]; simp only [h, ne_eq, not_false_eq_true, iff_true]; decide

theorem xui_eq (op c : Nat) (hop : op < 256) (hc : c < 256) :
    BitVec.ofBool (BitVec.ofNat 32 op - BitVec.ofNat 32 c == 0) = 1#1 ↔ op = c := by
  by_cases h : op = c
  · subst h; simp
  · have : (BitVec.ofNat 32 op - BitVec.ofNat 32 c == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h'
      apply h; have := congrArg BitVec.toNat h'
      simp [BitVec.toNat_sub] at this; omega
    rw [this]; simp only [h, iff_false]; decide

set_option maxHeartbeats 32000000 in
spec_holds gen_unop_int_spec := by
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40ef70#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xuiCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp] at hn8
  rw [hsp]
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %r12
  rw [ptsN_eq_bytes 8 (sp - 8) w3]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  -- mov %esi,%r12d; xor %esi,%esi
  have e6 : gpr32 f 6 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  xstep Hc
  -- push %rbp
  rw [ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- lea -0x1(%rdx),%ebp
  xstep Hc
  have hdm : BitVec.ofInt 32 (d - 1) = BitVec.ofInt 32 d - 1#32 := by
    apply BitVec.eq_of_toInt_eq
    simp only [BitVec.toInt_ofInt, BitVec.toInt_sub]
    simp [Int.bmod_def]; omega
  have e5 : ∀ x : BitVec 64, x.setWidth 32 = BitVec.ofInt 32 d →
      BitVec.setWidth 64 (BitVec.setWidth 32 (x + 18446744073709551615#64)) = (BitVec.ofInt 32 (d - 1)).setWidth 64 := by
    intro x hx; rw [hdm, ← hx]; bv_omega
  rw [e5 _ h2] at hgpr
  -- push %rbx
  rw [ptsN_eq_bytes 8 (sp - 24) w1, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %ebp,%edx; mov %rdi,%rbx
  have e5' : gpr32 f 5 = BitVec.ofInt 32 (d - 1) := by
    unfold gpr32; xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
  xstep Hc
  rw [e5'] at hgpr
  xstep Hc
  rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega] at hgpr
  rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  -- call load_stack
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ef86#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (xreg; done)
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg
  have hce : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := s) (rd := Jit.RAX)
    (k := d - 1) hce (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega)
    (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h7
  have g5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by
    rw [hk2 5 (by decide)]; xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega
  have g12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hk2 12 (by decide)]; xreg; generalize BitVec.ofNat 32 op = x; bv_omega
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.loadStack Jit.RAX (d - 1)) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 10 := by
    have := xg_loadStack_len Jit.RAX (d - 1) e.i s; rw [hs1] at this; omega
  generalize hG2 : f2 .GPR = G2 at *
  -- xor %esi,%esi; mov %ebp,%edx; mov %rbx,%rdi
  xstep Hc
  have e5 : gpr32 f2 5 = BitVec.ofInt 32 (d - 1) := by unfold gpr32; xreg; exact g5
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  -- call guard_int
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ef92#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | (xreg; rw [h42]; done) | rw [h42])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f2 .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &guard_int#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  ihave HS := guard_int_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f2) (s := s1) (r := Jit.RAX)
    (k := d - 1) hce (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 (d - 1) = x; bv_omega)
    (by decide) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  have g3' : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; xreg; exact g3
  have g5' : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by
    rw [hk3 5 (by decide)]; xreg; exact g5
  have g12' : gpr32 f3 12 = BitVec.ofNat 32 op := by
    unfold gpr32; rw [hk3 12 (by decide)]; xreg; exact g12
  have gk' : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5' h12'
    have hx : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 2 := by simp [calleeSaved] at hi; omega
    rw [hk3 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3' h5' h12'
  replace h43 : (f3 .GPR)[4]! = sp - 24 := by rw [h43]; bv_omega
  clear hgpr hk3 hcfg hrip hce h4d g3 g5 gk e5 g12
  subst hra1
  generalize hs2 : (Jit.jexec (Jit.guardInt Jit.RAX (d - 1)) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length ≤ s1.buf.length + 51 := by
    have := ((Jit.qgr_guardInt Jit.RAX (d - 1)).h e.i s1).1; rw [hs2] at this; omega
  rw [show n - 4 + 1 = n - 3 by omega]
  have g12x : (f3 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 op := g12'
  generalize hG3 : f3 .GPR = G3 at *
  -- cmp $0x1d,%r12d; je
  xstep Hc
  rw [g12'] at hzf hsf hof hcf
  xstep Hc
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  split at hrip
  · rename_i hb
    rw [xui_eq op 29 hop (by decide)] at hb
    rw [hb, xui_m_bnot]; unfold xuiS2; rw [hs1, hs2]
    iapply (xui_bnot (f := f3) (s := s2) (Gr := Gr) (k := d - 1) ⟨hcfg, hrip, by xuir h43, by xuir g3',
      by xuir g5', fun i hi a b c => by xuir (gk' i hi a b c)⟩ (by omega) hsp hal hn8 (by omega) (by omega)
      (by omega) hpm) $$ Hc HP HW P1 P2 P3 Hr Hk
  rename_i hb
  rw [xui_eq op 29 hop (by decide)] at hb
  -- jg
  xstep Hc
  split at hrip
  · rename_i hb
    rw [xui_gt op hop] at hb
    -- lea -0x1f(%r12),%eax; cmp $1,%eax; ja
    xstep Hc
    have ea : gpr32 f3 0 = BitVec.ofNat 32 op - 31#32 := by
      unfold gpr32; xreg; rw [← g12x]; generalize G3[12]! = x; bv_omega
    xstep Hc
    rw [ea] at hzf hcf hsf hof
    xstep Hc
    have hk0 : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → (f3 .GPR)[i]! = Gr[i]! := by
      intro i hi a b c
      have : i ≠ 0 := by simp [calleeSaved] at hi; omega
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by omega)]; exact gk' i hi a b c
    split at hrip
    · rename_i hb4
      rw [xui_ja op hop] at hb4
      rw [xui_m_box op d e.i s (by omega) (by omega) (by omega) (by omega) (by omega)]; unfold xuiS2
      rw [hs1, hs2]
      iapply (xui_box (f := f3) (s := s2) (Gr := Gr) (k := d - 1) ⟨hcfg, hrip, by xuir h43, by xuir g3',
        by xuir g5', hk0⟩ (by omega) hsp hal hn8 (by omega) (by omega)
        (by omega) hpm) $$ Hc HP HW P1 P2 P3 Hr Hk
    rename_i hb4
    rw [xui_ja op hop, Classical.not_not] at hb4
    obtain ⟨b, hb5⟩ : ∃ b : Bool, op = if b then 31 else 32 := by
      rcases hb4 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    rw [hb5, xui_m_incdec]; unfold xuiS2; rw [hs1, hs2]
    iapply (xui_incdec (f := f3) (s := s2) (Gr := Gr) (k := d - 1) b ⟨hcfg, hrip, by xuir h43, by xuir g3',
      by xuir g5', hk0⟩ (by rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by decide), g12x, hb5]; cases b <;> rfl)
      (by omega) hsp hal hn8 (by omega) (by omega) (by omega) hpm) $$ Hc HP HW P1 P2 P3 Hr Hk
  rename_i hb
  rw [xui_gt op hop] at hb
  -- cmp $0x1b,%r12d; je
  have g12c : gpr32 f3 12 = BitVec.ofNat 32 op := by unfold gpr32; rw [hgpr]; exact g12x
  xstep Hc
  rw [g12c] at hzf hsf hof hcf
  xstep Hc
  split at hrip
  · rename_i hb2
    rw [xui_eq op 27 hop (by decide)] at hb2
    rw [hb2, xui_m_neg]; unfold xuiS2; rw [hs1, hs2]
    iapply (xui_neg (f := f3) (s := s2) (Gr := Gr) (k := d - 1) ⟨hcfg, hrip, by xuir h43, by xuir g3',
      by xuir g5', fun i hi a b c => by xuir (gk' i hi a b c)⟩ (by omega) hsp hal hn8 (by omega) (by omega)
      (by omega) hpm) $$ Hc HP HW P1 P2 P3 Hr Hk
  rename_i hb2
  rw [xui_eq op 27 hop (by decide)] at hb2
  -- cmp $0x1c,%r12d; jne
  have g12d : gpr32 f3 12 = BitVec.ofNat 32 op := by unfold gpr32; rw [hgpr]; exact g12x
  xstep Hc
  rw [g12d] at hzf hsf hof hcf
  xstep Hc
  split at hrip
  · rename_i hb3
    rw [xui_ne op 28 hop (by decide)] at hb3
    rw [xui_m_box op d e.i s hb3 hb2 (by omega) (by omega) (by omega)]; unfold xuiS2; rw [hs1, hs2]
    iapply (xui_box (f := f3) (s := s2) (Gr := Gr) (k := d - 1) ⟨hcfg, hrip, by xuir h43, by xuir g3',
      by xuir g5', fun i hi a b c => by xuir (gk' i hi a b c)⟩ (by omega) hsp hal hn8 (by omega) (by omega)
      (by omega) hpm) $$ Hc HP HW P1 P2 P3 Hr Hk
  rename_i hb3
  rw [xui_ne op 28 hop (by decide)] at hb3
  have hb3' : op = 28 := by omega
  rw [hb3', xui_m_not]; unfold xuiS2; rw [hs1, hs2]
  iapply (xui_not (f := f3) (s := s2) (Gr := Gr) (k := d - 1) ⟨hcfg, hrip, by xuir h43, by xuir g3',
    by xuir g5', fun i hi a b c => by xuir (gk' i hi a b c)⟩ (by omega) hsp hal hn8 (by omega) (by omega)
    (by omega) hpm) $$ Hc HP HW P1 P2 P3 Hr Hk
