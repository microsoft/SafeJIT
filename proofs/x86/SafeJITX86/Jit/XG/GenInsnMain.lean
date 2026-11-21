import SafeJITX86.Jit.XG.GenInsnArith

/-! `gen_insn` (`src/x86_64/jit.c`): the prologue, the feedback check, the dispatch, and
`gen_insn_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Pure facts from `CodeWF` -/

section
variable {m : FnCode} {pc k : Nat}

theorem xgins_wf (hw : m.CodeWF) (hd : (k : Int) = m.depthAt pc) : m.InstWF pc k := by
  have := hw.2.2.2.2.2 pc (by rw [← hd]; omega)
  rw [← hd] at this; simpa using this

theorem xgins_dlt {t : Nat} {x : Nat} (h : m.depthAt t = (x : Int)) : t < m.len := by
  unfold FnCode.depthAt at h; split at h
  · assumption
  · omega

/-- The target of a jump is in the code. -/
theorem xgins_tgt (hi : m.InstWF pc k) (hj : m.byte pc = 33 ∨ m.byte pc = 34 ∨ m.byte pc = 35) :
    m.u16 (pc + 1) < m.len := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hjt, -⟩ := hi
  exact xgins_dlt (hjt (by simp only [Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE]; omega))

/-- The conditional jump after a comparison. -/
theorem xgins_fz {op : Nat} (hw : m.CodeWF) (hi : m.InstWF pc k) (hop : op = m.byte pc) (hlt : pc + opSize op < m.len)
    (hb : m.byte (pc + opSize op) = 34 ∨ m.byte (pc + opSize op) = 35) :
    pc + opSize op + 2 < m.len ∧ m.u16 (pc + opSize op + 1) < m.len := by
  subst hop
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hnx⟩ := hi
  have h0 := hnx hlt
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le h0
  have hi' := xgins_wf hw hx.symm
  have ht := xgins_tgt hi' (by omega)
  obtain ⟨-, hs, -⟩ := hi'
  have : opSize (m.byte (pc + opSize (m.byte pc))) = 3 := by
    rcases hb with h | h <;> rw [h] <;> rfl
  omega

/-- The stack effect of the instruction `op` at `pc`. -/
theorem xgins_eff {op : Nat} (hop : op = m.byte pc) : m.effect pc =
    (if op = 0 ∨ op = 4 ∨ op = 6 then (0, 1)
    else if op = 1 ∨ op = 5 ∨ op = 7 ∨ op = 34 ∨ op = 35 ∨ op = 37 then (1, 0)
    else if op = 2 then (1, 2) else if op = 3 then (2, 4)
    else if 8 ≤ op ∧ op ≤ 26 then (2, 1) else if op = 33 then (0, 0)
    else if op = 36 then (m.byte (pc + 1) + 1, 1) else if op = 38 then (m.u16 (pc + 1), 1)
    else if op = 39 then (2, 1) else if op = 40 then (3, 1) else if op = 42 then (0, 1)
    else if op = 44 then (2, 1) else (1, 1)) := by
  unfold FnCode.effect
  rw [← hop]
  rfl

end

theorem xgins_u16_lt (m : FnCode) (i : Nat) : m.u16 i < 2 ^ 16 := by
  unfold FnCode.u16 FnCode.byte
  have := (m.code.getD i 0).isLt; have := (m.code.getD (i + 1) 0).isLt; omega

theorem xgins_byte_lt (m : FnCode) (i : Nat) : m.byte i < 256 := by
  unfold FnCode.byte; exact (m.code.getD i 0).isLt

theorem xgins_al {sp : Addr} (h : sp.toNat % 16 = 8) (_hs : 64 ≤ sp.toNat) : (sp - 64).toNat % 16 = 8 := by
  bv_omega

theorem xgins_jt_ar (op : Nat) (h1 : 8 ≤ op) (h2 : op ≤ 32) :
    BitVec.ofNat 64 (xginsJt.getD op 0) = 0x410ef0#64 := by
  have : ∀ op < 33, 8 ≤ op → BitVec.ofNat 64 (xginsJt.getD op 0) = 0x410ef0#64 := by decide
  exact this op (by omega) h1

theorem xgins_xgc {e : XGEnv} {f1 : Regs} {X sp : Addr} (hc1 : Cfg f1) (hr1 : f1 .RIP = X)
    (h41 : (f1 .GPR)[4]! = sp - 64) (hal : sp.toNat % 16 = 8) (hs : 64 ≤ sp.toNat)
    (h71 : (f1 .GPR)[7]! = e.j) : XGC e f1 X :=
  ⟨hc1, hr1, by rw [h41]; exact xgins_al hal hs, h71⟩

/-! ## The dispatch through the jump table -/

variable [G : EngineGS]
variable [SafeJIT.Holds gen_obj_op_spec.Stmt] [SafeJIT.Holds deopt_if_spec.Stmt]
  [SafeJIT.Holds gen_binop_spec.Stmt] [SafeJIT.Holds gen_cond_jump_spec.Stmt]
  [SafeJIT.Holds gen_unop_spec.Stmt] [SafeJIT.Holds gen_get_length_spec.Stmt]
  [SafeJIT.Holds gen_set_local_spec.Stmt] [SafeJIT.Holds gen_dup2_spec.Stmt]
  [SafeJIT.Holds gen_get_local_spec.Stmt] [SafeJIT.Holds gen_get_elem_spec.Stmt]
  [SafeJIT.Holds gen_set_elem_spec.Stmt] [SafeJIT.Holds gen_get_global_spec.Stmt]
  [SafeJIT.Holds gen_set_global_spec.Stmt] [SafeJIT.Holds jump_to_pc_if_spec.Stmt]
  [SafeJIT.Holds gen_return_spec.Stmt] [SafeJIT.Holds gen_new_array_spec.Stmt]
  [SafeJIT.Holds gen_call_spec.Stmt] [SafeJIT.Holds gen_const_spec.Stmt]
  [SafeJIT.Holds gen_dup_spec.Stmt]

set_option maxHeartbeats 64000000 in
/-- After `jmp *0x4197f8(,%r8,8)` (`op < 42`, no deopt). -/
theorem xgins_disp {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {R : Nat × Jit.JS}
    {pc op k : Nat}
    (hn : 64 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = BitVec.ofNat 64 (xginsJt.getD op 0))
    (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hpm : pm.r = true)
    (h0 : (f .GPR)[0]! = e.fp) (h1 : (f .GPR)[1]! = e.fi.codeP + BitVec.ofNat 64 (pc + 1))
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 pc)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (opArgBytes op))
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 (k : Int)) (h7 : (f .GPR)[7]! = e.j)
    (h9 : (f .GPR)[9]! = e.fi.codeP)
    (hop42 : op < 42) (hop : op = e.fi.fc.byte pc) (hcw : e.fi.fc.CodeWF) (hi : e.fi.fc.InstWF pc k)
    (hpc : pc < e.fi.fc.len)
    (hfb : ¬(Jit.collectsFeedback op ∧ Jit.fbAt e.i pc = 0))
    (ht : R = Jit.jexec (Jit.genInsn pc op k) e.i s)
    (hl : s.buf.length + 8192 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) :
    ⊢ codeAt 0x410e50#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hs64 : 64 ≤ sp.toNat := by omega
  have hlen := e.hlen
  have hi' := hi
  obtain ⟨-, hsz, hpop, hdm, hd', -, hkc, hlo, hgl, -, -, -⟩ := hi'
  rw [← hop] at hsz hkc hlo hgl
  rw [xgins_eff hop] at hpop hd'
  have hcases : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨
      (8 ≤ op ∧ op ≤ 32) ∨ op = 33 ∨ op = 34 ∨ op = 35 ∨ op = 36 ∨ op = 37 ∨ op = 38 ∨ op = 39 ∨
      op = 40 ∨ op = 41 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hA | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · -- CONST
    simp at hpop hd'
    have hk := hkc rfl
    iintro #Hc #HP HW Hf
    ihave #Hfn := gP_fn $$ HP
    ihave %hro := xgins_fnro $$ Hfn
    iapply (xgins_constop (m := Jit.genConst (e.fi.consts.getD (e.fi.fc.u16 (pc + 1)) 0) k) (r := noRes)
      (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm h0 h1 h6 h7 (by unfold opSize at hsz; simp [opArgBytes] at hsz; omega)
      (by rw [hro.2.2.1]; exact hk)
      (by rw [ht, Jit.xgins_m_const pc k e.i s hfb, e.hconsts, e.hfc]) ?_) $$ Hc HP HW Hf
    intro f1 hc1 hr1 h41 h71 h61 h21
    exact gen_const_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (d := k)
      (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega)
      (by rw [h61, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl) h21 (by omega) (by omega) (by omega)
  · -- POP
    rw [ht, Jit.xgins_m_pop pc k e.i s hfb]
    iintro #Hc #HP HW Hf
    iapply (xgins_post (R := (0, s)) (by omega) hcfg (by rw [hrip]; decide) h4 hsp hs8 h15 hpm rfl) $$ Hc HW Hf
  · -- DUP
    simp at hpop hd'
    refine xgins_call (m := Jit.genDup k) (r := noRes) (c := 0x411062#64) (X := &gen_dup#64)
      (by simp [xginsCalls]) (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm
      (by rw [ht, Jit.xgins_m_dup pc k e.i s hfb]) ?_
    intro f1 hc1 hr1 h41 hk1
    exact gen_dup_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (d := k)
      (xgins_xgc hc1 hr1 h41 hal hs64 (by rw [hk1 7 (by decide)]; exact h7)) (by omega)
      (by rw [hk1 6 (by decide)]; exact h6) (by omega) (by omega) (by omega)
  · -- DUP2
    simp at hpop hd'
    refine xgins_call (m := Jit.genDup2 k) (r := noRes) (c := 0x410f9b#64) (X := &gen_dup2#64)
      (by simp [xginsCalls]) (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm
      (by rw [ht, Jit.xgins_m_dup2 pc k e.i s hfb]) ?_
    intro f1 hc1 hr1 h41 hk1
    exact gen_dup2_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (d := k)
      (xgins_xgc hc1 hr1 h41 hal hs64 (by rw [hk1 7 (by decide)]; exact h7)) (by omega)
      (by rw [hk1 6 (by decide)]; exact h6) (by omega) (by omega) (by omega)
  · -- GET_LOCAL
    simp at hpop hd'
    refine xgins_u16 (m := Jit.genGetLocal (e.fi.fc.u16 (pc + 1)) k) (r := noRes) (T := 0x410fa7#64)
      (c := 0x410fae#64) (X := &gen_get_local#64)
      (by simp [xginsU16]) (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm h1 h6 h7
      (by have : opSize 4 = 3 := rfl; omega)
      (by rw [ht, Jit.xgins_m_getLocal pc k e.i s hfb, e.hfc]) ?_
    intro f1 hc1 hr1 h41 h71 h61 h21
    exact gen_get_local_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (d := k)
      (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega) h61 h21 (hlo (Or.inl rfl)) (by omega) (by omega) (by omega)
  · -- SET_LOCAL
    simp at hpop hd'
    refine xgins_u16 (m := Jit.genSetLocal (e.fi.fc.u16 (pc + 1)) k) (r := noRes) (T := 0x410f88#64)
      (c := 0x410f8f#64) (X := &gen_set_local#64)
      (by simp [xginsU16]) (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm h1 h6 h7
      (by have : opSize 5 = 3 := rfl; omega)
      (by rw [ht, Jit.xgins_m_setLocal pc k e.i s hfb, e.hfc]) ?_
    intro f1 hc1 hr1 h41 h71 h61 h21
    exact gen_set_local_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (d := k)
      (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega) h61 h21 (hlo (Or.inr rfl)) (by omega) (by omega) (by omega)
  · -- GET_GLOBAL
    simp at hpop hd'
    refine xgins_u16 (m := Jit.genGetGlobal (e.fi.fc.u16 (pc + 1)) k) (r := noRes) (T := 0x410fda#64)
      (c := 0x410fe1#64) (X := &gen_get_global#64)
      (by simp [xginsU16]) (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm h1 h6 h7
      (by have : opSize 6 = 3 := rfl; omega)
      (by rw [ht, Jit.xgins_m_getGlobal pc k e.i s hfb, e.hfc]) ?_
    intro f1 hc1 hr1 h41 h71 h61 h21
    exact gen_get_global_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (d := k)
      (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega) h61 h21 (xgins_u16_lt _ _) (by omega) (by omega) (by omega)
  · -- SET_GLOBAL
    simp at hpop hd'
    refine xgins_u16 (m := Jit.genSetGlobal (e.fi.fc.u16 (pc + 1)) k) (r := noRes) (T := 0x410fed#64)
      (c := 0x410ff4#64) (X := &gen_set_global#64)
      (by simp [xginsU16]) (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm h1 h6 h7
      (by have : opSize 7 = 3 := rfl; omega)
      (by rw [ht, Jit.xgins_m_setGlobal pc k e.i s hfb, e.hfc]) ?_
    intro f1 hc1 hr1 h41 h71 h61 h21
    exact gen_set_global_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (d := k)
      (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega) h61 h21 (xgins_u16_lt _ _) (by omega) (by omega) (by omega)
  · -- the arithmetic operations
    have hpa : (op ≤ 26 → 2 ≤ k) ∧ 1 ≤ k := by
      refine ⟨fun h => ?_, ?_⟩ <;> revert hpop <;> (repeat' split) <;> intro hp <;> dsimp only at hp <;> omega
    refine xgins_arith (pc := pc) (op := op) (d := k) (by omega) hcfg (by rw [hrip, xgins_jt_ar op hA.1 hA.2]) h4 hsp hs8
      h15 hpm h0 h9 h2 h3 h5 h6 h7 hA hsz hfb ht ?_ ?_ ?_ hlen
    · intro h27 f1 hc1 hr1 h41 h71 h61 h21 h11
      exact gen_unop_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (pc := pc) (op := op) (d := k)
        (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega) h61 h21 h11 hpc (by omega) (by omega) (by omega) (by omega)
    · intro h26 br f1 hc1 hr1 h41 h71 h61 h21 h11 hbr hbr2
      refine gen_binop_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (pc := pc) (op := op) (d := k)
        (br := br) (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega) h61 h21 h11 hbr hpc (by omega) (by have := hpa.1 h26; omega)
        (by omega) ?_ (by omega) hF
      intro b hb
      rcases hbr2 with rfl | ⟨-, hlt, hnop, -, rfl⟩
      · cases hb
      · cases hb
        exact ⟨hnop, (xgins_fz hcw hi hop hlt hnop).2⟩
    · intro _ hlt hnop
      exact (xgins_fz hcw hi hop hlt hnop).1
  · -- JMP
    simp at hpop hd'
    refine xgins_jmp (m := Jit.jumpToPcIf none (e.fi.fc.u16 (pc + 1))) (r := noRes) (pc := pc)
      (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm h1 h7
      (by have : opSize 33 = 3 := rfl; omega)
      (by rw [ht, Jit.xgins_m_jmp pc k e.i s hfb, e.hfc]) ?_
    intro f1 hc1 hr1 h41 h71 h61 h21
    exact jump_to_pc_if_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (cc := none)
      (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega) h61 h21 (by simp) (xgins_tgt hi (by omega)) (by omega) hF
  · -- JMP_IF_FALSE
    simp at hpop hd'
    refine xgins_cond (m := Jit.genCondJump pc 34 k (e.fi.fc.u16 (pc + 1))) (r := noRes) (pc := pc) (op := 34)
      (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm h1 h2 h3 h6 h7
      (by have : opSize 34 = 3 := rfl; omega)
      (by rw [ht, Jit.xgins_m_cond pc k e.i s 34 (Or.inl rfl) hfb, e.hfc]) ?_
    intro f1 hc1 hr1 h41 h71 h61 h21 h11 h81
    exact gen_cond_jump_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s)
      (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega) h61 h21 h11 h81 hpc (by omega) (by omega) (by omega)
      (xgins_tgt hi (by omega)) (by omega) hF
  · -- JMP_IF_TRUE
    simp at hpop hd'
    refine xgins_cond (m := Jit.genCondJump pc 35 k (e.fi.fc.u16 (pc + 1))) (r := noRes) (pc := pc) (op := 35)
      (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm h1 h2 h3 h6 h7
      (by have : opSize 35 = 3 := rfl; omega)
      (by rw [ht, Jit.xgins_m_cond pc k e.i s 35 (Or.inr rfl) hfb, e.hfc]) ?_
    intro f1 hc1 hr1 h41 h71 h61 h21 h11 h81
    exact gen_cond_jump_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s)
      (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega) h61 h21 h11 h81 hpc (by omega) (by omega) (by omega)
      (xgins_tgt hi (by omega)) (by omega) hF
  · -- CALL
    simp at hpop hd'
    refine xgins_callop (m := Jit.genCall (e.fi.fc.byte (pc + 1)) k) (r := noRes) (pc := pc)
      (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm h1 h6 h7
      (by have : opSize 36 = 2 := rfl; omega)
      (by rw [ht, Jit.xgins_m_call pc k e.i s hfb, e.hfc]) ?_
    intro f1 hc1 hr1 h41 h71 h61 h21
    exact gen_call_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (d := k)
      (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega) h61 h21 (xgins_byte_lt _ _) (by omega) (by omega) (by omega)
  · -- RETURN
    simp at hpop hd'
    refine xgins_call (m := Jit.genReturn k) (r := noRes) (c := 0x411014#64) (X := &gen_return#64)
      (by simp [xginsCalls]) (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm
      (by rw [ht, Jit.xgins_m_return pc k e.i s hfb]) ?_
    intro f1 hc1 hr1 h41 hk1
    exact gen_return_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (d := k)
      (xgins_xgc hc1 hr1 h41 hal hs64 (by rw [hk1 7 (by decide)]; exact h7)) (by omega)
      (by rw [hk1 6 (by decide)]; exact h6) (by omega) (by omega) (by omega)
  · -- NEW_ARRAY
    simp at hpop hd'
    refine xgins_u16 (m := Jit.genNewArray (e.fi.fc.u16 (pc + 1)) k) (r := noRes) (T := 0x411020#64)
      (c := 0x411027#64) (X := &gen_new_array#64)
      (by simp [xginsU16]) (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm h1 h6 h7
      (by have : opSize 38 = 3 := rfl; omega)
      (by rw [ht, Jit.xgins_m_newArray pc k e.i s hfb, e.hfc]) ?_
    intro f1 hc1 hr1 h41 h71 h61 h21
    exact gen_new_array_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (d := k)
      (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega) h61 h21 (xgins_u16_lt _ _) (by omega) (by omega) (by omega)
      (by omega)
  · -- GET_ELEM
    simp at hpop hd'
    refine xgins_dpc (m := Jit.genGetElem pc k) (r := noRes) (T := 0x410fba#64) (c := 0x410fbe#64)
      (X := &gen_get_elem#64) (by simp [xginsDpc]) (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm h3 h6 h7
      (by rw [ht, Jit.xgins_m_getElem pc k e.i s hfb]) ?_
    intro f1 hc1 hr1 h41 h71 h61 h21
    exact gen_get_elem_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (d := k)
      (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega) h61 h21 hpc (by omega) (by omega) (by omega)
  · -- SET_ELEM
    simp at hpop hd'
    refine xgins_dpc (m := Jit.genSetElem pc k) (r := noRes) (T := 0x410fca#64) (c := 0x410fce#64)
      (X := &gen_set_elem#64) (by simp [xginsDpc]) (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm h3 h6 h7
      (by rw [ht, Jit.xgins_m_setElem pc k e.i s hfb]) ?_
    intro f1 hc1 hr1 h41 h71 h61 h21
    exact gen_set_elem_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (d := k)
      (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega) h61 h21 hpc (by omega) (by omega) (by omega)
  · -- GET_LENGTH
    simp at hpop hd'
    refine xgins_dpc (m := Jit.genGetLength pc k) (r := noRes) (T := 0x410f78#64) (c := 0x410f7c#64)
      (X := &gen_get_length#64) (by simp [xginsDpc]) (by omega) hcfg (by rw [hrip]; rfl) h4 hsp hs8 h15 hpm h3 h6 h7
      (by rw [ht, Jit.xgins_m_getLength pc k e.i s hfb]) ?_
    intro f1 hc1 hr1 h41 h71 h61 h21
    exact gen_get_length_spec (e := e) (Φ := Φ) (E := E) (n := n - 8) (f := f1) (s := s) (d := k)
      (xgins_xgc hc1 hr1 h41 hal hs64 h71) (by omega) h61 h21 hpc (by omega) (by omega) (by omega)

end SafeJIT.X86.Sep
