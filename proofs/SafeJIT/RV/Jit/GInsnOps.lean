import SafeJIT.RV.Jit.GInsn

/-! `gen_insn`: the targets of the jump table (except the arithmetic ones). -/

set_option linter.unusedSimpArgs false

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem byte_bv (m : FnCode) (j : Nat) :
    BitVec.setWidth 64 (m.code.getD j 0) = BitVec.ofNat 64 (m.byte j) := by
  apply BitVec.eq_of_toNat_eq
  have := (m.code.getD j 0).isLt
  simp [FnCode.byte]

theorem byte_lt (m : FnCode) (j : Nat) : m.byte j < 256 := (m.code.getD j 0).isLt

theorem shl3_nat (k : Nat) : BitVec.ofNat 64 k <<< (3#6) = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, Nat.mul_mod]

theorem gi_const' {pc : Nat} {d : Int} {i : JIn} {s : JS} {v : BitVec 64}
    (h : i.consts.getD (i.fc.u16 (pc + 1)) 0 = v) :
    exec (genInsn pc 0 d) i s = (0, (exec (genConst v d) i s).2) := by
  rw [gi_const, h]

variable [G : EngineGS] [GDeps]

set_option hygiene false in
/-- Open a target lemma: the context, and the facts of `InstWF`. -/
macro "gi_pre" : tactic => `(tactic| (
  gi_open
  have hi0 := hi
  unfold FnCode.InstWF at hi
  simp only [hop] at hi
  obtain ⟨-, hsz, hpop, hdm, hdm', -, hcst, hloc, hglb, -⟩ := hi
  have hlen : e.fi.fc.len = e.fi.fc.code.length := rfl))

set_option hygiene false in
/-- The `GC` of the register file `z` at a call. -/
macro "gi_gc" : term => `(⟨by rfacts, by rfacts, by rfacts <;> bv_omega, by rfacts⟩)

set_option hygiene false in
/-- Read the `u16` operand at `pc + 1` (at `a5 = code + pc + 1`). -/
macro "gi_u16" : tactic => `(tactic| (
  ihave ⟨Hb1, -⟩ := bytesQ_read _ (pc + 1 + 1) e.fi.codeP (by omega) $$ Hcb
  ihave ⟨Hb0, -⟩ := bytesQ_read _ (pc + 1) e.fi.codeP (by omega) $$ Hcb
  sl_step Hc with Hb1
  all_goals try (rfacts; bv_omega)
  sl_step Hc with Hb0
  all_goals try (rfacts; bv_omega)))

set_option maxHeartbeats 16000000 in
theorem gi_tPop {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 1 d) : ⊢ giWP e Φ n y x f s pc 1 d &gen_insn+0xa8#64 := by
  gi_open
  sl_step Hc
  sl_step Hc
  sl_regs zr hzr
  rcarry hzr
  have hcl2 : Clobbers y zr giCl := by rret' giCl
  have hx2 : zr 2 = y 2 - 64#64 := by rfacts <;> bv_omega
  have hx10 : insnRes 0 (zr 10) := by rfacts <;> rfl
  iapply gi_epi (n := n) (Φ := Φ) (f := f) (gi_pop (d := (d : Int))) (by omega) hn' hc0.1 hcl2 hx2 hx10
    $$ [] Hs4 F4 F5 F6 F7 HW K
  unfold gP; iframe Hc HR HΦ Hfi

set_option maxHeartbeats 16000000 in
theorem gi_tDup {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 2 d) : ⊢ giWP e Φ n y x f s pc 2 d &gen_insn+0x334#64 := by
  gi_pre
  have hef : e.fi.fc.effect pc = (1, 2) := by gi_eff
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  sl_steps Hc
  gi_leaf (w_dup (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (d := d) (by omega) (by omega)
    gi_gc (by rfacts) hpop (by omega) (by rw [hfc]; omega) (by omega)), (gi_dup (s := s) (d := (d : Int)))

set_option maxHeartbeats 16000000 in
theorem gi_tDup2 {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 3 d) : ⊢ giWP e Φ n y x f s pc 3 d &gen_insn+0x1e0#64 := by
  gi_pre
  have hef : e.fi.fc.effect pc = (2, 4) := by gi_eff
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  sl_steps Hc
  gi_leaf (w_dup2 (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (d := d) (by omega) (by omega)
    gi_gc (by rfacts) hpop (by omega) (by rw [hfc]; omega) (by omega)), (gi_dup2 (s := s) (d := (d : Int)))

set_option maxHeartbeats 16000000 in
theorem gi_tRet {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 37 d) : ⊢ giWP e Φ n y x f s pc 37 d &gen_insn+0x2b0#64 := by
  gi_pre
  have hef : e.fi.fc.effect pc = (1, 0) := by gi_eff
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  sl_steps Hc
  gi_leaf (w_return (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (d := d) (by omega) (by omega)
    gi_gc (by rfacts) hpop (by omega) (by rw [hfc]; omega) hep (by omega)), (gi_ret (s := s) (d := (d : Int)))

set_option maxHeartbeats 16000000 in
theorem gi_tGetElem {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 39 d) : ⊢ giWP e Φ n y x f s pc 39 d &gen_insn+0x218#64 := by
  gi_pre
  have hef : e.fi.fc.effect pc = (2, 1) := by gi_eff
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  have hfb : fbAt e.i pc ≠ 0 := fun h => hFB ⟨by decide, h⟩
  sl_steps Hc
  gi_leaf (w_getElem (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (pc := pc) (d := d) (by omega)
    (by omega) gi_gc (by rfacts) (by rfacts) hpc hpop (by rw [hfc]; omega) (by omega) (by omega)),
    (gi_getelem (s := s) (d := (d : Int)) hfb)

set_option maxHeartbeats 16000000 in
theorem gi_tSetElem {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 40 d) : ⊢ giWP e Φ n y x f s pc 40 d &gen_insn+0x230#64 := by
  gi_pre
  have hef : e.fi.fc.effect pc = (3, 1) := by gi_eff
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  have hfb : fbAt e.i pc ≠ 0 := fun h => hFB ⟨by decide, h⟩
  sl_steps Hc
  gi_leaf (w_setElem (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (pc := pc) (d := d) (by omega)
    (by omega) gi_gc (by rfacts) (by rfacts) hpc hpop (by rw [hfc]; omega) (by omega) (by omega)),
    (gi_setelem (s := s) (d := (d : Int)) hfb)

set_option maxHeartbeats 16000000 in
theorem gi_tLen {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 41 d) : ⊢ giWP e Φ n y x f s pc 41 d &gen_insn+0x1a4#64 := by
  gi_pre
  have hef : e.fi.fc.effect pc = (1, 1) := by gi_eff
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  have hfb : fbAt e.i pc ≠ 0 := fun h => hFB ⟨by decide, h⟩
  sl_steps Hc
  gi_leaf (w_getLength (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (pc := pc) (d := d) (by omega)
    (by omega) gi_gc (by rfacts) (by rfacts) hpc hpop (by rw [hfc]; omega) (by omega) (by omega)),
    (gi_len (s := s) (d := (d : Int)) hfb)

set_option maxHeartbeats 16000000 in
theorem gi_tGetL {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 4 d) (x15 : x 15 = e.fi.codeP + BitVec.ofNat 64 (pc + 1)) :
    ⊢ giWP e Φ n y x f s pc 4 d &gen_insn+0x1f4#64 := by
  gi_pre
  have hef : e.fi.fc.effect pc = (0, 1) := by gi_eff
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  have hsz' : pc + 3 ≤ e.fi.fc.len := by simpa [opSize, opArgBytes] using hsz
  have hl' := hloc (Or.inl (by decide))
  gi_u16
  sl_steps Hc
  gi_leaf (w_getLocal (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (l := e.i.fc.u16 (pc + 1))
    (d := d) (by omega) gi_gc (by rfacts; rw [hfc, ← u16_bv]) (by rfacts)
    (by rw [hlt, hfc]; omega) (u16_lt _ _) (by omega) (by rw [hfc]; omega)),
    (gi_getl (s := s) (d := (d : Int)))

set_option maxHeartbeats 16000000 in
theorem gi_tSetL {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 5 d) (x15 : x 15 = e.fi.codeP + BitVec.ofNat 64 (pc + 1)) :
    ⊢ giWP e Φ n y x f s pc 5 d &gen_insn+0x1bc#64 := by
  gi_pre
  have hef : e.fi.fc.effect pc = (1, 0) := by gi_eff
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  have hsz' : pc + 3 ≤ e.fi.fc.len := by simpa [opSize, opArgBytes] using hsz
  have hl' := hloc (Or.inr (by decide))
  gi_u16
  sl_steps Hc
  gi_leaf (w_setLocal (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (l := e.i.fc.u16 (pc + 1))
    (d := d) (by omega) (by omega) gi_gc (by rfacts; rw [hfc, ← u16_bv]) (by rfacts) hpop
    (by rw [hlt, hfc]; omega) (u16_lt _ _) (by omega) (by rw [hfc]; omega) (by omega)),
    (gi_setl (s := s) (d := (d : Int)))

set_option maxHeartbeats 16000000 in
theorem gi_tGetG {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 6 d) (x15 : x 15 = e.fi.codeP + BitVec.ofNat 64 (pc + 1)) :
    ⊢ giWP e Φ n y x f s pc 6 d &gen_insn+0x248#64 := by
  gi_pre
  have hef : e.fi.fc.effect pc = (0, 1) := by gi_eff
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  have hsz' : pc + 3 ≤ e.fi.fc.len := by simpa [opSize, opArgBytes] using hsz
  gi_u16
  sl_steps Hc
  gi_leaf (w_getGlobal (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (g := e.i.fc.u16 (pc + 1))
    (d := d) (by omega) (by omega) gi_gc (by rfacts; rw [hfc, ← u16_bv]) (by rfacts) (u16_lt _ _)
    (by rw [hfc]; omega) (by omega) (by omega)),
    (gi_getg (s := s) (d := (d : Int)))

set_option maxHeartbeats 16000000 in
theorem gi_tSetG {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 7 d) (x15 : x 15 = e.fi.codeP + BitVec.ofNat 64 (pc + 1)) :
    ⊢ giWP e Φ n y x f s pc 7 d &gen_insn+0x26c#64 := by
  gi_pre
  have hef : e.fi.fc.effect pc = (1, 0) := by gi_eff
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  have hsz' : pc + 3 ≤ e.fi.fc.len := by simpa [opSize, opArgBytes] using hsz
  gi_u16
  sl_steps Hc
  gi_leaf (w_setGlobal (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (g := e.i.fc.u16 (pc + 1))
    (d := d) (by omega) (by omega) gi_gc (by rfacts; rw [hfc, ← u16_bv]) (by rfacts) (u16_lt _ _) hpop
    (by omega) (by rw [hfc]; omega) (by omega)),
    (gi_setg (s := s) (d := (d : Int)))

set_option maxHeartbeats 16000000 in
theorem gi_tJmp {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 33 d) (x15 : x 15 = e.fi.codeP + BitVec.ofNat 64 (pc + 1)) :
    ⊢ giWP e Φ n y x f s pc 33 d &gen_insn+0x290#64 := by
  gi_pre
  have hsz' : pc + 3 ≤ e.fi.fc.len := by simpa [opSize, opArgBytes] using hsz
  gi_u16
  sl_steps Hc
  gi_leaf (w_jtp (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (t := e.i.fc.u16 (pc + 1))
    (by omega) (by omega) gi_gc (by rfacts; rw [hfc, ← u16_bv])
    (by rw [hfc]; exact iwf_tgt hi0 (.inl (by rw [hop]; rfl))) (by omega) hF),
    (gi_jmp (s := s) (d := (d : Int)))

set_option maxHeartbeats 16000000 in
theorem gi_tNewArr {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 38 d) (x15 : x 15 = e.fi.codeP + BitVec.ofNat 64 (pc + 1)) :
    ⊢ giWP e Φ n y x f s pc 38 d &gen_insn+0x2c4#64 := by
  gi_pre
  have hef : e.fi.fc.effect pc = (e.fi.fc.u16 (pc + 1), 1) := by gi_eff
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  have hsz' : pc + 3 ≤ e.fi.fc.len := by simpa [opSize, opArgBytes] using hsz
  gi_u16
  sl_steps Hc
  gi_leaf (w_newArray (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (m := e.i.fc.u16 (pc + 1))
    (d := d) (by omega) (by omega) gi_gc (by rfacts; rw [hfc, ← u16_bv]) (by rfacts) (by rw [hfc]; omega)
    (by rw [hfc]; omega) (by rw [hfc]; omega) (by omega)),
    (gi_newarr (s := s) (d := (d : Int)))

set_option maxHeartbeats 16000000 in
theorem gi_tCall {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 36 d) (x15 : x 15 = e.fi.codeP + BitVec.ofNat 64 (pc + 1)) :
    ⊢ giWP e Φ n y x f s pc 36 d &gen_insn+0x2e8#64 := by
  gi_pre
  have hef : e.fi.fc.effect pc = (e.fi.fc.byte (pc + 1) + 1, 1) := by gi_eff
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  have hsz' : pc + 2 ≤ e.fi.fc.len := by simpa [opSize, opArgBytes] using hsz
  ihave ⟨Hb0, -⟩ := bytesQ_read _ (pc + 1) e.fi.codeP (by omega) $$ Hcb
  sl_step Hc with Hb0
  all_goals try (rfacts; bv_omega)
  sl_steps Hc
  gi_leaf (w_call (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (argc := e.i.fc.byte (pc + 1))
    (d := d) (by omega) (by omega) gi_gc (by rfacts; rw [hfc, ← byte_bv]) (by rfacts) (by rw [hfc]; omega)
    (byte_lt _ _) (by rw [hfc]; omega) (by rw [hfc]; omega) (by omega)),
    (gi_call (s := s) (d := (d : Int)))

set_option maxHeartbeats 16000000 in
theorem gi_tCond {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc op d : Nat}
    (ho : op = 34 ∨ op = 35)
    (h : GiH e n y x s pc op d) (x15 : x 15 = e.fi.codeP + BitVec.ofNat 64 (pc + 1)) :
    ⊢ giWP e Φ n y x f s pc op d &gen_insn+0x164#64 := by
  gi_pre
  have hef : e.fi.fc.effect pc = (1, 0) := by rcases ho with rfl | rfl <;> gi_eff
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  have hsz' : pc + 3 ≤ e.fi.fc.len := by rcases ho with rfl | rfl <;> simpa [opSize, opArgBytes] using hsz
  have hfb : fbAt e.i pc ≠ 0 := fun h => hFB ⟨by rcases ho with rfl | rfl <;> decide, h⟩
  gi_u16
  sl_steps Hc
  gi_leaf (w_condJump (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (pc := pc) (op := op) (d := d)
    (t := e.i.fc.u16 (pc + 1)) (by omega) (by omega) gi_gc (by rfacts) (by rfacts) (by rfacts)
    (by rfacts; rw [hfc, ← u16_bv]) hpc (by omega) (u16_lt _ _)
    (by rw [hfc]; exact iwf_tgt hi0 (.inr (by rw [hop]; rcases ho with rfl | rfl <;> decide))) hpop (by rw [hfc]; omega) (by omega)
    (by omega) hF),
    (gi_cj (s := s) (d := (d : Int)) ho hfb)

set_option maxHeartbeats 16000000 in
theorem gi_tConst {e : GEnv} {Φ : Byte → IP} {n : Nat} {y x f : Nat → BitVec 64} {s : JS} {pc d : Nat}
    (h : GiH e n y x s pc 0 d) (x15 : x 15 = e.fi.codeP + BitVec.ofNat 64 (pc + 1)) :
    ⊢ giWP e Φ n y x f s pc 0 d &gen_insn+0x300#64 := by
  gi_pre
  have hef : e.fi.fc.effect pc = (0, 1) := by gi_eff
  rw [hef] at hpop hdm'
  dsimp only at hpop hdm'
  have hsz' : pc + 3 ≤ e.fi.fc.len := by simpa [opSize, opArgBytes] using hsz
  ihave %hro := gRo_pure $$ Hfi
  have hk : e.fi.fc.u16 (pc + 1) < e.fi.consts.length := by
    have := hcst (by decide); rw [hro.2]; exact this
  ihave ⟨%hal, #Hcsp, #Hk⟩ := gRo_const hk $$ Hfi
  gi_u16
  sl_step Hc with Hcsp
  all_goals try ((try rfacts); have := e.hfp; bv_omega)
  sl_steps Hc
  sl_step Hc with Hk
  all_goals try ((try rfacts); rw [u16_bv e.fi.fc (pc + 1), shl3_nat])
  sl_steps Hc
  gi_leaf (w_const (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (d := d) (by omega)
    gi_gc (by rfacts) (by rw [hfc]; omega) (by omega)),
    (gi_const' (pc := pc) (s := s) (d := (d : Int)) (v := e.fi.consts[e.fi.fc.u16 (pc + 1)])
      (by rw [hcs, hfc]; simp [List.getD_eq_getElem?_getD, hk]))

end SafeJIT.Jit
