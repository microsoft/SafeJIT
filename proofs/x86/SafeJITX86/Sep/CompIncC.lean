/-
`increment` (`0x4024d0`): `++`/`--` on an element or a property (kind `3`/`4`) (`0x40259f`).
-/
import SafeJITX86.Sep.CompIncB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

/-- The stack depths along `increment` on an element (`kd = 3`, after `emit_op_effect(3, 2, 4)`)
or a property (`kd = 4`, after `emit_op_effect(2, 1, 2)`). -/
theorem xinc34_sp {e : Em} {kd : BitVec 32} {op po pu i b : Nat}
    (hK : (kd = 3#32 ∧ op = 3 ∧ po = 2 ∧ pu = 4 ∧ 2 ≤ e.sp) ∨
      (kd = 4#32 ∧ op = 2 ∧ po = 1 ∧ pu = 2 ∧ 1 ≤ e.sp)) :
    po ≤ e.sp ∧ pu ≤ 4 ∧ op < 256 ∧ (kd = 3#32 → 2 ≤ (e.emitOpEffect op po pu).sp) ∧
      (kd = 4#32 → 1 ≤ (e.emitOpEffect op po pu).sp) ∧
      1 ≤ (lvLoad (e.emitOpEffect op po pu) kd i).sp ∧
      1 ≤ ((lvLoad (e.emitOpEffect op po pu) kd i).emitOpEffect (32 - b) 1 1).sp ∧
      (kd = 3#32 → 3 ≤ ((lvLoad (e.emitOpEffect op po pu) kd i).emitOpEffect (32 - b) 1 1).sp) ∧
      (kd = 4#32 → 2 ≤ ((lvLoad (e.emitOpEffect op po pu) kd i).emitOpEffect (32 - b) 1 1).sp) ∧
      1 ≤ (lvStore ((lvLoad (e.emitOpEffect op po pu) kd i).emitOpEffect (32 - b) 1 1) kd i).sp := by
  rcases hK with ⟨rfl, rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl, h⟩
  · refine ⟨h, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      (try simp_all (config := { decide := true }) [lvLoad, lvStore, emitIns_sp, xeOE_sp]) <;> omega
  · refine ⟨h, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      (try simp only [lvLoad, lvStore]) <;>
      (try simp (config := { decide := true }) only [if_true, if_false]) <;> (try split) <;>
      (try simp_all (config := { decide := true }) [emitIns_sp, xeOE_sp, Em.emitOpEffect]) <;> omega

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {s : Addr} {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.store_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x40259f`: `++`/`--` on an element or a property: `emit_op_effect(c, op, po, pu)`,
`load_lv(c, lv)`, `emit_op(c, 32 - b)`, `store_lv(c, lv)`, then return (prefix) or tail-call
`emit_op(c, 31 + b)` (postfix). -/
theorem inc_B (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hsl : 1984 ≤ G0[4]!.toNat)
    {e0 : Em} {kd : BitVec 32} {op po pu i b : Nat} {pre : Bool} {P : Prop} (hP : P) (hb : b ≤ 1)
    (hi16 : i < 2 ^ 16) (hk : G0[6]!.extractLsb' 0 32 = kd)
    (hi : G0[6]!.extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hK : (kd = 3#32 ∧ op = 3 ∧ po = 2 ∧ pu = 4 ∧ 2 ≤ e0.sp) ∨
      (kd = 4#32 ∧ op = 2 ∧ po = 1 ∧ pu = 2 ∧ 1 ≤ e0.sp))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40259f#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 40) (hG : IncG G0 (f .GPR) b pre)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 po)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 pu) :
    ⊢ codeAt 0x4024d0#64 incCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ cpVarsF fa -∗
      slots (G0[4]! - 1976) 242 -∗ rtWorld -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗
      emAt s e0 -∗ lvCs s e0 -∗
      incFr E Φ ra dq' pm' G0 (incQ P fa s G0 (if pre then
        lvStore ((lvLoad (e0.emitOpEffect op po pu) kd i).emitOpEffect (32 - b) 1 1) kd i else
        (lvStore ((lvLoad (e0.emitOpEffect op po pu) kd i).emitOpEffect (32 - b) 1 1) kd i).emitOpEffect
          (31 + b) 1 1)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := xinc34_sp (i := i) (b := b) hK
  iintro #Hc #HC #HΦ #HPN HV Hs HW Hfs HE Hcs HF
  icases HF with ⟨H14, H13, H12, H5, H3, Hra, K⟩
  generalize hG' : f .GPR = Gr at *
  -- emit_op_effect(c, op, po, pu)
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := G0[4]! - 48) 241 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hsp, Hs⟩ := (slots_split (b := G0[4]! - 1888) 11 230 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (G0[4]! - 48) w0]
  xstep Hc
  have hs48 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 48 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4025a7#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : IncG G0 (f .GPR) b pre := by incg
  have c4 : (f .GPR)[4]! = G0[4]! - 48 := by xreg; exact hs48
  have c7 : (f .GPR)[7]! = G0[7]! := by xreg; exact hG.1
  have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := e0) (op := op) (pops := po)
    (pushes := pu) hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) (by xreg; exact h6)
    (by xreg; exact h2) (by xreg; exact h1) q3 q1 q2
  rw [c4, c7, show (G0[4]! - 48 - 1840 : BitVec 64) = G0[4]! - 1888 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW Hfs HE S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨-, Hs, HW, HV, Hfs, HE⟩ S0
  subst hra1
  clear M
  have hG2 : IncG G0 (f2 .GPR) b pre := hG1.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 40 := by rw [h42]; bv_omega
  clear hk2 hgpr h42 c4 c7 hG1 hcfg hrip h1 h2 h6
  generalize hG2' : f2 .GPR = G2 at *
  ihave Hs := slots_cat 11 230 (by bv_omega) $$ Hsp Hs
  -- load_lv(c, lv)
  ihave S0 := p_slot_of_qword $$ S0
  ihave ⟨⟨%w1, S0⟩, -⟩ := slots_succ.1 $$ S0
  rw [ptsN_eq_bytes 8 (G0[4]! - 48) w1]
  xstep Hc
  xstep Hc
  have hs48 : G2[4]! - (8 : BitVec 64) = G0[4]! - 48 := by rw [g4]; bv_omega
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4025b2#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs48])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have hG1 : IncG G0 (f2 .GPR) b pre := by incg
  have c4 : (f2 .GPR)[4]! = G0[4]! - 48 := by xreg; exact hs48
  have c7 : (f2 .GPR)[7]! = G0[7]! := by xreg; exact hG2.1
  have c6 : (f2 .GPR)[6]! = G0[6]! := by xreg; exact hG2.2.1
  ihave Hcs := lvCs_mono (s := s) (e := e0) (e' := e0.emitOpEffect op po pu) rfl rfl $$ Hcs
  have M := load_lv_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e0.emitOpEffect op po pu) (kd := kd) (i := i) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) (by rw [c6]; exact hk) (by rw [c6]; exact hi) hi16
    q4 q5
  rw [c4, c7, show (G0[4]! - 48 - 1928 : BitVec 64) = G0[4]! - 1976 by bv_omega] at M
  iapply M $$ HC HΦ HPN Hcs HV Hs HW Hfs HE S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs, HW, HV, Hfs, HE, Hcs⟩ S0
  subst hra2
  clear M
  have hG3 : IncG G0 (f3 .GPR) b pre := hG1.ret hk3
  have g4 : (f3 .GPR)[4]! = G0[4]! - 40 := by rw [h43]; bv_omega
  clear hk3 hgpr h43 c4 c6 c7 hG1 hG2 hcfg hrip
  generalize hG3' : f3 .GPR = G3 at *
  -- emit_op(c, 32 - b)
  ihave ⟨Hsp, Hs⟩ := (slots_split (b := G0[4]! - 1896) 10 231 (by bv_omega)).1 $$ Hs
  ihave S0 := p_slot_of_qword $$ S0
  ihave ⟨⟨%w2, S0⟩, -⟩ := slots_succ.1 $$ S0
  rw [ptsN_eq_bytes 8 (G0[4]! - 48) w2]
  xstep Hc
  xstep Hc
  have hs48 : G3[4]! - (8 : BitVec 64) = G0[4]! - 48 := by rw [g4]; bv_omega
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x4025bd#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra3)
  all_goals try (rw [hs48])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have hG1 : IncG G0 (f3 .GPR) b pre := by incg
  have c4 : (f3 .GPR)[4]! = G0[4]! - 48 := by xreg; exact hs48
  have c7 : (f3 .GPR)[7]! = G0[7]! := by xreg; exact hG3.1
  have c6 : (f3 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (32 - b) := by
    xreg
    simp only [gpr32, hG3']
    rw [hG3.2.2.2.2.1]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide
  have M := emit_op_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := lvLoad (e0.emitOpEffect op po pu) kd i)
    (op := 32 - b) hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) c6 (by omega)
    (by rw [(xcp_inc hb).1]; exact q6)
  rw [c4, c7, show (G0[4]! - 48 - 1848 : BitVec 64) = G0[4]! - 1896 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW Hfs HE S0
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨-, Hs, HW, HV, Hfs, HE⟩ S0
  subst hra3
  clear M
  rw [(xcp_inc hb).1, (xcp_inc hb).2.1]
  have hG4 : IncG G0 (f4 .GPR) b pre := hG1.ret hk4
  have g4 : (f4 .GPR)[4]! = G0[4]! - 40 := by rw [h44]; bv_omega
  clear hk4 hgpr h44 c4 c6 c7 hG1 hG3 hcfg hrip
  generalize hG4' : f4 .GPR = G4 at *
  ihave Hs := slots_cat 10 231 (by bv_omega) $$ Hsp Hs
  -- store_lv(c, lv)
  ihave S0 := p_slot_of_qword $$ S0
  ihave ⟨⟨%w3, S0⟩, -⟩ := slots_succ.1 $$ S0
  rw [ptsN_eq_bytes 8 (G0[4]! - 48) w3]
  xstep Hc
  xstep Hc
  have hs48 : G4[4]! - (8 : BitVec 64) = G0[4]! - 48 := by rw [g4]; bv_omega
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x4025c8#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra4)
  all_goals try (rw [hs48])
  all_goals try (subst hra4; mside)
  rw [bytesOf_qword ra4]
  have hG1 : IncG G0 (f4 .GPR) b pre := by incg
  have c4 : (f4 .GPR)[4]! = G0[4]! - 48 := by xreg; exact hs48
  have c7 : (f4 .GPR)[7]! = G0[7]! := by xreg; exact hG4.1
  have c6 : (f4 .GPR)[6]! = G0[6]! := by xreg; exact hG4.2.1
  ihave Hcs := lvCs_mono (s := s) (e := lvLoad (e0.emitOpEffect op po pu) kd i)
    (e' := (lvLoad (e0.emitOpEffect op po pu) kd i).emitOpEffect (32 - b) 1 1) rfl rfl $$ Hcs
  have M := store_lv_spec (E := E) (Φ := Φ) (ra := ra4) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s)
    (e := (lvLoad (e0.emitOpEffect op po pu) kd i).emitOpEffect (32 - b) 1 1)
    (kd := kd) (i := i) hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega)
    (by rw [c6]; exact hk) (by rw [c6]; exact hi) hi16 q7 q8 q9
  rw [c4, c7, show (G0[4]! - 48 - 1928 : BitVec 64) = G0[4]! - 1976 by bv_omega] at M
  iapply M $$ HC HΦ HPN Hcs HV Hs HW Hfs HE S0
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ ⟨Hs, HW, HV, Hfs, HE, Hcs⟩ S0
  subst hra4
  clear M
  have hG5 : IncG G0 (f5 .GPR) b pre := hG1.ret hk5
  have g4 : (f5 .GPR)[4]! = G0[4]! - 40 := by rw [h45]; bv_omega
  clear hk5 hgpr h45 c4 c6 c7 hG1 hG4 hcfg hrip
  generalize hG5' : f5 .GPR = G5 at *
  generalize lvStore ((lvLoad (e0.emitOpEffect op po pu) kd i).emitOpEffect (32 - b) 1 1) kd i = e4 at *
  -- `if (!prefix)`
  xstep Hc
  xstep Hc
  have e5 := hgpr
  have dk0 : ∀ j ∈ calleeSaved, j ≠ 3 → j ≠ 5 → j ≠ 12 → j ≠ 13 → j ≠ 14 → G5[j]! = G0[j]! := by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> intros <;> first | contradiction | exact hG5.2.2.2.2.2
  split at hrip <;> rename_i hz <;> rw [hG5.2.2.2.1] at hz <;> cases pre <;>
    try (exfalso; revert hz; decide)
  · -- prefix: return
    xstep Hc with H3 (v := G0[3]!)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
    xstep Hc with H5 (v := G0[5]!)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
    xstep Hc with H12 (v := G0[12]!)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
    xstep Hc with H13 (v := G0[13]!)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
    xstep Hc with H14 (v := G0[14]!)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
    xstep Hc with Hra (v := ra)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
    rw [bytesOf_qword G0[3]!, bytesOf_qword G0[5]!, bytesOf_qword G0[12]!, bytesOf_qword G0[13]!,
      bytesOf_qword G0[14]!]
    ihave S0 := p_slot_of_qword $$ S0
    ihave Hs := slots_cat 241 1 (by bv_omega) $$ Hs S0
    ihave Hs := incFr_slots $$ Hs H14 H13 H12 H5 H3
    rw [if_pos rfl]
    iapply K $$ %f5 %⟨hcfg, hrip, ?_, ?_⟩ [Hs HW HV Hfs HE Hcs] Hra
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e5, g4]
      bv_omega
    · simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
      rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e5] <;>
        exact dk0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · isplitr
      · ipureintro; exact hP
      iframe
  · -- postfix: tail-call emit_op(c, 31 + b)
    xstep Hc with H3 (v := G0[3]!)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
    xstep Hc
    xstep Hc
    xstep Hc with H5 (v := G0[5]!)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
    xstep Hc with H12 (v := G0[12]!)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
    xstep Hc with H13 (v := G0[13]!)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
    xstep Hc with H14 (v := G0[14]!)
    all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
    xstep Hc
    have d4 : (f5 .GPR)[4]! = G0[4]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e5, g4]
      bv_omega
    have d7 : (f5 .GPR)[7]! = G0[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e5]
      exact hG5.1
    have c6 : (f5 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (31 + b) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e5]
      try simp only [gpr32, gpr64, e5]
      try simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e5]
      rw [hG5.2.2.1]
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide
    have dk : ∀ j ∈ calleeSaved, (f5 .GPR)[j]! = G0[j]! := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
      rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e5] <;>
        exact dk0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [bytesOf_qword G0[3]!, bytesOf_qword G0[5]!, bytesOf_qword G0[12]!, bytesOf_qword G0[13]!,
      bytesOf_qword G0[14]!]
    ihave S0 := p_slot_of_qword $$ S0
    ihave Hs := slots_cat 241 1 (by bv_omega) $$ Hs S0
    ihave Hs := incFr_slots $$ Hs H14 H13 H12 H5 H3
    ihave ⟨Hsp, Hs⟩ := (slots_split (b := G0[4]! - 1848) 16 231 (by bv_omega)).1 $$ Hs
    ihave Hcs := lvCs_mono (s := s) (e := e4) (e' := e4.emitOpEffect (31 + b) 1 1) rfl rfl $$ Hcs
    have M := emit_op_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
      (fa := fa) (fn := fn) (s := s) (e := e4) (op := 31 + b) hcfg hrip hpr'
      (by rw [d4]; exact hal) (by rw [d4]; omega) c6 (by omega) (by rw [(xcp_inc hb).2.2.1]; exact q10)
    rw [d4, d7, (xcp_inc hb).2.2.1, (xcp_inc hb).2.2.2] at M
    iapply M $$ HC HΦ HV Hs HW Hfs HE Hra
    iintro %f' %hret ⟨-, Hs, HW, HV, Hfs, HE⟩ Hra
    rw [if_neg (by decide)]
    iapply K $$ %f' %(hret.mono dk) [Hsp Hs HW HV Hfs HE Hcs] Hra
    isplitr
    · ipureintro; exact hP
    ihave Hs := slots_cat 16 231 (by bv_omega) $$ Hsp Hs
    iframe

end

end SafeJIT.X86.Sep
