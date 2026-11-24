/-
`increment(c, lv, inc, prefix)` (`0x4024d0`): the entry, the dispatch on the lvalue kind and
the proof of `increment_spec`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.CompIncC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

theorem xcmp_eq {x y : BitVec 32} (h : BitVec.ofBool (x - y == 0) = 1#1) : x = y := by
  revert h; bv_decide

theorem xcmp_ne {x y : BitVec 32} (h : ¬BitVec.ofBool (x - y == 0) = 1#1) : x ≠ y := by
  revert h; bv_decide

variable [G : EngineGS]

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.store_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_pop_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
spec_holds increment_spec := by
  replace hrip : f .RIP = 0x4024d0#64 := hrip
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #HPN HV Hs HW Hfs HE Hcs Hra K
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hc := inc_code $$ Ht
  ihave ⟨Hs, Hs5⟩ := (slots_split (b := G0[4]! - 40) 242 5 (by bv_omega)).1 $$ Hs
  ihave ⟨H3, Hs5⟩ := (slots_split (b := G0[4]! - 32) 1 4 (by bv_omega)).1 $$ Hs5
  ihave ⟨H5, Hs5⟩ := (slots_split (b := G0[4]! - 24) 1 3 (by bv_omega)).1 $$ Hs5
  ihave ⟨H12, Hs5⟩ := (slots_split (b := G0[4]! - 16) 1 2 (by bv_omega)).1 $$ Hs5
  ihave ⟨H13, H14⟩ := (slots_split (b := G0[4]! - 8) 1 1 (by bv_omega)).1 $$ Hs5
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ H3
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ H5
  ihave ⟨⟨%w12, H12⟩, -⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w13, H13⟩, -⟩ := slots_succ.1 $$ H13
  ihave ⟨⟨%w14, H14⟩, -⟩ := slots_succ.1 $$ H14
  rw [ptsN_eq_bytes 8 (G0[4]! - 40) w3, ptsN_eq_bytes 8 (G0[4]! - 32) w5,
    ptsN_eq_bytes 8 (G0[4]! - 24) w12, ptsN_eq_bytes 8 (G0[4]! - 16) w13,
    ptsN_eq_bytes 8 (G0[4]! - 8) w14]
  have hs0 : G0[4]! = G0[4]! - 0 := by bv_omega
  xstep Hc with H14 writes (bytesOf 8 G0[14]!)
  all_goals try pside hs0
  have hs : (f .GPR)[4]! = G0[4]! - 8 := by xreg
  xstep Hc with H13 writes (bytesOf 8 G0[13]!)
  all_goals try pside hs
  have hs : (f .GPR)[4]! = G0[4]! - 16 := by xreg; bv_omega
  xstep Hc with H12 writes (bytesOf 8 G0[12]!)
  all_goals try pside hs
  have hs : (f .GPR)[4]! = G0[4]! - 24 := by xreg; bv_omega
  xstep Hc with H5 writes (bytesOf 8 G0[5]!)
  all_goals try pside hs
  have hs : (f .GPR)[4]! = G0[4]! - 32 := by xreg; bv_omega
  xstep Hc with H3 writes (bytesOf 8 G0[3]!)
  all_goals try pside hs
  have r4 : (f .GPR)[4]! = G0[4]! - 40 := by xreg; bv_omega
  -- `if (lv.kind == 0)`
  have e1 := hgpr
  xstep Hc
  xstep Hc
  have r4 : (f .GPR)[4]! = G0[4]! - 40 := by xreg; bv_omega
  split at hrip
  · iapply (inc_err (pm := pm) (fa := fa) (fn := fn) hal hsl hcfg hrip r4) $$ Hc HC HΦ HV Hs HW
  rename_i hz0
  have hkz : kd ≠ 0#32 := by
    simp only [gpr32, e1] at hz0
    simp (disch := decide) only [vector_set!_getElem!_ne] at hz0
    rw [← hk]; intro hc; apply hz0
    rw [show BitVec.setWidth 32 G0[6]! = BitVec.extractLsb' 0 32 G0[6]! by ext j hj; simp [hj], hc]
    decide
  clear hz0
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc
  have s4 := hgpr
  xstep Hc
  have s5 := hgpr
  xstep Hc
  have s6 := hgpr
  xstep Hc
  have s7 := hgpr
  have hG1 : IncG G0 (f .GPR) b pre := by
    have hw : BitVec.setWidth 64 (BitVec.setWidth 8 G0[2]!) = BitVec.ofNat 64 b := by
      rw [h2]; rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [s7, s6, s5, s4, s3, s2, s1, gpr32, vector_set!_getElem!_ne,
        vector_set!_getElem!_self, hw]
    · rw [← h1]; ext j hj; simp [hj]
    · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide
  have r4 : (f .GPR)[4]! = G0[4]! - 40 := by
    rw [s7]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  have r6 : (f .GPR)[6]! = G0[6]! := by
    rw [s7]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have r7 : (f .GPR)[7]! = G0[7]! := by
    rw [s7]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear s1 s2 s3 s4 s5 s6 s7 e1 hgpr hs hs0
  generalize hG1' : f .GPR = G1 at *
  have hkw : BitVec.setWidth 32 G1[6]! = kd := by
    rw [r6, ← hk]; ext j hj; simp [hj]
  -- dispatch on the kind
  xstep Hc
  xstep Hc
  split at hrip
  · -- kd = 3
    rename_i hz
    have k3 : kd = 3#32 := by
      simp only [gpr32, hG1', hkw] at hz; exact xcmp_eq hz
    xstep Hc
    xstep Hc
    xstep Hc
    have hG2 : IncG G0 (f .GPR) b pre := by incg
    rw [show incr e kd i b pre = _ from by rw [incr, if_pos k3]]
    ihave HF : incFr E Φ ra dq' pm' G0 (incQ (kd ≠ 0#32 ∧ IncB e kd i b pre) fa s G0 (if pre then
        lvStore ((lvLoad (e.emitOpEffect 3 2 4) kd i).emitOpEffect (32 - b) 1 1) kd i else
        (lvStore ((lvLoad (e.emitOpEffect 3 2 4) kd i).emitOpEffect (32 - b) 1 1) kd i).emitOpEffect
          (31 + b) 1 1)) $$ [H14 H13 H12 H5 H3 Hra K]
    · unfold incFr; iframe
    iapply (inc_B (pm := pm) (fa := fa) (fn := fn) hpr' hal hsl ⟨hkz, fun _ h => absurd k3 h⟩ hb hi16
      hk hi (Or.inl ⟨k3, rfl, rfl, rfl, h3 k3⟩) hcfg hrip (by xreg; exact r4) hG2 (by xreg; rfl)
      (by xreg; rfl) (by xreg; rfl)) $$ Hc HC HΦ HPN HV Hs HW Hfs HE Hcs HF
  rename_i hz3
  have k3 : kd ≠ 3#32 := by
    simp only [gpr32, hG1', hkw] at hz3; exact xcmp_ne hz3
  clear hz3
  have e3 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · -- kd = 4
    rename_i hz
    have k4 : kd = 4#32 := by
      simp only [gpr32, e3, hkw] at hz; exact xcmp_eq hz
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have hG2 : IncG G0 (f .GPR) b pre := by incg
    rw [show incr e kd i b pre = _ from by rw [incr, if_neg k3, if_pos k4]]
    ihave HF : incFr E Φ ra dq' pm' G0 (incQ (kd ≠ 0#32 ∧ IncB e kd i b pre) fa s G0 (if pre then
        lvStore ((lvLoad (e.emitOpEffect 2 1 2) kd i).emitOpEffect (32 - b) 1 1) kd i else
        (lvStore ((lvLoad (e.emitOpEffect 2 1 2) kd i).emitOpEffect (32 - b) 1 1) kd i).emitOpEffect
          (31 + b) 1 1)) $$ [H14 H13 H12 H5 H3 Hra K]
    · unfold incFr; iframe
    iapply (inc_B (pm := pm) (fa := fa) (fn := fn) hpr' hal hsl ⟨hkz, fun _ _ h => absurd k4 h⟩ hb hi16
      hk hi (Or.inr ⟨k4, rfl, rfl, rfl, h4 k4⟩) hcfg hrip (by xreg; exact r4) hG2 (by xreg; rfl)
      (by xreg; rfl) (by xreg; rfl)) $$ Hc HC HΦ HPN HV Hs HW Hfs HE Hcs HF
  rename_i hz4
  have k4 : kd ≠ 4#32 := by
    simp only [gpr32, e3, hkw] at hz4; exact xcmp_ne hz4
  clear hz4
  have hk12 : kd = 1#32 ∨ kd = 2#32 := by
    rcases hk4 with h | h | h | h | h
    · exact absurd h hkz
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h k3
    · exact absurd h k4
  ihave HF : incFr E Φ ra dq' pm' G0 (incQ (kd ≠ 0#32 ∧ IncB e kd i b pre) fa s G0
      (incr e kd i b pre)) $$ [H14 H13 H12 H5 H3 Hra K]
  · unfold incFr; iframe
  -- load_lv(c, lv)
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := G0[4]! - 48) 241 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (G0[4]! - 48) w0]
  have hs48 : G1[4]! - (8 : BitVec 64) = G0[4]! - 48 := by rw [r4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40250f#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG2 : IncG G0 (f .GPR) b pre := by incg
  have c4 : (f .GPR)[4]! = G0[4]! - 48 := by xreg; exact hs48
  have c6 : (f .GPR)[6]! = G0[6]! := by xreg; exact r6
  have c7 : (f .GPR)[7]! = G0[7]! := by xreg; exact r7
  have M := load_lv_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e) (kd := kd) (i := i) hcfg hrip rfl
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) (by rw [c6]; exact hk) (by rw [c6]; exact hi) hi16
    (fun h => absurd h k3) (fun h => absurd h k4)
  rw [c4, c7, show (G0[4]! - 48 - 1928 : BitVec 64) = G0[4]! - 1976 by bv_omega] at M
  iapply M $$ HC HΦ HPN Hcs HV Hs HW Hfs HE S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, HV, Hfs, HE, Hcs⟩ S0
  subst hra1
  clear M
  have hG3 : IncG G0 (f2 .GPR) b pre := hG2.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 40 := by rw [h42]; bv_omega
  clear hk2 hgpr h42 c4 c6 c7 hG1 hG2 hcfg hrip
  generalize hG2' : f2 .GPR = G2 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Hs := slots_cat 241 1 (by bv_omega) $$ Hs S0
  have hs1 : 1 ≤ (lvLoad e kd i).sp := by
    rcases hk12 with rfl | rfl <;> simp [lvLoad, emitIns_sp]
  -- `if (prefix)`
  xstep Hc
  have e5 := hgpr
  xstep Hc
  split at hrip <;> rename_i hz <;> rw [hG3.2.2.2.1] at hz <;> cases pre <;>
    try (exfalso; revert hz; decide)
  · -- postfix
    rw [show incr e kd i b false = (incPre e kd i b).emitPop from by
      rw [incr, if_neg k3, if_neg k4, if_neg (by decide)]]
    iapply (inc_D (pm := pm) (fa := fa) (fn := fn) hpr' hal hsl
      (fun hL hm => ⟨hkz, fun _ _ _ => ⟨hL, hm⟩⟩) hb hi16 hk hi hk12 hI hl hg hs1 hcfg hrip
      (by rw [hgpr]; exact g4) (by rw [hgpr]; exact hG3)) $$ Hc HC HΦ HPN HV Hs HW Hfs HE Hcs HF
  · -- prefix
    rw [show incr e kd i b true = lvStore ((lvLoad e kd i).emitOpEffect (32 - b) 1 1) kd i from by
      rw [incr, if_neg k3, if_neg k4, if_pos rfl]]
    iapply (inc_C (pm := pm) (fa := fa) (fn := fn) hpr' hal hsl ⟨hkz, fun h => absurd h (by decide)⟩
      hb hi16 hk hi hs1 k3 k4 hcfg hrip (by rw [hgpr]; exact g4) (by rw [hgpr]; exact hG3))
      $$ Hc HC HΦ HPN HV Hs HW Hfs HE Hcs HF
end

end SafeJIT.X86.Sep
