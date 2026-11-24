/-
`increment` (`0x4024d0`): postfix `x++`/`x--` on a local or global (kind `1`/`2`) after
`load_lv` (`0x402538`).
-/
import SafeJIT.X86.Sep.CompIncA

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

set_option hygiene false in
/-- A register after a run of moves. -/
macro (name := compIncXreg) "xreg" : tactic =>
  `(tactic| (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {s : Addr} {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.store_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_pop_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x402538`: postfix `x++`/`x--` on a local or global after `load_lv`: `DUP`-like
`emit_op_effect(c, 30, 1, 1)`, `emit_op_effect(c, 2, 1, 2)`, `emit_op(c, 32 - b)`,
`store_lv(c, lv)`, then tail-call `emit_pop(c)`. -/
theorem inc_D (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hsl : 1984 ≤ G0[4]!.toNat)
    {e0 : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i b : Nat} {pre : Bool} {P : Prop}
    (hP : (incPre e0 kd i b).len ≤ 65535 → (incPre e0 kd i b).maxSp ≤ 30000 → P) (hb : b ≤ 1)
    (hi16 : i < 2 ^ 16) (hk : G0[6]!.extractLsb' 0 32 = kd)
    (hi : G0[6]!.extractLsb' 32 32 = BitVec.ofNat 32 i) (hk12 : kd = 1#32 ∨ kd = 2#32)
    (hI : e0.Inv opn) (hl : kd = 1#32 → i < e0.nlocals) (hg : kd = 2#32 → i < 4096)
    (hs1 : 1 ≤ (lvLoad e0 kd i).sp) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402538#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 40) (hG : IncG G0 (f .GPR) b pre) :
    ⊢ codeAt 0x4024d0#64 incCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ cpVarsF fa -∗
      slots (G0[4]! - 1976) 242 -∗ rtWorld -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗
      emAt s (lvLoad e0 kd i) -∗ lvCs s (lvLoad e0 kd i) -∗
      incFr E Φ ra dq' pm' G0 (incQ P fa s G0 (incPre e0 kd i b).emitPop) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have k3 : kd ≠ 3#32 := by rcases hk12 with rfl | rfl <;> decide
  have k4 : kd ≠ 4#32 := by rcases hk12 with rfl | rfl <;> decide
  iintro #Hc #HC #HΦ #HPN HV Hs HW Hfs HE Hcs HF
  icases HF with ⟨H14, H13, H12, H5, H3, Hra, K⟩
  generalize hG' : f .GPR = Gr at *
  -- emit_op_effect(c, 30, 1, 1)
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := G0[4]! - 48) 241 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hsp, Hs⟩ := (slots_split (b := G0[4]! - 1904) 9 232 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (G0[4]! - 48) w0]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hs48 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 48 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40254f#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : IncG G0 (f .GPR) b pre := by incg
  have c4 : (f .GPR)[4]! = G0[4]! - 48 := by xreg; exact hs48
  have c7 : (f .GPR)[7]! = G0[7]! := by xreg; exact hG.1
  have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := lvLoad e0 kd i) (op := 30) (pops := 1)
    (pushes := 1) hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) (by xreg; rfl)
    (by xreg; rfl) (by xreg; rfl) (by omega) hs1 (by omega)
  rw [c4, c7, show (G0[4]! - 48 - 1856 : BitVec 64) = G0[4]! - 1904 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW Hfs HE S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨-, Hs, HW, HV, Hfs, HE⟩ S0
  subst hra1
  clear M
  have hG2 : IncG G0 (f2 .GPR) b pre := hG1.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 40 := by rw [h42]; bv_omega
  clear hk2 hgpr h42 c4 c7 hG1 hcfg hrip
  generalize hG2' : f2 .GPR = G2 at *
  -- emit_op_effect(c, 2, 1, 2)
  ihave S0 := p_slot_of_qword $$ S0
  ihave ⟨⟨%w1, S0⟩, -⟩ := slots_succ.1 $$ S0
  rw [ptsN_eq_bytes 8 (G0[4]! - 48) w1]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hs48 : G2[4]! - (8 : BitVec 64) = G0[4]! - 48 := by rw [g4]; bv_omega
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x402566#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs48])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have hG1 : IncG G0 (f2 .GPR) b pre := by incg
  have c4 : (f2 .GPR)[4]! = G0[4]! - 48 := by xreg; exact hs48
  have c7 : (f2 .GPR)[7]! = G0[7]! := by xreg; exact hG2.1
  have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := s) (e := (lvLoad e0 kd i).emitOpEffect 30 1 1) (op := 2)
    (pops := 1) (pushes := 2) hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by omega) (by rw [xeOE_sp]; omega) (by omega)
  rw [c4, c7, show (G0[4]! - 48 - 1856 : BitVec 64) = G0[4]! - 1904 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW Hfs HE S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨-, Hs, HW, HV, Hfs, HE⟩ S0
  subst hra2
  clear M
  have hG3 : IncG G0 (f3 .GPR) b pre := hG1.ret hk3
  have g4 : (f3 .GPR)[4]! = G0[4]! - 40 := by rw [h43]; bv_omega
  clear hk3 hgpr h43 c4 c7 hG1 hG2 hcfg hrip
  generalize hG3' : f3 .GPR = G3 at *
  ihave Hs := slots_cat 9 232 (by bv_omega) $$ Hsp Hs
  -- emit_op(c, 32 - b)
  ihave ⟨Hsp, Hs⟩ := (slots_split (b := G0[4]! - 1912) 8 233 (by bv_omega)).1 $$ Hs
  ihave S0 := p_slot_of_qword $$ S0
  ihave ⟨⟨%w2, S0⟩, -⟩ := slots_succ.1 $$ S0
  rw [ptsN_eq_bytes 8 (G0[4]! - 48) w2]
  xstep Hc
  xstep Hc
  have hs48 : G3[4]! - (8 : BitVec 64) = G0[4]! - 48 := by rw [g4]; bv_omega
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x402571#64 := ⟨_, rfl⟩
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
    (fa := fa) (fn := fn) (s := s) (e := ((lvLoad e0 kd i).emitOpEffect 30 1 1).emitOpEffect 2 1 2)
    (op := 32 - b) hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) c6 (by omega)
    (by rw [(xcp_inc hb).1, xeOE_sp, xeOE_sp]; omega)
  rw [c4, c7, show (G0[4]! - 48 - 1864 : BitVec 64) = G0[4]! - 1912 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW Hfs HE S0
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨-, Hs, HW, HV, Hfs, HE⟩ S0
  subst hra3
  clear M
  rw [(xcp_inc hb).1, (xcp_inc hb).2.1]
  have hG4 : IncG G0 (f4 .GPR) b pre := hG1.ret hk4
  have g4 : (f4 .GPR)[4]! = G0[4]! - 40 := by rw [h44]; bv_omega
  clear hk4 hgpr h44 c4 c6 c7 hG1 hG3 hcfg hrip
  generalize hG4' : f4 .GPR = G4 at *
  ihave Hs := slots_cat 8 233 (by bv_omega) $$ Hsp Hs
  -- store_lv(c, lv)
  ihave S0 := p_slot_of_qword $$ S0
  ihave ⟨⟨%w3, S0⟩, -⟩ := slots_succ.1 $$ S0
  rw [ptsN_eq_bytes 8 (G0[4]! - 48) w3]
  xstep Hc
  xstep Hc
  have hs48 : G4[4]! - (8 : BitVec 64) = G0[4]! - 48 := by rw [g4]; bv_omega
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40257c#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra4)
  all_goals try (rw [hs48])
  all_goals try (subst hra4; mside)
  rw [bytesOf_qword ra4]
  have hG1 : IncG G0 (f4 .GPR) b pre := by incg
  have c4 : (f4 .GPR)[4]! = G0[4]! - 48 := by xreg; exact hs48
  have c7 : (f4 .GPR)[7]! = G0[7]! := by xreg; exact hG4.1
  have c6 : (f4 .GPR)[6]! = G0[6]! := by xreg; exact hG4.2.1
  ihave Hcs := lvCs_mono (s := s) (e := lvLoad e0 kd i)
    (e' := (((lvLoad e0 kd i).emitOpEffect 30 1 1).emitOpEffect 2 1 2).emitOpEffect (32 - b) 1 1)
    rfl rfl $$ Hcs
  have M := store_lv_spec (E := E) (Φ := Φ) (ra := ra4) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s)
    (e := (((lvLoad e0 kd i).emitOpEffect 30 1 1).emitOpEffect 2 1 2).emitOpEffect (32 - b) 1 1)
    (kd := kd) (i := i) hcfg hrip rfl (by rw [c4]; bv_omega) (by rw [c4]; bv_omega)
    (by rw [c6]; exact hk) (by rw [c6]; exact hi) hi16 (by rw [xeOE_sp, xeOE_sp, xeOE_sp]; omega)
    (fun h => absurd h k3) (fun h => absurd h k4)
  rw [c4, c7, show (G0[4]! - 48 - 1928 : BitVec 64) = G0[4]! - 1976 by bv_omega] at M
  iapply M $$ HC HΦ HPN Hcs HV Hs HW Hfs HE S0
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ ⟨Hs, HW, HV, Hfs, HE, Hcs⟩ S0
  subst hra4
  clear M
  rw [show lvStore ((((lvLoad e0 kd i).emitOpEffect 30 1 1).emitOpEffect 2 1 2).emitOpEffect
    (32 - b) 1 1) kd i = incPre e0 kd i b from rfl]
  have hG5 : IncG G0 (f5 .GPR) b pre := hG1.ret hk5
  have g4 : (f5 .GPR)[4]! = G0[4]! - 40 := by rw [h45]; bv_omega
  clear hk5 hgpr h45 c4 c6 c7 hG1 hG4 hcfg hrip
  generalize hG5' : f5 .GPR = G5 at *
  -- epilogue, then emit_pop(c)
  xstep Hc with H3 (v := G0[3]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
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
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
    bv_omega
  have d7 : (f5 .GPR)[7]! = G0[7]! := by xreg; exact hG5.1
  have dk : ∀ j ∈ calleeSaved, (f5 .GPR)[j]! = G0[j]! := by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      exact hG5.2.2.2.2.2
  rw [bytesOf_qword G0[3]!, bytesOf_qword G0[5]!, bytesOf_qword G0[12]!, bytesOf_qword G0[13]!,
    bytesOf_qword G0[14]!]
  ihave S0 := p_slot_of_qword $$ S0
  ihave Hs := slots_cat 241 1 (by bv_omega) $$ Hs S0
  ihave Hs := incFr_slots $$ Hs H14 H13 H12 H5 H3
  ihave ⟨Hsp, Hs⟩ := (slots_split (b := G0[4]! - 1872) 13 234 (by bv_omega)).1 $$ Hs
  ihave ⟨%hok, HE⟩ := emAt_ok $$ HE
  obtain ⟨hI', hs1'⟩ := xincPre_inv hI hb hi16 hk12 hl hg hok.1 hok.2
  ihave Hcs := lvCs_mono (s := s) (e := incPre e0 kd i b) (e' := (incPre e0 kd i b).emitPop)
    (emitPop_nc _) (emitPop_ni _) $$ Hcs
  have M := emit_pop_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := incPre e0 kd i b) hcfg hrip hpr' (by rw [d4]; exact hal)
    (by rw [d4]; omega) hI' hs1'
  rw [d4, d7] at M
  iapply M $$ HC HΦ HV Hs HW Hfs HE Hra
  iintro %f' %hret ⟨Hs, HW, HV, Hfs, HE⟩ Hra
  iapply K $$ %f' %(hret.mono dk) [Hsp Hs HW HV Hfs HE Hcs] Hra
  isplitr
  · ipureintro; exact hP hok.1 hok.2
  ihave Hs := slots_cat 13 234 (by bv_omega) $$ Hsp Hs
  iframe

end

end SafeJIT.X86.Sep
