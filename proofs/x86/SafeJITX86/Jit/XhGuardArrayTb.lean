/-
`guard_array`: the whole tag block (`0x409de0`–`0x409e3e`).
-/
import SafeJITX86.Jit.XhGuardArrayT

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xga_tb {G0 : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j : Addr} {os : OS} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x409de0#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hal : sp.toNat % 16 = 8) (hsl : 344 ≤ sp.toNat)
    (h3 : (f .GPR)[3]! = j) (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (hl : bs.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x409c60#64 xgaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xgaJ3 sp j G0 f'⌝ -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjBuf j (bs ++ xgaTB) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨Hs, Sa, Sd⟩ := (xga_open sp (sp - 56) 35 1 rfl (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, Pa⟩, -⟩ := slots_succ.1 $$ Sa
  ihave ⟨⟨%w1, Pd⟩, -⟩ := slots_succ.1 $$ Sd
  rw [ptsN_eq_bytes 8 (sp - 48) w1, ptsN_eq_bytes 8 (sp - 56) w0]
  xstep Hc with Pd writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4, show sp - 40 - 8 = sp - 48 by bv_omega])
  all_goals try mside
  have e1 := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  have e2 := hgpr
  have h4b : (f .GPR)[4]! = sp - 48 := by
    simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  xstep Hc with Pa writes (bytesOf 8 (7 : BitVec 64))
  all_goals try (rw [h4b, show sp - 48 - 8 = sp - 56 by bv_omega])
  all_goals try (rw [h4, show sp - 40 - 8 - 8 = sp - 56 by bv_omega])
  all_goals try mside
  have e3 := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  ihave Pa := ptsN_of_bytes $$ Pa
  ihave Pd := ptsN_of_bytes $$ Pd
  iapply xga_ec (E := E) (Φ := Φ) (pm := pm) (os := os) (bs := bs) (pfx := 0) (w := 0) (opc := 0x8b) (reg := 11)
    (rm := 7) (mem := true) (disp := 0) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hcfg hrip
    (by simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4b]; bv_omega)
    hal hsl
    (by simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    (by simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    $$ Hc HR HΦ Hs Pa Pd HW HB
  have hkf : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    rw [← hk i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne]
  clear hgpr e1 e2 e3 h4b
  iintro %f1 %⟨c1, r1, q41, qk1⟩ Hs Pa Pd HW HB
  have qk1' : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := fun i hi => by rw [qk1 i hi, hkf i hi]
  have q31 : (f1 .GPR)[3]! = j := by rw [qk1' 3 (by decide), ← hk 3 (by decide), h3]
  clear hcfg hrip
  have r1' : f1 .RIP = 0x409e01#64 := by rw [r1]; rfl
  clear r1
  have hlb := xp_emitB_len 0 0 0x8b 11 true 7 0
  generalize hG1 : f1 .GPR = G2 at *
  ihave ⟨Hs, S2⟩ := (slots_split (b := sp - 72) 33 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w2, Pb⟩, S1⟩ := slots_succ.1 $$ S2
  ihave S1 := slots_mv (b := sp - 64) (by bv_omega) $$ S1
  ihave ⟨⟨%w3, Pc⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (sp - 64) w3, ptsN_eq_bytes 8 (sp - 72) w2]
  xstep Hc with Pc writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [q41, show sp - 56 - 8 = sp - 64 by bv_omega])
  all_goals try mside
  have e1 := hgpr
  xstep Hc
  xstep Hc
  have e2 := hgpr
  have h4b : (f .GPR)[4]! = sp - 64 := by
    simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, q41]; bv_omega
  xstep Hc with Pb writes (bytesOf 8 (0xb : BitVec 64))
  all_goals try (rw [h4b, show sp - 64 - 8 = sp - 72 by bv_omega])
  all_goals try (rw [q41, show sp - 56 - 8 - 8 = sp - 72 by bv_omega])
  all_goals try mside
  have e3 := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave Pb := ptsN_of_bytes $$ Pb
  ihave Pc := ptsN_of_bytes $$ Pc
  iapply xga_ec2 (E := E) (Φ := Φ) (pm := pm) (os := os) (pfx := 0) (w := 0) (opc := 0x83) (reg := 7)
    (rm := 11) (mem := false) (disp := 0) rfl hcfg hrip
    (by simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4b]; bv_omega)
    hal hsl
    (by simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, q31])
    (by simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp only [List.length_append]; omega)
    $$ Hc HR HΦ Hs Pb Pc HW HB
  have hkf2 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    rw [← qk1' i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, e3, e2, e1, vector_set!_getElem!_ne]
  clear hgpr e1 e2 e3 h4b
  iintro %f2 %⟨c2, r2, q42, qk2⟩ Hs Pb Pc HW HB
  have qk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => by rw [qk2 i hi, hkf2 i hi]
  ihave Pb := slots_of_ptsN $$ Pb
  ihave Pc := slots_of_ptsN $$ Pc
  ihave Pa := slots_of_ptsN $$ Pa
  ihave Pd := slots_of_ptsN $$ Pd
  ihave Hs := slots_cat 33 1 (by bv_omega) $$ Hs Pb
  ihave Hs := slots_cat 34 1 (by bv_omega) $$ Hs Pc
  ihave Hs := slots_cat 35 1 (by bv_omega) $$ Hs Pa
  ihave Hs := slots_cat 36 1 (by bv_omega) $$ Hs Pd
  have hlb2 := xp_emitB_len 0 0 0x83 7 false 11 0
  iapply xga_s3 (E := E) (Φ := Φ) (G0 := G0) (pm := pm) (os := os) c2 (by rw [r2]; rfl) q42 hsl
    (by rw [qk2' 3 (by decide), ← hk 3 (by decide), h3]) qk2'
    (by simp only [List.length_append]; omega) $$ Hc HR HΦ Hs HW HB
  iintro %f4 %hJ Hs HW HB
  iapply K $$ %f4 %hJ Hs HW
  simp only [xgaTB, List.append_assoc]
  iexact HB

end SafeJIT.X86.Sep
