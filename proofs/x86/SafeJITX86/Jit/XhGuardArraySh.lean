/-
`guard_array`: the whole shift block (`0x409c80`–`0x409cfc`).
-/
import SafeJITX86.Jit.XhGuardArrayS2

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
theorem xga_sh {G0 : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp j : Addr} {os : OS} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x409c80#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hal : sp.toNat % 16 = 8) (hsl : 344 ≤ sp.toNat)
    (h3 : (f .GPR)[3]! = j) (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (hl : bs.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x409c60#64 xgaCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xgaJ2 sp j G0 f'⌝ -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjBuf j (bs ++ xgaShB) -∗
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
  iapply xga_ec (E := E) (Φ := Φ) (pm := pm) (os := os) (bs := bs) (pfx := 0) (w := 1) (opc := 0xc1) (reg := 4)
    (rm := 7) (mem := false) (disp := 0) (Or.inl rfl) hcfg hrip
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
  have hj : (f .GPR)[3]! = j := by rw [hkf 3 (by decide), ← hk 3 (by decide), h3]
  clear hgpr e1 e2 e3
  iintro %f1 %⟨c1, r1, q41, qk1⟩ Hs Pa Pd HW HB
  have qk1' : ∀ i ∈ calleeSaved, (f1 .GPR)[i]! = G0[i]! := fun i hi => by rw [qk1 i hi, hkf i hi]
  have hlb := xp_emitB_len 0 1 0xc1 4 false 7 0
  iapply xga_s1 (E := E) (Φ := Φ) (G0 := G0) (pm := pm) (os := os) c1 (by rw [r1]; rfl) q41 hsl
    (by rw [qk1' 3 (by decide), ← hk 3 (by decide), h3]) qk1'
    (by simp only [List.length_append]; omega) $$ Hc HR HΦ Hs Pa Pd HW HB
  iintro %f2 %⟨c2, r2, q42, q72, q62, q22, q12, q82, q92, qk2⟩ Hs HW HB Pa Pd
  iapply xga_ec (E := E) (Φ := Φ) (pm := pm) (os := os) (pfx := 0) (w := 1) (opc := 0xc1) (reg := 5)
    (rm := 7) (mem := false) (disp := 0) (Or.inr (Or.inl rfl)) c2 r2 q42 hal hsl q72 q62 q22 q12 q82 q92
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    $$ Hc HR HΦ Hs Pa Pd HW HB
  iintro %f3 %⟨c3, r3, q43, qk3⟩ Hs Pa Pd HW HB
  have qk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := fun i hi => by rw [qk3 i hi, qk2 i hi]
  have hlb2 := xp_emitB_len 0 1 0xc1 5 false 7 0
  iapply xga_s2 (E := E) (Φ := Φ) (G0 := G0) (pm := pm) (os := os) c3 (by rw [r3]; rfl) q43 hsl
    (by rw [qk3' 3 (by decide), ← hk 3 (by decide), h3]) qk3'
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) $$ Hc HR HΦ Hs Pa Pd HW HB
  iintro %f4 %hJ Hs HW HB
  iapply K $$ %f4 %hJ Hs HW
  simp only [xgaShB, List.append_assoc]
  iexact HB

end SafeJIT.X86.Sep
