/-
`LI` (`0x408dd0`, `src/x86_64/jit.c`): the sign-extended `mov r/m64, imm32` path from `0x408f50`
(`emit(j, 0, 1, 0xc7, 0, false, d, 0)` followed by the `imm32` byte loop) to the epilogue.
-/
import SafeJITX86.Jit.XLiLoopS

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable {os : OS} {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
theorem xli_pS {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte} {d : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408f50#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hal : s.toNat % 16 = 0) (hsl : 272 ≤ s.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 d)
    (hd : d < 16) (hr : xpK Gr f) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x408dd0#64 xliCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 248) 12 -∗ slots (s - 152) 19 -∗
      xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x408e43#64 ∧ (f' .GPR)[4]! = s ∧ xliK Gr f'⌝ -∗
        slots (s - 248) 12 -∗ slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ SafeJIT.X86.Jit.emitB 0 1 0xc7 0 false d 0 ++ xliB Gr[13]! 0 4) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs12 Hs HW HB K
  ihave Hs := slots_cat 12 19 (by bv_omega) $$ Hs12 Hs
  ihave ⟨Hs, Hs3⟩ := (slots_split (b := s - 24) 28 3 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w5, P5⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := s - 16) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w4, P4⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := s - 8) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w3, P3⟩, -⟩ := slots_succ.1 $$ Hs3
  rw [ptsN_eq_bytes 8 (s - 8) w3]
  xstep Hc with P3 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  have h4a : (f .GPR)[4]! = s - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (s - 16) w4]
  xstep Hc with P4 writes (bytesOf 8 G0[6]!)
  all_goals try (rw [h4, show s - 8 - 8 = s - 16 by bv_omega])
  all_goals try mside
  have h4b : (f .GPR)[4]! = s - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (s - 24) w5]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x408f6c#64 := ⟨_, rfl⟩
  xstep Hc with P5 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4b])
  all_goals try (rw [h4b, show s - 16 - 8 = s - 24 by bv_omega])
  all_goals try (rw [show s - 16 - 8 = s - 24 by bv_omega])
  all_goals try (rw [h4, show s - 8 - 8 - 8 = s - 24 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = s - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4b]; bv_omega
  obtain ⟨G1, hG1⟩ : ∃ G1, f .GPR = G1 := ⟨_, rfl⟩
  have hG1i : ∀ i ∈ calleeSaved, i ≠ 5 → G1[i]! = G0[i]! := by
    intro i hi h5
    rw [← hG1, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h5 |
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have h51 : G1[5]! = 0#64 := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl
  have M := xp_emit_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (dqa := .own 1) (pa := rwPerm) (va := G0[6]!) (vd := 0) (j := j) (bs := bs) (pfx := 0) (w := 1)
    (opc := 0xc7) (reg := 0) (rm := d) (mem := false) (disp := 0) hcfg hrip rfl rfl
    (by rw [h4d]; bv_omega) (by rw [h4d]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    h6 rfl (by decide) (by decide) (by decide) (by decide) hd (by decide) (by decide) hl
  rw [h4d, show s - 24 - 224 = s - 248 by bv_omega, show s - 24 + 8#64 = s - 16 by bv_omega,
    show s - 24 + 16#64 = s - 8 by bv_omega] at M
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P3 := ptsN_of_bytes $$ P3
  iapply M $$ HR HΦ Hs HW HB P5 P4 P3
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, HB, P4, P3⟩ P5
  subst hra1
  ihave P5 := xeb_slot $$ P5
  ihave Hs := slots_cat 28 1 (by bv_omega) $$ Hs P5
  clear hgpr hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (s - 16) G0[6]!, ptsN_eq_bytes 8 (s - 8) (0 : BitVec 64)]
  rw [hG1] at hk2
  xstep Hc with P4 (v := G0[6]!)
  all_goals try (rw [h42, show s - 24 + 8 = s - 16 by bv_omega])
  all_goals try mside
  have h4e : (f .GPR)[4]! = s - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]; bv_omega
  xstep Hc with P3 (v := (0 : BitVec 64))
  all_goals try (rw [h4e])
  all_goals try (rw [h42, show s - 24 + 8 + 8 = s - 8 by bv_omega])
  all_goals try mside
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P4 := slots_of_ptsN $$ P4
  ihave Hs := slots_cat 29 1 (by bv_omega) $$ Hs P4
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P3 := slots_of_ptsN $$ P3
  ihave Hs := slots_cat 30 1 (by bv_omega) $$ Hs P3
  ihave ⟨Hs12, Hs⟩ := (slots_split (b := s - 152) 12 19 (by bv_omega)).1 $$ Hs
  obtain ⟨G3, hG3⟩ : ∃ G3, f .GPR = G3 := ⟨_, rfl⟩
  have eK : ∀ i ∈ calleeSaved, i ≠ 5 → G3[i]! = Gr[i]! := by
    intro i hi h5'
    rw [← hG3, hgpr]
    have hi' := hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h5' |
      (simp (disch := decide) only [vector_set!_getElem!_ne]
       rw [hk2 _ hi', hG1i _ hi' h5', hr _ hi'])
  have e5 : G3[5]! = BitVec.ofNat 64 (8 * 0) := by
    rw [← hG3, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk2 _ (by decide), h51]; try rfl
  iapply xli_loopS 4 (Gr := G3) (pm := pm) (k := 0) (bs := bs ++ SafeJIT.X86.Jit.emitB 0 1 0xc7 0 false d 0)
    rfl (by omega) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]; bv_omega)
    ((eK 3 (by decide) (by decide)).trans hj) e5 (fun i _ => by rw [hG3])
    (by have := xp_emitB_len 0 1 0xc7 0 false d 0; simp only [List.length_append]; omega)
    $$ Hc HR HΦ Hs HW HB
  iintro %f' %⟨h1, h2, h3, h4'⟩ Hs HW HB
  rw [eK 13 (by decide) (by decide)]
  iapply K $$ %f' %⟨h1, h2, h3, fun i hi => by
    rw [h4' i hi]; simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl <;> exact eK _ (by decide) (by decide)⟩ Hs12 Hs HW HB

end SafeJIT.X86.Sep
