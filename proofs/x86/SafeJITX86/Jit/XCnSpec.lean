/-
`canon_nan.constprop.0` (`0x4090f0`, `src/x86_64/jit.c`): the proof of `canon_nan_spec`.
-/
import SafeJITX86.Jit.XCnTail
import SafeJITX86.Jit.XCnMid
import SafeJITX86.Jit.XCnLoop
import SafeJITX86.Jit.XCnS1

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xcn_code' {pm : Perm} [G : EngineGS] : rtCtx pm ⊢ codeAt 0x4090f0#64 xcnCode :=
  rtCtx_text.trans xcn_code

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds canon_nan_spec := by
  replace hrip : f .RIP = 0x4090f0#64 := hrip
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  iintro #HR #HΦ Hs HW HB Hra K
  ihave #Hc := xcn_code' $$ HR
  ihave ⟨Hs, Hs3⟩ := (slots_split (b := sp - 24) 39 3 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, S3⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 16) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w5, S5⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w12, S12⟩, -⟩ := slots_succ.1 $$ Hs3
  ihave ⟨Hs0, Hs⟩ := (slots_split (b := sp - 272) 8 31 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, Hs3⟩ := (slots_split (b := sp - 48) 28 3 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%wr, Pra⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 40) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w40, P40⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 32) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w32, P32⟩, -⟩ := slots_succ.1 $$ Hs3
  rw [ptsN_eq_bytes 8 (sp - 8) w12, ptsN_eq_bytes 8 (sp - 16) w5, ptsN_eq_bytes 8 (sp - 24) w3,
    ptsN_eq_bytes 8 (sp - 32) w32, ptsN_eq_bytes 8 (sp - 40) w40, ptsN_eq_bytes 8 (sp - 48) wr]
  xstep Hc with S12 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  have h4a : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with S5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  have h4b : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; bv_omega
  xstep Hc
  xstep Hc
  xstep Hc with S3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h4b, show sp - 16 - 8 = sp - 24 by bv_omega])
  all_goals try (rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try mside
  have h4c : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4b]; bv_omega
  xstep Hc
  xstep Hc with P32 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [h4c, show sp - 24 - 8 = sp - 32 by bv_omega])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  have h4d : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4c]; bv_omega
  xstep Hc with P40 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4d, show sp - 32 - 8 = sp - 40 by bv_omega])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega])
  all_goals try mside
  have h4e : (f .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4d]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x409115#64 := ⟨_, rfl⟩
  xstep Hc with Pra writes (bytesOf 8 ra1)
  all_goals try (rw [h4e, show sp - 40 - 8 = sp - 48 by bv_omega])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4f : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  obtain ⟨G1, hG1⟩ : ∃ G1, f .GPR = G1 := ⟨_, rfl⟩
  have g3 : G1[3]! = j := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
  have gK : ∀ k ∈ [13, 14, 15], G1[k]! = Gr[k]! := by
    intro k hk; rw [← hG1, hgpr]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xp_emit_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (dqa := .own 1) (pa := rwPerm) (va := 0#64) (vd := 0#64) (j := j) (bs := bs) (pfx := 0) (w := 1)
    (opc := 0x39) (reg := 14) (rm := 0) (mem := false) (disp := 0) hcfg hrip rfl rfl
    (by rw [h4f]; bv_omega) (by rw [h4f]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
    rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
  rw [h4f, show sp - 48 - 224 = sp - 272 by bv_omega, show sp - 48 + 8#64 = sp - 40 by bv_omega,
    show sp - 48 + 16#64 = sp - 32 by bv_omega] at M
  ihave P40 := ptsN_of_bytes $$ P40
  ihave P32 := ptsN_of_bytes $$ P32
  iapply M $$ HR HΦ Hs HW HB Pra P40 P32
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, HB, P40, P32⟩ Pra
  subst hra1
  ihave Pra := xeb_slot $$ Pra
  ihave Hs := slots_cat 28 1 (by bv_omega) $$ Hs Pra
  clear hgpr hcfg hrip
  have hrip : f2 .RIP = 0x409115#64 := hrip2
  have hcfg := hcfg2
  rw [hG1] at hk2
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (sp - 40) (0#64)]
  xstep Hc with P40 (v := (0#64))
  all_goals try (rw [h42, show sp - 48 + 8 = sp - 40 by bv_omega])
  all_goals try mside
  ihave P40 := ptsN_of_bytes $$ P40
  ihave P40 := slots_of_ptsN $$ P40
  ihave Hs := slots_cat 29 1 (by bv_omega) $$ Hs P40
  ihave ⟨Hs12, Hs⟩ := (slots_split (b := sp - 176) 12 18 (by bv_omega)).1 $$ Hs
  have k4 : (f2 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]; bv_omega
  have k3 : (f2 .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hk2 3 (by decide), g3]
  have kK : ∀ k ∈ [13, 14, 15], (f2 .GPR)[k]! = Gr[k]! := by
    intro k hk; rw [hgpr]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;>
      rw [hk2 _ (by decide), gK _ (by decide)]
  obtain ⟨G3, hG3⟩ : ∃ G3, f2 .GPR = G3 := ⟨_, rfl⟩
  rw [hG3] at k3 kK
  have hlE := xp_emitB_len 0 1 0x39 14 false 0 0
  have M1 := xcn_s0f (os := os) (E := E) (Φ := Φ) (Gr := G3) (pm := pm) (s := sp - 24) (j := j)
    (bs := bs ++ SafeJIT.X86.Jit.emitB 0 1 0x39 14 false 0 0) (w := 0#64) hcfg hrip
    (by rw [show sp - 24 - 8 = sp - 32 by bv_omega]; first | exact k4 | (rw [← hG3]; exact k4) | (rw [hG3] at k4; exact k4)) k3 (fun _ _ => by rw [hG3]) (by simp; omega)
  rw [show sp - 24 - 152 = sp - 176 by bv_omega, show sp - 24 - 8 = sp - 32 by bv_omega] at M1
  iapply M1 $$ Hc HR HΦ Hs P32 HW HB
  iintro %f3 %⟨hc3, hr3, h43, hk3⟩ Hs HW HB
  have M2 := xcn_s82 (os := os) (E := E) (Φ := Φ) (Gr := G3) (pm := pm) (s := sp - 24) (j := j)
    (bs := bs ++ SafeJIT.X86.Jit.emitB 0 1 0x39 14 false 0 0 ++ [0xf#8]) hc3 hr3 h43 k3 hk3 (by simp; omega)
  rw [show sp - 24 - 152 = sp - 176 by bv_omega] at M2
  iapply M2 $$ Hc HR HΦ Hs HW HB
  iintro %f4 %⟨hc4, hr4, h44, hk4⟩ Hs HW HB
  have M3 := xcn_loop (os := os) (E := E) (Φ := Φ) 4 (Gr := xcnB4 G3) (pm := pm) (s := sp - 24) (j := j)
    (bs := bs ++ SafeJIT.X86.Jit.emitB 0 1 0x39 14 false 0 0 ++ [0xf#8] ++ [0x82#8]) (by decide) (by decide)
    hc4 hr4 h44 (by simp only [xcnB4]; simp (disch := decide) only [vector_set!_getElem!_ne, k3])
    (by simp only [xcnB4]; simp (disch := decide) only [vector_set!_getElem!_self]) hk4 (by simp; omega)
  rw [show sp - 24 - 152 = sp - 176 by bv_omega] at M3
  iapply M3 $$ Hc HR HΦ Hs HW HB
  iintro %f5 %⟨hc5, hr5, h45, hk5⟩ Hs HW HB
  ihave ⟨Hs, Pr⟩ := (slots_split (b := sp - 32) 18 1 (by bv_omega)).1 $$ Hs
  ihave Hs0 := slots_cat 8 12 (by bv_omega) $$ Hs0 Hs12
  ihave Hs := slots_cat 20 18 (by bv_omega) $$ Hs0 Hs
  rw [show List.replicate 4 (0#8) = [0#8, 0#8, 0#8, 0#8] from rfl]
  iapply xcn_mid (os := os) (E := E) (Φ := Φ) (Gr := (xcnB4 G3).set! 5 0#64) (pm := pm) (sp := sp) (j := j)
    (P := bs ++ SafeJIT.X86.Jit.emitB 0 1 0x39 14 false 0 0 ++ [0xf#8] ++ [0x82#8]) hc5 hr5 h45
    (by simp only [xcnB4]; simp (disch := decide) only [vector_set!_getElem!_ne, k3])
    (by simp (disch := decide) only [vector_set!_getElem!_self]) hk5 hal hsl (by simp; omega)
    $$ Hc HR HΦ Hs Pr HW HB
  iintro %f6 %⟨hc6, hr6, h46, hk6⟩ Hs Pr HW HB
  ihave Hs := slots_cat 38 1 (by bv_omega) $$ Hs Pr
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S5 := ptsN_of_bytes $$ S5
  ihave S12 := ptsN_of_bytes $$ S12
  rw [← xcn_bytes]
  have e : ∀ k ∈ [13, 14, 15], (f6 .GPR)[k]! = Gr[k]! := by
    intro k hk
    rw [hk6 k (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk ⊢; omega), ← kK k hk]
    simp only [xcnB4]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply xcn_tail (os := os) (E := E) (Φ := Φ) (Gr := Gr) (pm := pm) (sp := sp) (ra := ra) (j := j)
    hc6 hr6 h46 (e 13 (by decide)) (e 14 (by decide)) (e 15 (by decide)) hpr'
    $$ Hc Hs S3 S5 S12 HW HB Hra K

end SafeJIT.X86.Sep
