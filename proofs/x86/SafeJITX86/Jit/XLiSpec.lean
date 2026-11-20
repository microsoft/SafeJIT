/-
`LI` (`0x40c2d0`, `src/x86_64/jit.c`): the proof of `li_spec`.
-/
import SafeJITX86.Jit.XLiPathA
import SafeJITX86.Jit.XLiPathC
import SafeJITX86.Jit.XLiPathS
import SafeJITX86.Jit.XLiTail

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xli_hiA (v : Int) (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 63) :
    (BitVec.ofInt 64 v >>> 32 = 0#64) ↔ (0 ≤ v ∧ v ≤ 0xffffffff) := by
  rw [← BitVec.toNat_inj]; simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt]; omega

theorem xli_tr (v : Int) : (BitVec.ofInt 64 v).setWidth 32 = BitVec.ofInt 32 v := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega

theorem xli_sxS (v : Int) (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 63) :
    (BitVec.signExtend 64 ((BitVec.ofInt 64 v).setWidth 32) = BitVec.ofInt 64 v) ↔
      (-2 ^ 31 ≤ v ∧ v < 2 ^ 31) := by
  rw [xli_tr, ← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt,
    BitVec.toInt_ofInt]
  simp only [Int.bmod]
  split <;> split <;> omega

theorem xli_B4 (x : BitVec 64) : xliB x 0 4 = SafeJIT.X86.Jit.le32 (x.setWidth 32) := by
  simp only [xliB, SafeJIT.X86.Jit.le32, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem xli_B8 (x : BitVec 64) : xliB x 0 8 =
    SafeJIT.X86.Jit.le32 (x.extractLsb' 0 32) ++ SafeJIT.X86.Jit.le32 (x.extractLsb' 32 32) := by
  simp only [xliB, SafeJIT.X86.Jit.le32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem xli_sxt (y : BitVec 32) : (BitVec.signExtend 64 y).setWidth 32 = y := by bv_decide

theorem xli_jg (d : Nat) (hd : d < 16) :
    (BitVec.ofBool (BitVec.ofNat 32 d - 7#32 == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 d - 7#32).msb = BitVec.ofBool ((BitVec.ofNat 32 d).ssubOverflow 7#32)) ↔
      7 < d := by
  have : ∀ d : Fin 16, (BitVec.ofBool (BitVec.ofNat 32 d.val - 7#32 == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 d.val - 7#32).msb = BitVec.ofBool ((BitVec.ofNat 32 d.val).ssubOverflow 7#32)) ↔
      7 < d.val := by decide
  exact this ⟨d, hd⟩

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds li_spec := by
  replace hrip : f .RIP = 0x40c2d0#64 := hrip
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  obtain ⟨xe1, xe2, xe3, xe4, xe5, xc1, xc2, xc3, xc4, xc5, xc6⟩ := xli_arith sp
  iintro #HR #HΦ Hs HW HB Hra K
  ihave #Hc := (rtCtx_text.trans xli_code) $$ HR
  ihave ⟨Hs0, Hs⟩ := (slots_split (b := sp - 40 - 152) 14 24 xc1.symm).1 $$ Hs
  ihave ⟨Hs, Hs5⟩ := (slots_split (b := sp - 40) 19 5 (by bv_omega)).1 $$ Hs
  ihave ⟨Hsub, Hs4⟩ := (slots_split (b := sp - 32) 1 4 (by bv_omega)).1 $$ Hs5
  ihave ⟨⟨%w3, S3⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := sp - 24) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w5, S5⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := sp - 16) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w12, S12⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w13, S13⟩, -⟩ := slots_succ.1 $$ Hs4
  rw [ptsN_eq_bytes 8 (sp - 8) w13, ptsN_eq_bytes 8 (sp - 16) w12, ptsN_eq_bytes 8 (sp - 24) w5,
    ptsN_eq_bytes 8 (sp - 32) w3]
  xstep Hc with S13 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  have h4a : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  xstep Hc
  xstep Hc with S12 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  have h4b : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; bv_omega
  xstep Hc
  xstep Hc with S5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try mside
  have h4c : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]; bv_omega
  have hx6 : gpr32 f 6 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  xstep Hc
  rw [hx6] at hgpr
  xstep Hc with S3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [h2] at hgpr
  have hzf1 := (hpost4 (by decide)).1
  rw [h2, show BitVec.ofInt 64 v >>> (32#8 &&& 63#8) = BitVec.ofInt 64 v >>> 32 by bv_decide] at hzf1
  obtain ⟨G1, hG1⟩ : ∃ G1, f .GPR = G1 := ⟨_, rfl⟩
  have g4 : G1[4]! = sp - 40 := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  have g3 : G1[3]! = j := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
  have g5 : G1[5]!.setWidth 32 = BitVec.ofNat 32 d := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact xli_ss _
  have g12 : G1[12]! = BitVec.ofInt 64 v := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g14 : G1[14]! = Gr[14]! := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have g15 : G1[15]! = Gr[15]! := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have g7 : G1[7]! = j := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have g6 : G1[6]!.setWidth 32 = BitVec.ofNat 32 d := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have g2 : G1[2]! = BitVec.ofInt 64 v := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h2]
  clear hpost4 hgpr
  xstep Hc
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S5 := ptsN_of_bytes $$ S5
  ihave S12 := ptsN_of_bytes $$ S12
  ihave S13 := ptsN_of_bytes $$ S13
  by_cases hA : 0 ≤ v ∧ v ≤ 0xffffffff
  · rw [(xli_hiA v hv1 hv2).2 hA, if_neg (by decide)] at hrip
    have hx6 : gpr32 f 6 = BitVec.ofNat 32 d := by simp only [gpr32, hgpr, g6]
    xstep Hc
    rw [hx6] at hzf hsf hof
    xstep Hc
    simp only [xli_jg d hd] at hrip
    by_cases hd8 : 7 < d
    · rw [if_pos hd8] at hrip
      iapply xli_s41 (Gr := G1) (pm := pm) (bs := bs) hcfg hrip (by rw [hgpr, g4]) g3 (by rw [hgpr, g7])
        (fun i _ => by rw [hgpr]) (by omega) $$ Hc HR HΦ Hs HW HB
      iintro %f1 %⟨hc1, hr1, h41, hk1⟩ Hs HW HB
      clear hcfg hrip hgpr
      have hrip : f1 .RIP = 0x40c4e3#64 := hr1
      have hcfg := hc1
      xstep Hc
      iapply xli_pA (Gr := G1) (pm := pm) (bs := bs ++ [0x41#8]) hcfg hrip (by rw [hgpr, h41]) g3 g5 hd
        (fun i hi => by rw [hgpr]; exact hk1 i hi) (by simp; omega) $$ Hc HR HΦ Hs HW HB
      iintro %f' %⟨hc', hr', h4', hk'⟩ Hs HW HB
      have hB : bs ++ [0x41#8] ++ [BitVec.ofNat 8 (0xb8 ||| d % 8)] ++ xliB G1[12]! 0 4 = bs ++ Jit.liB d v := by
        rw [g12, xli_B4, xli_tr]; unfold Jit.liB; rw [if_pos hA, if_pos (by omega)]; simp
      rw [hB]
      iapply xli_tail (Gr := Gr) (pm := pm) (sp := sp) (ra := ra) hc' hr' h4'
        (by rw [hk' 14 (by decide), g14]) (by rw [hk' 15 (by decide), g15]) hpr'
        $$ Hc HR HΦ Hs0 Hs Hsub S3 S5 S12 S13 HW HB Hra K
    · rw [if_neg hd8] at hrip
      iapply xli_pA (Gr := G1) (pm := pm) (bs := bs) hcfg hrip (by rw [hgpr, g4]) g3 g5 hd
        (fun i _ => by rw [hgpr]) (by omega) $$ Hc HR HΦ Hs HW HB
      iintro %f' %⟨hc', hr', h4', hk'⟩ Hs HW HB
      have hB : bs ++ [BitVec.ofNat 8 (0xb8 ||| d % 8)] ++ xliB G1[12]! 0 4 = bs ++ Jit.liB d v := by
        rw [g12, xli_B4, xli_tr]; unfold Jit.liB; rw [if_pos hA, if_neg (by omega)]; simp
      rw [hB]
      iapply xli_tail (Gr := Gr) (pm := pm) (sp := sp) (ra := ra) hc' hr' h4'
        (by rw [hk' 14 (by decide), g14]) (by rw [hk' 15 (by decide), g15]) hpr'
        $$ Hc HR HΦ Hs0 Hs Hsub S3 S5 S12 S13 HW HB Hra K
  · have hne := mt (xli_hiA v hv1 hv2).1 hA
    rw [show (BitVec.ofInt 64 v >>> 32 == 0) = false by simpa using hne, if_pos (by decide)] at hrip
    have hx2 : gpr32 f 2 = (BitVec.ofInt 64 v).setWidth 32 := by simp only [gpr32, hgpr, g2]
    xstep Hc
    rw [hx2] at hgpr
    xstep Hc
    rw [g2] at hzf
    obtain ⟨G2, hG2⟩ : ∃ G2, f .GPR = G2 := ⟨_, rfl⟩
    have k4 : G2[4]! = sp - 40 := by rw [← hG2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]
    have k3 : G2[3]! = j := by rw [← hG2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g3]
    have k7 : G2[7]! = j := by rw [← hG2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g7]
    have k6 : G2[6]!.setWidth 32 = BitVec.ofNat 32 d := by
      rw [← hG2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g6]
    have k5 : G2[5]!.setWidth 32 = BitVec.ofNat 32 d := by
      rw [← hG2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g5]
    have k12 : G2[12]! = BitVec.ofInt 64 v := by
      rw [← hG2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g12]
    have k13 : G2[13]! = BitVec.signExtend 64 ((BitVec.ofInt 64 v).setWidth 32) := by
      rw [← hG2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    have k14 : G2[14]! = Gr[14]! := by rw [← hG2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g14]
    have k15 : G2[15]! = Gr[15]! := by rw [← hG2, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g15]
    clear hgpr
    by_cases hS : -2 ^ 31 ≤ v ∧ v < 2 ^ 31
    · rw [(xli_sxS v hv1 hv2).2 hS, BitVec.sub_self] at hzf
      xstep Hc
      rw [if_pos (by decide)] at hrip
      ihave ⟨Hs2, Hs12⟩ := (slots_split (b := sp - 40 - 248) 2 12 (by bv_omega)).1 $$ Hs0
      iapply xli_pS (Gr := G2) (pm := pm) (bs := bs) (s := sp - 40) hcfg hrip (by simp only [hgpr, hG2, k4]) k3
        (by bv_omega) (by bv_omega) (by simp only [hgpr, hG2, k7]) (by simp only [hgpr, hG2, k6]) hd (fun i _ => by simp only [hgpr, hG2])
        (by omega) $$ Hc HR HΦ Hs12 Hs HW HB
      iintro %f' %⟨hc', hr', h4', hk'⟩ Hs12 Hs HW HB
      ihave Hs0 := slots_cat 2 12 (by bv_omega) $$ Hs2 Hs12
      have hB : bs ++ SafeJIT.X86.Jit.emitB 0 1 0xc7 0 false d 0 ++ xliB G2[13]! 0 4 = bs ++ Jit.liB d v := by
        rw [k13, xli_B4, xli_sxt, xli_tr]; unfold Jit.liB; rw [if_neg hA, if_pos hS]; simp
      rw [hB]
      iapply xli_tail (Gr := Gr) (pm := pm) (sp := sp) (ra := ra) hc' hr' h4'
        (by rw [hk' 14 (by decide), k14]) (by rw [hk' 15 (by decide), k15]) hpr'
        $$ Hc HR HΦ Hs0 Hs Hsub S3 S5 S12 S13 HW HB Hra K
    · have hne2 := mt (xli_sxS v hv1 hv2).1 hS
      rw [show (BitVec.signExtend 64 ((BitVec.ofInt 64 v).setWidth 32) - BitVec.ofInt 64 v == 0) = false by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h; exact hne2 (by bv_omega)] at hzf
      xstep Hc
      rw [if_neg (by decide)] at hrip
      iapply xli_pC (Gr := G2) (pm := pm) (bs := bs) (s := sp - 40) hcfg hrip (by simp only [hgpr, hG2, k4]) k3
        (by simp only [hgpr, hG2, k7]) (by simp only [gpr32, hgpr, hG2, k6]) k5 hd (fun i _ => by simp only [hgpr, hG2])
        (by omega) $$ Hc HR HΦ Hs HW HB
      iintro %f' %⟨hc', hr', h4', hk'⟩ Hs HW HB
      have hB : bs ++ [BitVec.ofNat 8 (0x48 ||| d / 8 % 2), BitVec.ofNat 8 (0xb8 ||| d % 8)] ++
          xliB G2[12]! 0 8 = bs ++ Jit.liB d v := by
        rw [k12, xli_B8]; unfold Jit.liB; rw [if_neg hA, if_neg hS]; simp
      rw [hB]
      iapply xli_tail (Gr := Gr) (pm := pm) (sp := sp) (ra := ra) hc' hr' h4'
        (by rw [hk' 14 (by decide), k14]) (by rw [hk' 15 (by decide), k15]) hpr'
        $$ Hc HR HΦ Hs0 Hs Hsub S3 S5 S12 S13 HW HB Hra K

end SafeJIT.X86.Sep
