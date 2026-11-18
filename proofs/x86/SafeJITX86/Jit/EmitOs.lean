import SafeJITX86.SpecParam
import SafeJITX86.Jit.EmitOsP6
import SafeJITX86.Jit.Xh14Tac

/-! `emit` (`0x4088c0`, `src/x86_64/jit.c`): proof of `emit_os_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xeo_PE_emitB (pfx w opc reg rm : Nat) (mem : Bool) (disp : Int) :
    xeoPE pfx w opc reg rm mem disp = Jit.emitB pfx w opc reg mem rm disp := by
  have hm : Jit.modOf (rm % 8) disp = Jit.modOf rm disp := by simp [Jit.modOf, Nat.mod_mod]
  cases mem <;>
    simp [xeoPE, xeoPX, xeoPA, xeoPO, xeoPM, xeoPRm, xeoPR, xeoPR2, Jit.emitB, Jit.memB, hm, Jit.RSP,
      Nat.or_assoc]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- The epilogues (`0x408992`, `0x408a53`, `0x408b33`): `add rsp, 0x18; pop rbx; pop rbp; pop r12;
pop r13; pop r14; pop r15; ret`. -/
theorem xeo12_epi {Gr : Vector (BitVec 64) 16} {f : Regs} {pm' : Perm} {dq' : DFrac} {sp ra : Addr}
    (hend : xeoEnd (sp - 72) f) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x4088c0#64 xeo12Code -∗
      bytesAt (sp - 48) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesAt (sp - 40) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesAt (sp - 32) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[14]!) -∗ bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[15]!) -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 48) 6 -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4⟩ := hend
  iintro #Hc S3 S5 S12 S13 S14 S15 Hra K
  generalize hG9 : f .GPR = G9 at *
  rcases hrip with hrip | hrip | hrip
  all_goals
    xstep Hc
    xstep Hc with S3 (v := Gr[3]!)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
    all_goals try xq
    xstep Hc with S5 (v := Gr[5]!)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
    all_goals try xq
    xstep Hc with S12 (v := Gr[12]!)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
    all_goals try xq
    xstep Hc with S13 (v := Gr[13]!)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
    all_goals try xq
    xstep Hc with S14 (v := Gr[14]!)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
    all_goals try xq
    xstep Hc with S15 (v := Gr[15]!)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
    all_goals try xq
    have h4r : (f .GPR)[4]! = sp := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
    have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    clear hgpr
    xstep Hc with Hra (v := ra)
    all_goals try (rw [h4r])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4r]
      · intro i hi
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hcs _ (by decide)
    ihave S3 := ptsN_of_bytes $$ S3
    ihave Hs := slots_of_ptsN $$ S3
    ihave Hs := x14_untop 1 (b := sp - 40) (by bv_omega) $$ Hs S5
    ihave Hs := x14_untop 2 (b := sp - 32) (by bv_omega) $$ Hs S12
    ihave Hs := x14_untop 3 (b := sp - 24) (by bv_omega) $$ Hs S13
    ihave Hs := x14_untop 4 (b := sp - 16) (by bv_omega) $$ Hs S14
    ihave Hs := x14_untop 5 (b := sp - 8) (by bv_omega) $$ Hs S15
    iapply K $$ %f %hret Hs Hra

theorem xeo_ptsN_mv {a b : Addr} {dq : DFrac} {p : Perm} {n : Nat} {w : BitVec (8 * n)} (h : a = b) :
    ptsN a dq p n w ⊢ ptsN b dq p n w := h ▸ .rfl

theorem xeo_os_in : osIs os ⊢ stdStreams os -∗ errno -∗ allocInv -∗ xjOs os := by
  iintro H1 H2 H3 H4; unfold xjOs; iframe H1; iframe H2; iframe H3; iexact H4

theorem xeo_os_out : xjOs os ⊢ osIs os ∗ stdStreams os ∗ errno ∗ allocInv := .rfl

theorem xeo_cat (x : BitVec 64) :
    @HAppend.hAppend _ _ _ BitVec.instHAppendHAddNat (x.extractLsb' 32 32) (x.extractLsb' 0 32) = x := by
  bv_decide

theorem xeo_sw (x : BitVec 64) : ((x.setWidth 32).setWidth 64).setWidth 8 = x.setWidth 8 := by bv_decide

set_option maxHeartbeats 16000000 in
spec_holds emit_os_spec := by
  replace hrip : f .RIP = 0x4088c0#64 := hrip
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  iintro #HR #HΦ Hs Hos HS He HA HB Hra Pa Pd K
  ihave #Hc := (rtCtx_text.trans xeo12_code) $$ HR
  ihave ⟨Hs, %q15, S15⟩ := x14_top 27 (b := sp - 8) (by bv_omega) $$ Hs
  xstep Hc with S15 writes (bytesOf 8 Gr[15]!)
  all_goals try (rw [hsp])
  all_goals try xq
  xstep Hc
  ihave ⟨Hs, %q14, S14⟩ := x14_top 26 (b := sp - 16) (by bv_omega) $$ Hs
  xstep Hc with S14 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try xq
  xstep Hc
  ihave ⟨Hs, %q13, S13⟩ := x14_top 25 (b := sp - 24) (by bv_omega) $$ Hs
  xstep Hc with S13 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try xq
  ihave ⟨Hs, %q12, S12⟩ := x14_top 24 (b := sp - 32) (by bv_omega) $$ Hs
  xstep Hc with S12 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try xq
  ihave ⟨Hs, %q5, S5⟩ := x14_top 23 (b := sp - 40) (by bv_omega) $$ Hs
  xstep Hc with S5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try xq
  xstep Hc
  ihave ⟨Hs, %q3, S3⟩ := x14_top 22 (b := sp - 48) (by bv_omega) $$ Hs
  xstep Hc with S3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try xq
  xstep Hc
  xstep Hc
  have h4s : (f .GPR)[4]! = sp - 72 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  ihave ⟨Pa0, Pa1⟩ := (ptsN_8_split va).1 $$ Pa
  rw [ptsN_eq_bytes 4 (sp + 8#64) (va.extractLsb' 0 32)]
  xstep Hc with Pa0 (v := va.extractLsb' 0 32)
  all_goals try (rw [show Gr[4]! - 8 - 8 - 8 - 8 - 8 - 8 - 24#64 + 80#64 = sp + 8#64 by rw [hsp]; bv_omega])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 - 24#64 + 80#64 = sp + 8#64 by bv_omega])
  all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
  all_goals try (exact hdat.load4 hfit)
  all_goals try (simpa using hdat.readable hfit hpa (n := 4) (off := 0) (by simp [bytesOf]))
  ihave ⟨Pd0, Pd1⟩ := (ptsN_8_split vd).1 $$ Pd
  rw [ptsN_eq_bytes 4 (sp + 16#64) (vd.extractLsb' 0 32)]
  xstep Hc with Pd0 (v := vd.extractLsb' 0 32)
  all_goals try (rw [show Gr[4]! - 8 - 8 - 8 - 8 - 8 - 8 - 24#64 + 88#64 = sp + 16#64 by rw [hsp]; bv_omega])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 - 24#64 + 88#64 = sp + 16#64 by bv_omega])
  all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
  all_goals try (exact hdat.load4 hfit)
  all_goals try (simpa using hdat.readable hfit hpa (n := 4) (off := 0) (by simp [bytesOf]))
  xeo_norm2
  obtain ⟨G1, hG1⟩ : ∃ G1, f .GPR = G1 := ⟨_, rfl⟩
  have e4 : G1[4]! = sp - 72 := by rw [← hG1]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  have e7 : G1[7]! = j := by rw [← hG1]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try exact h7
  have e3 : G1[3]! = j := by rw [← hG1]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try exact h7
  have e2 : gpr32 f 2 = BitVec.ofNat 32 w := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h2
  have e6 : gpr32 f 6 = BitVec.ofNat 32 pfx := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  have e5 : G1[5]!.setWidth 32 = BitVec.ofNat 32 reg := by
    rw [← hG1]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    first | rfl | (simp; done) | (rw [← h8]; bv_decide)
  have e15 : G1[15]!.setWidth 32 = BitVec.ofNat 32 opc := by
    rw [← hG1]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    first | rfl | (simp; done) | (rw [← h1]; bv_decide)
  have e14 : G1[14]!.setWidth 8 = if mem then 1#8 else 0#8 := by
    rw [← hG1]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [xeo_sw, h9]
  have e13 : G1[13]!.setWidth 32 = BitVec.ofNat 32 rm := by
    rw [← hG1]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [← hva]; bv_decide
  have e12 : G1[12]!.setWidth 32 = BitVec.ofInt 32 disp := by
    rw [← hG1]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [← hvd]; bv_decide
  ihave HW := xeo_os_in $$ Hos HS He HA
  ihave ⟨Hlo, Hloc⟩ := (slots_split (b := sp - 72) 19 3 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, L0⟩, Hloc⟩ := slots_succ.1 $$ Hloc
  ihave ⟨⟨%w8, L8⟩, Hloc⟩ := slots_succ.1 $$ Hloc
  ihave ⟨H8, H12⟩ := (ptsN_8_split w8).1 $$ L8
  ihave H8 := xeo_ptsN_mv (b := sp - 72 + 8#64) (by bv_omega) $$ H8
  ihave H12 := xeo_ptsN_mv (b := sp - 72 + 12#64) (by bv_omega) $$ H12
  ihave Hlo := slots_mv (b := sp - 72 - 152) (by bv_omega) $$ Hlo
  iapply xeo12_pE (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := G1) (s := sp - 72) (disp := disp) (mem := mem)
    hcfg hrip (by rw [hG1]; exact e4) (by rw [hG1]; exact e7) e3 (fun i _ => by rw [hG1]) e2 hw e6 hpfx
    e5 hreg e13 hrm e12 hd1 hd2 e14 e15 hopc (by omega) $$ Hc HR HΦ Hlo HW H8 H12 HB
  unfold xeoK2 xeoK
  iintro %a8 %a12 H8 H12 %f2 %hend Hlo HW HB
  ihave H12 := xeo_ptsN_mv (b := sp - 72 + 8#64 + 4) (by bv_omega) $$ H12
  ihave L8 := ptsN_4_4 (a := sp - 72 + 8#64) (dq := .own 1) (p := rwPerm) a8 a12 $$ [H8 H12]
  · isplitl [H8]; · iexact H8
    iexact H12
  ihave L8 := xeo_ptsN_mv (n := 8) (w := a12 ++ a8) (b := sp - 64) (by bv_omega) $$ L8
  ihave Hlo := slots_mv (b := sp - 224) (by bv_omega) $$ Hlo
  ihave Hlo := x14_untopP 19 (b := sp - 72) (by bv_omega) $$ Hlo L0
  ihave Hlo := x14_untopP 20 (b := sp - 64) (by bv_omega) $$ Hlo L8
  ihave Hlo := slots_cat 21 1 (by bv_omega) $$ Hlo Hloc
  iapply xeo12_epi (E := E) (Φ := Φ) (Gr := Gr) hend hpr' $$ Hc S3 S5 S12 S13 S14 S15 Hra
  iintro %f3 %hret Hhi Hra
  ihave Hs := slots_cat 22 6 (by bv_omega) $$ Hlo Hhi
  ihave ⟨Hos, HS, He, HA⟩ := xeo_os_out $$ HW
  rw [← ptsN_eq_bytes 4 (sp + 8#64) (va.extractLsb' 0 32), ← ptsN_eq_bytes 4 (sp + 16#64) (vd.extractLsb' 0 32)]
  ihave Pa := ptsN_4_4 (a := sp + 8#64) (dq := dqa) (p := pa) (va.extractLsb' 0 32) (va.extractLsb' 32 32) $$ [Pa0 Pa1]
  · isplitl [Pa0]; · iexact Pa0
    iexact Pa1
  ihave Pd := ptsN_4_4 (a := sp + 16#64) (dq := dqa) (p := pa) (vd.extractLsb' 0 32) (vd.extractLsb' 32 32) $$ [Pd0 Pd1]
  · isplitl [Pd0]; · iexact Pd0
    iexact Pd1
  rw [xeo_cat va, xeo_cat vd, xeo_PE_emitB]
  iapply K $$ %f3 %hret [Hs Hos HS He HA HB Pa Pd] Hra
  simp only []
  iframe Hs; iframe Hos; iframe HS; iframe He; iframe HA; iframe HB; iframe Pa; iexact Pd

end SafeJIT.X86.Sep
