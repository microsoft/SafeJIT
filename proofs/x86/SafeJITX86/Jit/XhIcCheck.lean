import SafeJITX86.SpecParam
import SafeJITX86.Jit.Intf.XGen
import SafeJITX86.Jit.Xh14IcC4

/-! `gen_ic_check.constprop.0` (`0x409950`, `src/x86_64/jit.c`): proof of `xh_gen_ic_check_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes up to the first branch: `tagOf`, `cmp r11d, 0xfffc`. -/
def xicL0 (bs : List Byte) : List Byte :=
  (((((bs ++ Jit.tagOfB 7) ++ Jit.emitB 0 0 0x81 7 false 11 0) ++ [(xicV 0).setWidth 8]) ++
    [(xicV 1).setWidth 8]) ++ [(xicV 2).setWidth 8]) ++ [(xicV 3).setWidth 8]

def xicB1 (bs : List Byte) : List Byte := xicL0 bs ++ Jit.branchFwdB (some 5)

def xicB2 (bs : List Byte) : List Byte :=
  ((((((((xicB1 bs ++ Jit.emitB 0 1 0x89 7 false 11 0) ++ Jit.emitB 0 1 0xc1 4 false 11 0) ++ [0x10]) ++
    Jit.emitB 0 1 0xc1 5 false 11 0) ++ [0x10]) ++ Jit.emitB 0 0 0x8b 10 true 11 0) ++
    Jit.emitB 0 0 0x83 7 false 10 0) ++ [4]) ++ Jit.branchFwdB (some 5)

def xicB3 (bs : List Byte) : List Byte :=
  (((xicB2 bs ++ Jit.emitB 0 1 0x8b 10 true 11 8) ++ Jit.emitB 0 1 0x8b 1 true 6 0) ++
    Jit.emitB 0 1 0x39 1 false 10 0) ++ Jit.branchFwdB (some 5)

theorem xic_jexec_map {α β} (g : α → β) (m : Jit.JM α) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (g <$> m) i s = (g (Jit.jexec m i s).1, (Jit.jexec m i s).2) := rfl

theorem xic_model (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.genIcCheck Jit.RDI Jit.RSI) i s =
      ([(xicB1 s.buf).length - 4, (xicB2 s.buf).length - 4, (xicB3 s.buf).length - 4],
        { s with buf := xicB3 s.buf }) := by
  have hle : Jit.le32 65532#32 =
      [(xicV 0).setWidth 8, (xicV 1).setWidth 8, (xicV 2).setWidth 8, (xicV 3).setWidth 8] := by decide
  simp [Jit.genIcCheck, Jit.jexec_bind, Jit.jexec_tagOf, Jit.jexec_branchFwdB, Jit.ALUI, Jit.MOV,
    Jit.SHIFTI, Jit.LOAD32, Jit.LOAD, Jit.ALU, Jit.jexec_emit, xic_jexec_map, Jit.TAG_OBJ, Jit.OBJ_OBJECT, Jit.T0, Jit.T1,
    Jit.ALU_CMP, Jit.SH_SHL, Jit.SH_SHR, Jit.AR_TYPE, Jit.OB_SHAPE, Jit.IC_SHAPE, Jit.CC_NE, Jit.RCX,
    Jit.RDI, Jit.RSI, Jit.R10, Jit.R11, xicB3, xicB2, xicB1, xicL0, hle]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- One iteration of the `put32` loop including the loop test `cmp ebp, 0x20; jne`. -/
theorem xic_it {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {k : Nat} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x409991#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h5 : Gr[5]! = BitVec.ofNat 64 (8 * k)) (h14 : Gr[14]! = 0xfffc#64) (hk : k < 4)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x409950#64 xicCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xpPost ((Gr.set! 13 (xicV k)).set! 5 (BitVec.ofNat 64 (8 * (k + 1)))) s
          (fun r => r = if k = 3 then 0x4099bc#64 else 0x409991#64) f'⌝ -∗
        slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j (bs ++ [(xicV k).setWidth 8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HW HB K
  iapply xic_l (E := E) (Φ := Φ) (os := os) (pm := pm) hcfg hrip h4 hj hr h5 h14 hk hl $$ Hc HR HΦ Hs HW HB
  iintro %f1 %⟨hcfg1, hrip1, h41, hk1⟩ Hs HW HB
  have h51 : (f1 .GPR)[5]! = BitVec.ofNat 64 (8 * (k + 1)) := (hk1 5 (by decide)).trans
    (by simp (disch := decide) only [vector_set!_getElem!_self])
  clear hcfg hrip h4 hr
  unfold xpK at hk1
  generalize hG1 : f1 .GPR = G1 at *
  have hx5 : gpr32 f1 5 = BitVec.ofNat 32 (8 * (k + 1)) := by
    simp only [gpr32, hG1, h51]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx5] at hzf
  xstep Hc
  have hp : xpPost ((Gr.set! 13 (xicV k)).set! 5 (BitVec.ofNat 64 (8 * (k + 1)))) s
      (fun r => r = if k = 3 then 0x4099bc#64 else 0x409991#64) f :=
    ⟨hcfg, by rw [hrip]; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide,
      by rw [hgpr]; exact h41, fun i hi => by rw [hgpr]; exact hk1 i hi⟩
  iapply K $$ %f %hp Hs HW HB

section main
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.tag_of_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- The epilogue at `0x409b5b`: `pop rax; mov eax, 3; pop rdx; pop rbx; pop rbp; pop r12; pop r13; pop r14;
ret`. -/
theorem xic_epi {V Gr : Vector (BitVec 64) 16} {f : Regs} {pm' : Perm} {dq' : DFrac} {sp ra : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x409b5b#64) (h4 : (f .GPR)[4]! = sp - 56) (hk : xpK V f)
    (h15 : V[15]! = Gr[15]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x409950#64 xicCode -∗ slots (sp - 336) 37 -∗
      bytesAt (sp - 40) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesAt (sp - 32) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[14]!) -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f' ∧ (f' .GPR)[0]!.setWidth 32 = 3#32⌝ -∗ slots (sp - 336) 42 -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs S3 S5 S12 S13 S14 Hra K
  unfold xpK at hk
  generalize hG9 : f .GPR = G9 at *
  ihave ⟨Hs, %p2, P2⟩ := x14_top 36 (b := sp - 48) (by bv_omega) $$ Hs
  ihave ⟨Hs, %p1, P1⟩ := x14_top 35 (b := sp - 56) (by bv_omega) $$ Hs
  xstep Hc with P1 (v := p1)
  all_goals try (rw [h4])
  all_goals try xq
  xstep Hc
  xstep Hc with P2 (v := p2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xq
  ihave Hs := x14_untop 35 (b := sp - 56) (by bv_omega) $$ Hs P1
  ihave Hs := x14_untop 36 (b := sp - 48) (by bv_omega) $$ Hs P2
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
  have h4r : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hk 15 (by decide), h15]
  have heax : (f .GPR)[0]!.setWidth 32 = 3#32 := by xrg
  clear hgpr
  xstep Hc with Hra (v := ra)
  all_goals try (rw [h4r])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f ∧ (f .GPR)[0]!.setWidth 32 = 3#32 := by
    refine ⟨⟨hcfg, hrip, ?_, ?_⟩, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4r]
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hcs _ (by decide)
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact heax
  ihave Hs := x14_untop 37 (b := sp - 40) (by bv_omega) $$ Hs S3
  ihave Hs := x14_untop 38 (b := sp - 32) (by bv_omega) $$ Hs S5
  ihave Hs := x14_untop 39 (b := sp - 24) (by bv_omega) $$ Hs S12
  ihave Hs := x14_untop 40 (b := sp - 16) (by bv_omega) $$ Hs S13
  ihave Hs := x14_untop 41 (b := sp - 8) (by bv_omega) $$ Hs S14
  iapply K $$ %f %hret Hs Hra

theorem xic_s1 (sp : Addr) : sp - 40 - 296 = sp - 336 := by bv_omega

theorem xic_s2 (sp : Addr) : sp - 40 - 16 = sp - 56 := by bv_omega

theorem xic_tagOfB_len (r : Nat) : (Jit.tagOfB r).length ≤ 21 := by
  have h1 := xp_emitB_len 0 1 0x89 r false Jit.T0 0
  have h2 := xp_emitB_len 0 1 0xc1 Jit.SH_SHR false Jit.T0 0
  simp only [Jit.tagOfB, List.length_append, List.length_singleton]; omega

set_option maxHeartbeats 16000000 in
spec_holds xh_gen_ic_check_spec := by
  replace hrip : f .RIP = 0x409950#64 := hrip
  rw [xic_model]
  simp only [List.getD_cons_zero, List.getD_cons_succ, xicB3, xicB2, xicB1, xicL0]
  have hT := xic_tagOfB_len 7
  have hE0 := xp_emitB_len 0 0 0x81 7 false 11 0
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  iintro #HR #HΦ Hs HW HB Pm0 Pm1 Pm2 Hra K
  ihave #Hc := (rtCtx_text.trans xic_code) $$ HR
  -- prologue: `push r14; mov r14d, 0xfffc; push r13; push r12; mov r12, rsi; mov esi, 7;
  -- push rbp; xor ebp, ebp; push rbx; mov rbx, rdi`
  ihave ⟨Hs, %q14, S14⟩ := x14_top 41 (b := sp - 8) (by bv_omega) $$ Hs
  xstep Hc with S14 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [hsp])
  all_goals try xq
  xstep Hc
  ihave ⟨Hs, %q13, S13⟩ := x14_top 40 (b := sp - 16) (by bv_omega) $$ Hs
  xstep Hc with S13 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try xq
  ihave ⟨Hs, %q12, S12⟩ := x14_top 39 (b := sp - 24) (by bv_omega) $$ Hs
  xstep Hc with S12 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try xq
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %q5, S5⟩ := x14_top 38 (b := sp - 32) (by bv_omega) $$ Hs
  xstep Hc with S5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try xq
  xstep Hc
  ihave ⟨Hs, %q3, S3⟩ := x14_top 37 (b := sp - 40) (by bv_omega) $$ Hs
  xstep Hc with S3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try xq
  xstep Hc
  ihave ⟨Hs, %qa, Sa⟩ := x14_top 36 (b := sp - 40 - 8) (by bv_omega) $$ Hs
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x409970#64 := ⟨_, rfl⟩
  xstep Hc with Sa writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try (subst hra1; xq)
  obtain ⟨G1, hG1⟩ : ∃ G1, f .GPR = G1 := ⟨_, rfl⟩
  have h13 : G1[3]! = j := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
  have h15 : G1[5]! = 0#64 := by rw [← hG1]; xrg
  have h112 : G1[12]! = m := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h6]
  have h114 : G1[14]! = 0xfffc#64 := by rw [← hG1]; xrg
  have h113 : G1[13]! = Gr[13]! := by rw [← hG1]; xrg
  have h115 : G1[15]! = Gr[15]! := by rw [← hG1]; xrg
  have h14 : G1[4]! = sp - 40 - 8 := by
    rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    bv_omega
  have M := x14_tag (E := E) (Φ := Φ) (V := G1) (os := os) (pm := pm) (a := sp - 336) (n := 36)
    (s := sp - 40) (ra := ra1) (j := j) (bs := s.buf) (r := 7) hcfg hrip (by rw [hG1, h14])
    (fun i _ => by rw [hG1]) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [← h13, ← hG1]; xrg) (by xrg) (by omega) (by omega)
  iapply M $$ HR HΦ Hs Sa HW HB
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs HW HB
  subst hra1
  clear hgpr hcfg hrip M
  unfold xpK at hk2
  generalize hG2 : f2 .GPR = G2 at *
  have h23 : G2[3]! = j := (hk2 3 (by decide)).trans h13
  -- `push 0; mov r8d, 7; mov rdi, rbx; push 0xb; xor r9d, r9d; mov ecx, 0x81; xor edx, edx;
  -- xor esi, esi; call emit`
  ihave ⟨Hs, %qb, Sb⟩ := x14_top 36 (b := sp - 48) (by bv_omega) $$ Hs
  obtain ⟨z0, hz0⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with Sb writes (bytesOf 8 z0)
  all_goals try (rw [h42])
  all_goals try (subst hz0; xq)
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qc, Sc⟩ := x14_top 35 (b := sp - 56) (by bv_omega) $$ Hs
  obtain ⟨zb, hzb⟩ : ∃ v : BitVec 64, v = 0xb#64 := ⟨_, rfl⟩
  xstep Hc with Sc writes (bytesOf 8 zb)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42])
  all_goals try (subst hzb; xq)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qd, Sd⟩ := x14_top 34 (b := sp - 64) (by bv_omega) $$ Hs
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40998e#64 := ⟨_, rfl⟩
  xstep Hc with Sd writes (bytesOf 8 ra2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42])
  all_goals try (subst hra2; xq)
  have M := x14_emit (E := E) (Φ := Φ) (V := G1) (os := os) (pm := pm) (a := sp - 336) (n := 34) (s := sp - 56)
    (ra := ra2) (wa := zb) (wd := z0) (j := j) (bs := s.buf ++ Jit.tagOfB 7) (pfx := 0) (w := 0)
    (opc := 0x81) (reg := 7) (mem := false) (rm := 11) (disp := 0) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]; bv_omega)
    (by have hr := hk2; xkr) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h23])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hzb]; decide) (by rw [hz0]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [List.length_append]; omega)
  rw [show sp - 56 - 8 = sp - 64 by bv_omega, show sp - 56 + 8 = sp - 48 by bv_omega] at M
  iapply M $$ HR HΦ Hs Sd Sc Sb HW HB
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs Sc Sb HW HB
  subst hra2
  clear hgpr hcfg hrip M
  unfold xpK at hk3
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with Sc (v := zb)
  all_goals try (rw [h43])
  all_goals try xq
  xstep Hc with Sb (v := z0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43])
  all_goals try xq
  ihave Hs := x14_untop 35 (b := sp - 56) (by bv_omega) $$ Hs Sc
  ihave Hs := x14_untop 36 (b := sp - 48) (by bv_omega) $$ Hs Sb
  have hE1 := xp_emitB_len 0 1 0x89 7 false 11 0
  have hE2 := xp_emitB_len 0 1 0xc1 4 false 11 0
  have hE3 := xp_emitB_len 0 1 0xc1 5 false 11 0
  have hE4 := xp_emitB_len 0 0 0x8b 10 true 11 0
  have hE5 := xp_emitB_len 0 0 0x83 7 false 10 0
  have hE6 := xp_emitB_len 0 1 0x8b 10 true 11 8
  have hE7 := xp_emitB_len 0 1 0x8b 1 true 6 0
  have hE8 := xp_emitB_len 0 1 0x39 1 false 10 0
  have hbf : (Jit.branchFwdB (some 5)).length = 6 := by simp [Jit.branchFwdB, Jit.le32]
  -- the `put32` loop
  have hk4 : xpK G1 f3 := by have hr := hk3; xkr
  have h44 : (f3 .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43]; bv_omega
  clear hgpr
  ihave ⟨Hs1, Hs⟩ := (slots_split (b := sp - 40 - 152) 18 19 (by bv_omega)).1 $$ Hs
  iapply xic_it (E := E) (Φ := Φ) (os := os) (pm := pm) (k := 0) hcfg hrip h44 h13 hk4 (by rw [h15]) h114
    (by decide) (by simp only [List.length_append]; omega) $$ Hc HR HΦ Hs HW HB
  iintro %fa %⟨hca, hra, h4a, hka⟩ Hs HW HB
  iapply xic_it (E := E) (Φ := Φ) (os := os) (pm := pm) (k := 1) hca
    (by have h : fa .RIP = _ := hra; rw [h]; decide) h4a
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h13]) hka
    (by simp (disch := decide) only [vector_set!_getElem!_self])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h114])
    (by decide) (by simp only [List.length_append, List.length_singleton]; omega) $$ Hc HR HΦ Hs HW HB
  iintro %fb %⟨hcb, hrb, h4b, hkb⟩ Hs HW HB
  iapply xic_it (E := E) (Φ := Φ) (os := os) (pm := pm) (k := 2) hcb
    (by have h : fb .RIP = _ := hrb; rw [h]; decide) h4b
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h13]) hkb
    (by simp (disch := decide) only [vector_set!_getElem!_self])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h114])
    (by decide) (by simp only [List.length_append, List.length_singleton]; omega) $$ Hc HR HΦ Hs HW HB
  iintro %fc %⟨hcc, hrc, h4c, hkc⟩ Hs HW HB
  iapply xic_it (E := E) (Φ := Φ) (os := os) (pm := pm) (k := 3) hcc
    (by have h : fc .RIP = _ := hrc; rw [h]; decide) h4c
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h13]) hkc
    (by simp (disch := decide) only [vector_set!_getElem!_self])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h114])
    (by decide) (by simp only [List.length_append, List.length_singleton]; omega) $$ Hc HR HΦ Hs HW HB
  iintro %fd %⟨hcd, hrd, h4d, hkd⟩ Hs HW HB
  ihave Hs := slots_cat 18 19 (by bv_omega) $$ Hs1 Hs
  ihave Hs := slots_mv (b := sp - 40 - 296) (by bv_omega) $$ Hs
  -- the three branches
  iapply xic_c1 (E := E) (Φ := Φ) (os := os) (pm := pm) (s := sp - 40) hcd
    (by have h : fd .RIP = _ := hrd; rw [h]; decide) h4d
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h13])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h112]) hkd (by bv_omega) (by bv_omega)
    (by simp only [List.length_append, List.length_singleton]; omega) $$ Hc HR HΦ Hs HW HB Pm0
  iintro %fe %⟨hce, hre, h4e, hke⟩ Hs HW HB Pm0
  iapply xic_c2 (E := E) (Φ := Φ) (os := os) (pm := pm) (s := sp - 40) hce hre h4e
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h13]) hke (by bv_omega) (by bv_omega)
    (by simp only [List.length_append, List.length_singleton]; omega) $$ Hc HR HΦ Hs HW HB
  iintro %fg %⟨hcg, hrg, h4g, hkg⟩ Hs HW HB
  iapply xic_c3 (E := E) (Φ := Φ) (os := os) (pm := pm) (s := sp - 40) hcg hrg h4g
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h13]) hkg (by bv_omega) (by bv_omega)
    (by simp only [List.length_append, List.length_singleton]; omega) $$ Hc HR HΦ Hs HW HB
  iintro %fh %⟨⟨hch, hrh, h4h, hkh⟩, h0h⟩ Hs HW HB
  iapply xic_c4 (E := E) (Φ := Φ) (os := os) (pm := pm) (s := sp - 40) hch hrh h4h
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h13])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h112]) hkh h0h (by bv_omega) (by bv_omega)
    (by simp only [List.length_append, List.length_singleton]; omega) $$ Hc HR HΦ Hs HW HB Pm1 Pm2
  iintro %f9 %⟨hcfg, hrip, h49, hk9⟩ Hs HW HB Pm1 Pm2
  ihave Hs := slots_mv (b := sp - 336) (xic_s1 sp) $$ Hs
  iapply xic_epi (E := E) (Φ := Φ) (Gr := Gr) hcfg hrip
    (by rw [h49]; exact xic_s2 sp) hk9 (by simp (disch := decide) only [vector_set!_getElem!_ne, h115]) hpr'
    $$ Hc Hs S3 S5 S12 S13 S14 Hra
  iintro %f' %⟨hret, heax⟩ Hs Hra
  iapply K $$ %f' %hret [Hs HW HB Pm0 Pm1 Pm2] Hra
  isplitl []
  · ipureintro; exact heax
  isplitl [Hs]
  · iexact Hs
  isplitl [HW]
  · iexact HW
  isplitl [HB]
  · iexact HB
  isplitl [Pm0]
  · iexact Pm0
  isplitl [Pm1]
  · iexact Pm1
  iexact Pm2

end main

end SafeJIT.X86.Sep
