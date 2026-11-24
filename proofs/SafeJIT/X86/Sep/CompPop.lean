/-
`emit_pop(c)` (at `0x402010`, `src/compiler.c`) in the separation logic: the two peepholes
(`TONUM DUP INC/DEC SET x; POP` → `INC/DEC SET x` and `DUP SET x; POP` → `SET x`), each with a
forward `memmove` of the `SET` instruction, else a tail call `emit_op_effect(c, POP, 1, 0)`.
-/
import SafeJIT.X86.Sep.Intf.CompPop
import SafeJIT.X86.Sep.CompPopBuf
import SafeJIT.X86.Sep.CompPopLemmas
import SafeJIT.X86.Sep.CompOpEffect

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `emit_pop`, `0x402010`–`0x40217b`. -/
def popCode : List Byte :=
  [0x41, 0x54, 0x55, 0x53, 0x48, 0x8b, 0x9f, 0x80, 0x00, 0x00, 0x00, 0x48, 0x63, 0x83, 0x68, 0x60,
   0x00, 0x00, 0x83, 0xf8, 0x02, 0x7e, 0x59, 0x8d, 0x68, 0xfe, 0x3b, 0xab, 0x70, 0x60, 0x00, 0x00,
   0x7e, 0x26, 0x48, 0x8b, 0x4b, 0x10, 0x4c, 0x63, 0xe0, 0x42, 0x0f, 0xb6, 0x14, 0x21, 0x83, 0xe2,
   0xfd, 0x80, 0xfa, 0x05, 0x75, 0x12, 0x4a, 0x8d, 0x54, 0x21, 0xfd, 0x80, 0x3a, 0x1e, 0x0f, 0x84,
   0xa4, 0x00, 0x00, 0x00, 0x0f, 0x1f, 0x40, 0x00, 0x8b, 0x93, 0x6c, 0x60, 0x00, 0x00, 0x85, 0xd2,
   0x78, 0x07, 0x8d, 0x4a, 0x01, 0x39, 0xc1, 0x74, 0x27, 0x5b, 0x31, 0xc9, 0x5d, 0xba, 0x01, 0x00,
   0x00, 0x00, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x41, 0x5c, 0xe9, 0x02, 0xfa, 0xff, 0xff, 0x66, 0x90,
   0x85, 0xc0, 0x78, 0xe5, 0xeb, 0xd2, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x8b, 0x73, 0x10, 0x48, 0x63, 0xca, 0x48, 0x01, 0xf1, 0x80, 0x39, 0x02, 0x75, 0xca, 0x3b,
   0x93, 0x70, 0x60, 0x00, 0x00, 0x7c, 0xc2, 0x48, 0x01, 0xc6, 0x0f, 0xb6, 0x06, 0x83, 0xe0, 0xfd,
   0x3c, 0x05, 0x75, 0xb5, 0xba, 0x03, 0x00, 0x00, 0x00, 0x48, 0x89, 0xcf, 0xe8, 0x2f, 0x8c, 0x00,
   0x00, 0x48, 0x63, 0x8b, 0x6c, 0x60, 0x00, 0x00, 0x48, 0x8b, 0x53, 0x20, 0xc7, 0x44, 0x4a, 0x02,
   0xff, 0xff, 0xff, 0xff, 0x83, 0x6b, 0x18, 0x01, 0x83, 0x6b, 0x30, 0x01, 0x89, 0x8b, 0x68, 0x60,
   0x00, 0x00, 0xc7, 0x83, 0x6c, 0x60, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xe9, 0x85, 0x00, 0x00,
   0x00, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x42, 0x80, 0x7c, 0x21, 0xfe, 0x02, 0x49, 0x8d,
   0x74, 0x24, 0xfe, 0x0f, 0x85, 0x4f, 0xff, 0xff, 0xff, 0x42, 0x0f, 0xb6, 0x4c, 0x21, 0xff, 0x44,
   0x8d, 0x41, 0xe1, 0x41, 0x80, 0xf8, 0x01, 0x0f, 0x87, 0x3b, 0xff, 0xff, 0xff, 0x88, 0x0a, 0x48,
   0x8b, 0x43, 0x10, 0xba, 0x03, 0x00, 0x00, 0x00, 0x4a, 0x8d, 0x0c, 0x20, 0x48, 0x8d, 0x3c, 0x30,
   0x48, 0x89, 0xce, 0xe8, 0xb8, 0x8b, 0x00, 0x00, 0x48, 0x8b, 0x43, 0x20, 0x4b, 0x8d, 0x14, 0x24,
   0xbe, 0xff, 0xff, 0xff, 0xff, 0x0f, 0xb7, 0x4c, 0x10, 0xfa, 0x66, 0x89, 0x4c, 0x10, 0xfc, 0xb9,
   0xff, 0xff, 0xff, 0xff, 0x66, 0x42, 0x89, 0x0c, 0x60, 0x66, 0x89, 0x74, 0x10, 0xfe, 0x83, 0x6b,
   0x18, 0x02, 0x83, 0x6b, 0x30, 0x01, 0x89, 0xab, 0x68, 0x60, 0x00, 0x00, 0xc7, 0x83, 0x6c, 0x60,
   0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x5b, 0x5d, 0x41, 0x5c, 0xc3]

variable [G : EngineGS]

theorem pop_code : textCode ⊢ codeAt 0x402010#64 popCode := textCode_code (by decide +kernel)

theorem xpp_a0 (pd : Addr) (n : Nat) :
    pd + BitVec.ofNat 64 (n + 3) <<< 1#2 = pd + BitVec.ofNat 64 (2 * (n + 3)) := by
  congr 1
  rw [BitVec.shiftLeft_eq']
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem xpp_a6 (pd : Addr) (n : Nat) :
    pd + (BitVec.ofNat 64 (n + 3) + BitVec.ofNat 64 (n + 3)) + 18446744073709551610#64 =
      pd + BitVec.ofNat 64 (2 * n) := by
  bv_omega

theorem xpp_a4 (pd : Addr) (n : Nat) :
    pd + (BitVec.ofNat 64 (n + 3) + BitVec.ofNat 64 (n + 3)) + 18446744073709551612#64 =
      pd + BitVec.ofNat 64 (2 * (n + 1)) := by
  bv_omega

theorem xpp_a2 (pd : Addr) (n : Nat) :
    pd + (BitVec.ofNat 64 (n + 3) + BitVec.ofNat 64 (n + 3)) + 18446744073709551614#64 =
      pd + BitVec.ofNat 64 (2 * (n + 2)) := by
  bv_omega

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 4000000 in
/-- The epilogue of `emit_pop` at `0x402176`: restore `rbx`, `rbp`, `r12` and return. -/
theorem xpp_ret {Gr : Vector (BitVec 64) 16} {f : Regs} {sp : Addr}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x402176#64)
    (h4 : (f .GPR)[4]! = sp - 24) (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x402010#64 popCode -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 24) 3 -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc S1 S2 S3 Hra K
  simp only [ptsN_eq_bytes]
  xstep Hc with S1 (v := Gr[3]!)
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc with S2 (v := Gr[5]!)
  all_goals try (rw [h4, show sp - 24 + 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc with S3 (v := Gr[12]!)
  all_goals try (rw [h4, show sp - 24 + 8 + 8 = sp - 8 by bv_omega])
  all_goals try mside
  xstep Hc with Hra (v := ra)
  all_goals try (rw [h4, show sp - 24 + 8 + 8 + 8 = sp by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact hr _ (by decide)
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S2 := slots_of_ptsN $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave S1 := slots_cat 1 1 (by bv_omega) $$ S1 S2
  ihave S1 := slots_cat 2 1 (by bv_omega) $$ S1 S3
  iapply K $$ %f %hret S1 Hra

set_option maxHeartbeats 8000000 in
/-- `0x402069`: restore `rbx`, `rbp`, `r12` and tail-call `emit_op_effect(c, POP, 1, 0)`. -/
theorem xpp_tail {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp c s : Addr} {e : Em}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x402069#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h7 : (f .GPR)[7]! = c) (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hal : sp.toNat % 16 = 8) (hsl : 1880 ≤ sp.toNat) (hs1 : 1 ≤ e.sp) :
    ⊢ codeAt 0x402010#64 popCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1872) 231 -∗
      rtWorld -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(slots (sp - 1872) 234 ∗ rtWorld ∗
        cpVarsF fa ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s (e.emitIns Op.POP 1 0 []))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs HW S1 S2 S3 Hfs HE Hra K
  rw [ptsN_eq_bytes 8 (sp - 24), ptsN_eq_bytes 8 (sp - 16), ptsN_eq_bytes 8 (sp - 8)]
  xstep Hc with S1 (v := Gr[3]!)
  all_goals try (rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc with S2 (v := Gr[5]!)
  all_goals try (rw [h4, show sp - 24 + 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc with S3 (v := Gr[12]!)
  all_goals try (rw [h4, show sp - 24 + 8 + 8 = sp - 8 by bv_omega])
  all_goals try mside
  xstep Hc
  have h4f : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have h7f : (f .GPR)[7]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have hkf : ∀ j ∈ calleeSaved, (f .GPR)[j]! = Gr[j]! := by
    intro j hj
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      exact hr _ (by decide)
  have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e) (op := 1) (pops := 1) (pushes := 0) hcfg hrip hpr'
    (by rw [h4f]; exact hal) (by rw [h4f]; omega)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
    (by decide) hs1 (by decide)
  rw [h4f, h7f] at M
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S2 := slots_of_ptsN $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave Hs := slots_cat 231 1 (by bv_omega) $$ Hs S1
  ihave Hs := slots_cat 232 1 (by bv_omega) $$ Hs S2
  ihave Hs := slots_cat 233 1 (by bv_omega) $$ Hs S3
  ihave ⟨H4, Hs⟩ := (slots_split (b := sp - 1856) 2 232 (by bv_omega)).1 $$ Hs
  iapply M $$ HC HΦ HV Hs HW Hfs HE Hra
  iintro %f4 %hret ⟨-, Hs, HW, HV, Hfs, HE⟩ Hra
  iapply K $$ %f4 %(hret.mono hkf) [Hs H4 HW HV Hfs HE] Hra
  simp only []
  ihave Hs := slots_cat 2 232 (by bv_omega) $$ H4 Hs
  rw [show e.emitIns Op.POP 1 0 [] = e.emitOpEffect 1 1 0 from rfl]
  iframe

set_option maxHeartbeats 8000000 in
/-- The second peephole at `0x4020b4` (`rcx = pc + p`, `rsi = pc + p + 1`): `DUP SET x` → `SET x`. -/
theorem xpp_body2 {Gr : Vector (BitVec 64) 16} {f : Regs} {sp s pc pd pt : Addr} {cap : Nat} {e : Em} {p : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4020b4#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = s) (h1 : (f .GPR)[1]! = pc + BitVec.ofNat 64 p)
    (h6 : (f .GPR)[6]! = pc + BitVec.ofNat 64 (p + 1)) (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hok : emOk e cap) (hp : e.prevOp = p) (hl : e.lastOp = (p + 1 : Nat)) (hlen : e.code.length = p + 4)
    (hs1 : 1 ≤ e.sp) :
    ⊢ codeAt 0x402010#64 popCode -∗ codeAt 0x40acf0#64 mmoveCode -∗ slots (sp - 1872) 231 -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      emAtU s e pc pd pt cap -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 1872) 234 -∗ emAt s (e.peep2 p) -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Hm Hs S1 S2 S3 HU Hra K
  have hb := hok.1
  have hinv := hok.2
  unfold emAtU
  icases HU with ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  ihave ⟨%⟨hpa, hov⟩, Hr, KR⟩ := xpp_gbuf_range p 4 (by omega) (by omega) $$ Bc
  ihave ⟨Hs, Hs0⟩ := (slots_split (b := sp - 32) 230 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs0
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4020c1#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have M := xmm_spec (E := E) (Φ := Φ) (sp := sp - 32) (ra := ra1) (d := pc + BitVec.ofNat 64 p) (dq' := .own 1)
    (pm' := rwPerm) (R := (e.code.drop p).take 4) (k := 1) (n := 3) (by simp; omega) (by omega) (by omega)
    (by rw [hpa]; omega) rfl hcfg hrip
    (by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h1])
    (by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]; bv_omega)
    (by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32])
  iapply M $$ Hm Hr S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hr S0
  subst hra1
  ihave S0 := xoe_slot $$ S0
  ihave Bc := KR $$ %_ %(by simp; omega) Hr
  have h4' : (f2 .GPR)[4]! = sp - 24 := by
    rw [h42]; bv_omega
  have hk' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hk2 i hi, hgpr, e1]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hk2 h42 hgpr e1 hs32 M
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 4 (s + 24684#64)]
  xstep Hc with H5 (v := BitVec.ofInt 32 e.prevOp)
  all_goals try (rw [hk' 3 (by decide), h3])
  all_goals try pside
  have hp16 : p < 2 ^ 16 := by have := hb.2.2.2.2.2.1; omega
  rw [hp, xcs_sext_ofNat32 hp16] at hgpr
  have e2 := hgpr
  rw [ptsN_eq_bytes 8 (s + 32#64)]
  xstep Hc with Hpd (v := pd)
  all_goals try (simp only [hk' 3 (by decide), h3])
  all_goals try mside
  have e3 := hgpr
  ihave ⟨%w, %⟨hd1, hd2, -⟩, Hw, KD⟩ := gbuf_set (2 * (p + 1)) 4 (by rw [hB_length]; omega) (by omega)
    (by rw [hB_length]; omega) $$ Bd
  rw [ptsN_eq_bytes 4 (pd + BitVec.ofNat 64 (2 * (p + 1)))]
  obtain ⟨m1, hm1⟩ : ∃ v : BitVec 32, v = 0xffffffff#32 := ⟨_, rfl⟩
  have ha : pd + BitVec.ofNat 64 p <<< 1#2 + 2#64 = pd + BitVec.ofNat 64 (2 * (p + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]; omega
  xstep Hc with Hw writes (bytesOf 4 m1)
  all_goals try (rw [ha]; subst hm1; pside)
  have h3G : G2[3]! = s := by rw [hk' 3 (by decide), h3]
  rw [ptsN_eq_bytes 4 (s + 24#64), ptsN_eq_bytes 4 (s + 48#64), ptsN_eq_bytes 4 (s + 24680#64)]
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 e.code.length - 1#32 := ⟨_, rfl⟩
  xstep Hc with Hlen writes (bytesOf 4 l1) (v := BitVec.ofNat 32 e.code.length)
  all_goals try (simp only [h3G]; subst hl1; pside)
  obtain ⟨s1, hs1'⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 e.sp - 1#32 := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 4 s1) (v := BitVec.ofNat 32 e.sp)
  all_goals try (simp only [h3G]; subst hs1'; pside)
  have hc1 : gpr32 f 1 = BitVec.ofNat 32 p := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  obtain ⟨o1, ho1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 p := ⟨_, rfl⟩
  xstep Hc with H4 writes (bytesOf 4 o1)
  all_goals try (simp only [h3G, hc1]; subst ho1; pside)
  obtain ⟨o2, ho2⟩ : ∃ v : BitVec 32, v = 0xffffffff#32 := ⟨_, rfl⟩
  xstep Hc with H5 writes (bytesOf 4 o2)
  all_goals try (simp only [h3G]; subst ho2; pside)
  xstep Hc
  ihave Hw := ptsN_of_bytes $$ Hw
  ihave Bd := KD $$ Hw
  subst hm1 hl1 hs1' ho1 ho2
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave H1 := ptsN_of_bytes $$ H1
  ihave H4 := ptsN_of_bytes $$ H4
  ihave H5 := ptsN_of_bytes $$ H5
  ihave Hpd := ptsN_of_bytes $$ Hpd
  have hlen' : (e.peep2 p).code.length = p + 3 := by simp [Em.peep2]; omega
  have eLen : BitVec.ofNat 32 e.code.length - 1#32 = BitVec.ofNat 32 (e.peep2 p).code.length := by
    rw [hlen', hlen]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have eSp : BitVec.ofNat 32 e.sp - 1#32 = BitVec.ofNat 32 (e.peep2 p).sp := by
    have := hb.1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, Em.peep2]; omega
  have eLo : BitVec.ofNat 32 p = BitVec.ofInt 32 (e.peep2 p).lastOp := by
    simp [Em.peep2, BitVec.ofInt_natCast]
  have eM1 : (4294967295#32 : BitVec 32) = BitVec.ofInt 32 (e.peep2 p).prevOp := by
    simp [Em.peep2]
  ihave Bc := xpp_gbuf_take (p + 3) (by simp; omega) $$ Bc
  ihave Bd := xpp_gbuf_take (2 * (p + 3)) (by simp [hB_length]; omega) $$ Bd
  ihave Bt := xpp_gbuf_take (p + 3) (by omega) $$ Bt
  rw [xpp_take2 _ _ hlen, xpp_dep2 _ _ (by omega)]
  rw [eLen, eSp, eLo, eM1]
  have hok' : emOk (e.peep2 p) cap := by
    obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, i1, i2, i3, i4, i5⟩ := hok
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Em.peep2] <;> omega
  ihave HE := emAt_close hok' $$ [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6]
  · unfold emAtU
    simp only [Em.peep2]
    iframe
    iapply ptsN_cong rfl (by simp) $$ H3
  iapply xpp_ret hpr' hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4'])
    (by intro i hi; rw [hgpr]; simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl <;>
          (simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hk' _ (by decide), hr _ (by decide)]))
    $$ Hc S1 S2 S3 Hra
  iintro %f' %hret Ss Hra
  iapply K $$ %f' %hret [Hs S0 Ss] HE Hra
  ihave Hs := slots_cat 230 1 (by bv_omega) $$ Hs S0
  iapply slots_cat 231 3 (by bv_omega) $$ Hs Ss

set_option maxHeartbeats 8000000 in
/-- The first peephole at `0x40211d` (`l = n + 3`): `TONUM DUP INC SET x` → `INC SET x`. -/
theorem xpp_body1 {Gr : Vector (BitVec 64) 16} {f : Regs} {sp s pc pd pt : Addr} {cap : Nat} {e : Em} {n : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x40211d#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = s) (h2 : (f .GPR)[2]! = pc + BitVec.ofNat 64 n)
    (h1 : (f .GPR)[1]! = BitVec.setWidth 64 (e.code.getD (n + 2) 0))
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 (n + 1)) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 (n + 3))
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 (n + 1)) (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hok : emOk e cap) (hl : e.lastOp = (n + 3 : Nat)) (hlen : e.code.length = n + 6)
    (hs1 : 1 ≤ e.sp) :
    ⊢ codeAt 0x402010#64 popCode -∗ codeAt 0x40acf0#64 mmoveCode -∗ slots (sp - 1872) 231 -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      emAtU s e pc pd pt cap -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 1872) 234 -∗ emAt s (e.peep1 (n + 3)) -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Hm Hs S1 S2 S3 HU Hra K
  have hb := hok.1
  have hinv := hok.2
  have hn16 : n < 2 ^ 16 := by omega
  unfold emAtU
  icases HU with ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  ihave ⟨%wb, %hb1, Hb, KB⟩ := gbuf_setB n (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 1 (pc + BitVec.ofNat 64 n)]
  obtain ⟨b, hbv⟩ : ∃ v : BitVec 8, v = e.code.getD (n + 2) 0 := ⟨_, rfl⟩
  have hw8 : BitVec.setWidth 8 G0[1]! = b := by rw [h1, hbv]; bv_omega
  xstep Hc with Hb writes (bytesOf 1 b)
  all_goals try (simp only [h2, hw8])
  all_goals try pside
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := KB $$ Hb
  rw [ptsN_eq_bytes 8 (s + 16#64)]
  xstep Hc with Hpc (v := pc)
  all_goals try (simp only [h3])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨%⟨hpa, hov⟩, Hr, KR⟩ := xpp_gbuf_range (n + 1) 5 (by simp; omega) (by omega) $$ Bc
  ihave ⟨Hs, Hs0⟩ := (slots_split (b := sp - 32) 230 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs0
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  have e1 := hgpr
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x402138#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have M := xmm_spec (E := E) (Φ := Φ) (sp := sp - 32) (ra := ra1) (d := pc + BitVec.ofNat 64 (n + 1))
    (dq' := .own 1) (pm' := rwPerm) (R := ((e.code.set n b).drop (n + 1)).take 5) (k := 2) (n := 3)
    (by simp; omega) (by omega) (by omega)
    (by rw [hpa]; omega) rfl hcfg hrip
    (by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h6])
    (by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h12]
        bv_omega)
    (by rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32])
  iapply M $$ Hm Hr S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hr S0
  subst hra1
  ihave S0 := xoe_slot $$ S0
  ihave Bc := KR $$ %_ %(by simp; omega) Hr
  have h4' : (f2 .GPR)[4]! = sp - 24 := by
    rw [h42]; bv_omega
  have hk' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hk2 i hi, hgpr, e1]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hk2 h42 hgpr e1 hs32 M
  generalize hG2 : f2 .GPR = G2 at *
  have h3G : G2[3]! = s := by rw [hk' 3 (by decide), h3]
  have h12G : G2[12]! = BitVec.ofNat 64 (n + 3) := by rw [hk' 12 (by decide), h12]
  rw [ptsN_eq_bytes 8 (s + 32#64)]
  xstep Hc with Hpd (v := pd)
  all_goals try (simp only [h3G])
  all_goals try mside
  xstep Hc
  xstep Hc
  ihave ⟨%⟨hd1, hd2⟩, Hd, KD⟩ := xpp_gbuf_setH n (by omega) (by omega) $$ Bd
  rw [ptsN_eq_bytes 2 (pd + BitVec.ofNat 64 (2 * n))]
  have ha6 := xpp_a6 pd n
  have ha4 := xpp_a4 pd n
  have ha2 := xpp_a2 pd n
  have ha0 := xpp_a0 pd n
  rw [← h12G] at ha6 ha4 ha2 ha0
  xstep Hc with Hd (v := e.depth.getD n 0)
  all_goals try (rw [ha6])
  all_goals try pside
  ihave Hd := ptsN_of_bytes $$ Hd
  ihave Bd := KD $$ Hd
  rw [xpp_set_self]
  ihave ⟨%⟨hd1, -⟩, Hd, KD⟩ := xpp_gbuf_setH (n + 1) (by omega) (by omega) $$ Bd
  rw [ptsN_eq_bytes 2 (pd + BitVec.ofNat 64 (2 * (n + 1)))]
  obtain ⟨dn, hdn⟩ : ∃ v : BitVec 16, v = e.depth.getD n 0 := ⟨_, rfl⟩
  have hdv : BitVec.setWidth 16 (BitVec.setWidth 64 (e.depth.getD n 0)) = dn := by rw [hdn]; bv_omega
  xstep Hc with Hd writes (bytesOf 2 dn)
  all_goals try (simp only [ha4, hdv])
  all_goals try pside
  ihave Hd := ptsN_of_bytes $$ Hd
  ihave Bd := KD $$ Hd
  xstep Hc
  ihave ⟨%⟨hd1, -⟩, Hd, KD⟩ := xpp_gbuf_setH (n + 3) (by simp; omega) (by simp; omega) $$ Bd
  rw [ptsN_eq_bytes 2 (pd + BitVec.ofNat 64 (2 * (n + 3)))]
  obtain ⟨m, hm⟩ : ∃ v : BitVec 16, v = 0xffff#16 := ⟨_, rfl⟩
  xstep Hc with Hd writes (bytesOf 2 m)
  all_goals try (simp only [ha0])
  all_goals try (subst hm; pside)
  ihave Hd := ptsN_of_bytes $$ Hd
  ihave Bd := KD $$ Hd
  ihave ⟨%⟨hd1, -⟩, Hd, KD⟩ := xpp_gbuf_setH (n + 2) (by simp; omega) (by simp; omega) $$ Bd
  rw [ptsN_eq_bytes 2 (pd + BitVec.ofNat 64 (2 * (n + 2)))]
  xstep Hc with Hd writes (bytesOf 2 m)
  all_goals try (simp only [ha2])
  all_goals try (subst hm; pside)
  ihave Hd := ptsN_of_bytes $$ Hd
  ihave Bd := KD $$ Hd
  rw [ptsN_eq_bytes 4 (s + 24#64), ptsN_eq_bytes 4 (s + 48#64), ptsN_eq_bytes 4 (s + 24680#64),
    ptsN_eq_bytes 4 (s + 24684#64)]
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 e.code.length - 2#32 := ⟨_, rfl⟩
  xstep Hc with Hlen writes (bytesOf 4 l1) (v := BitVec.ofNat 32 e.code.length)
  all_goals try (simp only [h3G]; subst hl1; pside)
  obtain ⟨s1, hs1'⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 e.sp - 1#32 := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 4 s1) (v := BitVec.ofNat 32 e.sp)
  all_goals try (simp only [h3G]; subst hs1'; pside)
  have hc5 : gpr32 f 5 = BitVec.ofNat 32 (n + 1) := by
    rw [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk' 5 (by decide), h5]
    apply BitVec.eq_of_toNat_eq; simp
  obtain ⟨o1, ho1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (n + 1) := ⟨_, rfl⟩
  xstep Hc with H4 writes (bytesOf 4 o1)
  all_goals try (simp only [h3G, hc5]; subst ho1; pside)
  obtain ⟨o2, ho2⟩ : ∃ v : BitVec 32, v = 0xffffffff#32 := ⟨_, rfl⟩
  xstep Hc with H5 writes (bytesOf 4 o2)
  all_goals try (simp only [h3G]; subst ho2; pside)
  subst hl1 hs1' ho1 ho2 hm hdn hbv
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave H1 := ptsN_of_bytes $$ H1
  ihave H4 := ptsN_of_bytes $$ H4
  ihave H5 := ptsN_of_bytes $$ H5
  ihave Hpd := ptsN_of_bytes $$ Hpd
  ihave Hpc := ptsN_of_bytes $$ Hpc
  have hlen' : (e.peep1 (n + 3)).code.length = n + 4 := by simp [Em.peep1]; omega
  have eLen : BitVec.ofNat 32 e.code.length - 2#32 = BitVec.ofNat 32 (e.peep1 (n + 3)).code.length := by
    rw [hlen', hlen]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have eSp : BitVec.ofNat 32 e.sp - 1#32 = BitVec.ofNat 32 (e.peep1 (n + 3)).sp := by
    have := hb.1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, Em.peep1]; omega
  have eLo : BitVec.ofNat 32 (n + 1) = BitVec.ofInt 32 (e.peep1 (n + 3)).lastOp := by
    simp only [Em.peep1]
    rw [show ((n + 3 : Nat) : Int) - 2 = ((n + 1 : Nat) : Int) by omega, BitVec.ofInt_natCast]
  have eM1 : (4294967295#32 : BitVec 32) = BitVec.ofInt 32 (e.peep1 (n + 3)).prevOp := by
    simp [Em.peep1]
  ihave Bc := xpp_gbuf_take (n + 4) (by simp; omega) $$ Bc
  ihave Bd := xpp_gbuf_take (2 * (n + 4)) (by simp [hB_length]; omega) $$ Bd
  ihave Bt := xpp_gbuf_take (n + 4) (by omega) $$ Bt
  rw [xpp1_code _ _ _ hlen, ← xpp_hB_take, xpp1_depx _ _ _ _ (by omega),
    show (65535#16 : BitVec 16) = -1 by decide]
  rw [eLen, eSp, eLo, eM1]
  have hok' : emOk (e.peep1 (n + 3)) cap := by
    obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, i1, i2, i3, i4, i5⟩ := hok
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Em.peep1] <;> omega
  ihave HE := emAt_close hok' $$ [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6]
  · unfold emAtU
    simp only [Em.peep1, show n + 3 - 3 = n by omega, show n + 3 - 1 = n + 2 by omega,
      show n + 3 - 2 = n + 1 by omega, show n + 3 + 1 = n + 4 by omega]
    iframe
  iapply xpp_ret hpr' hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4'])
    (by intro i hi; rw [hgpr]; simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl <;>
          (simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hk' _ (by decide), hr _ (by decide)]))
    $$ Hc S1 S2 S3 Hra
  iintro %f' %hret Ss Hra
  iapply K $$ %f' %hret [Hs S0 Ss] HE Hra
  ihave Hs := slots_cat 230 1 (by bv_omega) $$ Hs S0
  iapply slots_cat 231 3 (by bv_omega) $$ Hs Ss

end main

end SafeJIT.X86.Sep
