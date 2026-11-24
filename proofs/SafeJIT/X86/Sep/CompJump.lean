/-
`emit_jump(c, op)` (`0x401be0`) and `emit_jump_back(c, t)` (`0x401d20`) in the separation logic.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.CompOps
import SafeJIT.X86.Sep.CompOpEffect

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `emit_jump`, `0x401be0`–`0x401c1a`. -/
def ejCode : List Byte :=
  [0x53, 0x48, 0x89, 0xfb, 0xe8, 0x17, 0xff, 0xff, 0xff, 0x48, 0x8b, 0xbb, 0x80, 0x00, 0x00, 0x00,
   0xbe, 0xff, 0x00, 0x00, 0x00, 0xe8, 0xc6, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0xbb, 0x80, 0x00, 0x00,
   0x00, 0xbe, 0xff, 0x00, 0x00, 0x00, 0xe8, 0xb5, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0x83, 0x80, 0x00,
   0x00, 0x00, 0x5b, 0x8b, 0x40, 0x18, 0x83, 0xe8, 0x02, 0xc3]

/-- The bytes of `emit_jump_back`, `0x401d20`–`0x401d70`. -/
def ejbCode : List Byte :=
  [0x55, 0x31, 0xc9, 0x48, 0x89, 0xfd, 0x31, 0xd2, 0x53, 0x89, 0xf3, 0xbe, 0x21, 0x00, 0x00, 0x00,
   0x48, 0x83, 0xec, 0x08, 0xe8, 0x47, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0xbd, 0x80, 0x00, 0x00, 0x00,
   0x0f, 0xb6, 0xf3, 0xe8, 0x78, 0xfc, 0xff, 0xff, 0x48, 0x8b, 0xbd, 0x80, 0x00, 0x00, 0x00, 0x0f,
   0xb6, 0xf7, 0x48, 0x63, 0xdb, 0xe8, 0x66, 0xfc, 0xff, 0xff, 0x48, 0x8b, 0x85, 0x80, 0x00, 0x00,
   0x00, 0x48, 0x8b, 0x40, 0x28, 0xc6, 0x04, 0x18, 0x01, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0xc3]

variable [G : EngineGS]

theorem ej_code : textCode ⊢ codeAt 0x401be0#64 ejCode := textCode_code (by decide +kernel)
theorem ejb_code : textCode ⊢ codeAt 0x401d20#64 ejbCode := textCode_code (by decide +kernel)

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds emit_jump_spec := by
  replace hrip : f .RIP = 0x401be0#64 := hrip
  have hTC : cCtx pm fa fn ⊢ codeAt 0x401be0#64 ejCode := cCtx_rt.trans (rtCtx_text.trans ej_code)
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, Gr[7]! = c := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  rw [hc]
  iintro #HC #HΦ HV Hs HW Hfs HE Hra K
  ihave #Hc := hTC $$ HC
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 16) 233 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, Hs2⟩ := slots_succ.1 $$ Hs2
  ihave Hs2 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs2
  ihave ⟨⟨%w1, S1⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 16) w0, ptsN_eq_bytes 8 (sp - 8) w1]
  xstep Hc with S1 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp])
  all_goals try mside
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401be9#64 := ⟨_, rfl⟩
  have hs16 : G1[4]! - 8 = sp - 16 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; bv_omega
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs16])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h7c : (f .GPR)[7]! = c := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, hc]
  have h3c : G1[3]! = c := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, hc]
  have h6c : (f .GPR)[6]! = Gr[6]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have hk1 : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = G1[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := emit_op_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e) (op := op) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) (by rw [h6c]; exact h6) hop hpo
  rw [h4c, h7c, show sp - 16 - 1864 = sp - 1880 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW Hfs HE S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hle, Hs, HW, HV, Hfs, HE⟩ H0
  subst hra1
  ihave H0 := xoe_slot $$ H0
  have h3' : (f2 .GPR)[3]! = c := by rw [hk2 3 (by decide), hk1 3 (by decide), h3c]
  have h4' : (f2 .GPR)[4]! = sp - 8 := by rw [h42]; bv_omega
  have hk2' : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi hi3
    rw [hk2 i hi, hk1 i (by simpa using hi), e1]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (try exact absurd rfl hi3) <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hk1 hk2 h6c h7c h4c hs16 e1 hcfg hrip h42
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (c + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h3'])
  all_goals try mside
  xstep Hc
  have e3 := hgpr
  clear M
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x401bfa#64 := ⟨_, rfl⟩
  have hs3 : G3[4]! - 8 = sp - 16 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']; bv_omega
  ihave ⟨Hs5, Hs⟩ := (slots_split (b := sp - 1840) 5 228 (by bv_omega)).1 $$ Hs
  ihave H0 := slots_succ.1 $$ H0
  ihave ⟨⟨%w2, S0⟩, -⟩ := H0
  rw [ptsN_eq_bytes 8 (sp - 16) w2]
  xstep Hc with S0 writes (bytesOf 8 ra3)
  all_goals try (rw [hs3])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4c : (f2 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs3]
  have h7c : (f2 .GPR)[7]! = s := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f2 .GPR)[6]!.setWidth 8 = 255#8 := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (e := e.emitOpEffect op (cPops op) (cPushes op)) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
  rw [h4c, h7c, h6c, show sp - 16 - 1824 = sp - 1840 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW HE S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs, HW, HV, HE⟩ H0
  subst hra3
  ihave H0 := xoe_slot $$ H0
  have h3'' : (f3 .GPR)[3]! = c := by
    rw [hk3 3 (by decide), hgpr, e3]
    simp (disch := decide) only [vector_set!_getElem!_ne, h3']
  have h4'' : (f3 .GPR)[4]! = sp - 8 := by rw [h43]; bv_omega
  have hk3' : ∀ i ∈ calleeSaved, i ≠ 3 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi hi3
    rw [hk3 i hi, hgpr, e3, ← hk2' i hi hi3]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (try exact absurd rfl hi3) <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  clear hk3 h4c h7c h6c hs3 e3 hgpr hcfg hrip h43 hk2' h3' h4' M
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h3''])
  all_goals try mside
  xstep Hc
  have e4 := hgpr
  clear hgpr
  generalize hG5 : f3 .GPR = G5 at *
  obtain ⟨ra5, hra5⟩ : ∃ v : BitVec 64, v = 0x401c0b#64 := ⟨_, rfl⟩
  have hs5 : G5[4]! - 8 = sp - 16 := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_ne, h4'']; bv_omega
  ihave H0 := slots_succ.1 $$ H0
  ihave ⟨⟨%w3, S0⟩, -⟩ := H0
  rw [ptsN_eq_bytes 8 (sp - 16) w3]
  xstep Hc with S0 writes (bytesOf 8 ra5)
  all_goals try (rw [hs5])
  all_goals try (subst hra5; mside)
  rw [bytesOf_qword ra5]
  have h4c : (f3 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs5]
  have h7c : (f3 .GPR)[7]! = s := by
    rw [hgpr, e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f3 .GPR)[6]!.setWidth 8 = 255#8 := by
    rw [hgpr, e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := ra5) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (e := (e.emitOpEffect op (cPops op) (cPushes op)).emitByte 255#8) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
  rw [h4c, h7c, h6c, show sp - 16 - 1824 = sp - 1840 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW HE S0
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨Hs, HW, HV, HE⟩ H0
  subst hra5
  ihave H0 := xoe_slot $$ H0
  have h3f : (f4 .GPR)[3]! = c := by
    rw [hk4 3 (by decide), hgpr, e4]
    simp (disch := decide) only [vector_set!_getElem!_ne, h3'']
  have h4f : (f4 .GPR)[4]! = sp - 8 := by rw [h44]; bv_omega
  have hk4' : ∀ i ∈ calleeSaved, i ≠ 3 → (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi hi3
    rw [hk4 i hi, hgpr, e4, ← hk3' i hi hi3]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (try exact absurd rfl hi3) <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, h4'']
  clear hk4 h4c h7c h6c hs5 e4 hgpr hcfg hrip h44 hk3' h3'' h4'' M
  generalize hG6 : f4 .GPR = G6 at *
  ihave ⟨%hlen, Hlen, KE⟩ := emAt_len $$ HE
  rw [ptsN_eq_bytes 4 (s + 24#64)]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h3f])
  all_goals try mside
  xstep Hc with S1 (v := Gr[3]!)
  all_goals try (rw [h4f])
  all_goals try mside
  have hL : (((e.emitOpEffect op (cPops op) (cPushes op)).emitByte 255#8).emitByte 255#8).len = e.len + 3 := by
    simp [Em.len, Em.emitByte, Em.emitOpEffect]
  rw [hL] at hlen ⊢
  xstep Hc with Hlen (v := BitVec.ofNat 32 (e.len + 3))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have e5 := hgpr
  xstep Hc
  have e6 := hgpr
  xstep Hc with Hra (v := ra)
  all_goals try (rw [h4f, show sp - 8 + 8 = sp by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f4 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4f]; bv_omega
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact hk4' _ (by decide) (by decide)
  have hr0 : (f4 .GPR)[0]! = BitVec.ofNat 64 (e.len + 1) := by
    rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, e5]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave Hs := slots_cat 5 228 (by bv_omega) $$ Hs5 Hs
  ihave Hs := slots_cat 233 1 (by bv_omega) $$ Hs H0
  ihave Hs := slots_cat 234 1 (by bv_omega) $$ Hs S1
  ihave HE := KE $$ Hlen
  iapply K $$ %f4 %hret [Hs HW HV Hfs HE] Hra
  simp only []
  isplitr
  · ipureintro; exact ⟨hr0, hle⟩
  iframe
  rw [show e.emitIns op (cPops op) (cPushes op) (Em.u16b 65535) =
    ((e.emitOpEffect op (cPops op) (cPushes op)).emitByte 255#8).emitByte 255#8 from rfl]
  iexact HE

set_option maxHeartbeats 8000000 in
spec_holds emit_jump_back_spec := by
  replace hrip : f .RIP = 0x401d20#64 := hrip
  have hTC : cCtx pm fa fn ⊢ codeAt 0x401d20#64 ejbCode := cCtx_rt.trans (rtCtx_text.trans ejb_code)
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, Gr[7]! = c := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  rw [hc]
  iintro #HC #HΦ HV Hs HW Hfs HE Hra K
  ihave #Hc := hTC $$ HC
  ihave ⟨Hs, Hs4⟩ := (slots_split (b := sp - 32) 232 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave ⟨HP, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := sp - 16) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w2, S2⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w3, S3⟩, -⟩ := slots_succ.1 $$ Hs4
  rw [ptsN_eq_bytes 8 (sp - 32) w0, ptsN_eq_bytes 8 (sp - 16) w2, ptsN_eq_bytes 8 (sp - 8) w3]
  xstep Hc with S3 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with S2 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp, show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  have e2 := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  have hb3 : (f .GPR)[3]! = BitVec.setWidth 64 (BitVec.ofNat 32 tg) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hb5 : (f .GPR)[5]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hc]
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have e1 := hgpr
  clear e2
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401d39#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]! = c := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, hc]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 33 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = G1[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e) (op := 33) (pops := 0) (pushes := 0) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h6c h2c h1c (by decide) (by omega) (by omega)
  rw [h4c, h7c, show sp - 32 - 1856 = sp - 1888 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW Hfs HE S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hle, Hs, HW, HV, Hfs, HE⟩ H0
  subst hra1
  ihave H0 := xoe_slot $$ H0
  have h3' : (f2 .GPR)[3]! = BitVec.setWidth 64 (BitVec.ofNat 32 tg) := by
    rw [hk2 3 (by decide), hk1 3 (by decide), hb3]
  have h5' : (f2 .GPR)[5]! = c := by
    rw [hk2 5 (by decide), hk1 5 (by decide), hb5]
  have h4' : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  have hk2' : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi hi3 hi5
    rw [hk2 i hi, hk1 i (by simpa using hi), e1]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (try exact absurd rfl hi3) <;>
      (try exact absurd rfl hi5) <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hk1 hk2 h6c h7c h4c h2c h1c hs32 e1 hcfg hrip h42 M hb3 hb5
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (c + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h5'])
  all_goals try mside
  xstep Hc
  have e3 := hgpr
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x401d48#64 := ⟨_, rfl⟩
  have hs3 : G3[4]! - 8 = sp - 32 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']; bv_omega
  ihave ⟨Hs4, Hs⟩ := (slots_split (b := sp - 1856) 4 228 (by bv_omega)).1 $$ Hs
  ihave H0 := slots_succ.1 $$ H0
  ihave ⟨⟨%w4, S0⟩, -⟩ := H0
  rw [ptsN_eq_bytes 8 (sp - 32) w4]
  xstep Hc with S0 writes (bytesOf 8 ra3)
  all_goals try (rw [hs3])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4c : (f2 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs3]
  have h7c : (f2 .GPR)[7]! = s := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f2 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 tg := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h3']; apply BitVec.eq_of_toNat_eq; simp
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (e := e.emitOpEffect 33 0 0) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
  rw [h4c, h7c, h6c, show sp - 32 - 1824 = sp - 1856 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW HE S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs, HW, HV, HE⟩ H0
  subst hra3
  ihave H0 := xoe_slot $$ H0
  have h3'' : (f3 .GPR)[3]! = BitVec.setWidth 64 (BitVec.ofNat 32 tg) := by
    rw [hk3 3 (by decide), hgpr, e3]
    simp (disch := decide) only [vector_set!_getElem!_ne, h3']
  have h5'' : (f3 .GPR)[5]! = c := by
    rw [hk3 5 (by decide), hgpr, e3]
    simp (disch := decide) only [vector_set!_getElem!_ne, h5']
  have h4'' : (f3 .GPR)[4]! = sp - 24 := by rw [h43]; bv_omega
  have hk3' : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi hi3 hi5
    rw [hk3 i hi, hgpr, e3, ← hk2' i hi hi3 hi5]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (try exact absurd rfl hi3) <;>
      (try exact absurd rfl hi5) <;> simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  clear hk3 h4c h7c h6c hs3 e3 hgpr hcfg hrip h43 hk2' h3' h4' h5' M
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h5''])
  all_goals try mside
  xstep Hc
  have e4 := hgpr
  xstep Hc
  have hb3 : (f3 .GPR)[3]! = BitVec.signExtend 64 (BitVec.ofNat 32 tg) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, gpr32]
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_ne, h3'']
    congr 1; apply BitVec.eq_of_toNat_eq; simp
  have hs6 : (f3 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 (tg / 256) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [show 7 - 4 = 3 from rfl, h3'']
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega
  have hb5 : (f3 .GPR)[5]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5'']
  have hs5 : (f3 .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4'']; bv_omega
  have e5 := hgpr
  clear hgpr e4
  generalize hG5 : f3 .GPR = G5 at *
  obtain ⟨ra5, hra5⟩ : ∃ v : BitVec 64, v = 0x401d5a#64 := ⟨_, rfl⟩
  ihave H0 := slots_succ.1 $$ H0
  ihave ⟨⟨%w5, S0⟩, -⟩ := H0
  rw [ptsN_eq_bytes 8 (sp - 32) w5]
  xstep Hc with S0 writes (bytesOf 8 ra5)
  all_goals try (rw [hs5])
  all_goals try (subst hra5; mside)
  rw [bytesOf_qword ra5]
  have h4c : (f3 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs5]
  have h7c : (f3 .GPR)[7]! = s := by
    rw [hgpr, e5]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f3 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 (tg / 256) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hs6]
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := ra5) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (e := (e.emitOpEffect 33 0 0).emitByte (BitVec.ofNat 8 tg)) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
  rw [h4c, h7c, h6c, show sp - 32 - 1824 = sp - 1856 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW HE S0
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨Hs, HW, HV, HE⟩ H0
  subst hra5
  ihave H0 := xoe_slot $$ H0
  have h3f : (f4 .GPR)[3]! = BitVec.signExtend 64 (BitVec.ofNat 32 tg) := by
    rw [hk4 3 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, hb3]
  have h5f : (f4 .GPR)[5]! = c := by
    rw [hk4 5 (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, hb5]
  have h4f : (f4 .GPR)[4]! = sp - 24 := by rw [h44]; bv_omega
  have hk4' : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi hi3 hi5
    rw [hk4 i hi, hgpr, e5, ← hk3' i hi hi3 hi5]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (try exact absurd rfl hi3) <;>
      (try exact absurd rfl hi5) <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hk4 h4c h7c h6c hs5 hs6 e5 hgpr hcfg hrip h44 hk3' h3'' h4'' h5'' M hb3 hb5
  generalize hG6 : f4 .GPR = G6 at *
  rw [show ((e.emitOpEffect 33 0 0).emitByte (BitVec.ofNat 8 tg)).emitByte (BitVec.ofNat 8 (tg / 256)) =
    e.emitIns Op.JMP 0 0 (Em.u16b tg) from rfl]
  have hL1 : (e.emitIns Op.JMP 0 0 (Em.u16b tg)).code.length = e.len + 3 := by
    simp [Em.emitIns, Em.u16b, Em.len, Em.emitByte, Em.emitOpEffect]
  unfold Em.jumpBack
  generalize e.emitIns Op.JMP 0 0 (Em.u16b tg) = e1 at *
  unfold emAt bufAt
  icases HE with ⟨%hb, ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6'⟩
  ihave ⟨%w, %hw, Hb, KB⟩ := gbuf_setB (bs := e1.tgt) tg (by omega) (by omega) $$ Bt
  have hse : BitVec.signExtend 64 (BitVec.ofNat 32 tg) = BitVec.ofNat 64 tg := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · apply BitVec.eq_of_toNat_eq; simp; omega
    · rw [BitVec.msb_eq_decide]; simp; omega
  rw [hse] at h3f
  xstep Hc with Hfs (v := s)
  all_goals try (rw [h5f])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (s + 40#64) pt, ptsN_eq_bytes 1 _ w]
  xstep Hc with Hptr (v := pt)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
  all_goals try mside
  xstep Hc with Hb writes (bytesOf 1 (1#8))
  all_goals try (rw [h3f])
  all_goals try pside
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bt := KB $$ %(1#8) Hb
  have h4x : G6[4]! + 8#64 = sp - 16 := by rw [h4f]; bv_omega
  have h4y : G6[4]! + 8#64 + 8 = sp - 8 := by rw [h4f]; bv_omega
  have h4z : G6[4]! + 8#64 + 8 + 8 = sp := by rw [h4f]; bv_omega
  xstep Hc
  xstep Hc with S2 (v := Gr[3]!)
  all_goals try (rw [h4x])
  all_goals try mside
  xstep Hc with S3 (v := Gr[5]!)
  all_goals try (rw [h4y])
  all_goals try mside
  xstep Hc with Hra (v := ra)
  all_goals try (rw [h4z])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f4 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4f]; bv_omega
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact hk4' _ (by decide) (by decide) (by decide)
  ihave ⟨%wp, HP⟩ := HP
  ihave HP := slots_of_ptsN $$ HP
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S2 := slots_of_ptsN $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave Hs := slots_cat 4 228 (by bv_omega) $$ Hs4 Hs
  ihave Hs := slots_cat 232 1 (by bv_omega) $$ Hs H0
  ihave Hs := slots_cat 233 1 (by bv_omega) $$ Hs HP
  ihave Hs := slots_cat 234 1 (by bv_omega) $$ Hs S2
  ihave Hs := slots_cat 235 1 (by bv_omega) $$ Hs S3
  ihave Hptr := ptsN_of_bytes $$ Hptr
  iapply K $$ %f4 %hret [Hs HW HV Hfs Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6'] Hra
  simp only []
  isplitr
  · ipureintro; omega
  iframe
  isplitr
  · ipureintro; exact hb
  ipureintro; simp only [List.length_set]; exact hinv

end main

end SafeJIT.X86.Sep
