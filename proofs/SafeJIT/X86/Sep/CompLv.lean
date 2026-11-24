/-
`load_lv(c, lv)` (`0x4023e0`) and `store_lv(c, lv)` (`0x402230`) in the separation logic.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.CompLv
import SafeJIT.X86.Sep.Intf.CompOps
import SafeJIT.X86.Sep.Intf.CompProp
import SafeJIT.X86.Sep.CompOpEffect

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `load_lv`, `0x4023e0`–`0x4024ca`. -/
def llCode : List Byte :=
  [0x55, 0x48, 0x89, 0xf5, 0x53, 0x48, 0xc1, 0xfd, 0x20, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08,
   0x83, 0xfe, 0x03, 0x0f, 0x84, 0x87, 0x00, 0x00, 0x00, 0x7f, 0x4d, 0x83, 0xfe, 0x01, 0x0f, 0x84,
   0x9c, 0x00, 0x00, 0x00, 0x83, 0xfe, 0x02, 0x75, 0x67, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x31, 0xd2,
   0xbe, 0x06, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x63, 0xf6, 0xff, 0xff, 0x48, 0x8b, 0xbb,
   0x80, 0x00, 0x00, 0x00, 0x40, 0x0f, 0xb6, 0xf5, 0xe8, 0x93, 0xf5, 0xff, 0xff, 0x48, 0x8b, 0xbb,
   0x80, 0x00, 0x00, 0x00, 0x89, 0xe8, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0x0f, 0xb6, 0xf4, 0x5d, 0xe9,
   0x7c, 0xf5, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00, 0x83, 0xfe, 0x04, 0x75, 0x23, 0x85, 0xed, 0x75,
   0x67, 0x48, 0x83, 0xc4, 0x08, 0x48, 0x89, 0xdf, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00,
   0x00, 0x00, 0x5b, 0xbe, 0x29, 0x00, 0x00, 0x00, 0x5d, 0xe9, 0x12, 0xf6, 0xff, 0xff, 0x66, 0x90,
   0x48, 0x83, 0xc4, 0x08, 0x5b, 0x5d, 0xc3, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x83, 0xc4, 0x08, 0x48, 0x89, 0xdf, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xba, 0x02, 0x00, 0x00,
   0x00, 0x5b, 0xbe, 0x27, 0x00, 0x00, 0x00, 0x5d, 0xe9, 0xe3, 0xf5, 0xff, 0xff, 0x0f, 0x1f, 0x00,
   0xb9, 0x01, 0x00, 0x00, 0x00, 0x31, 0xd2, 0xbe, 0x04, 0x00, 0x00, 0x00, 0xe9, 0x64, 0xff, 0xff,
   0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x08, 0x89, 0xea, 0xbe, 0x2b,
   0x00, 0x00, 0x00, 0x5b, 0x5d, 0xe9, 0x56, 0xf7, 0xff, 0xff]

/-- The bytes of `store_lv`, `0x402230`–`0x40232a`. -/
def slCode : List Byte :=
  [0x55, 0x48, 0x89, 0xf5, 0x53, 0x48, 0xc1, 0xfd, 0x20, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08,
   0x83, 0xfe, 0x03, 0x0f, 0x84, 0xaf, 0x00, 0x00, 0x00, 0x0f, 0x8f, 0x89, 0x00, 0x00, 0x00, 0x83,
   0xfe, 0x01, 0x74, 0x5c, 0x83, 0xfe, 0x02, 0x0f, 0x85, 0xb5, 0x00, 0x00, 0x00, 0xb9, 0x02, 0x00,
   0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0xbe, 0x02, 0x00, 0x00, 0x00, 0xe8, 0x0f, 0xf8, 0xff,
   0xff, 0x31, 0xc9, 0xba, 0x01, 0x00, 0x00, 0x00, 0xbe, 0x07, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf,
   0xe8, 0xfb, 0xf7, 0xff, 0xff, 0x48, 0x8b, 0xbb, 0x80, 0x00, 0x00, 0x00, 0x40, 0x0f, 0xb6, 0xf5,
   0xe8, 0x2b, 0xf7, 0xff, 0xff, 0x48, 0x8b, 0xbb, 0x80, 0x00, 0x00, 0x00, 0x89, 0xe8, 0x48, 0x83,
   0xc4, 0x08, 0x5b, 0x0f, 0xb6, 0xf4, 0x5d, 0xe9, 0x14, 0xf7, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00,
   0xb9, 0x02, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0xbe, 0x02, 0x00, 0x00, 0x00, 0xe8,
   0xbc, 0xf7, 0xff, 0xff, 0x31, 0xc9, 0xba, 0x01, 0x00, 0x00, 0x00, 0xbe, 0x05, 0x00, 0x00, 0x00,
   0xeb, 0xab, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x83, 0xfe, 0x04, 0x75, 0x35, 0x85, 0xed, 0x74,
   0x3d, 0x48, 0x83, 0xc4, 0x08, 0x89, 0xea, 0xbe, 0x2c, 0x00, 0x00, 0x00, 0x5b, 0x5d, 0xe9, 0x2d,
   0xf9, 0xff, 0xff, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x08, 0xb9, 0x01, 0x00, 0x00,
   0x00, 0xba, 0x03, 0x00, 0x00, 0x00, 0xbe, 0x28, 0x00, 0x00, 0x00, 0x5b, 0x5d, 0xe9, 0x6e, 0xf7,
   0xff, 0xff, 0xbf, 0x99, 0x80, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0x32, 0xf0, 0xff, 0xff, 0xbf, 0xd8,
   0x86, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0x26, 0xf0, 0xff, 0xff]

variable [G : EngineGS]

theorem ll_code : textCode ⊢ codeAt 0x4023e0#64 llCode := textCode_code (by decide +kernel)

theorem sl_code : textCode ⊢ codeAt 0x402230#64 slCode := textCode_code (by decide +kernel)

theorem xsl_msg1 : RoHas 0x418099#64 (cMsg "invalid assignment target" ++ [0]) := by decide +kernel

theorem xsl_msg2 : RoHas 0x4186d8#64 (cMsg "assigning to .length is not supported" ++ [0]) := by
  decide +kernel

omit G in
theorem xlv_eq (kd a : BitVec 32) : BitVec.ofBool (kd - a == 0) = 1#1 ↔ kd = a := by bv_decide

omit G in
theorem xlv_ne (kd a : BitVec 32) : BitVec.ofBool (kd - a == 0) = 0#1 ↔ kd ≠ a := by bv_decide

omit G in
theorem xlv_jg (kd : BitVec 32) :
    (BitVec.ofBool (kd - 3#32 == 0) = 0#1 ∧
      BitVec.ofBool (kd - 3#32).msb = BitVec.ofBool (kd.ssubOverflow 3#32)) ↔ (3#32).slt kd := by
  bv_decide

omit G in
theorem xlv_sar (v : BitVec 64) : (v.sshiftRight' (32#8 &&& 63#8)).setWidth 32 = v.extractLsb' 32 32 := by
  bv_decide

omit G in
theorem xlv_tst {i : Nat} (hi : i < 65536) :
    BitVec.ofBool (BitVec.ofNat 32 i == 0) = 0#1 ↔ i ≠ 0 := by
  have key : ∀ a : BitVec 32, BitVec.ofBool (a == 0) = 0#1 ↔ a ≠ 0#32 := by intro a; bv_decide
  rw [key]; constructor
  · intro h h0; subst h0; exact h rfl
  · intro h h0; have := congrArg BitVec.toNat h0; simp at this; omega

omit G in
theorem xlv_tz {i : Nat} (hi : i < 65536) : BitVec.ofBool (BitVec.ofNat 32 i == 0) = 1#1 ↔ i = 0 := by
  have key : ∀ a : BitVec 32, BitVec.ofBool (a == 0) = 1#1 ↔ a = 0#32 := by intro a; bv_decide
  rw [key]; constructor
  · intro h0; have := congrArg BitVec.toNat h0; simp at this; omega
  · intro h; subst h; rfl

omit G in
theorem xlv_lo (v : BitVec 64) : v.setWidth 32 = v.extractLsb' 0 32 := by bv_decide

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_prop_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 8000000 in
/-- The tail of `load_lv` (`0x402415`, `rbx = c`, `ebp = i`): `op pops pushes` with the operand
`i`, then restore and tail-call `emit_byte`. -/
theorem xll_tail {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp c s : Addr} {e : Em} {i op pops pushes : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x402415#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = c)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i) (hi : i < 65536)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pops)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 pushes) (hop : op < 256) (hpo : pops ≤ e.sp)
    (hpu : pushes ≤ 4)
    (hr : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hal : sp.toNat % 16 = 8) (hsl : 1936 ≤ sp.toNat) :
    ⊢ codeAt 0x4023e0#64 llCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1928) 239 -∗
      rtWorld -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(slots (sp - 1928) 241 ∗ rtWorld ∗
        cpVarsF fa ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s (e.emitIns op pops pushes (Em.u16b i)))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs HW S3 S1 Hfs HE Hra K
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 32) 237 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, HP⟩ := slots_succ.1 $$ Hs2
  ihave ⟨H7, Hs⟩ := (slots_split (b := sp - 1888) 5 232 (by bv_omega)).1 $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  xstep Hc
  have e1 := hgpr
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40241d#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]! = c := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pops := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h2]
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 pushes := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h1]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e) (op := op) (pops := pops) (pushes := pushes) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h6c h2c h1c hop hpo hpu
  rw [h4c, h7c, show sp - 32 - 1856 = sp - 1888 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW Hfs HE S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hle, Hs, HW, HV, Hfs, HE⟩ H0
  subst hra1
  ihave H0 := xoe_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c h1c hs32 e1 hcfg hrip h42 M
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (c + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [hk2' 3 (by decide), h3])
  all_goals try mside
  xstep Hc
  have e3 := hgpr
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40242d#64 := ⟨_, rfl⟩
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
  have h6c : (f2 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 i := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hk2' 5 (by decide)]
    apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h5; simp at this ⊢; omega
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (e := e.emitOpEffect op pops pushes) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
  rw [h4c, h7c, h6c, show sp - 32 - 1824 = sp - 1856 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW HE S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs, HW, HV, HE⟩ H0
  subst hra3
  ihave H0 := xoe_slot $$ H0
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hk3 i hi, hgpr, e3, ← hk2' i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  have h4'' : (f3 .GPR)[4]! = sp - 24 := by rw [h43]; bv_omega
  clear hk3 h4c h7c h6c hs3 e3 hgpr hcfg hrip h43 hk2' h4' M
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc with Hfs (v := s)
  all_goals try (rw [hk3' 3 (by decide), h3])
  all_goals try mside
  have e5 := hgpr
  have hx5 : gpr32 f3 5 = BitVec.ofNat 32 i := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk3' 5 (by decide), h5]
  xstep Hc
  rw [hx5] at hgpr
  have e6 := hgpr
  rw [ptsN_eq_bytes 8 (sp - 16), ptsN_eq_bytes 8 (sp - 8)]
  xstep Hc
  have h4a : (f3 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4'']
    bv_omega
  have e7 := hgpr
  clear hgpr
  generalize hG5 : f3 .GPR = G5 at *
  xstep Hc with S3 (v := Gr[3]!)
  all_goals try (rw [h4a])
  all_goals try mside
  xstep Hc
  xstep Hc with S1 (v := Gr[5]!)
  all_goals try (rw [h4a, show sp - 16 + 8 = sp - 8 by bv_omega])
  all_goals try mside
  xstep Hc
  have h4f : (f3 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4a]
    bv_omega
  have h7f : (f3 .GPR)[7]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e7]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6f : (f3 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 (i / 256) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [show 4 - 4 = 0 from rfl, e7]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega
  have hkf : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      rw [e7] <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;>
      rw [hk3' _ (by decide)] <;> exact hr _ (by decide)
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (fa := fa) (fn := fn) (e := (e.emitOpEffect op pops pushes).emitByte (BitVec.ofNat 8 i)) hcfg hrip hpr'
    (by rw [h4f]; exact hal) (by rw [h4f]; omega)
  rw [h4f, h7f, h6f] at M
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave Hs := slots_cat 4 228 (by bv_omega) $$ Hs4 Hs
  ihave Hs := slots_cat 5 232 (by bv_omega) $$ H7 Hs
  ihave Hs := slots_cat 237 1 (by bv_omega) $$ Hs H0
  ihave Hs := slots_cat 238 1 (by bv_omega) $$ Hs HP
  ihave Hs := slots_cat 239 1 (by bv_omega) $$ Hs S3
  ihave Hs := slots_cat 240 1 (by bv_omega) $$ Hs S1
  ihave ⟨H10, Hs⟩ := (slots_split (b := sp - 1824) 13 228 (by bv_omega)).1 $$ Hs
  iapply M $$ HC HΦ HV Hs HW HE Hra
  iintro %f4 %hret ⟨Hs, HW, HV, HE⟩ Hra
  iapply K $$ %f4 %(hret.mono hkf) [Hs H10 HW HV Hfs HE] Hra
  simp only []
  ihave Hs := slots_cat 13 228 (by bv_omega) $$ H10 Hs
  iframe
  rw [show e.emitIns op pops pushes (Em.u16b i) =
    ((e.emitOpEffect op pops pushes).emitByte (BitVec.ofNat 8 i)).emitByte (BitVec.ofNat 8 (i / 256)) from rfl]
  iexact HE

set_option maxHeartbeats 8000000 in
/-- The tail of `store_lv` (`0x40227d`, `rbx = c`, `ebp = i`): `op pops pushes` with the operand
`i`, then restore and tail-call `emit_byte`. -/
theorem xsl_tail {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp c s : Addr} {e : Em} {i op pops pushes : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x40227d#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = c)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i) (hi : i < 65536)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pops)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 pushes) (hop : op < 256) (hpo : pops ≤ e.sp)
    (hpu : pushes ≤ 4)
    (hr : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!)
    (hal : sp.toNat % 16 = 8) (hsl : 1936 ≤ sp.toNat) :
    ⊢ codeAt 0x402230#64 slCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1928) 239 -∗
      rtWorld -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(slots (sp - 1928) 241 ∗ rtWorld ∗
        cpVarsF fa ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s (e.emitIns op pops pushes (Em.u16b i)))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs HW S3 S1 Hfs HE Hra K
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 32) 237 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, HP⟩ := slots_succ.1 $$ Hs2
  ihave ⟨H7, Hs⟩ := (slots_split (b := sp - 1888) 5 232 (by bv_omega)).1 $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  xstep Hc
  have e1 := hgpr
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x402285#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]! = c := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pops := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h2]
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 pushes := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h1]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e) (op := op) (pops := pops) (pushes := pushes) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h6c h2c h1c hop hpo hpu
  rw [h4c, h7c, show sp - 32 - 1856 = sp - 1888 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW Hfs HE S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hle, Hs, HW, HV, Hfs, HE⟩ H0
  subst hra1
  ihave H0 := xoe_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c h1c hs32 e1 hcfg hrip h42 M
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (c + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [hk2' 3 (by decide), h3])
  all_goals try mside
  xstep Hc
  have e3 := hgpr
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x402295#64 := ⟨_, rfl⟩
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
  have h6c : (f2 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 i := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hk2' 5 (by decide)]
    apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h5; simp at this ⊢; omega
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (e := e.emitOpEffect op pops pushes) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
  rw [h4c, h7c, h6c, show sp - 32 - 1824 = sp - 1856 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW HE S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs, HW, HV, HE⟩ H0
  subst hra3
  ihave H0 := xoe_slot $$ H0
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hk3 i hi, hgpr, e3, ← hk2' i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  have h4'' : (f3 .GPR)[4]! = sp - 24 := by rw [h43]; bv_omega
  clear hk3 h4c h7c h6c hs3 e3 hgpr hcfg hrip h43 hk2' h4' M
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc with Hfs (v := s)
  all_goals try (rw [hk3' 3 (by decide), h3])
  all_goals try mside
  have e5 := hgpr
  have hx5 : gpr32 f3 5 = BitVec.ofNat 32 i := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk3' 5 (by decide), h5]
  xstep Hc
  rw [hx5] at hgpr
  have e6 := hgpr
  rw [ptsN_eq_bytes 8 (sp - 16), ptsN_eq_bytes 8 (sp - 8)]
  xstep Hc
  have h4a : (f3 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4'']
    bv_omega
  have e7 := hgpr
  clear hgpr
  generalize hG5 : f3 .GPR = G5 at *
  xstep Hc with S3 (v := Gr[3]!)
  all_goals try (rw [h4a])
  all_goals try mside
  xstep Hc
  xstep Hc with S1 (v := Gr[5]!)
  all_goals try (rw [h4a, show sp - 16 + 8 = sp - 8 by bv_omega])
  all_goals try mside
  xstep Hc
  have h4f : (f3 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4a]
    bv_omega
  have h7f : (f3 .GPR)[7]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e7]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6f : (f3 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 (i / 256) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [show 4 - 4 = 0 from rfl, e7]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega
  have hkf : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      rw [e7] <;> simp (disch := decide) only [vector_set!_getElem!_ne] <;>
      rw [hk3' _ (by decide)] <;> exact hr _ (by decide)
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (fa := fa) (fn := fn) (e := (e.emitOpEffect op pops pushes).emitByte (BitVec.ofNat 8 i)) hcfg hrip hpr'
    (by rw [h4f]; exact hal) (by rw [h4f]; omega)
  rw [h4f, h7f, h6f] at M
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave Hs := slots_cat 4 228 (by bv_omega) $$ Hs4 Hs
  ihave Hs := slots_cat 5 232 (by bv_omega) $$ H7 Hs
  ihave Hs := slots_cat 237 1 (by bv_omega) $$ Hs H0
  ihave Hs := slots_cat 238 1 (by bv_omega) $$ Hs HP
  ihave Hs := slots_cat 239 1 (by bv_omega) $$ Hs S3
  ihave Hs := slots_cat 240 1 (by bv_omega) $$ Hs S1
  ihave ⟨H10, Hs⟩ := (slots_split (b := sp - 1824) 13 228 (by bv_omega)).1 $$ Hs
  iapply M $$ HC HΦ HV Hs HW HE Hra
  iintro %f4 %hret ⟨Hs, HW, HV, HE⟩ Hra
  iapply K $$ %f4 %(hret.mono hkf) [Hs H10 HW HV Hfs HE] Hra
  simp only []
  ihave Hs := slots_cat 13 228 (by bv_omega) $$ H10 Hs
  iframe
  rw [show e.emitIns op pops pushes (Em.u16b i) =
    ((e.emitOpEffect op pops pushes).emitByte (BitVec.ofNat 8 i)).emitByte (BitVec.ofNat 8 (i / 256)) from rfl]
  iexact HE

set_option maxHeartbeats 4000000 in
/-- `0x402470`: restore and return. -/
theorem xll_ret {Gr : Vector (BitVec 64) 16} {f : Regs} {sp : Addr}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x402470#64)
    (h4 : (f .GPR)[4]! = sp - 24) (hr : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x4023e0#64 llCode -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 16) 2 -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc S1 S2 Hra K
  simp only [ptsN_eq_bytes]
  xstep Hc
  have h4a : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have e1 := hgpr
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with S1 (v := Gr[3]!)
  all_goals try (rw [h4a])
  all_goals try mside
  xstep Hc with S2 (v := Gr[5]!)
  all_goals try (rw [h4a, show sp - 16 + 8 = sp - 8 by bv_omega])
  all_goals try mside
  xstep Hc with Hra (v := ra)
  all_goals try (rw [h4a, show sp - 16 + 8 + 8 = sp by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4a]; bv_omega
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1] <;>
        exact hr _ (by decide)
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S2 := slots_of_ptsN $$ S2
  ihave S1 := slots_cat 1 1 (by bv_omega) $$ S1 S2
  iapply K $$ %f %hret S1 Hra

set_option maxHeartbeats 8000000 in
spec_holds load_lv_spec := by
  replace hrip : f .RIP = 0x4023e0#64 := hrip
  have hTC : cCtx pm fa fn ⊢ codeAt 0x4023e0#64 llCode := cCtx_rt.trans (rtCtx_text.trans ll_code)
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, Gr[7]! = c := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  rw [hc]
  iintro #HC #HΦ #Hpn Hcs HV Hs HW Hfs HE Hra K
  ihave #Hc := hTC $$ HC
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 16) 239 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S3⟩, Hs1⟩ := slots_succ.1 $$ Hs2
  ihave Hs1 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs1
  ihave ⟨⟨%w1, S1⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (sp - 16) w0, ptsN_eq_bytes 8 (sp - 8) w1]
  xstep Hc with S1 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc
  xstep Hc with S3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  have g4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have g3 : (f .GPR)[3]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hc]
  have g5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [xlv_sar, hi]
  have g7 : (f .GPR)[7]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hc]
  have g6 : gpr32 f 6 = kd := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [xlv_lo, hk]
  have g6' : (f .GPR)[6]!.setWidth 32 = kd := g6
  have gr : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  simp only [g6] at hzf hsf hof
  xstep Hc
  by_cases k3 : kd = 3#32
  · rw [if_pos ((xlv_eq _ _).2 k3)] at hrip
    subst k3
    xstep Hc
    have h4a : (f .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]; bv_omega
    have e7 := hgpr
    clear hgpr
    generalize hG5 : f .GPR = G5 at *
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc with S3 (v := Gr[3]!)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4a])
    all_goals try mside
    xstep Hc
    xstep Hc with S1 (v := Gr[5]!)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4a]
      <;> rw [show sp - 16 + 8 = sp - 8 by bv_omega])
    all_goals try mside
    xstep Hc
    have h4f : (f .GPR)[4]! = sp := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4a]; bv_omega
    have h7f : (f .GPR)[7]! = c := by
      simp (disch := decide) only [hgpr, e7, vector_set!_getElem!_ne, vector_set!_getElem!_self, g3]
    have hkf : ∀ j ∈ calleeSaved, (f .GPR)[j]! = Gr[j]! := by
      intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, e7, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact gr _ (by decide)
    have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
      (fa := fa) (fn := fn) (s := s) (e := e) (op := 39) (pops := 2) (pushes := 1) hcfg hrip hpr'
      (by rw [h4f]; exact hal) (by rw [h4f]; omega)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by decide) (hpo rfl) (by decide)
    rw [h4f, h7f] at M
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S1 := slots_of_ptsN $$ S1
    ihave S3 := ptsN_of_bytes $$ S3
    ihave S3 := slots_of_ptsN $$ S3
    ihave Hs := slots_cat 239 1 (by bv_omega) $$ Hs S3
    ihave Hs := slots_cat 240 1 (by bv_omega) $$ Hs S1
    ihave ⟨H11, Hs⟩ := (slots_split (b := sp - 1856) 9 232 (by bv_omega)).1 $$ Hs
    iapply M $$ HC HΦ HV Hs HW Hfs HE Hra
    iintro %f4 %hret ⟨-, Hs, HW, HV, Hfs, HE⟩ Hra
    iapply K $$ %f4 %(hret.mono hkf) [Hs H11 HW HV Hfs HE Hcs] Hra
    simp only []
    ihave Hs := slots_cat 9 232 (by bv_omega) $$ H11 Hs
    rw [show lvLoad e 3#32 i = e.emitOpEffect 39 2 1 by simp [lvLoad] <;> rfl]
    iframe
    iapply lvCs_mono (e' := e.emitOpEffect 39 2 1) (emitIns_nc e 39 2 1 []) (emitIns_ni e 39 2 1 []) $$ Hcs
  rw [if_neg (fun h => k3 ((xlv_eq _ _).1 h))] at hrip
  xstep Hc
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S1 := ptsN_of_bytes $$ S1
  by_cases kg : (3#32).slt kd
  · rw [if_pos ((xlv_jg _).2 kg)] at hrip
    have hx : gpr32 f 6 = kd := by simp only [gpr32, hgpr, g6']
    xstep Hc
    simp only [hx] at hzf hsf hof
    xstep Hc
    by_cases k4 : kd = 4#32
    · rw [if_neg (fun h => (xlv_ne _ _).1 h k4)] at hrip
      subst k4
      rw [ptsN_eq_bytes 8 (sp - 16), ptsN_eq_bytes 8 (sp - 8)]
      have hx5 : gpr32 f 5 = BitVec.ofNat 32 i := by simp only [gpr32, hgpr, g5]
      xstep Hc
      simp only [hx5] at hzf hsf hof
      xstep Hc
      by_cases hi0 : i = 0
      · rw [if_neg (fun h => (xlv_tst hi16).1 h hi0)] at hrip
        subst hi0
        xstep Hc
        have h4a : (f .GPR)[4]! = sp - 16 := by
          rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]; bv_omega
        have e7 := hgpr
        clear hgpr
        generalize hG5 : f .GPR = G5 at *
        xstep Hc
        xstep Hc
        xstep Hc
        xstep Hc with S3 (v := Gr[3]!)
        all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4a])
        all_goals try mside
        xstep Hc
        xstep Hc with S1 (v := Gr[5]!)
        all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4a]
          <;> rw [show sp - 16 + 8 = sp - 8 by bv_omega])
        all_goals try mside
        xstep Hc
        have h4f : (f .GPR)[4]! = sp := by
          simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4a]; bv_omega
        have h7f : (f .GPR)[7]! = c := by
          simp (disch := decide) only [hgpr, e7, vector_set!_getElem!_ne, vector_set!_getElem!_self, g3]
        have hkf : ∀ j ∈ calleeSaved, (f .GPR)[j]! = Gr[j]! := by
          intro j hj
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [hgpr, e7, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
            exact gr _ (by decide)
        have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
          (fa := fa) (fn := fn) (s := s) (e := e) (op := 41) (pops := 1) (pushes := 1) hcfg hrip hpr'
          (by rw [h4f]; exact hal) (by rw [h4f]; omega)
          (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
          (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
          (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
          (by decide) (by have := hp4 rfl; omega) (by decide)
        rw [h4f, h7f] at M
        ihave S1 := ptsN_of_bytes $$ S1
        ihave S1 := slots_of_ptsN $$ S1
        ihave S3 := ptsN_of_bytes $$ S3
        ihave S3 := slots_of_ptsN $$ S3
        ihave Hs := slots_cat 239 1 (by bv_omega) $$ Hs S3
        ihave Hs := slots_cat 240 1 (by bv_omega) $$ Hs S1
        ihave ⟨H11, Hs⟩ := (slots_split (b := sp - 1856) 9 232 (by bv_omega)).1 $$ Hs
        iapply M $$ HC HΦ HV Hs HW Hfs HE Hra
        iintro %f4 %hret ⟨-, Hs, HW, HV, Hfs, HE⟩ Hra
        iapply K $$ %f4 %(hret.mono hkf) [Hs H11 HW HV Hfs HE Hcs] Hra
        simp only []
        ihave Hs := slots_cat 9 232 (by bv_omega) $$ H11 Hs
        rw [show lvLoad e 4#32 0 = e.emitOpEffect 41 1 1 by simp [lvLoad] <;> rfl]
        iframe
        iapply lvCs_mono (e' := e.emitOpEffect 41 1 1) (emitIns_nc e 41 1 1 []) (emitIns_ni e 41 1 1 []) $$ Hcs
      rw [if_pos ((xlv_tst hi16).2 hi0)] at hrip
      xstep Hc
      have h4a : (f .GPR)[4]! = sp - 16 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]; bv_omega
      have e7 := hgpr
      clear hgpr
      generalize hG5 : f .GPR = G5 at *
      have hx5' : gpr32 f 5 = BitVec.ofNat 32 i := by
        simp only [gpr32, hG5, e7]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g5
      xstep Hc
      rw [hx5'] at hgpr
      xstep Hc
      xstep Hc with S3 (v := Gr[3]!)
      all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4a])
      all_goals try mside
      xstep Hc with S1 (v := Gr[5]!)
      all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4a]
        <;> rw [show sp - 16 + 8 = sp - 8 by bv_omega])
      all_goals try mside
      xstep Hc
      have h4f : (f .GPR)[4]! = sp := by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4a]; bv_omega
      have h7f : (f .GPR)[7]! = c := by
        simp (disch := decide) only [hgpr, e7, vector_set!_getElem!_ne, vector_set!_getElem!_self, g7]
      have hkf : ∀ j ∈ calleeSaved, (f .GPR)[j]! = Gr[j]! := by
        intro j hj
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [hgpr, e7, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
          exact gr _ (by decide)
      unfold lvPN lvCs csAt
      icases Hpn with (%hn | #Hpn)
      · exact absurd rfl hn
      icases Hcs with ⟨%cs, %hcs, H0, Hic⟩
      have M := emit_prop_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
        (fa := fa) (fn := fn) (s := s) (e := e) (nm := i) (op := 43) hcfg hrip hpr'
        (by rw [h4f]; exact hal) (by rw [h4f]; omega)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
        (by decide) (by have := hp4 rfl; exact this)
      rw [h4f, h7f, show cPops 43 = 1 from rfl, show cPushes 43 = 1 from rfl] at M
      ihave S1 := ptsN_of_bytes $$ S1
      ihave S1 := slots_of_ptsN $$ S1
      ihave S3 := ptsN_of_bytes $$ S3
      ihave S3 := slots_of_ptsN $$ S3
      ihave Hs := slots_cat 239 1 (by bv_omega) $$ Hs S3
      ihave Hs := slots_cat 240 1 (by bv_omega) $$ Hs S1
      ihave ⟨H4, Hs⟩ := (slots_split (b := sp - 1912) 2 239 (by bv_omega)).1 $$ Hs
      iapply M $$ HC HΦ Hpn Hic HV Hs HW Hfs HE Hra
      iintro %f4 %hret ⟨-, Hs, HW, HV, Hfs, Hic, HE⟩ Hra
      iapply K $$ %f4 %(hret.mono hkf) [Hs H4 HW HV Hfs HE H0 Hic] Hra
      simp only []
      ihave Hs := slots_cat 2 239 (by bv_omega) $$ H4 Hs
      rw [show lvLoad e 4#32 i = { e with nics := e.nics + 1 }.emitIns 43 1 1 (Em.u16b e.nics) by
        simp [lvLoad, hi0]]
      iframe
      isplitr
      · ipureintro; rw [emitIns_nc]; exact hcs
      rw [emitIns_ni]
      iexact Hic
    rw [if_pos ((xlv_ne _ _).2 k4)] at hrip
    iapply xll_ret hpr' hcfg hrip (by rw [hgpr, g4]) (by rw [hgpr]; exact gr) $$ Hc S3 S1 Hra
    iintro %f4 %hret Hs2 Hra
    ihave Hs := slots_cat 239 2 (by bv_omega) $$ Hs Hs2
    iapply K $$ %f4 %hret [Hs HW HV Hfs HE Hcs] Hra
    simp only []
    have k1 : kd ≠ 1#32 := by rintro rfl; exact absurd kg (by decide)
    have k2 : kd ≠ 2#32 := by rintro rfl; exact absurd kg (by decide)
    rw [show lvLoad e kd i = e by simp [lvLoad, k1, k2, k3, k4]]
    iframe
  rw [if_neg (fun h => kg ((xlv_jg _).1 h))] at hrip
  have hx : gpr32 f 6 = kd := by simp only [gpr32, hgpr, g6']
  xstep Hc
  simp only [hx] at hzf hsf hof
  xstep Hc
  by_cases k1 : kd = 1#32
  · rw [if_pos ((xlv_eq _ _).2 k1)] at hrip
    subst k1
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    iapply xll_tail (Gr := Gr) (i := i) (op := 4) (pops := 0) (pushes := 1) hpr' hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g5])
      (by omega)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by decide) (by omega) (by decide)
      (by
        intro j hj
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
          exact gr _ (by decide))
      hal hsl $$ Hc HC HΦ HV Hs HW S3 S1 Hfs HE Hra [K Hcs]
    iintro %f' %hret ⟨Hs, HW, HV, Hfs, HE⟩ Hra
    iapply K $$ %f' %hret [Hs HW HV Hfs HE Hcs] Hra
    simp only []
    rw [show lvLoad e 1#32 i = e.emitIns 4 0 1 (Em.u16b i) by simp [lvLoad] <;> rfl]
    iframe
    iapply lvCs_mono (emitIns_nc _ _ _ _ _) (emitIns_ni _ _ _ _ _) $$ Hcs
  rw [if_neg (fun h => k1 ((xlv_eq _ _).1 h))] at hrip
  have hx' : gpr32 f 6 = kd := by simp only [gpr32, hgpr, g6']
  xstep Hc
  simp only [hx'] at hzf hsf hof
  xstep Hc
  by_cases k2 : kd = 2#32
  · rw [if_neg (fun h => (xlv_ne _ _).1 h k2)] at hrip
    subst k2
    xstep Hc
    xstep Hc
    xstep Hc
    iapply xll_tail (Gr := Gr) (i := i) (op := 6) (pops := 0) (pushes := 1) hpr' hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g5])
      (by omega)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by decide) (by omega) (by decide)
      (by
        intro j hj
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
          exact gr _ (by decide))
      hal hsl $$ Hc HC HΦ HV Hs HW S3 S1 Hfs HE Hra [K Hcs]
    iintro %f' %hret ⟨Hs, HW, HV, Hfs, HE⟩ Hra
    iapply K $$ %f' %hret [Hs HW HV Hfs HE Hcs] Hra
    simp only []
    rw [show lvLoad e 2#32 i = e.emitIns 6 0 1 (Em.u16b i) by simp [lvLoad] <;> rfl]
    iframe
    iapply lvCs_mono (emitIns_nc _ _ _ _ _) (emitIns_ni _ _ _ _ _) $$ Hcs
  rw [if_pos ((xlv_ne _ _).2 k2)] at hrip
  iapply xll_ret hpr' hcfg hrip (by rw [hgpr, g4]) (by rw [hgpr]; exact gr) $$ Hc S3 S1 Hra
  iintro %f4 %hret Hs2 Hra
  ihave Hs := slots_cat 239 2 (by bv_omega) $$ Hs Hs2
  iapply K $$ %f4 %hret [Hs HW HV Hfs HE Hcs] Hra
  simp only []
  have k4 : kd ≠ 4#32 := by rintro rfl; exact absurd kg (by decide)
  rw [show lvLoad e kd i = e by simp [lvLoad, k1, k2, k3, k4]]
  iframe

set_option maxHeartbeats 8000000 in
spec_holds store_lv_spec := by
  replace hrip : f .RIP = 0x402230#64 := hrip
  have hTC : cCtx pm fa fn ⊢ codeAt 0x402230#64 slCode := cCtx_rt.trans (rtCtx_text.trans sl_code)
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, Gr[7]! = c := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  rw [hc]
  iintro #HC #HΦ #Hpn Hcs HV Hs HW Hfs HE Hra K
  ihave #Hc := hTC $$ HC
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 16) 239 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S3⟩, Hs1⟩ := slots_succ.1 $$ Hs2
  ihave Hs1 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs1
  ihave ⟨⟨%w1, S1⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (sp - 16) w0, ptsN_eq_bytes 8 (sp - 8) w1]
  xstep Hc with S1 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc
  xstep Hc with S3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  have g4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have g3 : (f .GPR)[3]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hc]
  have g5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 i := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [xlv_sar, hi]
  have g7 : (f .GPR)[7]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hc]
  have g6 : gpr32 f 6 = kd := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [xlv_lo, hk]
  have g6' : (f .GPR)[6]!.setWidth 32 = kd := g6
  have gr : ∀ i ∈ [12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  simp only [g6] at hzf hsf hof
  xstep Hc
  by_cases k3 : kd = 3#32
  · rw [if_pos ((xlv_eq _ _).2 k3)] at hrip
    subst k3
    xstep Hc
    have h4a : (f .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]; bv_omega
    have e7 := hgpr
    clear hgpr
    generalize hG5 : f .GPR = G5 at *
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc with S3 (v := Gr[3]!)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4a])
    all_goals try mside
    xstep Hc with S1 (v := Gr[5]!)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4a]
      <;> rw [show sp - 16 + 8 = sp - 8 by bv_omega])
    all_goals try mside
    xstep Hc
    have h4f : (f .GPR)[4]! = sp := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4a]; bv_omega
    have h7f : (f .GPR)[7]! = c := by
      simp (disch := decide) only [hgpr, e7, vector_set!_getElem!_ne, vector_set!_getElem!_self, g7]
    have hkf : ∀ j ∈ calleeSaved, (f .GPR)[j]! = Gr[j]! := by
      intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, e7, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact gr _ (by decide)
    have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
      (fa := fa) (fn := fn) (s := s) (e := e) (op := 40) (pops := 3) (pushes := 1) hcfg hrip hpr'
      (by rw [h4f]; exact hal) (by rw [h4f]; omega)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by decide) (h3 rfl) (by decide)
    rw [h4f, h7f] at M
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S1 := slots_of_ptsN $$ S1
    ihave S3 := ptsN_of_bytes $$ S3
    ihave S3 := slots_of_ptsN $$ S3
    ihave Hs := slots_cat 239 1 (by bv_omega) $$ Hs S3
    ihave Hs := slots_cat 240 1 (by bv_omega) $$ Hs S1
    ihave ⟨H11, Hs⟩ := (slots_split (b := sp - 1856) 9 232 (by bv_omega)).1 $$ Hs
    iapply M $$ HC HΦ HV Hs HW Hfs HE Hra
    iintro %f4 %hret ⟨-, Hs, HW, HV, Hfs, HE⟩ Hra
    iapply K $$ %f4 %(hret.mono hkf) [Hs H11 HW HV Hfs HE Hcs] Hra
    simp only []
    ihave Hs := slots_cat 9 232 (by bv_omega) $$ H11 Hs
    rw [show lvStore e 3#32 i = e.emitOpEffect 40 3 1 by simp [lvStore] <;> rfl]
    iframe
    iapply lvCs_mono (e' := e.emitOpEffect 40 3 1) (emitIns_nc e 40 3 1 []) (emitIns_ni e 40 3 1 []) $$ Hcs
  rw [if_neg (fun h => k3 ((xlv_eq _ _).1 h))] at hrip
  xstep Hc
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S1 := ptsN_of_bytes $$ S1
  by_cases kg : (3#32).slt kd
  · rw [if_pos ((xlv_jg _).2 kg)] at hrip
    have hx : gpr32 f 6 = kd := by simp only [gpr32, hgpr, g6']
    xstep Hc
    simp only [hx] at hzf hsf hof
    xstep Hc
    by_cases k4 : kd = 4#32
    · rw [if_neg (fun h => (xlv_ne _ _).1 h k4)] at hrip
      subst k4
      rw [ptsN_eq_bytes 8 (sp - 16), ptsN_eq_bytes 8 (sp - 8)]
      have hx5 : gpr32 f 5 = BitVec.ofNat 32 i := by simp only [gpr32, hgpr, g5]
      xstep Hc
      simp only [hx5] at hzf hsf hof
      xstep Hc
      by_cases hi0 : i = 0
      · rw [if_pos ((xlv_tz hi16).2 hi0)] at hrip
        ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 32) 237 2 (by bv_omega)).1 $$ Hs
        ihave ⟨Hs9, Hs⟩ := (slots_split (b := sp - 1824) 13 224 (by bv_omega)).1 $$ Hs
        ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs2
        rw [ptsN_eq_bytes 8 (sp - 32) w0]
        xstep Hc
        xstep Hc
        have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
          simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4]; bv_omega
        have e1 := hgpr
        generalize hG2 : f .GPR = G2 at *
        obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40232a#64 := ⟨_, rfl⟩
        xstep Hc with S0 writes (bytesOf 8 ra1)
        all_goals try (rw [hs32])
        all_goals try (subst hra1; mside)
        have h4c : (f .GPR)[4]! = sp - 32 := by
          rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
        have h7c : (f .GPR)[7]! = 0x4186d8#64 := by
          rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
          (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) (by rw [h7c]; exact xsl_msg2) (by decide) (by decide)
        rw [h4c, show sp - 32 - 1792 = sp - 1824 by bv_omega] at M
        iapply M $$ HC HV Hs HW HΦ
      rw [if_neg (fun h => hi0 ((xlv_tz hi16).1 h))] at hrip
      xstep Hc
      have h4a : (f .GPR)[4]! = sp - 16 := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]; bv_omega
      have e7 := hgpr
      clear hgpr
      generalize hG5 : f .GPR = G5 at *
      have hx5' : gpr32 f 5 = BitVec.ofNat 32 i := by
        simp only [gpr32, hG5, e7]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g5
      xstep Hc
      rw [hx5'] at hgpr
      xstep Hc
      xstep Hc with S3 (v := Gr[3]!)
      all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4a])
      all_goals try mside
      xstep Hc with S1 (v := Gr[5]!)
      all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4a]
        <;> rw [show sp - 16 + 8 = sp - 8 by bv_omega])
      all_goals try mside
      xstep Hc
      have h4f : (f .GPR)[4]! = sp := by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4a]; bv_omega
      have h7f : (f .GPR)[7]! = c := by
        simp (disch := decide) only [hgpr, e7, vector_set!_getElem!_ne, vector_set!_getElem!_self, g7]
      have hkf : ∀ j ∈ calleeSaved, (f .GPR)[j]! = Gr[j]! := by
        intro j hj
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [hgpr, e7, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
          exact gr _ (by decide)
      unfold lvPN lvCs csAt
      icases Hpn with (%hn | #Hpn)
      · exact absurd rfl hn
      icases Hcs with ⟨%cs, %hcs, H0, Hic⟩
      have M := emit_prop_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
        (fa := fa) (fn := fn) (s := s) (e := e) (nm := i) (op := 44) hcfg hrip hpr'
        (by rw [h4f]; exact hal) (by rw [h4f]; omega)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
        (by decide) (h4 rfl)
      rw [h4f, h7f, show cPops 44 = 2 from rfl, show cPushes 44 = 1 from rfl] at M
      ihave S1 := ptsN_of_bytes $$ S1
      ihave S1 := slots_of_ptsN $$ S1
      ihave S3 := ptsN_of_bytes $$ S3
      ihave S3 := slots_of_ptsN $$ S3
      ihave Hs := slots_cat 239 1 (by bv_omega) $$ Hs S3
      ihave Hs := slots_cat 240 1 (by bv_omega) $$ Hs S1
      ihave ⟨H4, Hs⟩ := (slots_split (b := sp - 1912) 2 239 (by bv_omega)).1 $$ Hs
      iapply M $$ HC HΦ Hpn Hic HV Hs HW Hfs HE Hra
      iintro %f4 %hret ⟨-, Hs, HW, HV, Hfs, Hic, HE⟩ Hra
      iapply K $$ %f4 %(hret.mono hkf) [Hs H4 HW HV Hfs HE H0 Hic] Hra
      simp only []
      ihave Hs := slots_cat 2 239 (by bv_omega) $$ H4 Hs
      rw [show lvStore e 4#32 i = { e with nics := e.nics + 1 }.emitIns 44 2 1 (Em.u16b e.nics) by
        simp [lvStore]]
      iframe
      isplitr
      · ipureintro; rw [emitIns_nc]; exact hcs
      rw [emitIns_ni]
      iexact Hic
    rw [if_pos ((xlv_ne _ _).2 k4)] at hrip
    ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 32) 237 2 (by bv_omega)).1 $$ Hs
    ihave ⟨Hs9, Hs⟩ := (slots_split (b := sp - 1824) 13 224 (by bv_omega)).1 $$ Hs
    ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs2
    rw [ptsN_eq_bytes 8 (sp - 32) w0]
    xstep Hc
    xstep Hc
    have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4]; bv_omega
    have e1 := hgpr
    generalize hG2 : f .GPR = G2 at *
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40231e#64 := ⟨_, rfl⟩
    xstep Hc with S0 writes (bytesOf 8 ra1)
    all_goals try (rw [hs32])
    all_goals try (subst hra1; mside)
    have h4c : (f .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
    have h7c : (f .GPR)[7]! = 0x418099#64 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
      (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) (by rw [h7c]; exact xsl_msg1) (by decide) (by decide)
    rw [h4c, show sp - 32 - 1792 = sp - 1824 by bv_omega] at M
    iapply M $$ HC HV Hs HW HΦ
  rw [if_neg (fun h => kg ((xlv_jg _).1 h))] at hrip
  have hx : gpr32 f 6 = kd := by simp only [gpr32, hgpr, g6']
  xstep Hc
  simp only [hx] at hzf hsf hof
  xstep Hc
  by_cases k1 : kd = 1#32
  · rw [if_pos ((xlv_eq _ _).2 k1)] at hrip
    subst k1
    xstep Hc
    xstep Hc
    xstep Hc
    ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 32) 237 2 (by bv_omega)).1 $$ Hs
    ihave ⟨⟨%w0, S0⟩, HP⟩ := slots_succ.1 $$ Hs2
    ihave ⟨H7, Hs⟩ := (slots_split (b := sp - 1888) 5 232 (by bv_omega)).1 $$ Hs
    rw [ptsN_eq_bytes 8 (sp - 32) w0]
    have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4]; bv_omega
    have e1 := hgpr
    clear hgpr
    generalize hG2 : f .GPR = G2 at *
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4022c4#64 := ⟨_, rfl⟩
    xstep Hc with S0 writes (bytesOf 8 ra1)
    all_goals try (rw [hs32])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
    have h7c : (f .GPR)[7]! = c := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, g7]
    have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 2 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp
    have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp
    have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 2 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp
    have hk1 : ∀ j ∈ calleeSaved, (f .GPR)[j]! = G1[j]! := by
      intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr, e1]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (fa := fa) (fn := fn) (s := s) (e := e) (op := 2) (pops := 1) (pushes := 2) hcfg hrip rfl
      (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h6c h2c h1c (by decide) h1 (by decide)
    rw [h4c, h7c, show sp - 32 - 1856 = sp - 1888 by bv_omega] at M
    iapply M $$ HC HΦ HV Hs HW Hfs HE S0
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hle, Hs, HW, HV, Hfs, HE⟩ H0
    subst hra1
    ihave H0 := xoe_slot $$ H0
    ihave Hs := slots_cat 5 232 (by bv_omega) $$ H7 Hs
    ihave Hs := slots_cat 237 1 (by bv_omega) $$ Hs H0
    ihave Hs := slots_cat 238 1 (by bv_omega) $$ Hs HP
    have hk2' : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = G1[j]! := fun j hj => (hk2 j hj).trans (hk1 j hj)
    have h4' : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
    clear hk2 hk1 h6c h7c h4c h2c h1c hs32 e1 hcfg hrip h42 M
    generalize hG3 : f2 .GPR = G3 at *
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    iapply xsl_tail (Gr := Gr) (i := i) (op := 5) (pops := 1) (pushes := 0) (e := e.emitOpEffect 2 1 2) hpr' hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4'])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; rw [hk2' 3 (by decide)]; exact g3)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; rw [hk2' 5 (by decide)]; exact g5)
      (by omega)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by decide) (by show 1 ≤ e.sp - 1 + 2; omega) (by decide)
      (by
        intro j hj
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
          rw [hk2' _ (by decide)] <;> exact gr _ (by decide))
      hal hsl $$ Hc HC HΦ HV Hs HW S3 S1 Hfs HE Hra [K Hcs]
    iintro %f' %hret ⟨Hs, HW, HV, Hfs, HE⟩ Hra
    iapply K $$ %f' %hret [Hs HW HV Hfs HE Hcs] Hra
    simp only []
    rw [show lvStore e 1#32 i = (e.emitOpEffect 2 1 2).emitIns 5 1 0 (Em.u16b i) by simp [lvStore] <;> rfl]
    iframe
    iapply lvCs_mono (e' := (e.emitOpEffect 2 1 2).emitIns 5 1 0 (Em.u16b i)) (by rw [emitIns_nc]; rfl)
      (by rw [emitIns_ni]; rfl) $$ Hcs
  rw [if_neg (fun h => k1 ((xlv_eq _ _).1 h))] at hrip
  have hx' : gpr32 f 6 = kd := by simp only [gpr32, hgpr, g6']
  xstep Hc
  simp only [hx'] at hzf hsf hof
  xstep Hc
  by_cases k2 : kd = 2#32
  · rw [if_neg (fun h => (xlv_ne _ _).1 h k2)] at hrip
    subst k2
    xstep Hc
    xstep Hc
    xstep Hc
    ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 32) 237 2 (by bv_omega)).1 $$ Hs
    ihave ⟨⟨%w0, S0⟩, HP⟩ := slots_succ.1 $$ Hs2
    ihave ⟨H7, Hs⟩ := (slots_split (b := sp - 1888) 5 232 (by bv_omega)).1 $$ Hs
    rw [ptsN_eq_bytes 8 (sp - 32) w0]
    have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4]; bv_omega
    have e1 := hgpr
    clear hgpr
    generalize hG2 : f .GPR = G2 at *
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x402271#64 := ⟨_, rfl⟩
    xstep Hc with S0 writes (bytesOf 8 ra1)
    all_goals try (rw [hs32])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
    have h7c : (f .GPR)[7]! = c := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, g7]
    have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 2 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp
    have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp
    have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 2 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp
    have hk1 : ∀ j ∈ calleeSaved, (f .GPR)[j]! = G1[j]! := by
      intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr, e1]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (fa := fa) (fn := fn) (s := s) (e := e) (op := 2) (pops := 1) (pushes := 2) hcfg hrip rfl
      (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h6c h2c h1c (by decide) h1 (by decide)
    rw [h4c, h7c, show sp - 32 - 1856 = sp - 1888 by bv_omega] at M
    iapply M $$ HC HΦ HV Hs HW Hfs HE S0
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hle, Hs, HW, HV, Hfs, HE⟩ H0
    subst hra1
    ihave H0 := xoe_slot $$ H0
    ihave Hs := slots_cat 5 232 (by bv_omega) $$ H7 Hs
    ihave Hs := slots_cat 237 1 (by bv_omega) $$ Hs H0
    ihave Hs := slots_cat 238 1 (by bv_omega) $$ Hs HP
    have hk2' : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = G1[j]! := fun j hj => (hk2 j hj).trans (hk1 j hj)
    have h4' : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
    clear hk2 hk1 h6c h7c h4c h2c h1c hs32 e1 hcfg hrip h42 M
    generalize hG3 : f2 .GPR = G3 at *
    xstep Hc
    xstep Hc
    xstep Hc
    iapply xsl_tail (Gr := Gr) (i := i) (op := 7) (pops := 1) (pushes := 0) (e := e.emitOpEffect 2 1 2) hpr' hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4'])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; rw [hk2' 3 (by decide)]; exact g3)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; rw [hk2' 5 (by decide)]; exact g5)
      (by omega)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]; first | rfl | simp)
      (by decide) (by show 1 ≤ e.sp - 1 + 2; omega) (by decide)
      (by
        intro j hj
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
          rw [hk2' _ (by decide)] <;> exact gr _ (by decide))
      hal hsl $$ Hc HC HΦ HV Hs HW S3 S1 Hfs HE Hra [K Hcs]
    iintro %f' %hret ⟨Hs, HW, HV, Hfs, HE⟩ Hra
    iapply K $$ %f' %hret [Hs HW HV Hfs HE Hcs] Hra
    simp only []
    rw [show lvStore e 2#32 i = (e.emitOpEffect 2 1 2).emitIns 7 1 0 (Em.u16b i) by simp [lvStore] <;> rfl]
    iframe
    iapply lvCs_mono (e' := (e.emitOpEffect 2 1 2).emitIns 7 1 0 (Em.u16b i)) (by rw [emitIns_nc]; rfl)
      (by rw [emitIns_ni]; rfl) $$ Hcs
  rw [if_pos ((xlv_ne _ _).2 k2)] at hrip
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 32) 237 2 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs9, Hs⟩ := (slots_split (b := sp - 1824) 13 224 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  xstep Hc
  xstep Hc
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4]; bv_omega
  have e1 := hgpr
  generalize hG2 : f .GPR = G2 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40231e#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]! = 0x418099#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) (by rw [h7c]; exact xsl_msg1) (by decide) (by decide)
  rw [h4c, show sp - 32 - 1792 = sp - 1824 by bv_omega] at M
  iapply M $$ HC HV Hs HW HΦ

end main

end SafeJIT.X86.Sep
