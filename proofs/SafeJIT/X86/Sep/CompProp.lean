/-
`emit_prop(c, op, nm)` (`0x401c20`) in the separation logic: a property access with a fresh
inline cache.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.CompProp
import SafeJIT.X86.Sep.Intf.CompOps
import SafeJIT.X86.Sep.Intf.CompErr
import SafeJIT.X86.Sep.CompOpEffect

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `emit_prop`, `0x401c20`–`0x401d13`. -/
def epCode : List Byte :=
  [0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x4c, 0x8b, 0xa7, 0x80, 0x00, 0x00, 0x00, 0x41,
   0x8b, 0x9c, 0x24, 0x80, 0x60, 0x00, 0x00, 0x81, 0xfb, 0xff, 0xff, 0x00, 0x00, 0x0f, 0x84, 0xc4,
   0x00, 0x00, 0x00, 0x48, 0x89, 0xfd, 0x41, 0x89, 0xf6, 0x41, 0x89, 0xd5, 0x49, 0x8b, 0xbc, 0x24,
   0x78, 0x60, 0x00, 0x00, 0x41, 0x3b, 0x9c, 0x24, 0x84, 0x60, 0x00, 0x00, 0x74, 0x62, 0x48, 0x63,
   0xc3, 0x66, 0x0f, 0xef, 0xc0, 0x44, 0x89, 0xf6, 0x48, 0x8d, 0x04, 0x40, 0x48, 0x8d, 0x04, 0xc7,
   0x48, 0x89, 0xef, 0x44, 0x89, 0x68, 0x10, 0x0f, 0x11, 0x00, 0xc7, 0x40, 0x14, 0x00, 0x00, 0x00,
   0x00, 0x8d, 0x43, 0x01, 0x41, 0x89, 0x84, 0x24, 0x80, 0x60, 0x00, 0x00, 0xe8, 0x6f, 0xfe, 0xff,
   0xff, 0x48, 0x8b, 0xbd, 0x80, 0x00, 0x00, 0x00, 0x0f, 0xb6, 0xf3, 0xe8, 0x20, 0xfd, 0xff, 0xff,
   0x48, 0x8b, 0xbd, 0x80, 0x00, 0x00, 0x00, 0x0f, 0xb6, 0xf7, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d,
   0x41, 0x5e, 0xe9, 0x09, 0xfd, 0xff, 0xff, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x85, 0xdb, 0x75, 0x34, 0xbe, 0xc0, 0x00, 0x00, 0x00, 0xbb, 0x08, 0x00, 0x00, 0x00, 0x41, 0x89,
   0x9c, 0x24, 0x84, 0x60, 0x00, 0x00, 0xe8, 0xd5, 0x44, 0x00, 0x00, 0x41, 0x8b, 0x9c, 0x24, 0x80,
   0x60, 0x00, 0x00, 0x49, 0x89, 0x84, 0x24, 0x78, 0x60, 0x00, 0x00, 0x48, 0x89, 0xc7, 0xe9, 0x6b,
   0xff, 0xff, 0xff, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x01, 0xdb, 0x48, 0x63, 0xc3, 0x48, 0x8d, 0x34,
   0x40, 0x48, 0xc1, 0xe6, 0x03, 0xeb, 0xc7, 0xbf, 0x58, 0x86, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0x3d,
   0xf6, 0xff, 0xff]

variable [G : EngineGS]

theorem ep_code : textCode ⊢ codeAt 0x401c20#64 epCode := textCode_code (by decide +kernel)

theorem xep_msg : RoHas 0x418658#64 (cMsg "too many property accesses in one function" ++ [0]) := by
  decide +kernel

/-- An inline cache entry is written as 16 bytes, a 4-byte name and 4 more bytes. -/
theorem xep_ic_open {a : Addr} (w : BitVec (8 * 24)) :
    ptsN a (.own 1) rwPerm 24 w ⊢ ∃ (w0 : BitVec (8 * 16)) (w2 w3 : BitVec (8 * 4)),
      ptsN a (.own 1) rwPerm 16 w0 ∗ ptsN (a + 16) (.own 1) rwPerm 4 w2 ∗
      ptsN (a + 20) (.own 1) rwPerm 4 w3 := by
  rw [ptsN_eq_bytes]
  generalize hb : bytesOf 24 w = bs
  have hl : bs.length = 24 := by rw [← hb]; simp
  obtain ⟨b0, hb0⟩ := bytesOf_surj (n := 16) (bs := bs.take 16) (by simp; omega)
  obtain ⟨b2, hb2⟩ := bytesOf_surj (n := 4) (bs := (bs.drop 16).take 4) (by simp; omega)
  obtain ⟨b3, hb3⟩ := bytesOf_surj (n := 4) (bs := bs.drop 20) (by simp; omega)
  have e : bs = bytesOf 16 b0 ++ bytesOf 4 b2 ++ bytesOf 4 b3 := by
    have e3 : (bs.drop 16).take 4 ++ bs.drop 20 = bs.drop 16 := by
      rw [show bs.drop 20 = (bs.drop 16).drop 4 by simp [List.drop_drop]]; exact List.take_append_drop _ _
    rw [hb0, hb2, hb3]
    simp only [List.append_assoc, e3, List.take_append_drop]
  rw [e]
  iintro H
  iexists b0, b2, b3
  ihave ⟨H, H3⟩ := (bytesQ_append _ _ a).1 $$ H
  ihave ⟨H0, H2⟩ := (bytesQ_append _ _ a).1 $$ H
  simp only [List.length_append, bytesOf_length]
  rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes]
  iframe H0
  isplitl [H2]
  · iapply bytesQ_mv ?_ $$ H2; bv_omega
  · iapply bytesQ_mv ?_ $$ H3; bv_omega

theorem xep_setXmm_lo (z : BitVec 512) (v : BitVec 128) : (setXmm z v).extractLsb' 0 128 = v := by
  simp only [setXmm]; bv_decide

theorem xep_icBytes (n : Nat) :
    icBytes n = bytesOf 16 0 ++ bytesOf 4 (BitVec.ofNat 32 n) ++ bytesOf 4 0 := by
  rw [show bytesOf 16 (0 : BitVec (8 * 16)) = List.replicate 16 0 by decide,
    show bytesOf 4 (0 : BitVec (8 * 4)) = List.replicate 4 0 by decide]
  rfl

theorem xep_ic_close {a : Addr} (n : Nat) :
    ptsN a (.own 1) rwPerm 16 0 ∗ ptsN (a + 16) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) ∗
      ptsN (a + 20) (.own 1) rwPerm 4 0 ⊢ bytesQ a (.own 1) rwPerm (icBytes n) := by
  rw [xep_icBytes, ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes]
  iintro ⟨H0, H2, H3⟩
  iapply (bytesQ_append _ _ a).2
  isplitl [H0 H2]
  · iapply (bytesQ_append _ _ a).2
    iframe H0; simp only [bytesOf_length]
    iapply bytesQ_mv ?_ $$ H2; bv_omega
  · simp only [List.length_append, bytesOf_length]
    iapply bytesQ_mv ?_ $$ H3; bv_omega

theorem xep_icsBytes_length (ns : List Nat) : (icsBytes ns).length = 24 * ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [icsBytes, List.flatMap_cons, icBytes] at ih ⊢; omega

theorem xep_icsBytes_snoc (ns : List Nat) (n : Nat) : icsBytes (ns ++ [n]) = icsBytes ns ++ icBytes n := by
  simp [icsBytes]

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_gbuf.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 8000000 in
/-- The tail of `emit_prop` (`0x401c8c`, `ebx = n`): `op n`, restore and tail-call `emit_byte`. -/
theorem xep_tail {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp c s : Addr} {e : Em} {op n : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401c8c#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h5 : (f .GPR)[5]! = c) (h7 : (f .GPR)[7]! = c)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 n) (hn : n < 65536)
    (h15 : (f .GPR)[15]! = Gr[15]!)
    (hal : sp.toNat % 16 = 8) (hsl : 1920 ≤ sp.toNat) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ codeAt 0x401c20#64 epCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1912) 234 -∗
      rtWorld -∗ ptsN (sp - 40) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(⌜e.sp - cPops op + cPushes op ≤ 30000⌝ ∗
        slots (sp - 1912) 239 ∗ rtWorld ∗ cpVarsF fa ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗
        emAt s (e.emitIns op (cPops op) (cPushes op) (Em.u16b n)))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs HW S5 S4 S3 S2 S1 Hfs HE Hra K
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 48) 233 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401c91#64 := ⟨_, rfl⟩
  have hs48 : G0[4]! - 8 = sp - 48 := by rw [h4]; bv_omega
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
  have h7c : (f .GPR)[7]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := emit_op_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e) (op := op) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h6c hop hpo
  rw [h4c, h7c, show sp - 48 - 1864 = sp - 1912 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW Hfs HE S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hle, Hs, HW, HV, Hfs, HE⟩ H0
  subst hra1
  ihave H0 := xoe_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c hs48 hcfg hrip h42 M
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (c + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [hk2' 5 (by decide), h5])
  all_goals try mside
  xstep Hc
  have e3 := hgpr
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x401ca0#64 := ⟨_, rfl⟩
  have hs3 : G3[4]! - 8 = sp - 48 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']; bv_omega
  ihave ⟨Hs5, Hs⟩ := (slots_split (b := sp - 1872) 5 228 (by bv_omega)).1 $$ Hs
  ihave H0 := slots_succ.1 $$ H0
  ihave ⟨⟨%w4, S0⟩, -⟩ := H0
  rw [ptsN_eq_bytes 8 (sp - 48) w4]
  xstep Hc with S0 writes (bytesOf 8 ra3)
  all_goals try (rw [hs3])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4c : (f2 .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs3]
  have h7c : (f2 .GPR)[7]! = s := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f2 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 n := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hk2' 3 (by decide)]
    apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h3; simp at this ⊢; omega
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (e := e.emitOpEffect op (cPops op) (cPushes op)) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega)
  rw [h4c, h7c, h6c, show sp - 48 - 1824 = sp - 1872 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW HE S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs, HW, HV, HE⟩ H0
  subst hra3
  ihave H0 := xoe_slot $$ H0
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hk3 i hi, hgpr, e3, ← hk2' i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  have h4'' : (f3 .GPR)[4]! = sp - 40 := by rw [h43]; bv_omega
  clear hk3 h4c h7c h6c hs3 e3 hgpr hcfg hrip h43 hk2' h4' M
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc with Hfs (v := s)
  all_goals try (rw [hk3' 5 (by decide), h5])
  all_goals try mside
  have e5 := hgpr
  xstep Hc
  have e6 := hgpr
  rw [ptsN_eq_bytes 8 (sp - 40), ptsN_eq_bytes 8 (sp - 32), ptsN_eq_bytes 8 (sp - 24),
    ptsN_eq_bytes 8 (sp - 16), ptsN_eq_bytes 8 (sp - 8)]
  clear hgpr
  generalize hG5 : f3 .GPR = G5 at *
  have h4a : G5[4]! = sp - 40 := by
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_ne, h4'']
  xstep Hc with S5 (v := Gr[3]!)
  all_goals try (rw [h4a])
  all_goals try mside
  xstep Hc with S4 (v := Gr[5]!)
  all_goals try (rw [h4a, show sp - 40 + 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc with S3 (v := Gr[12]!)
  all_goals try (rw [h4a, show sp - 40 + 8 + 8 = sp - 24 by bv_omega])
  all_goals try mside
  xstep Hc with S2 (v := Gr[13]!)
  all_goals try (rw [h4a, show sp - 40 + 8 + 8 + 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc with S1 (v := Gr[14]!)
  all_goals try (rw [h4a, show sp - 40 + 8 + 8 + 8 + 8 = sp - 8 by bv_omega])
  all_goals try mside
  xstep Hc
  have h4f : (f3 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4a]
    bv_omega
  have h7f : (f3 .GPR)[7]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6f : (f3 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 (n / 256) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [show 7 - 4 = 3 from rfl, hk3' 3 (by decide)]
    apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h3
    simp [Nat.shiftRight_eq_div_pow] at this ⊢; omega
  have hkf : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk3' 15 (by decide), h15]
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (fa := fa) (fn := fn) (e := (e.emitOpEffect op (cPops op) (cPushes op)).emitByte (BitVec.ofNat 8 n))
    hcfg hrip hpr' (by rw [h4f]; exact hal) (by rw [h4f]; omega)
  rw [h4f, h7f, h6f] at M
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S2 := slots_of_ptsN $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave S4 := ptsN_of_bytes $$ S4
  ihave S4 := slots_of_ptsN $$ S4
  ihave S5 := ptsN_of_bytes $$ S5
  ihave S5 := slots_of_ptsN $$ S5
  ihave Hs := slots_cat 5 228 (by bv_omega) $$ Hs5 Hs
  ihave Hs := slots_cat 233 1 (by bv_omega) $$ Hs H0
  ihave Hs := slots_cat 234 1 (by bv_omega) $$ Hs S5
  ihave Hs := slots_cat 235 1 (by bv_omega) $$ Hs S4
  ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs S3
  ihave Hs := slots_cat 237 1 (by bv_omega) $$ Hs S2
  ihave Hs := slots_cat 238 1 (by bv_omega) $$ Hs S1
  ihave ⟨H11, Hs⟩ := (slots_split (b := sp - 1824) 11 228 (by bv_omega)).1 $$ Hs
  iapply M $$ HC HΦ HV Hs HW HE Hra
  iintro %f4 %hret ⟨Hs, HW, HV, HE⟩ Hra
  iapply K $$ %f4 %(hret.mono hkf) [Hs H11 HW HV Hfs HE] Hra
  simp only []
  isplitr
  · ipureintro; omega
  ihave Hs := slots_cat 11 228 (by bv_omega) $$ H11 Hs
  iframe
  rw [show e.emitIns op (cPops op) (cPushes op) (Em.u16b n) =
    ((e.emitOpEffect op (cPops op) (cPushes op)).emitByte (BitVec.ofNat 8 n)).emitByte
      (BitVec.ofNat 8 (n / 256)) from rfl]
  iexact HE

/-- The continuation of `emit_prop(c, op, nm)`. -/
abbrev xepK (sp ra : Addr) (dq' : DFrac) (pm' : Perm) (Gr : Vector (BitVec 64) 16) (fa c s : Addr) (e : Em)
    (op : Nat) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun _ => iprop(
    ⌜e.sp - cPops op + cPushes op ≤ 30000⌝ ∗ slots (sp - 1912) 239 ∗ rtWorld ∗ cpVarsF fa ∗
    ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ icTab s (e.nics + 1) ∗
    emAt s ({ e with nics := e.nics + 1 }.emitIns op (cPops op) (cPushes op) (Em.u16b e.nics))))

set_option maxHeartbeats 8000000 in
/-- `0x401c5e` (`rdi = p`, `ebx = n`, the table has room): append a fresh inline cache for `nm`,
then `xep_tail`. -/
theorem xep_store {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp c s p : Addr} {e : Em} {ns : List Nat} {nm op cap : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401c5e#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h5 : (f .GPR)[5]! = c) (h12 : (f .GPR)[12]! = s)
    (h7 : (f .GPR)[7]! = p) (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 ns.length)
    (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 op)
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nm) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hal : sp.toNat % 16 = 8) (hsl : 1920 ≤ sp.toNat)
    (hne : ns.length = e.nics) (hlt : ns.length < cap) (hcap : cap < 2 ^ 17) (hn : ns.length < 65535)
    (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ codeAt 0x401c20#64 epCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1912) 234 -∗
      rtWorld -∗ ptsN (sp - 40) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ bytesQ sp dq' pm' (qword ra) -∗
      ptsN (s + 24696#64) (.own 1) rwPerm 8 p -∗
      ptsN (s + 24704#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) -∗
      ptsN (s + 24708#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf p (24 * cap) (icsBytes ns) -∗
      □ ([∗list] n ∈ ns, propName n) -∗ □ propName nm -∗
      xepK (E := E) (Φ := Φ) sp ra dq' pm' Gr fa c s e op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs HW S5 S4 S3 S2 S1 Hfs HE Hra H0 H8 H12 Bg #Hns #Hnm K
  have hl : (icsBytes ns).length = 24 * ns.length := xep_icsBytes_length ns
  ihave ⟨%w, %⟨ha, hp16⟩, Hw, KB⟩ := gbuf_push 24 (by omega) (by omega) $$ Bg
  rw [hl] at ha
  ihave Hw := ptsN_mv (b := p + BitVec.ofNat 64 (24 * ns.length)) (by rw [hl]) $$ Hw
  ihave ⟨%c0, %c2, %c3, C0, C2, C3⟩ := xep_ic_open $$ Hw
  have hx3 : gpr32 f 3 = BitVec.ofNat 32 ns.length := by simp only [gpr32, hG, h3]
  xstep Hc
  rw [hx3, cs_sext_ofNat (by omega)] at hgpr
  xstep Hc
  have hx14 : gpr32 f 14 = BitVec.ofNat 32 op := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  xstep Hc
  rw [hx14] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  have hA : G0[7]! + (BitVec.ofNat 64 ns.length + BitVec.ofNat 64 ns.length <<< 1#2) <<< 3#2 =
      p + BitVec.ofNat 64 (24 * ns.length) := by
    rw [h7]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega
  have hx13 : gpr32 f 13 = BitVec.ofNat 32 nm := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h13]
  rw [ptsN_eq_bytes 4 (_ + 16), ptsN_eq_bytes 16, ptsN_eq_bytes 4 (_ + 20)]
  xstep Hc with C2 writes (bytesOf 4 (BitVec.ofNat 32 nm))
  all_goals try (rw [hA])
  all_goals try (rw [hx13])
  all_goals try pside
  xstep Hc with C0 writes (bytesOf 16 (0 : BitVec 128))
  all_goals try (rw [hA])
  all_goals try (rw [xep_setXmm_lo])
  all_goals try pside
  xstep Hc with C3 writes (bytesOf 4 (0 : BitVec 32))
  all_goals try (rw [hA])
  all_goals try pside
  xstep Hc
  have hx : gpr32 f 0 = BitVec.ofNat 32 (ns.length + 1) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h3; simp at this ⊢; omega
  rw [ptsN_eq_bytes 4 (s + 24704#64)]
  obtain ⟨v, hv⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (ns.length + 1) := ⟨_, rfl⟩
  xstep Hc with H8 writes (bytesOf 4 v)
  all_goals try (rw [h12])
  all_goals try (rw [hx, hv])
  all_goals try pside
  subst hv
  ihave Hic := xep_ic_close (a := p + BitVec.ofNat 64 (24 * ns.length)) nm $$ [C0 C2 C3]
  · ihave C0 := ptsN_of_bytes $$ C0
    ihave C2 := ptsN_of_bytes $$ C2
    ihave C3 := ptsN_of_bytes $$ C3
    iframe
  obtain ⟨wi, hwi⟩ := bytesOf_surj (n := 24) (bs := icBytes nm) (by simp [icBytes])
  ihave Bg := KB $$ %wi [Hic]
  · rw [ptsN_eq_bytes, hwi]; iapply bytesQ_mv ?_ $$ Hic; rw [hl]
  rw [hwi, ← xep_icsBytes_snoc]
  ihave H8 := ptsN_of_bytes $$ H8
  iapply xep_tail (Gr := Gr) (n := ns.length) (op := op) (e := e) hpr' hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h5])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h5])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3]) (by omega)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h15]) hal hsl hop hpo
    $$ Hc HC HΦ HV Hs HW S5 S4 S3 S2 S1 Hfs HE Hra
  iintro %f' %hret ⟨%hle, Hs, HW, HV, Hfs, HE⟩ Hra
  iapply K $$ %f' %hret [Hs HW HV Hfs HE H0 H8 H12 Bg] Hra
  simp only []
  isplitr
  · ipureintro; exact hle
  iframe Hs HW HV Hfs
  isplitr [HE]
  · unfold icTab
    iexists p, cap, ns ++ [nm]
    isplitr; · ipureintro; simp; omega
    iframe H0
    isplitl [H8]
    · simp only [List.length_append, List.length_cons, List.length_nil]
      iexact H8
    iframe H12
    iframe Bg
    imodintro
    iapply BigSepL.bigSepL_snoc.2
    isplit
    · iexact Hns
    · iexact Hnm
  · rw [← hne]
    iapply (show emAt s (e.emitIns op (cPops op) (cPushes op) (Em.u16b ns.length)) ⊢
      emAt s ({ e with nics := ns.length + 1 }.emitIns op (cPops op) (cPushes op) (Em.u16b ns.length))
      from .rfl)
    iexact HE

set_option maxHeartbeats 8000000 in
/-- `0x401cce` (`ebx = nc`, `rsi = 24 nc`, `rdi = p`, the table is full): store the new capacity,
`xrealloc` the table, store the new pointer and continue with `xep_store`. -/
theorem xep_grow {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp c s p : Addr} {e : Em} {ns : List Nat} {nm op nc : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401cce#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h5 : (f .GPR)[5]! = c) (h12 : (f .GPR)[12]! = s)
    (h7 : (f .GPR)[7]! = p) (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nc)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 (24 * nc))
    (h14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 op)
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 nm) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hal : sp.toNat % 16 = 8) (hsl : 1920 ≤ sp.toNat)
    (hne : ns.length = e.nics) (hlt : ns.length < nc) (hnc : nc < 2 ^ 17) (hn : ns.length < 65535)
    (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ codeAt 0x401c20#64 epCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1912) 234 -∗
      rtWorld -∗ ptsN (sp - 40) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[14]! -∗
      ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ bytesQ sp dq' pm' (qword ra) -∗
      ptsN (s + 24696#64) (.own 1) rwPerm 8 p -∗
      ptsN (s + 24704#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) -∗
      ptsN (s + 24708#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) -∗
      gbuf p (24 * ns.length) (icsBytes ns) -∗
      □ ([∗list] n ∈ ns, propName n) -∗ □ propName nm -∗
      xepK (E := E) (Φ := Φ) sp ra dq' pm' Gr fa c s e op -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs HW S5 S4 S3 S2 S1 Hfs HE Hra H0 H8 H12 Bg #Hns #Hnm K
  ihave #HR := cCtx_rt $$ HC
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 48) 233 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H18⟩ := (slots_split (b := sp - 192) 215 18 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 48) w0, ptsN_eq_bytes 4 (s + 24708#64)]
  obtain ⟨v, hv⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 nc := ⟨_, rfl⟩
  have hx : gpr32 f 3 = v := by simp only [gpr32, hG, h3, hv]
  xstep Hc with H12 writes (bytesOf 4 v)
  all_goals try (rw [h12])
  all_goals try (rw [hx])
  all_goals try pside
  subst hv
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401cdb#64 := ⟨_, rfl⟩
  have hs48 : G0[4]! - 8 = sp - 48 := by rw [h4]; bv_omega
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
  have h7c : (f .GPR)[7]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 (24 * nc) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hl : (icsBytes ns).length = 24 * ns.length := xep_icsBytes_length ns
  have M := xrealloc_gbuf (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := 24 * ns.length) (n := 24 * nc) (bs := icsBytes ns) hcfg hrip rfl h6c
    (by omega) (by omega) (by omega)
  rw [h4c, h7c, show sp - 48 - 144 = sp - 192 by bv_omega] at M
  iapply M $$ HR HΦ H18 HW Bg S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨H18, HW, Bg⟩ H0'
  subst hra1
  ihave H0' := xoe_slot $$ H0'
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  have h12' : (f2 .GPR)[12]! = s := by rw [hk2' 12 (by decide), h12]
  clear hk2 hk1 h6c h7c h4c hs48 hcfg hrip h42 M
  generalize hp' : (f2 .GPR)[0]! = p' at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 4 (s + 24704#64), ptsN_eq_bytes 8 (s + 24696#64)]
  xstep Hc with H8 (v := BitVec.ofNat 32 ns.length)
  all_goals try (rw [h12'])
  all_goals try pside
  obtain ⟨v, hv⟩ : ∃ v : BitVec 64, v = p' := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 v)
  all_goals try (rw [h12'])
  all_goals try (simp only [hp', hv])
  all_goals try mside
  subst hv
  xstep Hc
  xstep Hc
  ihave H8 := ptsN_of_bytes $$ H8
  ihave H12 := ptsN_of_bytes $$ H12
  ihave H0 := ptsN_of_bytes $$ H0
  ihave Hs := slots_cat 215 18 (by bv_omega) $$ Hs H18
  ihave Hs := slots_cat 233 1 (by bv_omega) $$ Hs H0'
  iapply xep_store (Gr := Gr) (p := v) (cap := nc) (nm := nm) hpr' hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4'])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; rw [hk2' 5 (by decide), h5])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h12'])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self, hp'])
    (by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; rw [hk2' 14 (by decide), h14])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; rw [hk2' 13 (by decide), h13])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; rw [hk2' 15 (by decide), h15])
    hal hsl hne hlt hnc hn hop hpo
    $$ Hc HC HΦ HV Hs HW S5 S4 S3 S2 S1 Hfs HE Hra H0 H8 H12 Bg Hns Hnm K

theorem xep_je {x k : Nat} (hx : x < 2 ^ 31) (hk : k < 2 ^ 31) :
    BitVec.ofBool (BitVec.ofNat 32 x - BitVec.ofNat 32 k == 0) = 1#1 ↔ x = k := by
  have h1 : (BitVec.ofNat 32 x).toNat = x := by simp; omega
  have h2 : (BitVec.ofNat 32 k).toNat = k := by simp; omega
  generalize BitVec.ofNat 32 x = a at h1 ⊢
  generalize BitVec.ofNat 32 k = b at h2 ⊢
  subst h1 h2
  rw [show (a.toNat = b.toNat) ↔ a = b from ⟨BitVec.eq_of_toNat_eq, congrArg _⟩]
  bv_decide

set_option maxHeartbeats 8000000 in
spec_holds emit_prop_spec := by
  replace hrip : f .RIP = 0x401c20#64 := hrip
  have hTC : cCtx pm fa fn ⊢ codeAt 0x401c20#64 epCode := cCtx_rt.trans (rtCtx_text.trans ep_code)
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, Gr[7]! = c := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  rw [hc]
  iintro #HC #HΦ #Hnm Hic HV Hs HW Hfs HE Hra K
  ihave #Hc := hTC $$ HC
  unfold icTab
  icases Hic with ⟨%p, %cap, %ns, %hns, H0, H8, H12, Bg, #Hns⟩
  ihave ⟨Hs, Hs5⟩ := (slots_split (b := sp - 40) 234 5 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S5⟩, Hs4⟩ := slots_succ.1 $$ Hs5
  ihave Hs4 := slots_mv (b := sp - 32) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w1, S4⟩, Hs3⟩ := slots_succ.1 $$ Hs4
  ihave Hs3 := slots_mv (b := sp - 24) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w2, S3⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 16) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w3, S2⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w4, S1⟩, -⟩ := slots_succ.1 $$ Hs3
  rw [ptsN_eq_bytes 8 (sp - 40) w0, ptsN_eq_bytes 8 (sp - 32) w1, ptsN_eq_bytes 8 (sp - 24) w2,
    ptsN_eq_bytes 8 (sp - 16) w3, ptsN_eq_bytes 8 (sp - 8) w4]
  xstep Hc with S1 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc with S2 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc with S3 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try mside
  xstep Hc with S4 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc with S5 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega])
  all_goals try mside
  have g4 : (f .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have g7 : (f .GPR)[7]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hc]
  have gr : ∀ i ∈ [2, 6, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 8 (c + 128#64) s, ptsN_eq_bytes 4 (s + 24704#64)]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [g7])
  all_goals try mside
  xstep Hc with H8 (v := BitVec.ofNat 32 ns.length)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
  all_goals try pside
  have hx3 : gpr32 f 3 = BitVec.ofNat 32 ns.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  simp only [hx3] at hzf hsf hof
  xstep Hc
  obtain ⟨hne, hlc, hn16, hcap⟩ := hns
  have hje := xep_je (x := ns.length) (k := 65535) (by omega) (by omega)
  by_cases hff : ns.length = 65535
  · rw [if_pos (hje.2 hff)] at hrip
    ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 48) 233 1 (by bv_omega)).1 $$ Hs
    ihave ⟨Hs9, Hs⟩ := (slots_split (b := sp - 1840) 9 224 (by bv_omega)).1 $$ Hs
    ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs2
    rw [ptsN_eq_bytes 8 (sp - 48) w0]
    xstep Hc
    xstep Hc
    have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]; bv_omega
    have e1 := hgpr
    generalize hG2 : f .GPR = G2 at *
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401d13#64 := ⟨_, rfl⟩
    xstep Hc with S0 writes (bytesOf 8 ra1)
    all_goals try (rw [hs48])
    all_goals try (subst hra1; mside)
    have h4c : (f .GPR)[4]! = sp - 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
    have h7c : (f .GPR)[7]! = 0x418658#64 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
      (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) (by rw [h7c]; exact xep_msg) (by decide) (by decide)
    rw [h4c, show sp - 48 - 1792 = sp - 1840 by bv_omega] at M
    iapply M $$ HC HV Hs HW HΦ
  rw [if_neg (fun h => hff (hje.1 h))] at hrip
  xstep Hc
  have hx6 : gpr32 f 6 = BitVec.ofNat 32 op := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, gr 6 (by decide), h6]
  xstep Hc
  rw [hx6] at hgpr
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 nm := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, gr 2 (by decide), h2]
  xstep Hc
  rw [hx2] at hgpr
  rw [ptsN_eq_bytes 8 (s + 24696#64), ptsN_eq_bytes 4 (s + 24708#64)]
  xstep Hc with H0 (v := p)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try mside
  have hx3b : gpr32 f 3 = BitVec.ofNat 32 ns.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with H12 (v := BitVec.ofNat 32 cap)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  simp only [hx3b] at hzf
  xstep Hc
  have hje2 := xep_je (x := ns.length) (k := cap) (by omega) (by omega)
  have g5 : (f .GPR)[5]! = c := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, g7]
  rw [← ptsN_eq_bytes 8 (c + 128#64) s]
  ihave H0 := ptsN_of_bytes $$ H0
  ihave H8 := ptsN_of_bytes $$ H8
  ihave H12 := ptsN_of_bytes $$ H12
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S4 := ptsN_of_bytes $$ S4
  ihave S5 := ptsN_of_bytes $$ S5
  by_cases hcn : ns.length = cap
  · rw [if_pos (hje2.2 hcn)] at hrip
    subst hcn
    have hx3c : gpr32 f 3 = BitVec.ofNat 32 ns.length := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    simp only [hx3c] at hzf
    xstep Hc
    by_cases hz : ns.length = 0
    · rw [hz] at hrip
      rw [if_neg (by decide)] at hrip
      xstep Hc
      xstep Hc
      iapply xep_grow (Gr := Gr) (p := p) (nc := 8) (nm := nm) hpr' hcfg hrip
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, g7])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by
          simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
          apply BitVec.eq_of_toNat_eq; simp)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by
          simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
          apply BitVec.eq_of_toNat_eq; simp)
        (by
          simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
          apply BitVec.eq_of_toNat_eq; simp)
        (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, gr 15 (by decide)])
        hal hsl hne (by omega) (by decide) (by omega) hop hpo
        $$ Hc HC HΦ HV Hs HW S5 S4 S3 S2 S1 Hfs HE Hra H0 H8 H12 Bg Hns Hnm [K]
      · unfold xepK icTab; iexact K
    have hnz : (BitVec.ofNat 32 ns.length == 0) = false := by
      have : BitVec.ofNat 32 ns.length ≠ 0#32 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      simpa using this
    rw [if_pos (by rw [hnz]; decide)] at hrip
    have hx3d : gpr32 f 3 = BitVec.ofNat 32 ns.length := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx3d] at hgpr
    have hx3e : gpr32 f 3 = BitVec.ofNat 32 (2 * ns.length) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp; omega
    xstep Hc
    rw [hx3e, cs_sext_ofNat (by omega)] at hgpr
    xstep Hc
    xstep Hc
    xstep Hc
    iapply xep_grow (Gr := Gr) (p := p) (nc := 2 * ns.length) (nm := nm) hpr' hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, g7])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega)
      (by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega)
      (by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp)
      (by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, gr 15 (by decide)])
      hal hsl hne (by omega) (by omega) (by omega) hop hpo
      $$ Hc HC HΦ HV Hs HW S5 S4 S3 S2 S1 Hfs HE Hra H0 H8 H12 Bg Hns Hnm [K]
    · unfold xepK icTab; iexact K
  rw [if_neg (fun h => hcn (hje2.1 h))] at hrip
  iapply xep_store (Gr := Gr) (p := p) (cap := cap) (nm := nm) hpr' hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4])
    g5
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self])
    (by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp)
    (by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp)
    (by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp)
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, gr 15 (by decide)])
    hal hsl hne (by omega) hcap (by omega) hop hpo
    $$ Hc HC HΦ HV Hs HW S5 S4 S3 S2 S1 Hfs HE Hra H0 H8 H12 Bg Hns Hnm [K]
  · unfold xepK icTab; iexact K

end main

end SafeJIT.X86.Sep
