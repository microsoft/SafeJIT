/-
`emit_const(c, val)` (`0x401f20`, `add_const` inlined) in the separation logic: the constant table
of a `FnState`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.CompConst
import SafeJIT.X86.Sep.Intf.CompOps
import SafeJIT.X86.Sep.CompOpEffect

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `emit_const`, `0x401f20`–`0x402008`. -/
def ecCode : List Byte :=
  [0x41, 0x55, 0x41, 0x54, 0x49, 0x89, 0xfc, 0x55, 0x53, 0x48, 0x89, 0xf3, 0x48, 0x83, 0xec, 0x08,
   0x4c, 0x8b, 0xaf, 0x80, 0x00, 0x00, 0x00, 0x41, 0x8b, 0x6d, 0x48, 0x49, 0x8b, 0x7d, 0x40, 0x85,
   0xed, 0x0f, 0x8e, 0x98, 0x00, 0x00, 0x00, 0x48, 0x63, 0xc5, 0x31, 0xd2, 0xeb, 0x0b, 0x66, 0x90,
   0x48, 0x83, 0xc2, 0x01, 0x48, 0x39, 0xd0, 0x74, 0x47, 0x48, 0x3b, 0x1c, 0xd7, 0x75, 0xf1, 0x89,
   0xd5, 0x4c, 0x89, 0xe7, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0xe8, 0x0e, 0xfb,
   0xff, 0xff, 0x49, 0x8b, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0x40, 0x0f, 0xb6, 0xf5, 0xe8, 0x3d,
   0xfa, 0xff, 0xff, 0x49, 0x8b, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0x89, 0xe8, 0x48, 0x83, 0xc4,
   0x08, 0x5b, 0x0f, 0xb6, 0xf4, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xe9, 0x21, 0xfa, 0xff, 0xff, 0x90,
   0x81, 0xfd, 0xff, 0xff, 0x00, 0x00, 0x74, 0x54, 0x41, 0x8b, 0x55, 0x4c, 0x39, 0xd5, 0x74, 0x0d,
   0x48, 0x89, 0x1c, 0xc7, 0x8d, 0x45, 0x01, 0x41, 0x89, 0x45, 0x48, 0xeb, 0xa4, 0x01, 0xd2, 0x48,
   0x63, 0xf2, 0x48, 0xc1, 0xe6, 0x03, 0x41, 0x89, 0x55, 0x4c, 0xe8, 0xe1, 0x41, 0x00, 0x00, 0x49,
   0x89, 0x45, 0x40, 0x48, 0x89, 0xc7, 0x49, 0x63, 0x45, 0x48, 0x48, 0x89, 0xc5, 0xeb, 0xd1, 0x41,
   0x8b, 0x55, 0x4c, 0x39, 0xea, 0x75, 0x10, 0x85, 0xd2, 0x75, 0xd2, 0xbe, 0x80, 0x00, 0x00, 0x00,
   0xba, 0x10, 0x00, 0x00, 0x00, 0xeb, 0xcf, 0x48, 0x63, 0xc5, 0xeb, 0xb4, 0xbf, 0x86, 0x80, 0x41,
   0x00, 0x31, 0xc0, 0xe8, 0x48, 0xf3, 0xff, 0xff]

variable [G : EngineGS]

theorem ec_code : textCode ⊢ codeAt 0x401f20#64 ecCode := textCode_code (by decide +kernel)

theorem xec_msg : RoHas 0x418086#64 (cMsg "too many constants" ++ [0]) := by decide +kernel

omit G in
theorem xbytesOf8_inj {a b : BitVec 64} (h : bytesOf 8 a = bytesOf 8 b) : a = b := by
  simp only [bytesOf, List.cons.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  bv_decide

omit G in
theorem xidxOf_at {l : List (BitVec 64)} {a : BitVec 64} {i : Nat} (hi : i < l.length) (h : a ∉ l.take i)
    (he : l[i] = a) : l.idxOf a = i := by
  have e := List.take_append_drop i l
  rw [List.drop_eq_getElem_cons hi, he] at e
  rw [← e, List.idxOf_append, if_neg h]
  simp [List.idxOf_cons_self]; omega

omit G in
theorem xnotin_take_succ {l : List (BitVec 64)} {a : BitVec 64} {i : Nat} (hi : i < l.length)
    (h : a ∉ l.take i) (he : l[i] ≠ a) : a ∉ l.take (i + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; intro hm
  rcases List.mem_append.1 hm with hm | hm
  · exact h hm
  · simp at hm; exact he hm.symm

section main
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_gbuf.Stmt]
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

omit J in
theorem xemAt_nc {s : Addr} {e : Em} (k : Nat) : emAt s e ⊣⊢ emAt s { e with nconsts := k } := .rfl

omit J in
/-- Word `i` of a growable buffer of words. -/
theorem xgbuf_getW {p : Addr} {cap : Nat} {cs : List (BitVec 64)} (i : Nat) (h : i < cs.length)
    (hc : 8 * cs.length ≤ cap) :
    gbuf p cap (wordsBytes cs) ⊢ ⌜(p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i ∧ p.toNat % 16 = 0⌝ ∗
      ptsN (p + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 cs[i] ∗
      (ptsN (p + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 cs[i] -∗ gbuf p cap (wordsBytes cs)) := by
  have hl : (wordsBytes cs).length = 8 * cs.length := wordsBytes_length cs
  iintro H
  ihave ⟨%w, %⟨h1, h16, hw⟩, Hw, K⟩ := gbuf_set (8 * i) 8 (by omega) (by omega) (by omega) $$ H
  have hA : (wordsBytes (cs.take i)).length = 8 * i := by rw [wordsBytes_length]; simp; omega
  have hwi : w = cs[i] := by
    apply xbytesOf8_inj
    rw [hw, wordsBytes_split cs i h, List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by rw [hA]; exact Nat.le_refl _), List.nil_append, List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)]
  subst hwi
  isplitr; · ipureintro; exact ⟨h1, h16⟩
  iframe Hw
  iintro Hw
  ihave Hg := K $$ %_ Hw
  have e : ∀ (l : List Byte) k, l.take k ++ (l.drop k).take 8 ++ l.drop (k + 8) = l := by
    intro l k
    rw [List.append_assoc, show l.drop (k + 8) = (l.drop k).drop 8 by rw [List.drop_drop]; try omega,
      List.take_append_drop, List.take_append_drop]
  rw [hw, e]
  iexact Hg

/-- The continuation of `emit_const(c, val)` on the constant table `cs` and the emitter `e`. -/
abbrev xecK (sp ra : Addr) (dq' : DFrac) (pm' : Perm) (Gr : Vector (BitVec 64) 16) (fa c s : Addr) (e : Em)
    (cs : List (BitVec 64)) (val : BitVec 64) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun _ => iprop(⌜e.sp + 1 ≤ 30000⌝ ∗ slots (sp - 1904) 238 ∗ rtWorld ∗
    cpVarsF fa ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ csAt0 s (addC cs val) ∗
    emAt s ({ e with nconsts := (addC cs val).length }.emitIns Op.CONST 0 1 (Em.u16b (cs.idxOf val)))))

set_option maxHeartbeats 8000000 in
/-- The tail of `emit_const` (`0x401f61`, `ebp = idx`): `CONST idx`, restore and tail-call
`emit_byte`. -/
theorem xec_tail {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp c s : Addr} {e : Em} {idx : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401f61#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h12 : (f .GPR)[12]! = c)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 idx) (hidx : idx < 65536)
    (hr : ∀ i ∈ [14, 15], (f .GPR)[i]! = Gr[i]!)
    (hal : sp.toNat % 16 = 8) (hsl : 1912 ≤ sp.toNat) :
    ⊢ codeAt 0x401f20#64 ecCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1904) 234 -∗
      rtWorld -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(⌜e.sp + 1 ≤ 30000⌝ ∗ slots (sp - 1904) 238 ∗ rtWorld ∗
        cpVarsF fa ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s (e.emitIns Op.CONST 0 1 (Em.u16b idx)))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra K
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 48) 232 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, HP⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401f72#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
  have h7c : (f .GPR)[7]! = c := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h12]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := emit_op_effect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e) (op := 0) (pops := 0) (pushes := 1) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h6c h2c h1c (by decide) (by omega) (by omega)
  rw [h4c, h7c, show sp - 48 - 1856 = sp - 1904 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW Hfs HE S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hle, Hs, HW, HV, Hfs, HE⟩ H0
  subst hra1
  ihave H0 := xoe_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c h1c hs48 e1 hcfg hrip h42 M
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (c + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [hk2' 12 (by decide), h12])
  all_goals try mside
  xstep Hc
  have e3 := hgpr
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x401f83#64 := ⟨_, rfl⟩
  have hs3 : G3[4]! - 8 = sp - 48 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']; bv_omega
  ihave ⟨Hs4, Hs⟩ := (slots_split (b := sp - 1872) 4 228 (by bv_omega)).1 $$ Hs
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
  have h6c : (f2 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 idx := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hk2' 5 (by decide)]
    apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h5; simp at this ⊢; omega
  have M := emit_byte_em (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (e := e.emitOpEffect 0 0 1) hcfg hrip rfl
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
  all_goals try (rw [hk3' 12 (by decide), h12])
  all_goals try mside
  have e5 := hgpr
  have hx5 : gpr32 f3 5 = BitVec.ofNat 32 idx := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk3' 5 (by decide), h5]
  xstep Hc
  rw [hx5] at hgpr
  have e6 := hgpr
  ihave HP := slots_mv (b := sp - 40) (by bv_omega) $$ HP
  rw [ptsN_eq_bytes 8 (sp - 32), ptsN_eq_bytes 8 (sp - 24), ptsN_eq_bytes 8 (sp - 16), ptsN_eq_bytes 8 (sp - 8)]
  xstep Hc
  have h4a : (f3 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4'']
    bv_omega
  have e7 := hgpr
  clear hgpr
  generalize hG5 : f3 .GPR = G5 at *
  xstep Hc with S4 (v := Gr[3]!)
  all_goals try (rw [h4a])
  all_goals try mside
  have e8 := hgpr
  xstep Hc
  have e9 := hgpr
  xstep Hc with S3 (v := Gr[5]!)
  all_goals try (rw [h4a, show sp - 32 + 8 = sp - 24 by bv_omega])
  all_goals try mside
  xstep Hc with S2 (v := Gr[12]!)
  all_goals try (rw [h4a, show sp - 32 + 8 + 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc with S1 (v := Gr[13]!)
  all_goals try (rw [h4a, show sp - 32 + 8 + 8 + 8 = sp - 8 by bv_omega])
  all_goals try mside
  xstep Hc
  have h4f : (f3 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4a]
    bv_omega
  have h7f : (f3 .GPR)[7]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e7]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6f : (f3 .GPR)[6]!.setWidth 8 = BitVec.ofNat 8 (idx / 256) := by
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
    (fa := fa) (fn := fn) (e := (e.emitOpEffect 0 0 1).emitByte (BitVec.ofNat 8 idx)) hcfg hrip hpr'
    (by rw [h4f]; exact hal) (by rw [h4f]; omega)
  rw [h4f, h7f, h6f] at M
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S2 := slots_of_ptsN $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave S4 := ptsN_of_bytes $$ S4
  ihave S4 := slots_of_ptsN $$ S4
  ihave Hs := slots_cat 4 228 (by bv_omega) $$ Hs4 Hs
  ihave Hs := slots_cat 232 1 (by bv_omega) $$ Hs H0
  ihave Hs := slots_cat 233 1 (by bv_omega) $$ Hs HP
  ihave Hs := slots_cat 234 1 (by bv_omega) $$ Hs S4
  ihave Hs := slots_cat 235 1 (by bv_omega) $$ Hs S3
  ihave Hs := slots_cat 236 1 (by bv_omega) $$ Hs S2
  ihave Hs := slots_cat 237 1 (by bv_omega) $$ Hs S1
  ihave ⟨H10, Hs⟩ := (slots_split (b := sp - 1824) 10 228 (by bv_omega)).1 $$ Hs
  iapply M $$ HC HΦ HV Hs HW HE Hra
  iintro %f4 %hret ⟨Hs, HW, HV, HE⟩ Hra
  iapply K $$ %f4 %(hret.mono hkf) [Hs H10 HW HV Hfs HE] Hra
  simp only []
  isplitr
  · ipureintro; omega
  ihave Hs := slots_cat 10 228 (by bv_omega) $$ H10 Hs
  iframe
  rw [show e.emitIns Op.CONST 0 1 (Em.u16b idx) =
    ((e.emitOpEffect 0 0 1).emitByte (BitVec.ofNat 8 idx)).emitByte (BitVec.ofNat 8 (idx / 256)) from rfl]
  iexact HE

set_option maxHeartbeats 8000000 in
/-- `0x401fb0` (`rdi = p`, `rax = ebp = n`): append `val` to the table (which has room), then
`xec_tail` with `n`. -/
theorem xec_store {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp c s p : Addr} {e : Em} {cs : List (BitVec 64)} {val : BitVec 64} {cap : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401fb0#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h12 : (f .GPR)[12]! = c) (h3 : (f .GPR)[3]! = val)
    (h13 : (f .GPR)[13]! = s) (h7 : (f .GPR)[7]! = p) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 cs.length)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 cs.length)
    (hr : ∀ i ∈ [14, 15], (f .GPR)[i]! = Gr[i]!)
    (hal : sp.toNat % 16 = 8) (hsl : 1912 ≤ sp.toNat)
    (hnin : val ∉ cs) (hlt : cs.length < cap) (hcap : cap < 2 ^ 17) (hn : cs.length < 65535) :
    ⊢ codeAt 0x401f20#64 ecCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1904) 234 -∗
      rtWorld -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ bytesQ sp dq' pm' (qword ra) -∗
      ptsN (s + 64#64) (.own 1) rwPerm 8 p -∗ ptsN (s + 72#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
      ptsN (s + 76#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf p (8 * cap) (wordsBytes cs) -∗
      □ ([∗list] c ∈ cs, valOk c) -∗ □ valOk val -∗
      xecK (E := E) (Φ := Φ) sp ra dq' pm' Gr fa c s e cs val -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra H64 H72 H76 Bg #Hvs #Hv K
  have hl : (wordsBytes cs).length = 8 * cs.length := wordsBytes_length cs
  ihave ⟨%w, %⟨ha, hp16⟩, Hw, KB⟩ := gbuf_push 8 (by omega) (by omega) $$ Bg
  have hpa : p + BitVec.ofNat 64 (wordsBytes cs).length = G0[7]! + G0[0]! <<< 3#2 := by
    rw [h7, h0, hl]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [hpa, ptsN_eq_bytes 8 (G0[7]! + _), ptsN_eq_bytes 4 (s + 72#64)]
  xstep Hc with Hw writes (bytesOf 8 val)
  all_goals try (rw [h3])
  all_goals try mside
  xstep Hc
  have hx : gpr32 f 0 = BitVec.ofNat 32 (cs.length + 1) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h5; simp at this ⊢; omega
  obtain ⟨v, hv⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (cs.length + 1) := ⟨_, rfl⟩
  xstep Hc with H72 writes (bytesOf 4 v)
  all_goals try (rw [h13])
  all_goals try (rw [hx, hv])
  all_goals try pside
  subst hv
  xstep Hc
  ihave Hw := ptsN_of_bytes $$ Hw
  ihave Bg := KB $$ Hw
  ihave HE := (xemAt_nc (cs.length + 1)).1 $$ HE
  iapply xec_tail (Gr := Gr) (idx := cs.length) hpr' hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h12])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h5]) (by omega)
    (by
      intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
        exact hr _ (by decide)) hal hsl $$ Hc HC HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra
  iintro %f' %hret ⟨%hle, Hs, HW, HV, Hfs, HE⟩ Hra
  have ea : addC cs val = cs ++ [val] := by simp [addC, hnin]
  iapply K $$ %f' %hret [Hs HW HV Hfs HE H64 H72 H76 Bg] Hra
  simp only []
  isplitr
  · ipureintro; exact hle
  iframe Hs HW HV Hfs
  isplitr [HE]
  · rw [ea]; unfold csAt0
    iexists p, cap
    isplitr; · ipureintro; simp; omega
    iframe H64
    isplitl [H72]
    · ihave H72 := ptsN_of_bytes $$ H72
      simp only [List.length_append, List.length_cons, List.length_nil]
      iexact H72
    iframe H76
    isplitl [Bg]
    · rw [show wordsBytes (cs ++ [val]) = wordsBytes cs ++ bytesOf 8 val by simp [wordsBytes]]
      iexact Bg
    imodintro
    iapply BigSepL.bigSepL_snoc.2
    isplit
    · iexact Hvs
    · iexact Hv
  · rw [ea, List.idxOf_eq_length hnin, show (cs ++ [val]).length = cs.length + 1 by simp]
    iexact HE

set_option maxHeartbeats 8000000 in
/-- `0x401fc6` (`edx = nc`, `rsi = 8 nc`, the table is full): store the new capacity, `xrealloc` the
table, store the new pointer and continue with `xec_store`. -/
theorem xec_grow {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp c s p : Addr} {e : Em} {cs : List (BitVec 64)} {val : BitVec 64} {nc : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401fc6#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h12 : (f .GPR)[12]! = c) (h3 : (f .GPR)[3]! = val)
    (h13 : (f .GPR)[13]! = s) (h7 : (f .GPR)[7]! = p) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 nc)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 (8 * nc))
    (hr : ∀ i ∈ [14, 15], (f .GPR)[i]! = Gr[i]!)
    (hal : sp.toNat % 16 = 8) (hsl : 1912 ≤ sp.toNat)
    (hnin : val ∉ cs) (hlt : cs.length < nc) (hcap : nc < 2 ^ 17) (hn : cs.length < 65535) :
    ⊢ codeAt 0x401f20#64 ecCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1904) 234 -∗
      rtWorld -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ bytesQ sp dq' pm' (qword ra) -∗
      ptsN (s + 64#64) (.own 1) rwPerm 8 p -∗ ptsN (s + 72#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
      ptsN (s + 76#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
      gbuf p (8 * cs.length) (wordsBytes cs) -∗
      □ ([∗list] c ∈ cs, valOk c) -∗ □ valOk val -∗
      xecK (E := E) (Φ := Φ) sp ra dq' pm' Gr fa c s e cs val -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra H64 H72 H76 Bg #Hvs #Hv K
  ihave #HR := cCtx_rt $$ HC
  ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 48) 232 2 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H18⟩ := (slots_split (b := sp - 192) 214 18 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, HP⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 48) w0, ptsN_eq_bytes 4 (s + 76#64)]
  obtain ⟨v, hv⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 nc := ⟨_, rfl⟩
  have hx : gpr32 f 2 = v := by simp only [gpr32, hG, h2, hv]
  xstep Hc with H76 writes (bytesOf 4 v)
  all_goals try (rw [h13])
  all_goals try (rw [hx])
  all_goals try pside
  subst hv
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x401fcf#64 := ⟨_, rfl⟩
  have hs48 : G0[4]! - 8 = sp - 48 := by rw [h4]; bv_omega
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
  have h7c : (f .GPR)[7]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 (8 * nc) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hl : (wordsBytes cs).length = 8 * cs.length := wordsBytes_length cs
  have M := xrealloc_gbuf (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := 8 * cs.length) (n := 8 * nc) (bs := wordsBytes cs) hcfg hrip rfl h6c
    (by omega) (by omega) (by omega)
  rw [h4c, h7c, show sp - 48 - 144 = sp - 192 by bv_omega] at M
  iapply M $$ HR HΦ H18 HW Bg S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨H18, HW, Bg⟩ H0
  subst hra1
  ihave H0 := xoe_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  have h13' : (f2 .GPR)[13]! = s := by rw [hk2' 13 (by decide), h13]
  clear hk2 hk1 h6c h7c h4c hs48 hcfg hrip h42 M
  generalize hp' : (f2 .GPR)[0]! = p' at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 4 (s + 72#64), ptsN_eq_bytes 8 (s + 64#64)]
  obtain ⟨v, hv⟩ : ∃ v : BitVec 64, v = p' := ⟨_, rfl⟩
  xstep Hc with H64 writes (bytesOf 8 v)
  all_goals try (rw [h13'])
  all_goals try (simp only [hp', hv])
  all_goals try mside
  subst hv
  xstep Hc
  xstep Hc with H72 (v := BitVec.ofNat 32 cs.length)
  all_goals try (rw [h13'])
  all_goals try pside
  xstep Hc
  xstep Hc
  rw [cs_sext_ofNat (by omega)] at hgpr
  ihave H72 := ptsN_of_bytes $$ H72
  ihave H76 := ptsN_of_bytes $$ H76
  ihave H64 := ptsN_of_bytes $$ H64
  ihave Hs := slots_cat 214 18 (by bv_omega) $$ Hs H18
  ihave Hs := slots_cat 232 1 (by bv_omega) $$ Hs H0
  ihave HP := slots_mv (b := sp - 40) (by bv_omega) $$ HP
  ihave Hs := slots_cat 233 1 (by bv_omega) $$ Hs HP
  iapply xec_store (Gr := Gr) (p := v) (cap := nc) hpr' hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4'])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; rw [hk2' 12 (by decide), h12])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; rw [hk2' 3 (by decide), h3])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h13'])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hp'])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp)
    (by
      intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
        rw [hk2' _ (by decide)] <;> exact hr _ (by decide)) hal hsl hnin hlt hcap hn
    $$ Hc HC HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra H64 H72 H76 Bg Hvs Hv K

theorem xec_je {x k : Nat} (hx : x < 2 ^ 31) (hk : k < 2 ^ 31) :
    BitVec.ofBool (BitVec.ofNat 32 x - BitVec.ofNat 32 k == 0) = 1#1 ↔ x = k := by
  have h1 : (BitVec.ofNat 32 x).toNat = x := by simp; omega
  have h2 : (BitVec.ofNat 32 k).toNat = k := by simp; omega
  generalize BitVec.ofNat 32 x = a at h1 ⊢
  generalize BitVec.ofNat 32 k = b at h2 ⊢
  subst h1 h2
  rw [show (a.toNat = b.toNat) ↔ a = b from ⟨BitVec.eq_of_toNat_eq, congrArg _⟩]
  bv_decide

set_option maxHeartbeats 8000000 in
/-- `0x401fa0` (`rax = ebp = n > 0`, `val` is not in the table): a syntax error if the table is
full, else grow it if needed and append `val`. -/
theorem xec_nf {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp c s p : Addr} {e : Em} {cs : List (BitVec 64)} {val : BitVec 64} {cap : Nat}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x401fa0#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h12 : (f .GPR)[12]! = c) (h3 : (f .GPR)[3]! = val)
    (h13 : (f .GPR)[13]! = s) (h7 : (f .GPR)[7]! = p) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 cs.length)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 cs.length)
    (hr : ∀ i ∈ [14, 15], (f .GPR)[i]! = Gr[i]!)
    (hal : sp.toNat % 16 = 8) (hsl : 1912 ≤ sp.toNat)
    (hnin : val ∉ cs) (hle : cs.length ≤ cap) (hcap : cap < 2 ^ 17) (hn : cs.length ≤ 65535)
    (hpos : 0 < cs.length) :
    ⊢ codeAt 0x401f20#64 ecCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1904) 234 -∗
      rtWorld -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ bytesQ sp dq' pm' (qword ra) -∗
      ptsN (s + 64#64) (.own 1) rwPerm 8 p -∗ ptsN (s + 72#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
      ptsN (s + 76#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf p (8 * cap) (wordsBytes cs) -∗
      □ ([∗list] c ∈ cs, valOk c) -∗ □ valOk val -∗
      xecK (E := E) (Φ := Φ) sp ra dq' pm' Gr fa c s e cs val -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra H64 H72 H76 Bg #Hvs #Hv K
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 cs.length := by simp only [gpr32, hG, h5]
  xstep Hc
  simp only [hx5] at hzf hsf hof
  xstep Hc
  have hje := xec_je (x := cs.length) (k := 65535) (by omega) (by omega)
  by_cases hff : cs.length = 65535
  · rw [if_pos (hje.2 hff)] at hrip
    ihave ⟨Hs, Hs2⟩ := (slots_split (b := sp - 48) 232 2 (by bv_omega)).1 $$ Hs
    ihave ⟨Hs8, Hs⟩ := (slots_split (b := sp - 1840) 8 224 (by bv_omega)).1 $$ Hs
    ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs2
    rw [ptsN_eq_bytes 8 (sp - 48) w0]
    xstep Hc
    xstep Hc
    have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
    have e1 := hgpr
    generalize hG1 : f .GPR = G1 at *
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x402008#64 := ⟨_, rfl⟩
    xstep Hc with S0 writes (bytesOf 8 ra1)
    all_goals try (rw [hs48])
    all_goals try (subst hra1; mside)
    have h4c : (f .GPR)[4]! = sp - 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
    have h7c : (f .GPR)[7]! = 0x418086#64 := by
      rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
      (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) (by rw [h7c]; exact xec_msg) (by decide) (by decide)
    rw [h4c, show sp - 48 - 1792 = sp - 1840 by bv_omega] at M
    iapply M $$ HC HV Hs HW HΦ
  rw [if_neg (fun h => hff (hje.1 h))] at hrip
  rw [ptsN_eq_bytes 4 (s + 76#64)]
  xstep Hc with H76 (v := BitVec.ofNat 32 cap)
  all_goals try (rw [h13])
  all_goals try pside
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 cap := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hx5b : gpr32 f 5 = BitVec.ofNat 32 cs.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
  xstep Hc
  simp only [hx5b, hx2] at hzf
  xstep Hc
  have hje2 := xec_je (x := cs.length) (k := cap) (by omega) (by omega)
  have hr' : ∀ i ∈ [14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
      exact hr _ (by decide)
  by_cases hcn : cs.length = cap
  · rw [if_pos (hje2.2 hcn)] at hrip
    have hx2' : gpr32 f 2 = BitVec.ofNat 32 cap := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx2'] at hgpr
    have hx2'' : gpr32 f 2 = BitVec.ofNat 32 (2 * cap) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp; omega
    xstep Hc
    rw [hx2''] at hgpr
    xstep Hc
    subst hcn
    iapply xec_grow (Gr := Gr) (p := p) (nc := 2 * cs.length) hpr' hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h13])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7])
      (by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega)
      (by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_self]
        rw [cs_sext_ofNat (by omega)]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
      (by
        intro i hi
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
          exact hr _ (by decide)) hal hsl hnin (by omega) (by omega) (by omega)
      $$ Hc HC HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra H64 H72 [H76] [Bg] Hvs Hv K
    · iapply ptsN_of_bytes $$ H76
    · iexact Bg
  rw [if_neg (fun h => hcn (hje2.1 h))] at hrip
  ihave H76 := ptsN_of_bytes $$ H76
  iapply xec_store (Gr := Gr) (p := p) (cap := cap) hpr' hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h12])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h13])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h0])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h5])
    hr' hal hsl hnin (by omega) hcap (by omega)
    $$ Hc HC HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra H64 H72 H76 Bg Hvs Hv K

theorem xec_je64 {x k : Nat} (hx : x < 2 ^ 63) (hk : k < 2 ^ 63) :
    BitVec.ofBool (BitVec.ofNat 64 x - BitVec.ofNat 64 k == 0) = 1#1 ↔ x = k := by
  have h1 : (BitVec.ofNat 64 x).toNat = x := by simp; omega
  have h2 : (BitVec.ofNat 64 k).toNat = k := by simp; omega
  generalize BitVec.ofNat 64 x = a at h1 ⊢
  generalize BitVec.ofNat 64 k = b at h2 ⊢
  subst h1 h2
  rw [show (a.toNat = b.toNat) ↔ a = b from ⟨BitVec.eq_of_toNat_eq, congrArg _⟩]
  bv_decide

theorem xec_jne (a b : BitVec 64) : BitVec.ofBool (a - b == 0) = 0#1 ↔ a ≠ b := by
  bv_decide

set_option maxHeartbeats 8000000 in
/-- The search of `emit_const` (`0x401f59`) from index `i` (`rdx`), `val` not among the first `i`
constants. -/
theorem xec_loop {Gr : Vector (BitVec 64) 16} {pm : Perm} {fa : Addr} {fn : List Byte}
    {sp c s p : Addr} {e : Em} {cs : List (BitVec 64)} {val : BitVec 64} {cap : Nat}
    (hpr' : pm'.r = true) (hal : sp.toNat % 16 = 8) (hsl : 1912 ≤ sp.toNat)
    (hle : cs.length ≤ cap) (hcap : cap < 2 ^ 17) (hn : cs.length ≤ 65535) (k : Nat) :
    ∀ (i : Nat) (f : Regs), cs.length - i = k → Cfg f → f .RIP = 0x401f59#64 →
    (f .GPR)[4]! = sp - 40 → (f .GPR)[12]! = c → (f .GPR)[3]! = val →
    (f .GPR)[13]! = s → (f .GPR)[7]! = p → (f .GPR)[0]! = BitVec.ofNat 64 cs.length →
    (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 cs.length → (f .GPR)[2]! = BitVec.ofNat 64 i →
    (∀ i ∈ [14, 15], (f .GPR)[i]! = Gr[i]!) → val ∉ cs.take i → i < cs.length →
    ⊢ codeAt 0x401f20#64 ecCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (sp - 1904) 234 -∗
      rtWorld -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗
      ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ bytesQ sp dq' pm' (qword ra) -∗
      ptsN (s + 64#64) (.own 1) rwPerm 8 p -∗ ptsN (s + 72#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
      ptsN (s + 76#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf p (8 * cap) (wordsBytes cs) -∗
      □ ([∗list] c ∈ cs, valOk c) -∗ □ valOk val -∗
      xecK (E := E) (Φ := Φ) sp ra dq' pm' Gr fa c s e cs val -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  induction k with
  | zero => intro i f hk; intros; omega
  | succ k ih =>
  intro i f hk hcfg hrip h4 h12 h3 h13 h7 h0 h5 h2 hr hin hi
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HC #HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra H64 H72 H76 Bg #Hvs #Hv K
  ihave ⟨%⟨ha, hp16⟩, Hw, KB⟩ := xgbuf_getW i hi (by omega) $$ Bg
  have hpa : p + BitVec.ofNat 64 (8 * i) = G0[7]! + G0[2]! <<< 3#2 := by
    rw [h7, h2]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [hpa, ptsN_eq_bytes 8 (G0[7]! + _)]
  xstep Hc with Hw (v := cs[i])
  all_goals try mside
  rw [h3] at hzf
  xstep Hc
  ihave Bg := KB $$ Hw
  have hrr : ∀ i ∈ [14, 15], G0[i]! = Gr[i]! := hr
  by_cases heq : val = cs[i]
  · rw [if_neg (by rw [xec_jne]; exact fun h => h heq)] at hrip
    have hx2 : gpr32 f 2 = BitVec.ofNat 32 i := by
      simp only [gpr32, hgpr, h2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx2] at hgpr
    ihave HE := (xemAt_nc cs.length).1 $$ HE
    iapply xec_tail (Gr := Gr) (idx := i) hpr' hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self]; apply BitVec.eq_of_toNat_eq; simp)
      (by omega)
      (by
        intro i hi
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
          exact hr _ (by decide)) hal hsl $$ Hc HC HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra
    iintro %f' %hret ⟨%hle', Hs, HW, HV, Hfs, HE⟩ Hra
    have hm : val ∈ cs := by rw [heq]; exact List.getElem_mem hi
    have ea : addC cs val = cs := by simp [addC, hm]
    iapply K $$ %f' %hret [Hs HW HV Hfs HE H64 H72 H76 Bg] Hra
    simp only []
    isplitr
    · ipureintro; exact hle'
    iframe Hs HW HV Hfs
    isplitr [HE]
    · rw [ea]; unfold csAt0
      iexists p, cap
      isplitr; · ipureintro; omega
      iframe
      imodintro; iexact Hvs
    · rw [ea, xidxOf_at hi hin heq.symm]
      iexact HE
  rw [if_pos (by rw [xec_jne]; exact heq)] at hrip
  have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  rw [h0, h2, hi1] at hzf
  rw [h2, hi1] at hgpr
  xstep Hc
  have hin' := xnotin_take_succ hi hin (fun h => heq h.symm)
  have hje := xec_je64 (x := cs.length) (k := i + 1) (by omega) (by omega)
  by_cases hlast : i + 1 = cs.length
  · rw [if_pos (hje.2 hlast.symm)] at hrip
    rw [hlast, List.take_length] at hin'
    iapply xec_nf (Gr := Gr) (p := p) (cap := cap) hpr' hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h13])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h0])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h5])
      (by
        intro i hi
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
          exact hr _ (by decide)) hal hsl hin' hle hcap hn (by omega)
      $$ Hc HC HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra H64 H72 H76 Bg Hvs Hv K
  rw [if_neg (fun h => hlast (hje.1 h).symm)] at hrip
  iapply ih (i + 1) f (by omega) hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h13])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h0])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h5])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self])
      (by
        intro i hi
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
          exact hr _ (by decide)) hin' (by omega)
      $$ Hc HC HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra H64 H72 H76 Bg Hvs Hv K

theorem xec_K {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {fa c s : Addr} {e : Em} {cs : List (BitVec 64)}
    {val : BitVec 64} :
    ⊢ retK E Φ sp ra dq' pm' Gr (fun _ => iprop(⌜e.sp + 1 ≤ 30000⌝ ∗ slots (sp - 1904) 238 ∗ rtWorld ∗
        cpVarsF fa ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ csAt s (addC cs val) e.nics ∗
        emAt s ({ e with nconsts := (addC cs val).length }.emitIns Op.CONST 0 1 (Em.u16b (cs.idxOf val))))) -∗
      icTab s e.nics -∗ xecK (E := E) (Φ := Φ) sp ra dq' pm' Gr fa c s e cs val := by
  iintro K I %f' %hret ⟨%hle, Hs, HW, HV, Hfs, Hcs, HE⟩ Hra
  iapply K $$ %f' %hret [Hs HW HV Hfs Hcs HE I] Hra
  simp only []
  isplitr
  · ipureintro; exact hle
  unfold csAt
  iframe

set_option maxHeartbeats 8000000 in
spec_holds emit_const_spec := by
  replace hrip : f .RIP = 0x401f20#64 := hrip
  have hTC : cCtx pm fa fn ⊢ codeAt 0x401f20#64 ecCode := cCtx_rt.trans (rtCtx_text.trans ec_code)
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, Gr[7]! = c := ⟨_, rfl⟩
  obtain ⟨val, hv⟩ : ∃ v, Gr[6]! = v := ⟨_, rfl⟩
  rw [hsp] at hal hsl ⊢
  rw [hc, hv]
  iintro #HC #HΦ #Hv Hcs HV Hs HW Hfs HE Hra K
  ihave #Hc := hTC $$ HC
  ihave K := xec_K $$ K
  unfold csAt
  icases Hcs with ⟨Hcs, I⟩
  ihave K := K $$ I
  unfold csAt0
  icases Hcs with ⟨%p, %cap, %hcs, H64, H72, H76, Bg, #Hvs⟩
  ihave ⟨Hs, Hs4⟩ := (slots_split (b := sp - 32) 234 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S4⟩, Hs3⟩ := slots_succ.1 $$ Hs4
  ihave Hs3 := slots_mv (b := sp - 24) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w1, S3⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 16) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w2, S2⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave Hs3 := slots_mv (b := sp - 8) (by bv_omega) $$ Hs3
  ihave ⟨⟨%w3, S1⟩, -⟩ := slots_succ.1 $$ Hs3
  rw [ptsN_eq_bytes 8 (sp - 32) w0, ptsN_eq_bytes 8 (sp - 24) w1, ptsN_eq_bytes 8 (sp - 16) w2,
    ptsN_eq_bytes 8 (sp - 8) w3]
  xstep Hc with S1 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc with S2 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc with S3 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try mside
  xstep Hc with S4 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have g4 : (f .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have g12 : (f .GPR)[12]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hc]
  have g3 : (f .GPR)[3]! = val := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hv]
  have g7 : (f .GPR)[7]! = c := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hc]
  have gr : ∀ i ∈ [14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 8 (c + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [g7])
  all_goals try mside
  rw [ptsN_eq_bytes 4 (s + 72#64), ptsN_eq_bytes 8 (s + 64#64)]
  xstep Hc with H72 (v := BitVec.ofNat 32 cs.length)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
  all_goals try pside
  xstep Hc with H64 (v := p)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try mside
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 cs.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  simp only [hx5] at hzf hsf hof
  xstep Hc
  have hmsb : (BitVec.ofNat 32 cs.length).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  rw [hmsb] at hrip
  have gr' : ∀ i ∈ [14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
      exact gr _ (by decide)
  ihave Hfs := ptsN_of_bytes $$ Hfs
  ihave H72 := ptsN_of_bytes $$ H72
  ihave H64 := ptsN_of_bytes $$ H64
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S4 := ptsN_of_bytes $$ S4
  by_cases hpos : 0 < cs.length
  · have hz : (BitVec.ofNat 32 cs.length == 0) = false := by
      have : BitVec.ofNat 32 cs.length ≠ 0#32 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      simpa using this
    rw [if_neg (by rw [hz]; decide)] at hrip
    have hx5' : gpr32 f 5 = BitVec.ofNat 32 cs.length := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx5', cs_sext_ofNat (by omega)] at hgpr
    xstep Hc
    xstep Hc
    iapply xec_loop (Gr := Gr) (p := p) (cap := cap) (c := c) (s := s) (e := e) (val := val) (ra := ra)
      (dq' := dq') hpr' hal hsl (by omega) hcs.2.1 hcs.2.2 _ 0 f rfl hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp)
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self])
      (by
        intro i hi
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
          exact gr _ (by decide))
      (by simp) hpos
      $$ Hc HC HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra H64 H72 H76 Bg Hvs Hv K
  have hcs0 : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hcs0
  rw [if_pos (Or.inl (by decide))] at hrip
  rw [ptsN_eq_bytes 4 (s + 76#64)]
  xstep Hc with H76 (v := BitVec.ofNat 32 cap)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 cap := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hx5b : gpr32 f 5 = BitVec.ofNat 32 0 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  simp only [hx5b, hx2] at hzf
  xstep Hc
  by_cases hc0 : cap = 0
  · subst hc0
    rw [if_neg (by decide)] at hrip
    have hx2c : gpr32 f 2 = BitVec.ofNat 32 0 := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    simp only [hx2c] at hzf
    xstep Hc
    rw [if_neg (by decide)] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    iapply xec_grow (Gr := Gr) (p := p) (nc := 16) (cs := []) hpr' hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_self] <;>
          first | rfl | decide | (apply BitVec.eq_of_toNat_eq; simp))
      (by
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
          first | rfl | decide | (apply BitVec.eq_of_toNat_eq; simp))
      (by
        intro i hi
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
          exact gr _ (by decide)) hal hsl (by simp) (by decide) (by decide) (by decide)
      $$ Hc HC HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra H64 H72 [H76] Bg Hvs Hv K
    iapply ptsN_of_bytes $$ H76
  have hcz : BitVec.ofNat 32 cap ≠ 0#32 := by
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  rw [if_pos (by rw [show (BitVec.ofNat 32 cap == 0) = false from by simpa using hcz]; decide)] at hrip
  have hx5c : gpr32 f 5 = BitVec.ofNat 32 0 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx5c, cs_sext_ofNat (by omega)] at hgpr
  xstep Hc
  ihave H76 := ptsN_of_bytes $$ H76
  iapply xec_store (Gr := Gr) (p := p) (cap := cap) (cs := []) hpr' hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g4])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g12])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, g3])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_self] <;>
        first | rfl | decide | (apply BitVec.eq_of_toNat_eq; simp))
    (by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        first | rfl | decide | (apply BitVec.eq_of_toNat_eq; simp))
    (by
      intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl <;> simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;>
        exact gr _ (by decide)) hal hsl (by simp) (by simp; omega) (by omega) (by decide)
    $$ Hc HC HΦ HV Hs HW S4 S3 S2 S1 Hfs HE Hra H64 H72 H76 Bg Hvs Hv K

end main

end SafeJIT.X86.Sep
