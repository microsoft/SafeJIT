/-
`fseek` (`0x40ab30`, `src/libc/stdio.c`) in the x86 separation logic: flush, then
`lseek` through `__syscall` and `__syscall_ret`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.StdioFile

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS Fd)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem fsk_a1 (x : BitVec 64) : x - 8 - 8 - 8 - 8 = x - 32 := by bv_omega
theorem fsk_a2 (x : BitVec 64) : x - 32 - 48 = x - 80 := by bv_omega
theorem fsk_a3 (x : BitVec 64) : x - 24 - 8 - 8 = x - 40 := by bv_omega
theorem fsk_a4 (x : BitVec 64) : x - 40 - 8 = x - 48 := by bv_omega
theorem fsk_a5 (x : BitVec 64) : x - 48 + 8 = x - 40 := by bv_omega
theorem fsk_a6 (x : BitVec 64) : x - 40 + 8 = x - 32 := by bv_omega
theorem fsk_a7 (x : BitVec 64) : x - 32 + 8 = x - 24 := by bv_omega
theorem fsk_a8 (x : BitVec 64) : x - 24 + 8 = x - 16 := by bv_omega
theorem fsk_a9 (x : BitVec 64) : x - 16 + 8 = x - 8 := by bv_omega
theorem fsk_a10 (x : BitVec 64) : x - 8 + 8 = x := by bv_omega
theorem fsk_a11 (x : BitVec 64) : x - 8 - 8 = x - 16 := by bv_omega
theorem fsk_a12 (x : BitVec 64) : x - 8 - 8 - 8 = x - 24 := by bv_omega

variable [G : EngineGS]

theorem fsk_split {sp : Addr} :
    ⊢ slots (sp - 96) 12 -∗ slots (sp - 96) 2 ∗ slots (sp - 80) 6 ∗ slots (sp - 32) 4 := by
  iintro H
  ihave ⟨H1, H2⟩ := (slots_split (a := sp - 96) (b := sp - 80) 2 10 (by bv_omega)).1 $$ H
  ihave ⟨H2, H3⟩ := (slots_split (a := sp - 80) (b := sp - 32) 6 4 (by bv_omega)).1 $$ H2
  iframe H1 H2 H3

theorem fsk_split6 {sp : Addr} :
    ⊢ slots (sp - 80) 6 -∗ slots (sp - 80) 4 ∗ slots (sp - 48) 1 ∗ slots (sp - 40) 1 := by
  iintro H
  ihave ⟨H1, H2⟩ := (slots_split (a := sp - 80) (b := sp - 48) 4 2 (by bv_omega)).1 $$ H
  ihave ⟨H2, H3⟩ := (slots_split (a := sp - 48) (b := sp - 40) 1 1 (by bv_omega)).1 $$ H2
  iframe H1 H2 H3

theorem fsk_join {sp : Addr} :
    ⊢ slots (sp - 96) 2 -∗ slots (sp - 80) 4 -∗ slots (sp - 48) 1 -∗ slots (sp - 40) 1 -∗
      slots (sp - 32) 1 -∗ slots (sp - 24) 1 -∗ slots (sp - 16) 1 -∗ slots (sp - 8) 1 -∗
      slots (sp - 96) 12 := by
  iintro H0 H1 H2 H3 H4 H5 H6 H7
  ihave H := slots_cat (a := sp - 96) 2 4 (by bv_omega) $$ H0 H1
  ihave H := slots_cat (a := sp - 96) 6 1 (by bv_omega) $$ H H2
  ihave H := slots_cat (a := sp - 96) 7 1 (by bv_omega) $$ H H3
  ihave H := slots_cat (a := sp - 96) 8 1 (by bv_omega) $$ H H4
  ihave H := slots_cat (a := sp - 96) 9 1 (by bv_omega) $$ H H5
  ihave H := slots_cat (a := sp - 96) 10 1 (by bv_omega) $$ H H6
  iapply slots_cat (a := sp - 96) 11 1 (by bv_omega) $$ H H7

/-- The bytes of `fseek`, `0x40ab30`–`0x40ab73`. -/
def fskCode : List Byte :=
  [0x41, 0x54, 0x49, 0x89, 0xf4, 0x55, 0x48, 0x89, 0xfd, 0x53, 0x89, 0xd3, 0xe8, 0x8f, 0xf8, 0xff,
   0xff, 0x48, 0x83, 0xec, 0x08, 0x48, 0x63, 0x75, 0x00, 0x48, 0x63, 0xcb, 0x6a, 0x00, 0x4c, 0x89,
   0xe2, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xc0, 0xbf, 0x08, 0x00, 0x00, 0x00, 0xe8, 0x3f, 0x0b, 0x00,
   0x00, 0x48, 0x89, 0xc7, 0xe8, 0x57, 0x0b, 0x00, 0x00, 0x5a, 0x59, 0x48, 0xc1, 0xf8, 0x3f, 0x5b,
   0x5d, 0x41, 0x5c, 0xc3]

theorem fsk_code : textCode ⊢ codeAt 0x40ab30#64 fskCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 16000000 in
spec_holds fseek_spec := by
  replace hrip : f .RIP = 0x40ab30#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht Hs Hos He HF Hr K
  ihave #Hc := fsk_code $$ Ht
  ihave ⟨HA, HM, Hs⟩ := fsk_split $$ Hs
  ihave ⟨⟨%w8, H8⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w9, H9⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w10, H10⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w11, H11⟩, -⟩ := slots_succ.1 $$ Hs
  rw [fsk_a7, fsk_a8, fsk_a9]
  rw [ptsN_eq_bytes 8 _ w8, ptsN_eq_bytes 8 _ w9, ptsN_eq_bytes 8 _ w10, ptsN_eq_bytes 8 _ w11]
  have a8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H11 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [a8]; pside)
  xstep Hc
  have a16 : Gr[4]! - 8 - 8 = sp - 16 := by rw [hsp]; exact fsk_a11 sp
  xstep Hc with H10 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [a16]; pside)
  xstep Hc
  have a24 : Gr[4]! - 8 - 8 - 8 = sp - 24 := by rw [hsp]; exact fsk_a12 sp
  xstep Hc with H9 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [a24]; pside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ab41#64 := ⟨_, rfl⟩
  have a32 : Gr[4]! - 8 - 8 - 8 - 8 = sp - 32 := by rw [hsp]; exact fsk_a1 sp
  xstep Hc with H8 writes (bytesOf 8 ra1)
  all_goals try (rw [a32]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a32]
  have k7 : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k5 : (f .GPR)[5]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k12 : (f .GPR)[12]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k13 : (f .GPR)[13]! = Gr[13]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k14 : (f .GPR)[14]! = Gr[14]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k15 : (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := flush_buf_spec (E := E) (Φ := Φ) (os := os) (fd := fd) (u := u) (af := af) (pos := 0)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (fun h => absurd rfl h)
  rw [k4, k7, fsk_a2] at M
  generalize hGc : f .GPR = Gc at *
  ihave H8 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra1) $$ [H8]
  · rw [← bytesOf_qword]; iexact H8
  iapply M $$ Ht HM Hos HF H8
  iintro %f2 %hx ⟨%os2, %hs2, HM, Hos, ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩⟩ H8
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  rw [hra1] at hrip
  rw [fsk_a7] at c4
  have d5 : (f2 .GPR)[5]! = Gr[7]! := by rw [cs2 5 (by decide), k5]
  have d12 : (f2 .GPR)[12]! = Gr[6]! := by rw [cs2 12 (by decide), k12]
  have d13 : (f2 .GPR)[13]! = Gr[13]! := by rw [cs2 13 (by decide), k13]
  have d14 : (f2 .GPR)[14]! = Gr[14]! := by rw [cs2 14 (by decide), k14]
  have d15 : (f2 .GPR)[15]! = Gr[15]! := by rw [cs2 15 (by decide), k15]
  clear cs2 hgpr k4 k5 k7 k12 k13 k14 k15 a8 a16 a24 a32
  generalize hG2 : f2 .GPR = G2 at *
  have hfd2 : FileFd os2 fd := (sf_same_seeked hs2 hfd).2
  ihave ⟨HM, H6, H7⟩ := fsk_split6 $$ HM
  ihave ⟨⟨%w6, H6⟩, -⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w7, H7⟩, -⟩ := slots_succ.1 $$ H7
  rw [ptsN_eq_bytes 8 _ w6, ptsN_eq_bytes 8 _ w7, ptsN_eq_bytes 4 _ fd]
  xstep Hc
  xstep Hc with Hfd (v := fd)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, d5, BitVec.add_zero]; pside)
  xstep Hc
  have a40 : G2[4]! - 8#64 - 8 = sp - 40 := by rw [c4]; exact fsk_a3 sp
  xstep Hc with H7 writes (bytesOf 8 0#64)
  all_goals try (rw [a40]; pside)
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40ab61#64 := ⟨_, rfl⟩
  have a48 : G2[4]! - 8#64 - 8 - 8 = sp - 48 := by rw [a40]; exact fsk_a4 sp
  xstep Hc with H6 writes (bytesOf 8 ra2)
  all_goals try (rw [a48]; subst hra2; pside)
  have k4 : (f2 .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a48]
  have k7 : (f2 .GPR)[7]! = 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f2 .GPR)[6]! = BitVec.signExtend 64 fd := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k13 : (f2 .GPR)[13]! = Gr[13]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, d13]
  have k14 : (f2 .GPR)[14]! = Gr[14]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, d14]
  have k15 : (f2 .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, d15]
  obtain ⟨fcs, foff, hcs⟩ := hfd2
  have M := sx_lseek (E := E) (Φ := Φ) (os := os2) (cs := fcs) (off := foff) (a6 := 0#64)
    (dq := .own 1) (p := rwPerm) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl rfl k7 (by rw [k6]; exact hcs)
  rw [k4, k6, fsk_a5] at M
  generalize hGc : f2 .GPR = Gc at *
  ihave H6 : bytesQ (sp - 48) (.own 1) rwPerm (qword ra2) $$ [H6]
  · rw [← bytesOf_qword]; iexact H6
  iapply M $$ Ht [H7] Hos H6
  · rw [ptsN_eq_bytes]; iexact H7
  iintro %f3 %hx ⟨%v, %hv, ⟨%os3, %hls, Hos⟩, H7⟩ H6
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  rw [hra2] at hrip
  rw [fsk_a5] at c4
  ihave H7 : bytesQ (sp - 40) (.own 1) rwPerm (bytesOf 8 0#64) $$ [H7]
  · rw [← ptsN_eq_bytes, ← fsk_a5]; iexact H7
  have e13 : (f3 .GPR)[13]! = Gr[13]! := by rw [cs2 13 (by decide), k13]
  have e14 : (f3 .GPR)[14]! = Gr[14]! := by rw [cs2 14 (by decide), k14]
  have e15 : (f3 .GPR)[15]! = Gr[15]! := by rw [cs2 15 (by decide), k15]
  clear cs2 hgpr k4 k6 k7 k13 k14 k15 d13 d14 d15 a40 a48
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40ab69#64 := ⟨_, rfl⟩
  ihave H6 : bytesQ (sp - 48) (.own 1) rwPerm (bytesOf 8 ra2) $$ [H6]
  · rw [bytesOf_qword]; iexact H6
  have a48 : G3[4]! - 8 = sp - 48 := by rw [c4]; exact fsk_a4 sp
  xstep Hc with H6 writes (bytesOf 8 ra3)
  all_goals try (rw [a48]; subst hra3; pside)
  have k4 : (f3 .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a48]
  have k7 : (f3 .GPR)[7]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hv]
  have k13 : (f3 .GPR)[13]! = Gr[13]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e13]
  have k14 : (f3 .GPR)[14]! = Gr[14]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e14]
  have k15 : (f3 .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e15]
  have M := syscall_ret_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl
  rw [k4, k7] at M
  generalize hGc : f3 .GPR = Gc at *
  ihave H6 : bytesQ (sp - 48) (.own 1) rwPerm (qword ra3) $$ [H6]
  · rw [← bytesOf_qword]; iexact H6
  iapply M $$ Ht He H6
  iintro %f4 %hx ⟨%hr, He⟩ H6
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  rw [hra3] at hrip
  rw [fsk_a5] at c4
  have h13 : (f4 .GPR)[13]! = Gr[13]! := by rw [cs2 13 (by decide), k13]
  have h14 : (f4 .GPR)[14]! = Gr[14]! := by rw [cs2 14 (by decide), k14]
  have h15 : (f4 .GPR)[15]! = Gr[15]! := by rw [cs2 15 (by decide), k15]
  clear cs2 hgpr k4 k7 k13 k14 k15 e13 e14 e15 a48
  generalize hG4 : f4 .GPR = G4 at *
  ihave H8 : bytesQ (sp - 32) (.own 1) rwPerm (bytesOf 8 ra1) $$ [H8]
  · rw [bytesOf_qword]; iexact H8
  xstep Hc with H7 (v := 0#64)
  all_goals try (rw [c4]; pside)
  have a32 : G4[4]! + 8 = sp - 32 := by rw [c4]; exact fsk_a6 sp
  xstep Hc with H8 (v := ra1)
  all_goals try (rw [a32]; pside)
  xstep Hc
  have a24 : G4[4]! + 8 + 8 = sp - 24 := by rw [a32]; exact fsk_a7 sp
  xstep Hc with H9 (v := Gr[3]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a24]; pside)
  have a16 : G4[4]! + 8 + 8 + 8 = sp - 16 := by rw [a24]; exact fsk_a8 sp
  xstep Hc with H10 (v := Gr[5]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a16]; pside)
  have a8 : G4[4]! + 8 + 8 + 8 + 8 = sp - 8 := by rw [a16]; exact fsk_a9 sp
  xstep Hc with H11 (v := Gr[12]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a8]; pside)
  have a0 : G4[4]! + 8 + 8 + 8 + 8 + 8 = sp := by rw [a8]; exact fsk_a10 sp
  xstep Hc with Hr (v := ra)
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a0]
    exact hdat.load8 hfit
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a0]
    simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hx : XRet Gr sp ra f4 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rg; rw [a0]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rg; try assumption)
  have hsk := sf_seeked_trans (sf_same_seeked hs2 hfd) (sf_lseek ⟨fcs, foff, hcs⟩ hls)
  iapply K $$ %f4 %hx [HA HM H6 H7 H8 H9 H10 H11 Hos He Hfd Hu Haf Herr Hpos Hbuf] Hr
  iexists os3; isplitr; · ipureintro; exact hsk
  isplitl [HA HM H6 H7 H8 H9 H10 H11]
  · ihave H6 := sf_oneq $$ H6
    ihave H7 := sf_one $$ H7
    ihave H8 := sf_one $$ H8
    ihave H9 := sf_one $$ H9
    ihave H10 := sf_one $$ H10
    ihave H11 := sf_one $$ H11
    iapply fsk_join $$ HA HM H6 H7 H8 H9 H10 H11
  simp only [fileAt, ptsN_eq_bytes]; iframe Hos He Hfd Hu Haf Herr Hpos Hbuf; ipureintro; exact hfp

end SafeJIT.X86.Sep
