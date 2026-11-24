/-
`fclose` (`0x40aad0`, `src/libc/stdio.c`) in the x86 separation logic: flush, `close`
through `__syscall` and `__syscall_ret`, then free the slot (for `files[3..]`).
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

theorem fcl_a1 (x : BitVec 64) : x - 8 - 8 = x - 16 := by bv_omega
theorem fcl_a2 (x : BitVec 64) : x - 16 - 48 = x - 64 := by bv_omega
theorem fcl_a3 (x : BitVec 64) : x - 16 + 8 = x - 8 := by bv_omega
theorem fcl_a4 (x : BitVec 64) : x - 8 - 8 - 8 = x - 24 := by bv_omega
theorem fcl_a5 (x : BitVec 64) : x - 24 - 8 = x - 32 := by bv_omega
theorem fcl_a6 (x : BitVec 64) : x - 32 + 8 = x - 24 := by bv_omega
theorem fcl_a7 (x : BitVec 64) : x - 24 + 8 = x - 16 := by bv_omega
theorem fcl_a8 (x : BitVec 64) : x - 8 + 8 = x := by bv_omega
theorem fcl_a9 (x : BitVec 64) : x - 8 = x - 80 + BitVec.ofNat 64 (8 * 9) := by bv_omega

variable [G : EngineGS]

theorem fcl_split {sp : Addr} :
    ⊢ slots (sp - 80) 10 -∗ slots (sp - 80) 2 ∗ slots (sp - 64) 4 ∗ slots (sp - 32) 1 ∗
      slots (sp - 24) 1 ∗ slots (sp - 16) 1 ∗ slots (sp - 8) 1 := by
  iintro H
  ihave ⟨H1, H2⟩ := (slots_split (a := sp - 80) (b := sp - 64) 2 8 (by bv_omega)).1 $$ H
  ihave ⟨H2, H3⟩ := (slots_split (a := sp - 64) (b := sp - 32) 4 4 (by bv_omega)).1 $$ H2
  ihave ⟨H3, H4⟩ := (slots_split (a := sp - 32) (b := sp - 24) 1 3 (by bv_omega)).1 $$ H3
  ihave ⟨H4, H5⟩ := (slots_split (a := sp - 24) (b := sp - 16) 1 2 (by bv_omega)).1 $$ H4
  ihave ⟨H5, H6⟩ := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).1 $$ H5
  iframe H1 H2 H3 H4 H5 H6

theorem fcl_flush {sp : Addr} :
    slots (sp - 64) 6 ⊣⊢ slots (sp - 64) 4 ∗ slots (sp - 32) 1 ∗ slots (sp - 24) 1 := by
  refine (slots_split (a := sp - 64) (b := sp - 32) 4 2 (by bv_omega)).trans ?_
  exact sep_congr .rfl (slots_split (a := sp - 32) (b := sp - 24) 1 1 (by bv_omega))

theorem fcl_join {sp : Addr} :
    ⊢ slots (sp - 80) 2 -∗ slots (sp - 64) 6 -∗ slots (sp - 16) 1 -∗ slots (sp - 80) 9 := by
  iintro H0 H1 H2
  ihave H := slots_cat (a := sp - 80) 2 6 (by bv_omega) $$ H0 H1
  iapply slots_cat (a := sp - 80) 8 1 (by bv_omega) $$ H H2

/-- The bytes of `fclose`, `0x40aad0`–`0x40ab26`. -/
def fclCode : List Byte :=
  [0x53, 0x48, 0x89, 0xfb, 0xe8, 0xf7, 0xf8, 0xff, 0xff, 0x48, 0x83, 0xec, 0x08, 0x48, 0x63, 0x33,
   0x31, 0xc9, 0x6a, 0x00, 0x31, 0xd2, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xc0, 0xbf, 0x03, 0x00, 0x00,
   0x00, 0xe8, 0xaa, 0x0b, 0x00, 0x00, 0x48, 0x89, 0xc7, 0xe8, 0xc2, 0x0b, 0x00, 0x00, 0x5a, 0x59,
   0x48, 0x81, 0xfb, 0xe8, 0x51, 0x42, 0x00, 0x72, 0x07, 0xc7, 0x43, 0x04, 0x00, 0x00, 0x00, 0x00,
   0x85, 0xc0, 0x78, 0x0c, 0x8b, 0x43, 0x0c, 0x5b, 0xf7, 0xd8, 0x19, 0xc0, 0xc3, 0x0f, 0x1f, 0x00,
   0xb8, 0xff, 0xff, 0xff, 0xff, 0x5b, 0xc3]

theorem fcl_code : textCode ⊢ codeAt 0x40aad0#64 fclCode := textCode_code (by decide +kernel)

section fcl
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16} {os0 : OS} {fd af : BitVec 32}

/-- `fclose`'s return. -/
abbrev fclK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (os0 : OS) (fd af : BitVec 32) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun _ => iprop(∃ os' u', ⌜OnlyFd os0 os' fd⌝ ∗ slots (sp - 80) 10 ∗
    osIs os' ∗ errno ∗ fileAt Gr[7]! fd u' af 0))

set_option maxHeartbeats 4000000 in
/-- `0x40ab10`: the result from the error flag; pop and return. -/
theorem fcl_tail (hpr' : pm'.r = true) {f : Regs} {os : OS} {u : BitVec 32} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40ab10#64) (h4 : (f .GPR)[4]! = sp - 8) (h3 : (f .GPR)[3]! = Gr[7]!)
    (hk : sfKeep Gr (f .GPR)) (ho : OnlyFd os0 os fd) :
    ⊢ codeAt 0x40aad0#64 fclCode -∗ slots (sp - 80) 9 -∗ bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[3]!) -∗
      osIs os -∗ errno -∗ fileAt Gr[7]! fd u af 0 -∗ bytesQ sp dq' pm' (qword ra) -∗
      fclK E Φ sp ra dq' pm' Gr os0 fd af -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HL H3 Hos He ⟨%hfp, Hfd, Hu, Haf, ⟨%e, Herr⟩, Hpos, Hbuf⟩ Hr K
  generalize hG : f .GPR = G0 at *
  obtain ⟨h5, h12, h13, h14, h15⟩ := hk
  have a0 : G0[4]! + 8 = sp := by rw [h4]; exact fcl_a8 sp
  xstep Hc
  xstep Hc
  split at hrip
  · rw [ptsN_eq_bytes 4 _ e]
    xstep Hc
    xstep Hc with H3 (v := Gr[3]!)
    all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; pside)
    xstep Hc with Hr (v := ra)
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a0]
      exact hdat.load8 hfit
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a0]
      simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    have hx : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rg; rw [a0]
      · intro i hi
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rg; try assumption)
    iapply K $$ %f %hx [HL H3 Hos He Hfd Hu Haf Herr Hpos Hbuf] Hr
    iexists os, u; isplitr; · ipureintro; exact ho
    isplitl [HL H3]
    · iapply sf_cons (k := 9) (fcl_a9 sp) $$ HL H3
    simp only [fileAt, ptsN_eq_bytes]; iframe Hos He Hfd Hu Haf Hpos Hbuf
    isplitr; · ipureintro; exact hfp
    iexists e; rw [ptsN_eq_bytes]; iexact Herr
  · rw [ptsN_eq_bytes 4 _ e]
    xstep Hc with Herr (v := e)
    all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, h3]; pside)
    xstep Hc with H3 (v := Gr[3]!)
    all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; pside)
    xstep Hc
    xstep Hc
    xstep Hc with Hr (v := ra)
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a0]
      exact hdat.load8 hfit
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a0]
      simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    have hx : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rg; rw [a0]
      · intro i hi
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rg; try assumption)
    iapply K $$ %f %hx [HL H3 Hos He Hfd Hu Haf Herr Hpos Hbuf] Hr
    iexists os, u; isplitr; · ipureintro; exact ho
    isplitl [HL H3]
    · iapply sf_cons (k := 9) (fcl_a9 sp) $$ HL H3
    simp only [fileAt, ptsN_eq_bytes]; iframe Hos He Hfd Hu Haf Hpos Hbuf
    isplitr; · ipureintro; exact hfp
    iexists e; rw [ptsN_eq_bytes]; iexact Herr

set_option maxHeartbeats 16000000 in
spec_holds fclose_spec := by
  replace hrip : f .RIP = 0x40aad0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht Hs Hos He HF Hr K
  ihave #Hc := fcl_code $$ Ht
  ihave ⟨HA, HM, H32, H24, H16, H8⟩ := fcl_split $$ Hs
  ihave ⟨⟨%w16, H16⟩, -⟩ := slots_succ.1 $$ H16
  ihave ⟨⟨%w8, H8⟩, -⟩ := slots_succ.1 $$ H8
  rw [ptsN_eq_bytes 8 _ w16, ptsN_eq_bytes 8 _ w8]
  have a8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H8 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [a8]; pside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40aad9#64 := ⟨_, rfl⟩
  have a16 : Gr[4]! - 8 - 8 = sp - 16 := by rw [hsp]; exact fcl_a1 sp
  xstep Hc with H16 writes (bytesOf 8 ra1)
  all_goals try (rw [a16]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a16]
  have k7 : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k3 : (f .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have kK : sfKeep Gr (f .GPR) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have M := flush_buf_spec (E := E) (Φ := Φ) (os := os) (fd := fd) (u := u) (af := af) (pos := 0)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (fun h => absurd rfl h)
  rw [k4, k7, fcl_a2] at M
  generalize hGc : f .GPR = Gc at *
  ihave H16 : bytesQ (sp - 16) (.own 1) rwPerm (qword ra1) $$ [H16]
  · rw [← bytesOf_qword]; iexact H16
  ihave HM := fcl_flush.2 $$ [HM H32 H24]
  · iframe HM H32 H24
  iapply M $$ Ht HM Hos HF H16
  iintro %f2 %hx ⟨%os2, %hs2, HM, Hos, ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩⟩ H16
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  rw [hra1] at hrip
  rw [fcl_a3] at c4
  have d3 : (f2 .GPR)[3]! = Gr[7]! := by rw [cs2 3 (by decide), k3]
  have dK : sfKeep Gr (f2 .GPR) := by
    obtain ⟨h5, h12, h13, h14, h15⟩ := kK
    exact ⟨(cs2 5 (by decide)).trans h5, (cs2 12 (by decide)).trans h12,
      (cs2 13 (by decide)).trans h13, (cs2 14 (by decide)).trans h14, (cs2 15 (by decide)).trans h15⟩
  clear cs2 hgpr k3 k4 k7 kK a8 a16
  generalize hG2 : f2 .GPR = G2 at *
  ihave ⟨HM, H32, H24⟩ := fcl_flush.1 $$ HM
  ihave ⟨⟨%w32, H32⟩, -⟩ := slots_succ.1 $$ H32
  ihave ⟨⟨%w24, H24⟩, -⟩ := slots_succ.1 $$ H24
  rw [ptsN_eq_bytes 8 _ w32, ptsN_eq_bytes 8 _ w24, ptsN_eq_bytes 4 _ fd]
  xstep Hc
  xstep Hc with Hfd (v := fd)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, d3, BitVec.add_zero]; pside)
  xstep Hc
  have a24 : G2[4]! - 8#64 - 8 = sp - 24 := by rw [c4]; exact fcl_a4 sp
  xstep Hc with H24 writes (bytesOf 8 0#64)
  all_goals try (rw [a24]; pside)
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40aaf6#64 := ⟨_, rfl⟩
  have a32 : G2[4]! - 8#64 - 8 - 8 = sp - 32 := by rw [a24]; exact fcl_a5 sp
  xstep Hc with H32 writes (bytesOf 8 ra2)
  all_goals try (rw [a32]; subst hra2; pside)
  have k4 : (f2 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a32]
  have k7 : (f2 .GPR)[7]! = 3#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f2 .GPR)[6]! = BitVec.signExtend 64 fd := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k3 : (f2 .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, d3]
  have kK : sfKeep Gr (f2 .GPR) := by
    obtain ⟨h5, h12, h13, h14, h15⟩ := dK
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; assumption)
  have M := sx_close (E := E) (Φ := Φ) (os := os2) (a6 := 0#64)
    (dq := .own 1) (p := rwPerm) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl rfl k7
  rw [k4, k6, fcl_a6] at M
  generalize hGc : f2 .GPR = Gc at *
  ihave H32 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra2) $$ [H32]
  · rw [← bytesOf_qword]; iexact H32
  iapply M $$ Ht [H24] Hos H32
  · rw [ptsN_eq_bytes]; iexact H24
  iintro %f3 %hx ⟨%v, %hv, ⟨%os3, %hcl, Hos⟩, H24⟩ H32
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  rw [hra2] at hrip
  rw [fcl_a6] at c4
  ihave H24 : bytesQ (sp - 24) (.own 1) rwPerm (bytesOf 8 0#64) $$ [H24]
  · rw [← ptsN_eq_bytes, ← fcl_a6]; iexact H24
  have e3 : (f3 .GPR)[3]! = Gr[7]! := by rw [cs2 3 (by decide), k3]
  have eK : sfKeep Gr (f3 .GPR) := by
    obtain ⟨h5, h12, h13, h14, h15⟩ := kK
    exact ⟨(cs2 5 (by decide)).trans h5, (cs2 12 (by decide)).trans h12,
      (cs2 13 (by decide)).trans h13, (cs2 14 (by decide)).trans h14, (cs2 15 (by decide)).trans h15⟩
  clear cs2 hgpr k3 k4 k6 k7 kK a24 a32
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40aafe#64 := ⟨_, rfl⟩
  ihave H32 : bytesQ (sp - 32) (.own 1) rwPerm (bytesOf 8 ra2) $$ [H32]
  · rw [bytesOf_qword]; iexact H32
  have a32 : G3[4]! - 8 = sp - 32 := by rw [c4]; exact fcl_a5 sp
  xstep Hc with H32 writes (bytesOf 8 ra3)
  all_goals try (rw [a32]; subst hra3; pside)
  have k4 : (f3 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a32]
  have k7 : (f3 .GPR)[7]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hv]
  have k3 : (f3 .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e3]
  have kK : sfKeep Gr (f3 .GPR) := by
    obtain ⟨h5, h12, h13, h14, h15⟩ := eK
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; assumption)
  have M := syscall_ret_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl
  rw [k4, k7] at M
  generalize hGc : f3 .GPR = Gc at *
  ihave H32 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra3) $$ [H32]
  · rw [← bytesOf_qword]; iexact H32
  iapply M $$ Ht He H32
  iintro %f4 %hx ⟨%hr, He⟩ H32
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  rw [hra3] at hrip
  rw [fcl_a6] at c4
  have g3 : (f4 .GPR)[3]! = Gr[7]! := by rw [cs2 3 (by decide), k3]
  have gK : sfKeep Gr (f4 .GPR) := by
    obtain ⟨h5, h12, h13, h14, h15⟩ := kK
    exact ⟨(cs2 5 (by decide)).trans h5, (cs2 12 (by decide)).trans h12,
      (cs2 13 (by decide)).trans h13, (cs2 14 (by decide)).trans h14, (cs2 15 (by decide)).trans h15⟩
  clear cs2 hgpr k3 k4 k7 kK eK e3 a32
  generalize hG4 : f4 .GPR = G4 at *
  ihave H16 : bytesQ (sp - 16) (.own 1) rwPerm (bytesOf 8 ra1) $$ [H16]
  · rw [bytesOf_qword]; iexact H16
  xstep Hc with H24 (v := 0#64)
  all_goals try (rw [c4]; pside)
  have a16 : G4[4]! + 8 = sp - 16 := by rw [c4]; exact fcl_a7 sp
  xstep Hc with H16 (v := ra1)
  all_goals try (rw [a16]; pside)
  have a8 : G4[4]! + 8 + 8 = sp - 8 := by rw [a16]; exact fcl_a3 sp
  have ho : OnlyFd os os3 fd :=
    sf_only_trans ⟨hs2.2, fun j _ => by rw [hs2.1]⟩ (sf_close hcl)
  obtain ⟨h5, h12, h13, h14, h15⟩ := gK
  ihave H32 := sf_oneq $$ H32
  ihave H24 := sf_one $$ H24
  ihave H16 := sf_one $$ H16
  ihave HM := fcl_flush.2 $$ [HM H32 H24]
  · iframe HM H32 H24
  ihave HL := fcl_join $$ HA HM H16
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (fcl_tail hpr' hcfg hrip (by rg; exact a8) (by rg; exact g3)
      (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rg; assumption)) ho) $$ Hc HL H8 Hos He [Hfd Hu Haf Herr Hpos Hbuf] Hr K
    simp only [fileAt, ptsN_eq_bytes]; iframe Hfd Hu Haf Herr Hpos Hbuf; ipureintro; exact hfp
  · rw [ptsN_eq_bytes 4 _ u]
    xstep Hc with Hu writes (bytesOf 4 0#32)
    all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, g3]; pside)
    iapply (fcl_tail (u := 0#32) hpr' hcfg hrip (by rg; exact a8) (by rg; exact g3)
      (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rg; assumption)) ho) $$ Hc HL H8 Hos He [Hfd Hu Haf Herr Hpos Hbuf] Hr K
    simp only [fileAt, ptsN_eq_bytes]; iframe Hfd Hu Haf Herr Hpos Hbuf; ipureintro; exact hfp

end fcl

end SafeJIT.X86.Sep
