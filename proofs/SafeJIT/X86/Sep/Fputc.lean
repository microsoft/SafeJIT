/-
`fputc` (`0x40a6a0`) and `fwrite` (`0x40a880`, `src/libc/stdio.c`) in the x86 separation
logic: both append through `__stdio_write` and then flush if the stream is unbuffered
(`af ≠ 0`).
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.StdioWrite

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS Fd)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The bytes of `fputc`, `0x40a6a0`–`0x40a6f7`. -/
def fcCode : List Byte :=
  [0x55, 0x48, 0x89, 0xf5, 0xba, 0x01, 0x00, 0x00, 0x00, 0x53, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x18,
   0x40, 0x88, 0x7c, 0x24, 0x0f, 0x48, 0x8d, 0x74, 0x24, 0x0f, 0x48, 0x89, 0xef, 0xe8, 0x8e, 0xfd,
   0xff, 0xff, 0x8b, 0x55, 0x08, 0x85, 0xd2, 0x75, 0x17, 0x8b, 0x45, 0x0c, 0x85, 0xc0, 0x75, 0x20,
   0x0f, 0xb6, 0xc3, 0x48, 0x83, 0xc4, 0x18, 0x5b, 0x5d, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0x89, 0xef, 0xe8, 0xe8, 0xfc, 0xff, 0xff, 0xeb, 0xdf, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0xb8, 0xff, 0xff, 0xff, 0xff, 0xeb, 0xdc]

variable [G : EngineGS]

theorem fc_code : textCode ⊢ codeAt 0x40a6a0#64 fcCode := textCode_code (by decide +kernel)

/-- R12–R15 of `G` are those of `Gr`. -/
def fcKeep (Gr G : Vector (BitVec 64) 16) : Prop :=
  G[12]! = Gr[12]! ∧ G[13]! = Gr[13]! ∧ G[14]! = Gr[14]! ∧ G[15]! = Gr[15]!

set_option hygiene false in
macro "fckeep" : tactic => `(tactic| (
  obtain ⟨hk12, hk13, hk14, hk15⟩ := hk
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rg; try assumption)))

/-- `fputc`'s saved registers and the stack below them. -/
abbrev fcFr (sp : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(slots (sp - 128) 14 ∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! ∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]!)

/-- `fputc`'s return. -/
abbrev fcK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (os0 : OS) (fp : Addr) (fd u af : BitVec 32) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun _ => iprop(∃ os' pos', ⌜SameFds os0 os'⌝ ∗ slots (sp - 128) 16 ∗
    osIs os' ∗ fileAt fp fd u af pos'))

theorem fc_slots {sp : Addr} {a b : BitVec 64} :
    ⊢ slots (sp - 128) 14 -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 a) -∗ bytesAt (sp - 8) rwPerm (bytesOf 8 b) -∗
      slots (sp - 128) 16 := by
  iintro HL Ha Hb
  simp only [← ptsN_eq_bytes]
  ihave Ha := slots_of_ptsN $$ Ha
  ihave Hb := slots_of_ptsN $$ Hb
  ihave H := slots_cat (a := sp - 16) 1 1 (by bv_omega) $$ Ha Hb
  iapply slots_cat (a := sp - 128) 14 2 (by bv_omega) $$ HL H

section fc
variable {E : CoPset} {Φ : Byte → IP} {sp ra fp : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16} {os0 : OS} {fd u af : BitVec 32}

set_option maxHeartbeats 4000000 in
/-- `0x40a6d3`: pop the frame and return. -/
theorem fc_ret (hpr' : pm'.r = true) {f : Regs} {os : OS} {q : Nat} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40a6d3#64) (h4 : (f .GPR)[4]! = sp - 40) (hk : fcKeep Gr (f .GPR))
    (hs : SameFds os0 os) :
    ⊢ codeAt 0x40a6a0#64 fcCode -∗ fcFr sp Gr -∗ osIs os -∗ fileAt fp fd u af q -∗
      bytesQ sp dq' pm' (qword ra) -∗ fcK E Φ sp ra dq' pm' Gr os0 fp fd u af -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc ⟨HL, H3, H5⟩ Hos HF Hr K
  generalize hG : f .GPR = G0 at *
  simp only [ptsN_eq_bytes]
  xstep Hc
  have a16 : G0[4]! + 24#64 = sp - 16 := by rw [h4]; bv_omega
  xstep Hc with H3 (v := Gr[3]!)
  all_goals try (rw [a16]; pside)
  have a8 : G0[4]! + 24#64 + 8 = sp - 8 := by rw [a16]; bv_omega
  xstep Hc with H5 (v := Gr[5]!)
  all_goals try (rw [a8]; pside)
  have a0 : G0[4]! + 24#64 + 8 + 8 = sp := by rw [a8]; bv_omega
  xstep Hc with Hr (v := ra)
  · rw [a0]; exact hdat.load8 hfit
  · rw [a0]; simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hx : XRet Gr sp ra f := by
    obtain ⟨hk12, hk13, hk14, hk15⟩ := hk
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rg; rw [a0]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rg; try assumption)
  iapply K $$ %f %hx [HL H3 H5 Hos HF] Hr
  iexists os, q; isplitr; · ipureintro; exact hs
  iframe Hos HF
  iapply fc_slots $$ HL H3 H5

set_option maxHeartbeats 4000000 in
/-- `0x40a6c9`: `-1` on the error flag, else the byte; then return. -/
theorem fc_err (hpr' : pm'.r = true) {f : Regs} {os : OS} {q : Nat} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40a6c9#64) (h4 : (f .GPR)[4]! = sp - 40) (h5 : (f .GPR)[5]! = fp)
    (hk : fcKeep Gr (f .GPR)) (hs : SameFds os0 os) :
    ⊢ codeAt 0x40a6a0#64 fcCode -∗ fcFr sp Gr -∗ osIs os -∗ fileAt fp fd u af q -∗
      bytesQ sp dq' pm' (qword ra) -∗ fcK E Φ sp ra dq' pm' Gr os0 fp fd u af -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HF Hos ⟨%hfp, Hfd, Hu, Haf, ⟨%e, Herr⟩, Hpos, Hbuf⟩ Hr K
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 _ e]
  xstep Hc with Herr (v := e)
  all_goals try (rw [h5]; pside)
  have e1 := hgpr
  xstep Hc
  xstep Hc
  simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_self] at hrip
  have hee : BitVec.setWidth 32 (BitVec.setWidth 64 e) = e := by bv_omega
  rw [hee] at hrip
  ihave HFl : fileAt fp fd u af q $$ [Hfd Hu Haf Herr Hpos Hbuf]
  · simp only [fileAt, ptsN_eq_bytes]
    iframe Hfd Hu Haf Hpos Hbuf
    isplitr; · ipureintro; exact hfp
    iexists e; rw [ptsN_eq_bytes]; iexact Herr
  by_cases he : e = 0
  · rw [if_neg (by simp [he])] at hrip
    xstep Hc
    iapply (fc_ret hpr' hcfg hrip (by rg; exact h4) (by fckeep) hs) $$ Hc HF Hos HFl Hr K
  · rw [if_pos (by rw [beq_eq_false_iff_ne.mpr he]; rfl)] at hrip
    xstep Hc
    xstep Hc
    iapply (fc_ret hpr' hcfg hrip (by rg; exact h4) (by fckeep) hs) $$ Hc HF Hos HFl Hr K

set_option maxHeartbeats 8000000 in
/-- `0x40a6c2`: flush if unbuffered, then check the error flag. -/
theorem fc_tail (hpr' : pm'.r = true) {f : Regs} {os : OS} {q : Nat} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40a6c2#64) (h4 : (f .GPR)[4]! = sp - 40) (h5 : (f .GPR)[5]! = fp)
    (hk : fcKeep Gr (f .GPR)) (hs : SameFds os0 os) (hout : OutFd os0 fd) :
    ⊢ textCode -∗ fcFr sp Gr -∗ osIs os -∗ fileAt fp fd u af q -∗
      bytesQ sp dq' pm' (qword ra) -∗ fcK E Φ sp ra dq' pm' Gr os0 fp fd u af -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht HF Hos ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩ Hr K
  ihave #Hc := fc_code $$ Ht
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 _ af]
  xstep Hc with Haf (v := af)
  all_goals try (rw [h5]; pside)
  have e1 := hgpr
  xstep Hc
  xstep Hc
  simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_self] at hrip
  have hee : BitVec.setWidth 32 (BitVec.setWidth 64 af) = af := by bv_omega
  rw [hee] at hrip
  ihave HFl : fileAt fp fd u af q $$ [Hfd Hu Haf Herr Hpos Hbuf]
  · simp only [fileAt, ptsN_eq_bytes]
    iframe Hfd Hu Haf Herr Hpos Hbuf
    ipureintro; exact hfp
  by_cases ha : af = 0
  · rw [if_neg (by simp [ha])] at hrip
    iapply (fc_err hpr' hcfg hrip (by rg; exact h4) (by rg; exact h5) (by fckeep) hs) $$ Hc HF Hos HFl Hr K
  rw [if_pos (by rw [beq_eq_false_iff_ne.mpr ha]; rfl)] at hrip
  have g4 : (f .GPR)[4]! = sp - 40 := by rg; exact h4
  have g5 : (f .GPR)[5]! = fp := by rg; exact h5
  have hk1 : fcKeep Gr (f .GPR) := by fckeep
  clear hgpr e1
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  icases HF with ⟨HL, H3, H5⟩
  ihave ⟨HL, HM⟩ := (slots_split (a := sp - 128) (b := sp - 96) 4 10 (by bv_omega)).1 $$ HL
  ihave ⟨HM, HN⟩ := (slots_split (a := sp - 96) (b := sp - 48) 6 4 (by bv_omega)).1 $$ HM
  ihave ⟨⟨%w0, H0⟩, HN⟩ := slots_succ.1 $$ HN
  rw [ptsN_eq_bytes 8 _ w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40a6e8#64 := ⟨_, rfl⟩
  have a48 : G1[4]! - 8 = sp - 48 := by rw [g4]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [a48]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a48]
  have k7 : (f .GPR)[7]! = fp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g5]
  have M := flush_buf_spec (E := E) (Φ := Φ) (os := os) (fd := fd) (u := u) (af := af) (pos := q)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (fun _ => hout.of_same hs)
  rw [k4, k7, show sp - 48 - 48 = sp - 96 by bv_omega] at M
  have cs : ∀ j ∈ calleeSaved, (f .GPR)[j]! = G1[j]! := by
    intro j hj; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  generalize hGc : f .GPR = Gc at *
  ihave H0 : bytesQ (sp - 48) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply M $$ Ht HM Hos HFl H0
  iintro %f2 %hx ⟨%os2, %hs2, HM, Hos, HFl⟩ H0
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  have c : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = G1[j]! := fun j hj => (cs2 j hj).trans (cs j hj)
  rw [hra1] at hrip
  have hk2 : fcKeep Gr (f2 .GPR) := by
    obtain ⟨hk12, hk13, hk14, hk15⟩ := hk1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [c 12 (by decide)]; exact hk12
    · rw [c 13 (by decide)]; exact hk13
    · rw [c 14 (by decide)]; exact hk14
    · rw [c 15 (by decide)]; exact hk15
  have d4 : (f2 .GPR)[4]! = sp - 40 := by rw [c4]; bv_omega
  have d5 : (f2 .GPR)[5]! = fp := by rw [c 5 (by decide)]; exact g5
  clear cs cs2 hgpr k4 k7 hGc
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  ihave H0 : slots (sp - 48) 1 $$ [H0]
  · iapply slots_of_ptsN; rw [ptsN_eq_bytes, bytesOf_qword]; iexact H0
  ihave HN := slots_cat (a := sp - 48) 1 3 (by bv_omega) $$ H0 HN
  ihave HM := slots_cat (a := sp - 96) 6 4 (by bv_omega) $$ HM HN
  ihave HL : slots (sp - 128) 14 $$ [HL HM]
  · iapply slots_cat (a := sp - 128) 4 10 (by bv_omega) $$ HL HM
  iapply (fc_err hpr' hcfg hrip (by rw [hgpr]; exact d4) (by rw [hgpr]; exact d5) (by rw [hgpr]; exact hk2)
    (hs.trans hs2)) $$ Hc [HL H3 H5] Hos HFl Hr K
  isplitl [HL]; · iexact HL
  iframe H3 H5

end fc

end SafeJIT.X86.Sep

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS Fd)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem fc_drop7 (w : BitVec (8 * 8)) (b : Byte) : ((bytesOf 8 w).set 7 b).drop 7 = [b] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_drop, List.length_set, bytesOf_length] at h1
    simp [List.getElem_set]; omega

omit G in
theorem fc_a25 (x : BitVec 64) : x - 8 - 8 - 24#64 + 15#64 = x - 32 + BitVec.ofNat 64 7 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

macro "fcoff" : tactic => `(tactic| (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add] <;> omega))

omit G in
theorem fc_a48 (x : BitVec 64) : x - 8 - 8 - 24#64 - 8 = x - 48 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

omit G in
theorem fc_a128 {x : BitVec 64} : x - 48 - 80 = x - 128 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

omit G in
theorem fc_a40 (x : BitVec 64) : x - 48 + 8 = x - 40 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

set_option maxHeartbeats 16000000 in
spec_holds fputc_spec := by
  replace hrip : f .RIP = 0x40a6a0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht Hs Hos HFl Hr K
  ihave #Hc := fc_code $$ Ht
  ihave ⟨HL, Hs⟩ := (slots_split (a := sp - 128) (b := sp - 16) 14 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show sp - 16 + 8 = sp - 8 by bv_omega]
  ihave ⟨HS, HL⟩ := (slots_split (a := sp - 128) (b := sp - 48) 10 4 (by bv_omega)).1 $$ HL
  ihave ⟨⟨%wr, HR⟩, HL⟩ := slots_succ.1 $$ HL
  rw [show sp - 48 + 8 = sp - 40 by bv_omega]
  ihave ⟨HA, HL⟩ := (slots_split (a := sp - 40) (b := sp - 32) 1 2 (by bv_omega)).1 $$ HL
  ihave ⟨⟨%wb, HB⟩, HD⟩ := slots_succ.1 $$ HL
  rw [show sp - 32 + 8 = sp - 24 by bv_omega]
  rw [ptsN_eq_bytes 8 _ w3, ptsN_eq_bytes 8 _ w5, ptsN_eq_bytes 8 _ wr, ptsN_eq_bytes 8 _ wb]
  have a8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [a8]; pside)
  xstep Hc
  xstep Hc
  have a16 : Gr[4]! - 8 - 8 = sp - 16 := by rw [hsp]; bv_omega
  xstep Hc with H3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [a16]; pside)
  have e5 := hgpr
  xstep Hc
  simp (disch := decide) only [gpr32, e5, vector_set!_getElem!_ne] at hgpr
  xstep Hc
  have a25 : Gr[4]! - 8 - 8 - 24#64 + 15#64 = sp - 32 + BitVec.ofNat 64 7 := by
    rw [hsp]; exact fc_a25 sp
  xstep Hc with HB writes ((bytesOf 8 wb).set 7 (Gr[7]!.setWidth 8))
  all_goals try rw [a25]
  · exact (huser 7 (by simp)).canonical
  · exact hdat.readable hfit rfl (by simp)
  · exact hdat.writable hfit rfl (by simp)
  · exact writes_store1 (by simp) _
  · exact hdat.store1 (by simp) (by simp) _
  all_goals try (simp; done)
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40a6c2#64 := ⟨_, rfl⟩
  have a48 : Gr[4]! - 8 - 8 - 24#64 - 8 = sp - 48 := by rw [hsp]; exact fc_a48 sp
  xstep Hc with HR writes (bytesOf 8 ra1)
  all_goals try (rw [a48]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a48]
  have k6 : (f .GPR)[6]! = sp - 32 + BitVec.ofNat 64 7 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a25]
  have k7 : (f .GPR)[7]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k2 : (f .GPR)[2]! = 1#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have cs : ∀ j ∈ calleeSaved, j ≠ 3 → (f .GPR)[j]! = if j = 5 then Gr[6]! else Gr[j]! := by
    intro j hj; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> intro h3 <;>
      first | exact absurd rfl h3 | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try simp)
  have M := sw_main (E := E) (Φ := Φ) (os := os) (fd := fd) (u := u) (af := af) (pos := pos)
    (dq := .own 1) (p := rwPerm) (bs := [Gr[7]!.setWidth 8])
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hout (by rw [k2]; rfl) rfl
  rw [k4, k6, k7, show sp - 48 - 80 = sp - 128 by rw [fc_a128]] at M
  generalize hGc : f .GPR = Gc at *
  have hsplit := bytesQ_split (dq := .own 1) (p := rwPerm) ((bytesOf 8 wb).set 7 (Gr[7]!.setWidth 8)) 7 (sp - 32)
  rw [fc_drop7, show min 7 ((bytesOf 8 wb).set 7 (Gr[7]!.setWidth 8)).length = 7 by simp] at hsplit
  ihave ⟨HB1, HB2⟩ := hsplit.1 $$ HB
  ihave HR : bytesQ (sp - 48) (.own 1) rwPerm (qword ra1) $$ [HR]
  · rw [← bytesOf_qword]; iexact HR
  iapply M $$ Ht HS Hos HFl HB2 HR
  iintro %f2 %hx ⟨%os2, %pos2, %hs2, HS, Hos, HFl, HB2⟩ HR
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  rw [hra1] at hrip
  have d4 : (f2 .GPR)[4]! = sp - 40 := by rw [c4]; exact fc_a40 sp
  have d5 : (f2 .GPR)[5]! = Gr[6]! := by rw [cs2 5 (by decide), cs 5 (by decide) (by decide)]; rfl
  have hk : fcKeep Gr (f2 .GPR) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cs2 12 (by decide), cs 12 (by decide) (by decide)]; rfl
    · rw [cs2 13 (by decide), cs 13 (by decide) (by decide)]; rfl
    · rw [cs2 14 (by decide), cs 14 (by decide) (by decide)]; rfl
    · rw [cs2 15 (by decide), cs 15 (by decide) (by decide)]; rfl
  clear cs cs2 hgpr k4 k6 k7 k2 hGc
  ihave HB := hsplit.2 $$ [HB1 HB2]
  · iframe HB1 HB2
  obtain ⟨wb', hwb'⟩ := bytesOf_surj (n := 8) (bs := (bytesOf 8 wb).set 7 (Gr[7]!.setWidth 8)) (by simp)
  ihave HB : slots (sp - 32) 1 $$ [HB]
  · iapply slots_of_ptsN; rw [ptsN_eq_bytes, hwb']; iexact HB
  ihave HR : slots (sp - 48) 1 $$ [HR]
  · iapply slots_of_ptsN; rw [ptsN_eq_bytes, bytesOf_qword]; iexact HR
  ihave HB := slots_cat (a := sp - 32) 1 1 (by fcoff) $$ HB HD
  ihave HA := slots_cat (a := sp - 40) 1 2 (by fcoff) $$ HA HB
  ihave HR := slots_cat (a := sp - 48) 1 3 (by fcoff) $$ HR HA
  ihave HS : slots (sp - 128) 14 $$ [HS HR]
  · iapply slots_cat (a := sp - 128) 10 4 (by fcoff) $$ HS HR
  iapply (fc_tail hpr' hcfg hrip d4 d5 hk hs2 hout) $$ Ht [HS H3 H5] Hos HFl Hr [K]
  · isplitl [HS]; · iexact HS
    simp only [ptsN_eq_bytes]; iframe H3 H5
  · iexact K

/-- The bytes of `fwrite`, `0x40a880`–`0x40a8eb`. -/
def fwCode : List Byte :=
  [0x48, 0x85, 0xf6, 0x74, 0x63, 0x55, 0x53, 0x48, 0x89, 0xd3, 0x48, 0x83, 0xec, 0x08, 0x48, 0x85,
   0xd2, 0x74, 0x35, 0x48, 0x89, 0xf0, 0x48, 0xf7, 0xe3, 0x70, 0x2d, 0x48, 0x89, 0xcd, 0x48, 0x89,
   0xc2, 0x48, 0x89, 0xfe, 0x48, 0x89, 0xcf, 0xe8, 0xa4, 0xfb, 0xff, 0xff, 0x8b, 0x55, 0x08, 0x85,
   0xd2, 0x75, 0x25, 0x8b, 0x45, 0x0c, 0x85, 0xc0, 0x75, 0x0e, 0x48, 0x83, 0xc4, 0x08, 0x48, 0x89,
   0xd8, 0x5b, 0x5d, 0xc3, 0x0f, 0x1f, 0x40, 0x00, 0x48, 0x83, 0xc4, 0x08, 0x31, 0xc0, 0x5b, 0x5d,
   0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xef, 0xe8, 0xf0, 0xfa, 0xff, 0xff,
   0xeb, 0xd1, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x31, 0xc0, 0xc3]

theorem fw_code : textCode ⊢ codeAt 0x40a880#64 fwCode := textCode_code (by decide +kernel)

/-- `fwrite`'s saved registers and the stack below them. -/
abbrev fwFr (sp : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(slots (sp - 112) 12 ∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! ∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]!)

/-- `fwrite`'s return. -/
abbrev fwK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (os0 : OS) (fp : Addr) (fd u af : BitVec 32) (src : Addr) (dq : DFrac)
    (p : Perm) (bs : List Byte) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun _ => iprop(∃ os' pos', ⌜SameFds os0 os'⌝ ∗ slots (sp - 112) 14 ∗
    osIs os' ∗ fileAt fp fd u af pos' ∗ bytesQ src dq p bs))

theorem fw_slots {sp : Addr} {a b : BitVec 64} :
    ⊢ slots (sp - 112) 12 -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 a) -∗ bytesAt (sp - 8) rwPerm (bytesOf 8 b) -∗
      slots (sp - 112) 14 := by
  iintro HL Ha Hb
  simp only [← ptsN_eq_bytes]
  ihave Ha := slots_of_ptsN $$ Ha
  ihave Hb := slots_of_ptsN $$ Hb
  ihave H := slots_cat (a := sp - 16) 1 1 (by bv_omega) $$ Ha Hb
  iapply slots_cat (a := sp - 112) 12 2 (by bv_omega) $$ HL H

section fw
variable {E : CoPset} {Φ : Byte → IP} {sp ra fp src : Addr} {dq' dq : DFrac} {pm' p : Perm}
  {Gr : Vector (BitVec 64) 16} {os0 : OS} {fd u af : BitVec 32} {bs : List Byte}

set_option maxHeartbeats 4000000 in
/-- `0x40a8ba` (`rv = false`: return the count) and `0x40a8c8` (`rv = true`: return 0):
pop the frame and return. -/
theorem fw_ret (hpr' : pm'.r = true) (rv : Bool) {f : Regs} {os : OS} {q : Nat} (hcfg : Cfg f)
    (hrip : f .RIP = if rv then 0x40a8c8#64 else 0x40a8ba#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hk : fcKeep Gr (f .GPR)) (hs : SameFds os0 os) :
    ⊢ codeAt 0x40a880#64 fwCode -∗ fwFr sp Gr -∗ osIs os -∗ fileAt fp fd u af q -∗ bytesQ src dq p bs -∗
      bytesQ sp dq' pm' (qword ra) -∗ fwK E Φ sp ra dq' pm' Gr os0 fp fd u af src dq p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc ⟨HL, H3, H5⟩ Hos HF Hb Hr K
  generalize hG : f .GPR = G0 at *
  simp only [ptsN_eq_bytes]
  have a16 : G0[4]! + 8#64 = sp - 16 := by rw [h4]; bv_omega
  have a8 : G0[4]! + 8#64 + 8 = sp - 8 := by rw [a16]; bv_omega
  have a0 : G0[4]! + 8#64 + 8 + 8 = sp := by rw [a8]; bv_omega
  cases rv <;> simp only [Bool.false_eq_true, if_true, if_false] at hrip
  all_goals
    xstep Hc
    xstep Hc
    xstep Hc with H3 (v := Gr[3]!)
    all_goals try (rw [a16]; pside)
    xstep Hc with H5 (v := Gr[5]!)
    all_goals try (rw [a8]; pside)
    xstep Hc with Hr (v := ra)
    · rw [a0]; exact hdat.load8 hfit
    · rw [a0]; simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    have hx : XRet Gr sp ra f := by
      obtain ⟨hk12, hk13, hk14, hk15⟩ := hk
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rg; rw [a0]
      · intro i hi
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rg; try assumption)
    iapply K $$ %f %hx [HL H3 H5 Hos HF Hb] Hr
    iexists os, q; isplitr; · ipureintro; exact hs
    iframe Hos HF Hb
    iapply fw_slots $$ HL H3 H5

set_option maxHeartbeats 4000000 in
/-- `0x40a8b3`: 0 on the error flag, else the count; then return. -/
theorem fw_err (hpr' : pm'.r = true) {f : Regs} {os : OS} {q : Nat} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40a8b3#64) (h4 : (f .GPR)[4]! = sp - 24) (h5 : (f .GPR)[5]! = fp)
    (hk : fcKeep Gr (f .GPR)) (hs : SameFds os0 os) :
    ⊢ codeAt 0x40a880#64 fwCode -∗ fwFr sp Gr -∗ osIs os -∗ fileAt fp fd u af q -∗ bytesQ src dq p bs -∗
      bytesQ sp dq' pm' (qword ra) -∗ fwK E Φ sp ra dq' pm' Gr os0 fp fd u af src dq p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HF Hos ⟨%hfp, Hfd, Hu, Haf, ⟨%e, Herr⟩, Hpos, Hbuf⟩ Hb Hr K
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 _ e]
  xstep Hc with Herr (v := e)
  all_goals try (rw [h5]; pside)
  have e1 := hgpr
  xstep Hc
  xstep Hc
  simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_self] at hrip
  have hee : BitVec.setWidth 32 (BitVec.setWidth 64 e) = e := by bv_omega
  rw [hee] at hrip
  ihave HFl : fileAt fp fd u af q $$ [Hfd Hu Haf Herr Hpos Hbuf]
  · simp only [fileAt, ptsN_eq_bytes]
    iframe Hfd Hu Haf Hpos Hbuf
    isplitr; · ipureintro; exact hfp
    iexists e; rw [ptsN_eq_bytes]; iexact Herr
  by_cases he : e = 0
  · rw [if_neg (by simp [he])] at hrip
    iapply (fw_ret hpr' false hcfg hrip (by rg; exact h4) (by fckeep) hs) $$ Hc HF Hos HFl Hb Hr K
  · rw [if_pos (by rw [beq_eq_false_iff_ne.mpr he]; rfl)] at hrip
    iapply (fw_ret hpr' true hcfg hrip (by rg; exact h4) (by fckeep) hs) $$ Hc HF Hos HFl Hb Hr K

set_option maxHeartbeats 8000000 in
/-- `0x40a8ac`: flush if unbuffered, then check the error flag. -/
theorem fw_tail (hpr' : pm'.r = true) {f : Regs} {os : OS} {q : Nat} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40a8ac#64) (h4 : (f .GPR)[4]! = sp - 24) (h5 : (f .GPR)[5]! = fp)
    (hk : fcKeep Gr (f .GPR)) (hs : SameFds os0 os) (hout : OutFd os0 fd) :
    ⊢ textCode -∗ fwFr sp Gr -∗ osIs os -∗ fileAt fp fd u af q -∗ bytesQ src dq p bs -∗
      bytesQ sp dq' pm' (qword ra) -∗ fwK E Φ sp ra dq' pm' Gr os0 fp fd u af src dq p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht HF Hos ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩ Hb Hr K
  ihave #Hc := fw_code $$ Ht
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 _ af]
  xstep Hc with Haf (v := af)
  all_goals try (rw [h5]; pside)
  have e1 := hgpr
  xstep Hc
  xstep Hc
  simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_self] at hrip
  have hee : BitVec.setWidth 32 (BitVec.setWidth 64 af) = af := by bv_omega
  rw [hee] at hrip
  ihave HFl : fileAt fp fd u af q $$ [Hfd Hu Haf Herr Hpos Hbuf]
  · simp only [fileAt, ptsN_eq_bytes]
    iframe Hfd Hu Haf Herr Hpos Hbuf
    ipureintro; exact hfp
  by_cases ha : af = 0
  · rw [if_neg (by simp [ha])] at hrip
    iapply (fw_err hpr' hcfg hrip (by rg; exact h4) (by rg; exact h5) (by fckeep) hs) $$ Hc HF Hos HFl Hb Hr K
  rw [if_pos (by rw [beq_eq_false_iff_ne.mpr ha]; rfl)] at hrip
  have g4 : (f .GPR)[4]! = sp - 24 := by rg; exact h4
  have g5 : (f .GPR)[5]! = fp := by rg; exact h5
  have hk1 : fcKeep Gr (f .GPR) := by fckeep
  clear hgpr e1
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  icases HF with ⟨HL, H3, H5⟩
  ihave ⟨HL, HM⟩ := (slots_split (a := sp - 112) (b := sp - 80) 4 8 (by bv_omega)).1 $$ HL
  ihave ⟨HM, HN⟩ := (slots_split (a := sp - 80) (b := sp - 32) 6 2 (by bv_omega)).1 $$ HM
  ihave ⟨⟨%w0, H0⟩, HN⟩ := slots_succ.1 $$ HN
  rw [ptsN_eq_bytes 8 _ w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40a8e0#64 := ⟨_, rfl⟩
  have a32 : G1[4]! - 8 = sp - 32 := by rw [g4]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [a32]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a32]
  have k7 : (f .GPR)[7]! = fp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g5]
  have M := flush_buf_spec (E := E) (Φ := Φ) (os := os) (fd := fd) (u := u) (af := af) (pos := q)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (fun _ => hout.of_same hs)
  rw [k4, k7, show sp - 32 - 48 = sp - 80 by bv_omega] at M
  have cs : ∀ j ∈ calleeSaved, (f .GPR)[j]! = G1[j]! := by
    intro j hj; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  generalize hGc : f .GPR = Gc at *
  ihave H0 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply M $$ Ht HM Hos HFl H0
  iintro %f2 %hx ⟨%os2, %hs2, HM, Hos, HFl⟩ H0
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  have c : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = G1[j]! := fun j hj => (cs2 j hj).trans (cs j hj)
  rw [hra1] at hrip
  have hk2 : fcKeep Gr (f2 .GPR) := by
    obtain ⟨hk12, hk13, hk14, hk15⟩ := hk1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [c 12 (by decide)]; exact hk12
    · rw [c 13 (by decide)]; exact hk13
    · rw [c 14 (by decide)]; exact hk14
    · rw [c 15 (by decide)]; exact hk15
  have d4 : (f2 .GPR)[4]! = sp - 24 := by rw [c4]; bv_omega
  have d5 : (f2 .GPR)[5]! = fp := by rw [c 5 (by decide)]; exact g5
  clear cs cs2 hgpr k4 k7 hGc
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  ihave H0 : slots (sp - 32) 1 $$ [H0]
  · iapply slots_of_ptsN; rw [ptsN_eq_bytes, bytesOf_qword]; iexact H0
  ihave HN := slots_cat (a := sp - 32) 1 1 (by bv_omega) $$ H0 HN
  ihave HM := slots_cat (a := sp - 80) 6 2 (by bv_omega) $$ HM HN
  ihave HL : slots (sp - 112) 12 $$ [HL HM]
  · iapply slots_cat (a := sp - 112) 4 8 (by bv_omega) $$ HL HM
  iapply (fw_err hpr' hcfg hrip (by rw [hgpr]; exact d4) (by rw [hgpr]; exact d5) (by rw [hgpr]; exact hk2)
    (hs.trans hs2)) $$ Hc [HL H3 H5] Hos HFl Hb Hr K
  isplitl [HL]; · iexact HL
  iframe H3 H5

end fw

omit G in
theorem fw_mul (a b : BitVec 64) : (BitVec.setWidth 128 a * BitVec.setWidth 128 b).toNat = a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  simp [BitVec.toNat_mul, BitVec.toNat_setWidth]
  calc a.toNat * b.toNat < 2^64 * 2^64 := Nat.mul_lt_mul'' ha hb
    _ = _ := by decide
omit G in
theorem fw_hi (a b : BitVec 64) :
    BitVec.extractLsb' 64 64 (BitVec.setWidth 128 a * BitVec.setWidth 128 b) = 0 ↔ a.toNat * b.toNat < 2 ^ 64 := by
  rw [← BitVec.toNat_inj]
  simp only [BitVec.extractLsb'_toNat, fw_mul]
  have ha := a.isLt; have hb := b.isLt
  have : a.toNat * b.toNat < 2^64 * 2^64 := Nat.mul_lt_mul'' ha hb
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; omega)]
  have z : (0 : BitVec 64).toNat = 0 := rfl
  rw [z, Nat.shiftRight_eq_div_pow]; omega
omit G in
theorem fw_lo (a b : BitVec 64) (h : a.toNat * b.toNat < 2 ^ 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 128 a * BitVec.setWidth 128 b)).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_setWidth, fw_mul, Nat.mod_eq_of_lt h]

set_option maxHeartbeats 16000000 in
spec_holds fwrite_spec := by
  replace hrip : f .RIP = 0x40a880#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht Hs Hos HFl Hb Hr K
  ihave #Hc := fw_code $$ Ht
  xstep Hc
  xstep Hc
  by_cases hn0 : Gr[6]! = 0
  · rw [hn0, if_pos (by decide)] at hrip
    xstep Hc
    xstep Hc with Hr (v := ra)
    · rw [hsp]; exact hdat.load8 hfit
    · rw [hsp]; simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    have hx : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rg; rw [hsp]
      · intro i hi
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rg
    iapply K $$ %f %hx [Hs Hos HFl Hb] Hr
    iexists os, pos; isplitr; · ipureintro; exact SameFds.refl _
    iframe Hs Hos HFl Hb
  rw [if_neg (by rw [beq_eq_false_iff_ne.mpr hn0]; decide)] at hrip
  ihave ⟨HL, Hs⟩ := (slots_split (a := sp - 112) (b := sp - 16) 12 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show sp - 16 + 8 = sp - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 _ w3, ptsN_eq_bytes 8 _ w5]
  have a8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [a8]; pside)
  have a16 : Gr[4]! - 8 - 8 = sp - 16 := by rw [hsp]; bv_omega
  xstep Hc with H3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [a16]; pside)
  xstep Hc
  xstep Hc
  have a24 : Gr[4]! - 8 - 8 - 8#64 = sp - 24 := by rw [hsp]; bv_omega
  have hk : fcKeep Gr (f .GPR) := by refine ⟨?_, ?_, ?_, ?_⟩ <;> rg
  have g4 : (f .GPR)[4]! = sp - 24 := by rg; exact a24
  have g3 : (f .GPR)[3]! = Gr[2]! := by rg
  have g6 : (f .GPR)[6]! = Gr[6]! := by rg
  have g7 : (f .GPR)[7]! = Gr[7]! := by rg
  have g1 : (f .GPR)[1]! = Gr[1]! := by rg
  have g2 : (f .GPR)[2]! = Gr[2]! := by rg
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave HF : fwFr sp Gr $$ [HL H3 H5]
  · isplitl [HL]; · iexact HL
    simp only [ptsN_eq_bytes]; iframe H3 H5
  xstep Hc
  xstep Hc
  by_cases hm0 : Gr[2]! = 0
  · rw [g2, hm0, if_pos (by decide)] at hrip
    iapply (fw_ret hpr' true hcfg hrip (by rw [hgpr]; exact g4) (by rw [hgpr]; exact hk) (SameFds.refl _))
      $$ Hc HF Hos HFl Hb Hr K
  rw [g2, if_neg (by rw [beq_eq_false_iff_ne.mpr hm0]; decide)] at hrip
  xstep Hc
  xstep Hc
  xstep Hc
  have l4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact g4
  have lk : fcKeep G1 (f .GPR) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have hk1 : fcKeep Gr (f .GPR) := by
    obtain ⟨a, b, c, d⟩ := lk; obtain ⟨a', b', c', d'⟩ := hk
    exact ⟨a.trans a', b.trans b', c.trans c', d.trans d'⟩
  rw [g6, g3] at hrip hgpr
  by_cases hov : Gr[6]!.toNat * Gr[2]!.toNat < 2 ^ 64
  rotate_left
  · rw [if_neg (mt (fw_hi _ _).1 hov), if_pos rfl] at hrip
    iapply (fw_ret hpr' true hcfg hrip l4 hk1 (SameFds.refl _)) $$ Hc HF Hos HFl Hb Hr K
  rw [if_pos ((fw_hi _ _).2 hov), if_neg (by decide)] at hrip
  have l5 := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  icases HF with ⟨HL, H3, H5⟩
  ihave ⟨HS, HL⟩ := (slots_split (a := sp - 112) (b := sp - 32) 10 2 (by fcoff)).1 $$ HL
  ihave ⟨⟨%wr, HR⟩, HD⟩ := slots_succ.1 $$ HL
  rw [ptsN_eq_bytes 8 _ wr]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40a8ac#64 := ⟨_, rfl⟩
  have a32 : G1[4]! - 8 = sp - 32 := by rw [g4]; fcoff
  xstep Hc with HR writes (bytesOf 8 ra1)
  all_goals try (rw [a32]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a32]
  have k6 : (f .GPR)[6]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g7
  have k7 : (f .GPR)[7]! = Gr[1]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g1
  have k2 : bs.length = (f .GPR)[2]!.toNat := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [fw_lo _ _ hov, hlen]
  have k5 : (f .GPR)[5]! = Gr[1]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g1
  have kk : fcKeep Gr (f .GPR) := by
    obtain ⟨a, b, c, d⟩ := hk
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]) <;> assumption
  have M := sw_main (E := E) (Φ := Φ) (os := os) (fd := fd) (u := u) (af := af) (pos := pos)
    (dq := dq) (p := p) (bs := bs)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hout k2 hr
  rw [k4, k6, k7, show sp - 32 - 80 = sp - 112 by fcoff] at M
  generalize hGc : f .GPR = Gc at *
  ihave HR : bytesQ (sp - 32) (.own 1) rwPerm (qword ra1) $$ [HR]
  · rw [← bytesOf_qword]; iexact HR
  iapply M $$ Ht HS Hos HFl Hb HR
  iintro %f2 %hx ⟨%os2, %pos2, %hs2, HS, Hos, HFl, Hb⟩ HR
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  rw [hra1] at hrip
  have d4 : (f2 .GPR)[4]! = sp - 24 := by rw [c4]; fcoff
  have d5 : (f2 .GPR)[5]! = Gr[1]! := by rw [cs2 5 (by decide)]; exact k5
  have hk2 : fcKeep Gr (f2 .GPR) := by
    obtain ⟨a, b, c, d⟩ := kk
    exact ⟨(cs2 12 (by decide)).trans a, (cs2 13 (by decide)).trans b,
      (cs2 14 (by decide)).trans c, (cs2 15 (by decide)).trans d⟩
  ihave HR : slots (sp - 32) 1 $$ [HR]
  · iapply slots_of_ptsN; rw [ptsN_eq_bytes, bytesOf_qword]; iexact HR
  ihave HR := slots_cat (a := sp - 32) 1 1 (by fcoff) $$ HR HD
  ihave HS : slots (sp - 112) 12 $$ [HS HR]
  · iapply slots_cat (a := sp - 112) 10 2 (by fcoff) $$ HS HR
  iapply (fw_tail hpr' hcfg hrip d4 d5 hk2 hs2 hout) $$ Ht [HS H3 H5] Hos HFl Hb Hr [K]
  · isplitl [HS]; · iexact HS
    iframe H3 H5
  · iexact K

end SafeJIT.X86.Sep
