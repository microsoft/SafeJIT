/-
`fflush` (`0x40a4c0`) and `exit` (`0x40b830`, `src/libc/stdio.c`, `src/libc/exit.c`) in the
x86 separation logic.  `fflush(NULL)` flushes `stdout` and `stderr`; `exit` does that and
then calls `_Exit`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.FlushBuf
import SafeJIT.X86.Sep.Exit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS Fd)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The bytes of `fflush`, `0x40a4c0`–`0x40a4fc`. -/
def fflCode : List Byte :=
  [0x53, 0x48, 0x85, 0xff, 0x74, 0x1a, 0x48, 0x89, 0xfb, 0xe8, 0x02, 0xff, 0xff, 0xff, 0x8b, 0x43,
   0x0c, 0x5b, 0xf7, 0xd8, 0x19, 0xc0, 0xc3, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x8b, 0x3d, 0xa1, 0x7c, 0x01, 0x00, 0xe8, 0xe4, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x3d, 0x8d,
   0x7c, 0x01, 0x00, 0xe8, 0xd8, 0xfe, 0xff, 0xff, 0x31, 0xc0, 0x5b, 0xc3]

/-- The bytes of `exit`, `0x40b830`–`0x40b841`. -/
def exCode : List Byte :=
  [0x53, 0x89, 0xfb, 0x31, 0xff, 0xe8, 0x86, 0xec, 0xff, 0xff, 0x89, 0xdf, 0xe8, 0xcf, 0xff, 0xff,
   0xff]

variable [G : EngineGS]

theorem ffl_code : textCode ⊢ codeAt 0x40a4c0#64 fflCode := textCode_code (by decide +kernel)
theorem ex_code : textCode ⊢ codeAt 0x40b830#64 exCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 8000000 in
spec_holds fflush_spec := by
  replace hrip : f .RIP = 0x40a4c0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht Hs Hos HFl Hr K
  ihave #Hc := ffl_code $$ Ht
  ihave ⟨HL, Hs⟩ := (slots_split (a := sp - 64) (b := sp - 16) 6 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show sp - 16 + 8 = sp - 8 by bv_omega, ptsN_eq_bytes 8 _ w0, ptsN_eq_bytes 8 _ w3]
  xstep Hc with H3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp]; pside)
  xstep Hc
  xstep Hc
  rw [beq_eq_false_iff_ne.mpr hf, if_neg (by decide)] at hrip
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40a4ce#64 := ⟨_, rfl⟩
  have a16 : Gr[4]! - 8 - 8 = sp - 16 := by rw [hsp]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [a16]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a16]
  have k7 : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := flush_buf_spec (E := E) (Φ := Φ) (os := os) (fd := fd) (u := u) (af := af) (pos := pos)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl hout
  rw [k4, k7, show sp - 16 - 48 = sp - 64 by bv_omega] at M
  have cs : ∀ j ∈ calleeSaved, (f .GPR)[j]! = if j = 3 then Gr[7]! else Gr[j]! := by
    intro j hj; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl)
  generalize hGc : f .GPR = Gc at *
  ihave H0 : bytesQ (sp - 16) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply M $$ Ht HL Hos HFl H0
  iintro %f2 %hx ⟨%os2, %hs2, HL, Hos, HFl⟩ H0
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  have c : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = if j = 3 then Gr[7]! else Gr[j]! :=
    fun j hj => (cs2 j hj).trans (cs j hj)
  rw [hra1] at hrip
  have d3 : (f2 .GPR)[3]! = Gr[7]! := c 3 (by decide)
  clear cs cs2 hgpr k4 k7 hGc
  generalize hG2 : f2 .GPR = G2 at *
  icases HFl with ⟨%hfp, Hfd, Hu, Haf, ⟨%e, Herr⟩, Hpos, Hbuf⟩
  rw [ptsN_eq_bytes 4 _ e]
  xstep Hc with Herr (v := e)
  all_goals try (rw [d3]; pside)
  have a8 : G2[4]! = sp - 8 := by rw [c4]; bv_omega
  xstep Hc with H3 (v := Gr[3]!)
  all_goals try (rw [a8]; pside)
  xstep Hc
  xstep Hc
  have a0 : G2[4]! + 8 = sp := by rw [a8]; bv_omega
  xstep Hc with Hr (v := ra)
  · rw [a0]; exact hdat.load8 hfit
  · rw [a0]; simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hx : XRet Gr sp ra f2 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rg; rw [a0]
    · intro i hi
      have ci := c i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rg; try simpa using ci)
  iapply K $$ %f2 %hx [HL H0 H3 Hos Hfd Hu Haf Herr Hpos Hbuf] Hr
  iexists os2; isplitr; · ipureintro; exact hs2
  ihave H0 : slots (sp - 16) 1 $$ [H0]
  · iapply slots_of_ptsN; rw [ptsN_eq_bytes, bytesOf_qword]; iexact H0
  ihave H3 : slots (sp - 8) 1 $$ [H3]
  · iapply slots_of_ptsN; rw [ptsN_eq_bytes]; iexact H3
  ihave H0 := slots_cat (a := sp - 16) 1 1 (by bv_omega) $$ H0 H3
  isplitl [HL H0]; · iapply slots_cat (a := sp - 64) 6 2 (by bv_omega) $$ HL H0
  iframe Hos
  simp only [fileAt, ptsN_eq_bytes]
  iframe Hfd Hu Haf Hpos Hbuf
  isplitr; · ipureintro; exact hfp
  iexists e; rw [ptsN_eq_bytes]; iexact Herr

set_option maxHeartbeats 16000000 in
/-- `fflush(NULL)`: flush `stdout` and `stderr`. -/
theorem ff_null {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} (hcfg : Cfg f) (hrip : f .RIP = 0x40a4c0#64) (hpr' : pm'.r = true) (h7 : (f .GPR)[7]! = 0) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 64) 8 -∗ osIs os -∗ stdStreams os -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(∃ os', slots ((f .GPR)[4]! - 64) 8 ∗
        osIs os' ∗ stdStreams os')) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hst⟩ Hr K
  obtain ⟨hoo, hoe, hpo0, hpe0⟩ := hst
  ihave #Hc := ffl_code $$ Ht
  ihave ⟨HL, Hs⟩ := (slots_split (a := sp - 64) (b := sp - 16) 6 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show sp - 16 + 8 = sp - 8 by bv_omega, ptsN_eq_bytes 8 _ w0, ptsN_eq_bytes 8 _ w3]
  xstep Hc with H3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp]; pside)
  xstep Hc
  xstep Hc
  rw [h7, if_pos (by decide)] at hrip
  rw [ptsN_eq_bytes 8 &stdout#64]
  xstep Hc with Hpo (v := po)
  all_goals try mside
  have a8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  have g7 : (f .GPR)[7]! = po := by rg
  have g4 : (f .GPR)[4]! = sp - 8 := by rg; exact a8
  have g3 : ∀ j ∈ calleeSaved, (f .GPR)[j]! = Gr[j]! := by
    intro j hj; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rg
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- call flush_buf(stdout)
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40a4ec#64 := ⟨_, rfl⟩
  have a16 : G1[4]! - 8 = sp - 16 := by rw [g4]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [a16]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = sp - 16 := by rg; exact a16
  have k7 : (f .GPR)[7]! = po := by rg; exact g7
  have M := flush_buf_spec (E := E) (Φ := Φ) (os := os) (fd := fo) (u := uo) (af := ao) (pos := qo)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (fun _ => hoo)
  rw [k4, k7, show sp - 16 - 48 = sp - 64 by bv_omega] at M
  have cs : ∀ j ∈ calleeSaved, (f .GPR)[j]! = Gr[j]! := by
    intro j hj; rw [← g3 j hj]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rg
  generalize hGc : f .GPR = Gc at *
  ihave H0 : bytesQ (sp - 16) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply M $$ Ht HL Hos HFo H0
  iintro %f2 %hx ⟨%os1, %hs1, HL, Hos, HFo⟩ H0
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  have c : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = Gr[j]! := fun j hj => (cs2 j hj).trans (cs j hj)
  rw [hra1] at hrip
  clear cs cs2 g3 hgpr k4 k7 hGc hG1
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 &stderr#64]
  xstep Hc with Hpe (v := pe)
  all_goals try mside
  -- call flush_buf(stderr)
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40a4f8#64 := ⟨_, rfl⟩
  have b16 : G2[4]! - 8 = sp - 16 := by rw [c4]; bv_omega
  ihave H0 : bytesAt (sp - 16) rwPerm (bytesOf 8 ra1) $$ [H0]
  · rw [bytesOf_qword]; iexact H0
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [b16]; subst hra2; pside)
  have k4 : (f2 .GPR)[4]! = sp - 16 := by rg; exact b16
  have k7 : (f2 .GPR)[7]! = pe := by rg
  have M := flush_buf_spec (E := E) (Φ := Φ) (os := os1) (fd := fe) (u := ue) (af := ae) (pos := qe)
    (ra := ra2) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (fun _ => hoe.of_same hs1)
  rw [k4, k7, show sp - 16 - 48 = sp - 64 by bv_omega] at M
  have cs : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = Gr[j]! := by
    intro j hj; rw [← c j hj]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rg
  generalize hGc : f2 .GPR = Gc at *
  ihave H0 : bytesQ (sp - 16) (.own 1) rwPerm (qword ra2) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply M $$ Ht HL Hos HFe H0
  iintro %f3 %hx ⟨%os2, %hs2, HL, Hos, HFe⟩ H0
  clear M
  obtain ⟨hcfg, hrip, d4, cs2⟩ := hx
  have d : ∀ j ∈ calleeSaved, (f3 .GPR)[j]! = Gr[j]! := fun j hj => (cs2 j hj).trans (cs j hj)
  rw [hra2] at hrip
  clear cs cs2 c hgpr k4 k7 hGc hG2
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  have a8' : G3[4]! = sp - 8 := by rw [d4]; bv_omega
  xstep Hc with H3 (v := Gr[3]!)
  all_goals try (rw [a8']; pside)
  have a0 : G3[4]! + 8 = sp := by rw [a8']; bv_omega
  xstep Hc with Hr (v := ra)
  · rw [a0]; exact hdat.load8 hfit
  · rw [a0]; simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hx : XRet Gr sp ra f3 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rg; rw [a0]
    · intro i hi
      have ci := d i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rg; try exact ci)
  iapply K $$ %f3 %hx [HL H0 H3 Hos Hpo Hpe HFo HFe] Hr
  iexists os2
  ihave H0 : slots (sp - 16) 1 $$ [H0]
  · iapply slots_of_ptsN; rw [ptsN_eq_bytes, bytesOf_qword]; iexact H0
  ihave H3 : slots (sp - 8) 1 $$ [H3]
  · iapply slots_of_ptsN; rw [ptsN_eq_bytes]; iexact H3
  ihave H0 := slots_cat (a := sp - 16) 1 1 (by bv_omega) $$ H0 H3
  isplitl [HL H0]; · iapply slots_cat (a := sp - 64) 6 2 (by bv_omega) $$ HL H0
  iframe Hos
  iexists po, pe, fo, uo, ao, fe, ue, ae, 0, 0
  rw [ptsN_eq_bytes 8 &stdout#64 po, ptsN_eq_bytes 8 &stderr#64 pe]
  iframe Hpo Hpe HFo HFe
  ipureintro; exact ⟨(hoo.of_same hs1).of_same hs2, (hoe.of_same hs1).of_same hs2, hpo0, hpe0⟩

omit G in
theorem ex_w8 (x : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x)))).setWidth 8 =
      x.setWidth 8 := by
  ext i hi; simp [BitVec.getElem_setWidth]

set_option maxHeartbeats 8000000 in
spec_holds libc_exit_spec := by
  replace hrip : f .RIP = 0x40b830#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht Hs Hos Hst HΦ
  ihave #Hc := ex_code $$ Ht
  ihave ⟨HL, Hs⟩ := (slots_split (a := sp - 80) (b := sp - 16) 8 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show sp - 16 + 8 = sp - 8 by bv_omega, ptsN_eq_bytes 8 _ w0, ptsN_eq_bytes 8 _ w3]
  xstep Hc with H3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp]; pside)
  have e0 := hgpr
  xstep Hc
  simp (disch := decide) only [gpr32, e0, vector_set!_getElem!_ne] at hgpr
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40b83a#64 := ⟨_, rfl⟩
  have a16 : Gr[4]! - 8 - 8 = sp - 16 := by rw [hsp]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [a16]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = sp - 16 := by rg; exact a16
  have k7 : (f .GPR)[7]! = 0 := by rg; rfl
  have k3 : (f .GPR)[3]! = BitVec.setWidth 64 (BitVec.setWidth 32 Gr[7]!) := by rg
  have M := ff_null (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl k7
  rw [k4, show sp - 16 - 64 = sp - 80 by bv_omega] at M
  generalize hGc : f .GPR = Gc at *
  ihave H0 : bytesQ (sp - 16) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply M $$ Ht HL Hos Hst H0
  iintro %f2 %hx ⟨%os2, HL, Hos, Hst⟩ H0
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  have c3 : (f2 .GPR)[3]! = BitVec.setWidth 64 (BitVec.setWidth 32 Gr[7]!) := (cs2 3 (by decide)).trans k3
  rw [hra1] at hrip
  generalize hG2 : f2 .GPR = G2 at *
  have e2 := hG2
  xstep Hc
  simp (disch := decide) only [gpr32, e2] at hgpr
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40b841#64 := ⟨_, rfl⟩
  have b16 : G2[4]! - 8 = sp - 16 := by rw [c4]; bv_omega
  ihave H0 : bytesAt (sp - 16) rwPerm (bytesOf 8 ra1) $$ [H0]
  · rw [bytesOf_qword]; iexact H0
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rg; rw [b16]; subst hra2; pside)
  all_goals try (rw [b16]; subst hra2; pside)
  have k7' : (f2 .GPR)[7]!.setWidth 8 = Gr[7]!.setWidth 8 := by
    rg; rw [c3]; exact ex_w8 _
  iapply exit_spec (E := E) (Φ := Φ) hcfg hrip $$ Ht
  rw [k7']; iexact HΦ

end SafeJIT.X86.Sep
