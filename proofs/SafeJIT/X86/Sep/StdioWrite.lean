/-
`__stdio_write` (`0x40a450`, `src/libc/stdio.c`) in the x86 separation logic: append
`p[0..n)` to the stream's buffer byte by byte, calling `flush_buf` when it is full.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.FlushBuf

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS Fd)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The bytes of `__stdio_write`, `0x40a450`–`0x40a4b0`. -/
def swCode : List Byte :=
  [0x48, 0x85, 0xd2, 0x74, 0x5b, 0x41, 0x54, 0x4c, 0x8d, 0x24, 0x16, 0x55, 0x48, 0x89, 0xfd, 0x53,
   0x48, 0x89, 0xf3, 0x48, 0x8b, 0x4f, 0x10, 0xeb, 0x21, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x8d, 0x48, 0x01, 0x48, 0x83, 0xc3, 0x01, 0x48, 0x89, 0x4d, 0x10, 0x0f, 0xb6, 0x73, 0xff,
   0x40, 0x88, 0x74, 0x05, 0x18, 0x4c, 0x39, 0xe3, 0x74, 0x1e, 0x48, 0x89, 0xc8, 0x48, 0x81, 0xf9,
   0x00, 0x10, 0x00, 0x00, 0x75, 0xda, 0x48, 0x89, 0xef, 0xe8, 0x32, 0xff, 0xff, 0xff, 0x48, 0x8b,
   0x45, 0x10, 0xeb, 0xcc, 0x0f, 0x1f, 0x40, 0x00, 0x5b, 0x5d, 0x41, 0x5c, 0xc3, 0x0f, 0x1f, 0x00,
   0xc3]

variable [G : EngineGS]

theorem sw_code : textCode ⊢ codeAt 0x40a450#64 swCode := textCode_code (by decide +kernel)

/-- `__stdio_write`'s saved registers and the stack below them. -/
abbrev swFr (sp : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(slots (sp - 80) 7 ∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! ∗
    ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! ∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]!)

/-- `__stdio_write`'s return. -/
abbrev swrK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (os0 : OS) (fp : Addr) (fd u af : BitVec 32) (src : Addr)
    (dq : DFrac) (p : Perm) (bs : List Byte) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun _ => iprop(∃ os' pos', ⌜SameFds os0 os'⌝ ∗ slots (sp - 80) 10 ∗
    osIs os' ∗ fileAt fp fd u af pos' ∗ bytesQ src dq p bs))

theorem sw_slots {sp : Addr} {a b c : BitVec 64} :
    ⊢ slots (sp - 80) 7 -∗ bytesAt (sp - 24) rwPerm (bytesOf 8 a) -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 b) -∗
      bytesAt (sp - 8) rwPerm (bytesOf 8 c) -∗ slots (sp - 80) 10 := by
  iintro HL Ha Hb Hc
  simp only [← ptsN_eq_bytes]
  ihave Ha := slots_of_ptsN $$ Ha
  ihave Hb := slots_of_ptsN $$ Hb
  ihave Hc := slots_of_ptsN $$ Hc
  ihave H := slots_cat (a := sp - 16) 1 1 (by bv_omega) $$ Hb Hc
  ihave H := slots_cat (a := sp - 24) 1 2 (by bv_omega) $$ Ha H
  iapply slots_cat (a := sp - 80) 7 3 (by bv_omega) $$ HL H

/-- The loop at `0x40a48a`, with `i < n` bytes appended and `q` bytes buffered. -/
abbrev swLoop (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (os0 : OS) (fp : Addr) (fd u af : BitVec 32) (src : Addr)
    (dq : DFrac) (p : Perm) (bs : List Byte) : IP :=
  iprop(∀ (f : Regs) (os : OS) (i q : Nat), ⌜Cfg f ∧ f .RIP = 0x40a48a#64 ∧ (f .GPR)[4]! = sp - 24 ∧
      (f .GPR)[3]! = src + BitVec.ofNat 64 i ∧ (f .GPR)[12]! = src + BitVec.ofNat 64 bs.length ∧
      (f .GPR)[5]! = fp ∧ (f .GPR)[1]! = BitVec.ofNat 64 q ∧ flKeep Gr (f .GPR) ∧ SameFds os0 os ∧
      i < bs.length ∧ q ≤ 4096⌝ -∗
    swFr sp Gr -∗ osIs os -∗ fileAt fp fd u af q -∗ bytesQ src dq p bs -∗ bytesQ sp dq' pm' (qword ra) -∗
    swrK E Φ sp ra dq' pm' Gr os0 fp fd u af src dq p bs -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

omit G in
theorem sw_d {src : Addr} {i n : Nat} (hn : n < 2 ^ 64) (hi : i < n) :
    src + BitVec.ofNat 64 i + 1#64 - (src + BitVec.ofNat 64 n) = 0 ↔ i + 1 = n := by
  constructor
  · intro h; bv_omega
  · intro h; subst h; bv_omega

omit G in
theorem sw_succ {src : Addr} {i : Nat} : src + BitVec.ofNat 64 i + 1#64 = src + BitVec.ofNat 64 (i + 1) := by
  bv_omega

section sw
variable {E : CoPset} {Φ : Byte → IP} {sp ra fp src : Addr} {dq' dq : DFrac} {pm' p : Perm}
  {Gr : Vector (BitVec 64) 16} {os0 : OS} {fd u af : BitVec 32} {bs : List Byte}

set_option maxHeartbeats 4000000 in
/-- `0x40a4a8`: restore the saved registers and return. -/
theorem sw_exit (hpr' : pm'.r = true) {f : Regs} {os : OS} {q : Nat} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40a4a8#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hk : flKeep Gr (f .GPR)) (hs : SameFds os0 os) :
    ⊢ codeAt 0x40a450#64 swCode -∗ swFr sp Gr -∗ osIs os -∗ fileAt fp fd u af q -∗ bytesQ src dq p bs -∗
      bytesQ sp dq' pm' (qword ra) -∗ swrK E Φ sp ra dq' pm' Gr os0 fp fd u af src dq p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc ⟨HL, H3, H5, H12⟩ Hos HF Hb Hr K
  generalize hG : f .GPR = G0 at *
  simp only [ptsN_eq_bytes]
  xstep Hc with H3 (v := Gr[3]!)
  all_goals try (simp only [h4]; pside)
  have a16 : G0[4]! + 8 = sp - 16 := by rw [h4]; bv_omega
  have a8 : G0[4]! + 8 + 8 = sp - 8 := by rw [h4]; bv_omega
  have a0 : G0[4]! + 8 + 8 + 8 = sp := by rw [h4]; bv_omega
  xstep Hc with H5 (v := Gr[5]!)
  all_goals try (simp only [a16]; pside)
  xstep Hc with H12 (v := Gr[12]!)
  all_goals try (simp only [a8]; pside)
  xstep Hc with Hr (v := ra)
  · rw [a0]; exact hdat.load8 hfit
  · rw [a0]; simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hx : XRet Gr sp ra f := by
    obtain ⟨hk13, hk14, hk15⟩ := hk
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rg; rw [a0]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rg; try assumption)
  iapply K $$ %f %hx [HL H3 H5 H12 Hos HF Hb] Hr
  iexists os, q; isplitr; · ipureintro; exact hs
  iframe Hos HF Hb
  iapply sw_slots $$ HL H3 H5 H12

set_option maxHeartbeats 8000000 in
/-- `0x40a470`: append byte `i` at buffer position `q < 4096`, then loop or return. -/
theorem sw_store (hpr' : pm'.r = true) (hpr : p.r = true) {f : Regs} {os : OS} {i q : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40a470#64) (h4 : (f .GPR)[4]! = sp - 24)
    (h3 : (f .GPR)[3]! = src + BitVec.ofNat 64 i) (h12 : (f .GPR)[12]! = src + BitVec.ofNat 64 bs.length)
    (h5 : (f .GPR)[5]! = fp) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 q) (hk : flKeep Gr (f .GPR))
    (hs : SameFds os0 os) (hi : i < bs.length) (hq : q < 4096) (hn : bs.length < 2 ^ 64) :
    ⊢ codeAt 0x40a450#64 swCode -∗ swLoop E Φ sp ra dq' pm' Gr os0 fp fd u af src dq p bs -∗
      swFr sp Gr -∗ osIs os -∗ fileAt fp fd u af q -∗ bytesQ src dq p bs -∗
      bytesQ sp dq' pm' (qword ra) -∗ swrK E Φ sp ra dq' pm' Gr os0 fp fd u af src dq p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc L HF Hos ⟨%hfp, Hfd, Hu, Haf, ⟨%e, Herr⟩, Hpos, Hbuf⟩ Hb Hr K
  unfold anyBytes
  icases Hbuf with ⟨%buf, %hbl, Hbuf⟩
  generalize hG : f .GPR = G0 at *
  subst h5
  xstep Hc
  xstep Hc
  simp only [ptsN_eq_bytes]
  have h0q : G0[0]! + 1#64 = BitVec.ofNat 64 (q + 1) := by rw [h0]; bv_omega
  xstep Hc with Hpos writes (bytesOf 8 (BitVec.ofNat 64 (q + 1)))
  all_goals try (rw [h0q]; pside)
  all_goals try pside
  have a1 : G0[3]! + 1#64 + 18446744073709551615#64 = src + BitVec.ofNat 64 i := by rw [h3]; bv_omega
  xstep Hc with Hb (v := bs.getD i 0)
  · rw [a1]; exact (huser i hi).canonical
  · rw [a1]; exact hdat.load1 hi
  · rw [a1]; exact hdat.readable hfit hpr (by omega)
  have a2 : G0[5]! + G0[0]! + 24#64 = G0[5]! + 24 + BitVec.ofNat 64 q := by rw [h0]; bv_omega
  xstep Hc with Hbuf writes (buf.set q (bs.getD i 0))
  all_goals try rw [a2]
  · exact (huser q (by omega)).canonical
  · exact hdat.readable hfit rfl (by omega)
  · exact hdat.writable hfit rfl (by omega)
  · exact writes_store1 (by omega) _
  · exact hdat.store1 (by omega) (by omega) _
  all_goals try (simp; done)
  xstep Hc
  xstep Hc
  rw [h3, h12] at hrip
  have hk1 : flKeep Gr (f .GPR) := by flkeep
  ihave HFl : fileAt G0[5]! fd u af (q + 1) $$ [Hfd Hu Haf Herr Hpos Hbuf]
  · iapply fl_file ⟨hfp.1, hfp.2.1, by omega⟩ (by simp [hbl]) $$ Hfd Hu Haf Herr Hpos Hbuf
  by_cases hl : i + 1 = bs.length
  · rw [(sw_d hn hi).2 hl, if_pos (by decide)] at hrip
    iapply (sw_exit hpr' hcfg hrip (by rg; exact h4) hk1 hs) $$ Hc HF Hos HFl Hb Hr K
  rw [beq_eq_false_iff_ne.mpr (fun h => hl ((sw_d hn hi).1 h)), if_neg (by decide)] at hrip
  have hpre : Cfg f ∧ f .RIP = 0x40a48a#64 ∧ (f .GPR)[4]! = sp - 24 ∧
      (f .GPR)[3]! = src + BitVec.ofNat 64 (i + 1) ∧ (f .GPR)[12]! = src + BitVec.ofNat 64 bs.length ∧
      (f .GPR)[5]! = G0[5]! ∧ (f .GPR)[1]! = BitVec.ofNat 64 (q + 1) ∧ flKeep Gr (f .GPR) ∧
      SameFds os0 os ∧ i + 1 < bs.length ∧ q + 1 ≤ 4096 := by
    refine ⟨hcfg, hrip, by rg; exact h4, ?_, by rg; exact h12, by rg, by rg; exact h0q, hk1, hs,
      by omega, by omega⟩
    rg; rw [h3, sw_succ]
  iapply L $$ %f %os %(i + 1) %(q + 1) %hpre HF Hos HFl Hb Hr K

set_option maxHeartbeats 16000000 in
/-- The loop at `0x40a48a`: flush a full buffer, then append the next byte. -/
theorem sw_loop (hpr' : pm'.r = true) (hpr : p.r = true) (hout : OutFd os0 fd) (hn : bs.length < 2 ^ 64) :
    ⊢ textCode -∗ swLoop E Φ sp ra dq' pm' Gr os0 fp fd u af src dq p bs := by
  iintro #Ht
  ihave #Hc := sw_code $$ Ht
  iloeb as IH
  iintro %f %os %i %q %⟨hcfg, hrip, h4, h3, h12, h5, h1, hk, hs, hi, hq⟩ HF Hos HFl Hb Hr K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have hk1 : flKeep Gr (f .GPR) := by flkeep
  rw [h1] at hrip
  by_cases hq4 : q = 4096
  rotate_left
  · rw [if_pos (by rw [beq_eq_false_iff_ne.mpr (by bv_omega)]; decide)] at hrip
    iapply (sw_store hpr' hpr hcfg hrip (by rg; exact h4) (by rg; exact h3) (by rg; exact h12)
      (by rg; exact h5) (by rg; exact h1) hk1 hs hi (by omega) hn) $$ Hc IH HF Hos HFl Hb Hr K
  subst hq4
  rw [if_neg (by decide)] at hrip
  icases HF with ⟨HL, H3, H5, H12⟩
  ihave ⟨HL, H0⟩ := (slots_split (a := sp - 80) (b := sp - 32) 6 1 (by bv_omega)).1 $$ HL
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ H0
  rw [ptsN_eq_bytes 8 _ w0]
  have g4 : (f .GPR)[4]! = sp - 24 := by rg; exact h4
  have g3 : (f .GPR)[3]! = src + BitVec.ofNat 64 i := by rg; exact h3
  have g12 : (f .GPR)[12]! = src + BitVec.ofNat 64 bs.length := by rg; exact h12
  have g5 : (f .GPR)[5]! = fp := by rg; exact h5
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40a49e#64 := ⟨_, rfl⟩
  have a32 : G1[4]! - 8 = sp - 32 := by rw [g4]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [a32]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a32]
  have k7 : (f .GPR)[7]! = fp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g5]
  have M := flush_buf_spec (E := E) (Φ := Φ) (os := os) (fd := fd) (u := u) (af := af) (pos := 4096)
    (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (fun _ => hout.of_same hs)
  rw [k4, k7, show sp - 32 - 48 = sp - 80 by bv_omega] at M
  have cs : ∀ j ∈ calleeSaved, (f .GPR)[j]! = G1[j]! := by
    intro j hj; simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  generalize hGc : f .GPR = Gc at *
  ihave H0 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply M $$ Ht HL Hos HFl H0
  iintro %f2 %hx ⟨%os2, %hs2, HL, Hos, HFl⟩ H0
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  have c : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = G1[j]! := fun j hj => (cs2 j hj).trans (cs j hj)
  rw [hra1] at hrip
  have hk2 : flKeep Gr (f2 .GPR) := by
    obtain ⟨hk13, hk14, hk15⟩ := hk1
    refine ⟨?_, ?_, ?_⟩
    · rw [c 13 (by decide)]; exact hk13
    · rw [c 14 (by decide)]; exact hk14
    · rw [c 15 (by decide)]; exact hk15
  have d4 : (f2 .GPR)[4]! = sp - 24 := by rw [c4]; bv_omega
  have d3 : (f2 .GPR)[3]! = src + BitVec.ofNat 64 i := by rw [c 3 (by decide)]; exact g3
  have d12 : (f2 .GPR)[12]! = src + BitVec.ofNat 64 bs.length := by rw [c 12 (by decide)]; exact g12
  have d5 : (f2 .GPR)[5]! = fp := by rw [c 5 (by decide)]; exact g5
  clear c cs cs2 hgpr k4 k7 c4 hk1 hG1 hGc
  generalize hG2 : f2 .GPR = G2 at *
  icases HFl with ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  rw [ptsN_eq_bytes 8 _ (BitVec.ofNat 64 0)]
  xstep Hc with Hpos (v := BitVec.ofNat 64 0)
  all_goals try (rw [d5]; pside)
  xstep Hc
  have hk3 : flKeep Gr (f2 .GPR) := by have hk := hk2; flkeep
  ihave H0 : slots (sp - 32) 1 $$ [H0]
  · iapply slots_of_ptsN; rw [ptsN_eq_bytes, bytesOf_qword]; iexact H0
  ihave HF : swFr sp Gr $$ [HL H0 H3 H5 H12]
  · simp only [swFr, ptsN_eq_bytes]
    iframe H3 H5 H12
    iapply slots_cat (a := sp - 80) 6 1 (by bv_omega) $$ HL H0
  iapply (sw_store (q := 0) hpr' hpr hcfg hrip (by rg; exact d4) (by rg; exact d3)
    (by rg; exact d12) (by rg; exact d5) (by rg)
    hk3 (hs.trans hs2) hi (by omega) hn) $$ Hc IH HF Hos [Hfd Hu Haf Herr Hpos Hbuf] Hb Hr K
  simp only [fileAt, ptsN_eq_bytes]
  iframe Hfd Hu Haf Herr Hpos Hbuf; ipureintro; exact hfp

end sw

set_option maxHeartbeats 8000000 in
/-- `__stdio_write` when the source bytes are readable. -/
theorem sw_main {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {fd u af : BitVec 32} {pos : Nat} {dq : DFrac} {p : Perm} {bs : List Byte} (hcfg : Cfg f)
    (hrip : f .RIP = &__stdio_write#64) (hpr' : pm'.r = true) (hout : OutFd os fd)
    (hlen : bs.length = (f .GPR)[2]!.toNat) (hpr : p.r = true) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 80) 10 -∗ osIs os -∗ fileAt (f .GPR)[7]! fd u af pos -∗ bytesQ (f .GPR)[6]! dq p bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(∃ os' pos', ⌜SameFds os os'⌝ ∗ slots ((f .GPR)[4]! - 80) 10 ∗ osIs os' ∗ fileAt (f .GPR)[7]! fd u af pos' ∗ bytesQ (f .GPR)[6]! dq p bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  replace hrip : f .RIP = 0x40a450#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  have hn : bs.length < 2 ^ 64 := hlen ▸ Gr[2]!.isLt
  iintro #Ht Hs Hos HFl Hb Hr K
  ihave #Hc := sw_code $$ Ht
  xstep Hc
  xstep Hc
  by_cases h0 : bs.length = 0
  · have e0 : Gr[2]! = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hlen, h0]; rfl)
    rw [e0, if_pos (by decide)] at hrip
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
    iexists os, pos; iframe Hs Hos HFl Hb; ipureintro; exact SameFds.refl os
  rw [beq_eq_false_iff_ne.mpr (fun h => h0 (by rw [hlen, h]; rfl)), if_neg (by decide)] at hrip
  ihave ⟨HL, Hs⟩ := (slots_split (a := sp - 80) (b := sp - 24) 7 3 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w12, H12⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 _ w3, ptsN_eq_bytes 8 _ w5, ptsN_eq_bytes 8 _ w12]
  xstep Hc with H12 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp]; pside)
  xstep Hc
  have a16 : Gr[4]! - 8 - 8 = sp - 16 := by rw [hsp]; bv_omega
  xstep Hc with H5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [a16]; pside)
  xstep Hc
  have a24 : Gr[4]! - 8 - 8 - 8 = sp - 24 := by rw [hsp]; bv_omega
  xstep Hc with H3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [a24]; pside)
  xstep Hc
  icases HFl with ⟨%hfa, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  rw [ptsN_eq_bytes 8 _ (BitVec.ofNat 64 pos)]
  xstep Hc with Hpos (v := BitVec.ofNat 64 pos)
  all_goals try pside
  xstep Hc
  have e2 : BitVec.ofNat 64 bs.length = Gr[2]! := by rw [hlen]; simp
  have hpre : Cfg f ∧ f .RIP = 0x40a48a#64 ∧ (f .GPR)[4]! = sp - 24 ∧
      (f .GPR)[3]! = Gr[6]! + BitVec.ofNat 64 0 ∧ (f .GPR)[12]! = Gr[6]! + BitVec.ofNat 64 bs.length ∧
      (f .GPR)[5]! = Gr[7]! ∧ (f .GPR)[1]! = BitVec.ofNat 64 pos ∧ flKeep Gr (f .GPR) ∧
      SameFds os os ∧ 0 < bs.length ∧ pos ≤ 4096 := by
    refine ⟨hcfg, hrip, ?_, ?_, ?_, ?_, ?_, ?_, SameFds.refl os, by omega, hfa.2.2⟩
    · rg; exact a24
    · rg; simp
    · rg; rw [e2]
    · rg
    · rg
    · refine ⟨?_, ?_, ?_⟩ <;> rg
  ihave L := sw_loop (E := E) (Φ := Φ) (sp := sp) (ra := ra) (dq' := dq') (Gr := Gr) (fd := fd) (u := u)
    (af := af) (fp := Gr[7]!) (src := Gr[6]!) (dq := dq) (bs := bs) hpr' hpr hout hn $$ Ht
  iapply L $$ %f %os %0 %pos %hpre [HL H3 H5 H12] Hos [Hfd Hu Haf Herr Hpos Hbuf] Hb Hr K
  · simp only [swFr, ptsN_eq_bytes]; iframe HL H3 H5 H12
  · simp only [fileAt, ptsN_eq_bytes]; iframe Hfd Hu Haf Herr Hpos Hbuf; ipureintro; exact hfa

spec_holds stdio_write_spec :=
  sw_main hcfg hrip hpr' hout hlen hr

end SafeJIT.X86.Sep
