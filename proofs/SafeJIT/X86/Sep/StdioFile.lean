/-
`ftell` (`0x40ab80`), `fseek` (`0x40ab30`), `fclose` (`0x40aad0`) and `fread`
(`0x40a8f0`, `src/libc/stdio.c`) in the x86 separation logic: the regular-file side of
the stdio layer, through `__syscall` and `__syscall_ret`.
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

theorem sf_only_refl (os : OS) (fd : BitVec 32) : OnlyFd os os fd := ⟨rfl, fun _ _ => rfl⟩

theorem sf_only_trans {os os' os'' : OS} {fd : BitVec 32} (h : OnlyFd os os' fd)
    (h' : OnlyFd os' os'' fd) : OnlyFd os os'' fd :=
  ⟨h'.1.trans h.1, fun j hj => (h'.2 j hj).trans (h.2 j hj)⟩

theorem sf_seeked_refl {os : OS} {fd : BitVec 32} (h : FileFd os fd) : SeekedFd os os fd :=
  ⟨sf_only_refl _ _, h⟩

theorem sf_seeked_trans {os os' os'' : OS} {fd : BitVec 32} (h : SeekedFd os os' fd)
    (h' : SeekedFd os' os'' fd) : SeekedFd os os'' fd := ⟨sf_only_trans h.1 h'.1, h'.2⟩

theorem sf_same_seeked {os os' : OS} {fd : BitVec 32} (h : SameFds os os') (hf : FileFd os fd) :
    SeekedFd os os' fd := by
  obtain ⟨cs, off, hc⟩ := hf
  exact ⟨⟨h.2, fun j _ => by rw [h.1]⟩, cs, off, by rw [h.1]; exact hc⟩

theorem sf_lseek {os os' : OS} {fd : BitVec 32} {wh : Nat} {o v : BitVec 64}
    (hf : FileFd os fd) (h : LseekRes os (fd.signExtend 64).toNat wh o v os') : SeekedFd os os' fd := by
  rcases h with ⟨_, rfl⟩ | ⟨cs, off, _, base, _, _, _, rfl⟩
  · exact sf_seeked_refl hf
  · exact ⟨⟨rfl, fun j hj => by simp [SafeJIT.Proc.Sys.updFd, hj]⟩, cs, (base + o.toInt).toNat, by simp [SafeJIT.Proc.Sys.updFd]⟩

theorem sf_close {os os' : OS} {fd : BitVec 32} {v : BitVec 64}
    (h : CloseRes os (fd.signExtend 64).toNat v os') : OnlyFd os os' fd := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact sf_only_refl _ _
  · exact ⟨rfl, fun j hj => by simp [SafeJIT.Proc.Sys.updFd, hj]⟩

theorem sf_s8 (x : BitVec 64) : x - 8 - 8 = x - 16 := by bv_omega
theorem sf_s16 (x : BitVec 64) : x - 16 - 8 = x - 24 := by bv_omega
theorem sf_s24 (x : BitVec 64) : x - 24 - 8 = x - 32 := by bv_omega
theorem sf_m3 (x : BitVec 64) : x - 8 - 8 - 8 = x - 24 := by bv_omega
theorem sf_m4 (x : BitVec 64) : x - 8 - 8 - 8 - 8 = x - 32 := by bv_omega
theorem sf_p32 (x : BitVec 64) : x - 32 + 8 = x - 24 := by bv_omega
theorem sf_p24 (x : BitVec 64) : x - 24 + 8 = x - 16 := by bv_omega
theorem sf_p16 (x : BitVec 64) : x - 16 + 8 = x - 8 := by bv_omega
theorem sf_p8 (x : BitVec 64) : x - 8 + 8 = x := by bv_omega

variable [G : EngineGS]

theorem sf_one {a : Addr} {w : BitVec 64} : ⊢ bytesAt a rwPerm (bytesOf 8 w) -∗ slots a 1 := by
  iintro H; iapply slots_of_ptsN; rw [ptsN_eq_bytes]; iexact H

theorem sf_oneq {a : Addr} {w : BitVec 64} : ⊢ bytesAt a rwPerm (qword w) -∗ slots a 1 := by
  iintro H; rw [← bytesOf_qword]; iapply sf_one $$ H

theorem sf_cons {a b : Addr} {k : Nat} {w : BitVec 64} (h : b = a + BitVec.ofNat 64 (8 * k)) :
    ⊢ slots a k -∗ bytesAt b rwPerm (bytesOf 8 w) -∗ slots a (k + 1) := by
  iintro Ha Hb
  ihave Hb := sf_one $$ Hb
  iapply slots_cat k 1 h $$ Ha Hb

theorem sf_slots4 {sp : Addr} {a b c d : BitVec 64} :
    ⊢ bytesAt (sp - 32) rwPerm (qword a) -∗ bytesAt (sp - 24) rwPerm (bytesOf 8 b) -∗
      bytesAt (sp - 16) rwPerm (bytesOf 8 c) -∗ bytesAt (sp - 8) rwPerm (bytesOf 8 d) -∗
      slots (sp - 32) 4 := by
  iintro Ha Hb Hc Hd
  rw [← bytesOf_qword]
  ihave H := sf_one $$ Ha
  ihave H := sf_cons (k := 1) (by bv_omega) $$ H Hb
  ihave H := sf_cons (k := 2) (by bv_omega) $$ H Hc
  iapply sf_cons (k := 3) (by bv_omega) $$ H Hd

/-- RBP and R12–R15 of `G` are those of `Gr`. -/
def sfKeep (Gr G : Vector (BitVec 64) 16) : Prop :=
  G[5]! = Gr[5]! ∧ G[12]! = Gr[12]! ∧ G[13]! = Gr[13]! ∧ G[14]! = Gr[14]! ∧ G[15]! = Gr[15]!

/-- The bytes of `ftell`, `0x40ab80`–`0x40abc9`. -/
def ftCode : List Byte :=
  [0x53, 0x48, 0x63, 0x37, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x45, 0x31, 0xc9, 0x45, 0x31,
   0xc0, 0x48, 0x89, 0xfb, 0xbf, 0x08, 0x00, 0x00, 0x00, 0x48, 0x83, 0xec, 0x08, 0x6a, 0x00, 0xe8,
   0xfc, 0x0a, 0x00, 0x00, 0x48, 0x89, 0xc7, 0xe8, 0x14, 0x0b, 0x00, 0x00, 0x5a, 0x59, 0x48, 0x85,
   0xc0, 0x78, 0x0d, 0x48, 0x03, 0x43, 0x10, 0x5b, 0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0x5b, 0xc3]

theorem ft_code : textCode ⊢ codeAt 0x40ab80#64 ftCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 16000000 in
spec_holds ftell_spec := by
  replace hrip : f .RIP = 0x40ab80#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht Hs Hos He ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩ Hr K
  ihave #Hc := ft_code $$ Ht
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 _ w0, ptsN_eq_bytes 8 _ w1, ptsN_eq_bytes 8 _ w3, ptsN_eq_bytes 4 _ fd]
  have a8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [a8]; pside)
  xstep Hc with Hfd (v := fd)
  all_goals try pside
  have g3 : (f .GPR)[3]! = Gr[3]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have g7 : (f .GPR)[7]! = Gr[7]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have g4 : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a8]
  have g6 : (f .GPR)[6]! = BitVec.signExtend 64 fd := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g5 : (f .GPR)[5]! = Gr[5]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have g12 : (f .GPR)[12]! = Gr[12]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have g13 : (f .GPR)[13]! = Gr[13]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have g14 : (f .GPR)[14]! = Gr[14]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have g15 : (f .GPR)[15]! = Gr[15]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  generalize hG1 : f .GPR = G1 at *
  xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have a24 : G1[4]! - 8#64 - 8 = sp - 24 := by rw [g4]; exact sf_m3 sp
  xstep Hc with H1 writes (bytesOf 8 0#64)
  all_goals try (rw [a24]; pside)
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40aba4#64 := ⟨_, rfl⟩
  have a32 : G1[4]! - 8#64 - 8 - 8 = sp - 32 := by rw [g4]; exact sf_m4 sp
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [a32]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a32]
  have k7 : (f .GPR)[7]! = 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = BitVec.signExtend 64 fd := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g6]
  have k1 : (f .GPR)[1]! = 1#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k2 : (f .GPR)[2]! = 0#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k3 : (f .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g7]
  have cK : sfKeep Gr (f .GPR) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; assumption)
  obtain ⟨fcs, foff, hcs⟩ := hfd
  have M := sx_lseek (E := E) (Φ := Φ) (os := os) (cs := fcs) (off := foff) (a6 := 0#64)
    (dq := .own 1) (p := rwPerm) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl rfl k7 (by rw [k6]; exact hcs)
  rw [k4, k6, k1, k2, sf_p32] at M
  generalize hGc : f .GPR = Gc at *
  ihave H0 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply M $$ Ht [H1] Hos H0
  · rw [ptsN_eq_bytes]; iexact H1
  iintro %f2 %hx ⟨%v, %hv, ⟨%os2, %hls, Hos⟩, H1⟩ H0
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  rw [hra1] at hrip
  rw [sf_p32] at c4
  have d3 : (f2 .GPR)[3]! = Gr[7]! := by rw [cs2 3 (by decide), k3]
  have dK : sfKeep Gr (f2 .GPR) := by
    obtain ⟨h5, h12, h13, h14, h15⟩ := cK
    exact ⟨(cs2 5 (by decide)).trans h5, (cs2 12 (by decide)).trans h12,
      (cs2 13 (by decide)).trans h13, (cs2 14 (by decide)).trans h14, (cs2 15 (by decide)).trans h15⟩
  clear cs2 cK hgpr k1 k2 k3 k4 k6 k7 g3 g4 g5 g6 g7 g12 g13 g14 g15 a24 a32 a8
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40abac#64 := ⟨_, rfl⟩
  ihave H0 : bytesQ (sp - 32) (.own 1) rwPerm (bytesOf 8 ra1) $$ [H0]
  · rw [bytesOf_qword]; iexact H0
  have a32 : G2[4]! - 8 = sp - 32 := by rw [c4]; exact sf_s24 sp
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [a32]; subst hra2; pside)
  have k4 : (f2 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a32]
  have k7 : (f2 .GPR)[7]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hv]
  have cK : sfKeep Gr (f2 .GPR) := by
    obtain ⟨h5, h12, h13, h14, h15⟩ := dK
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; assumption)
  have k3 : (f2 .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, d3]
  have M := syscall_ret_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl
  rw [k4, k7] at M
  generalize hGc : f2 .GPR = Gc at *
  ihave H0 : bytesQ (sp - 32) (.own 1) rwPerm (qword ra2) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply M $$ Ht He H0
  iintro %f3 %hx ⟨%hr, He⟩ H0
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  rw [hra2] at hrip
  rw [sf_p32] at c4
  have d3 : (f3 .GPR)[3]! = Gr[7]! := by rw [cs2 3 (by decide), k3]
  have dK : sfKeep Gr (f3 .GPR) := by
    obtain ⟨h5, h12, h13, h14, h15⟩ := cK
    exact ⟨(cs2 5 (by decide)).trans h5, (cs2 12 (by decide)).trans h12,
      (cs2 13 (by decide)).trans h13, (cs2 14 (by decide)).trans h14, (cs2 15 (by decide)).trans h15⟩
  clear cs2 cK hgpr k3 k4 k7 a32
  generalize hG3 : f3 .GPR = G3 at *
  ihave H1 : bytesQ (sp - 24) (.own 1) rwPerm (bytesOf 8 0#64) $$ [H1]
  · rw [← ptsN_eq_bytes, ← sf_p32]; iexact H1
  rw [ptsN_eq_bytes 8 _ w2]
  xstep Hc with H1 (v := 0#64)
  all_goals try (rw [c4]; pside)
  have a16 : G3[4]! + 8 = sp - 16 := by rw [c4]; exact sf_p24 sp
  xstep Hc with H2 (v := w2)
  all_goals try (rw [a16]; pside)
  xstep Hc
  xstep Hc
  obtain ⟨h5, h12, h13, h14, h15⟩ := dK
  have a8 : G3[4]! + 8 + 8 = sp - 8 := by rw [a16]; exact sf_p16 sp
  have hsk := sf_lseek ⟨fcs, foff, hcs⟩ hls
  by_cases hm : BitVec.ofBool G3[0]!.msb = 1#1
  · rw [if_pos hm] at hrip
    ihave HF : fileAt Gr[7]! fd u af 0 $$ [Hfd Hu Haf Herr Hpos Hbuf]
    · simp only [fileAt, ptsN_eq_bytes]; iframe Hfd Hu Haf Herr Hpos Hbuf; ipureintro; exact hfp
    xstep Hc
    xstep Hc with H3 (v := Gr[3]!)
    all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a8]; pside)
    have a0 : G3[4]! + 8 + 8 + 8 = sp := by rw [a8]; exact sf_p8 sp
    xstep Hc with Hr (v := ra)
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a0]
      exact hdat.load8 hfit
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a0]
      simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    have hx : XRet Gr sp ra f3 := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rg; rw [a0]
      · intro i hi
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rg; try assumption)
    iapply K $$ %f3 %hx [H0 H1 H2 H3 Hos He HF] Hr
    iexists os2; isplitr; · ipureintro; exact hsk
    iframe Hos He HF
    iapply sf_slots4 $$ H0 H1 H2 H3
  · rw [if_neg hm] at hrip
    rw [ptsN_eq_bytes 8 _ (BitVec.ofNat 64 0)]
    xstep Hc with Hpos (v := BitVec.ofNat 64 0)
    all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, d3]; pside)
    ihave HF : fileAt Gr[7]! fd u af 0 $$ [Hfd Hu Haf Herr Hpos Hbuf]
    · simp only [fileAt, ptsN_eq_bytes]; iframe Hfd Hu Haf Herr Hbuf Hpos; ipureintro; exact hfp
    xstep Hc with H3 (v := Gr[3]!)
    all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a8]; pside)
    have a0 : G3[4]! + 8 + 8 + 8 = sp := by rw [a8]; exact sf_p8 sp
    xstep Hc with Hr (v := ra)
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a0]
      exact hdat.load8 hfit
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a0]
      simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    have hx : XRet Gr sp ra f3 := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rg; rw [a0]
      · intro i hi
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rg; try assumption)
    iapply K $$ %f3 %hx [H0 H1 H2 H3 Hos He HF] Hr
    iexists os2; isplitr; · ipureintro; exact hsk
    iframe Hos He HF
    iapply sf_slots4 $$ H0 H1 H2 H3

end SafeJIT.X86.Sep
