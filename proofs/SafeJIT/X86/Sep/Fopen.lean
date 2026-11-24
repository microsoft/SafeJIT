/-
`fopen` (`0x40a9e0`, `src/libc/stdio.c`) in the x86 separation logic: check the mode
against `"r"` and `"rb"` with `strcmp`, take the free `files[3]`, then `openat` through
`__syscall` (retrying on `EINTR`) and `__syscall_ret`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.StdioFile
import SafeJIT.X86.Sep.LibcSys
import SafeJIT.X86.Sep.Strcmp

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS Fd)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem fop_a1 (x : BitVec 64) : x - 24 + 8 = x - 16 := by bv_omega
theorem fop_a2 (x : BitVec 64) : x - 24 + 8 + 8 = x - 8 := by bv_omega
theorem fop_a3 (x : BitVec 64) : x - 24 + 8 + 8 + 8 = x := by bv_omega
theorem fop_a4 (x : BitVec 64) : x - 24 = x - 48 + BitVec.ofNat 64 (8 * 3) := by bv_omega
theorem fop_a5 (x : BitVec 64) : x - 16 = x - 48 + BitVec.ofNat 64 (8 * 4) := by bv_omega
theorem fop_a6 (x : BitVec 64) : x - 8 = x - 48 + BitVec.ofNat 64 (8 * 5) := by bv_omega
theorem fop_a7 (x : BitVec 64) : x - 8 - 8 = x - 16 := by bv_omega
theorem fop_a8 (x : BitVec 64) : x - 8 - 8 - 8 = x - 24 := by bv_omega
theorem fop_a9 (x : BitVec 64) : x - 8 - 8 - 8 - 8 = x - 32 := by bv_omega
theorem fop_a10 (x : BitVec 64) : x - 32 + 8 = x - 24 := by bv_omega
theorem fop_a11 (x : BitVec 64) : x - 24 - 8#64 = x - 32 := by bv_omega
theorem fop_a12 (x : BitVec 64) : x - 24 - 8#64 - 8 = x - 40 := by bv_omega
theorem fop_a13 (x : BitVec 64) : x - 24 - 8#64 - 8 - 8 = x - 48 := by bv_omega
theorem fop_a14 (x : BitVec 64) : x - 48 + 8 = x - 40 := by bv_omega
theorem fop_a15 (x : BitVec 64) : x - 40 + 8 = x - 32 := by bv_omega
theorem fop_a16 (x : BitVec 64) : x - 40 + 8 + 8 = x - 24 := by bv_omega
theorem fop_a17 (x : BitVec 64) : x - 40 + 8 + 8 - 8 = x - 32 := by bv_omega

theorem fop_a18 (x : BitVec 64) : x - 24 - 8 = x - 32 := by bv_omega
theorem fop_lit_r : (0x418084#64 : BitVec 64) = &"var"+0x2#64 := by decide
theorem fop_lit_rb : (0x4183e9#64 : BitVec 64) = &"rb"#64 := by decide

theorem fop_eqb {x c : BitVec 64} (h : BitVec.ofBool (x - c == 0) = 1#1) : x = c := by
  cases hh : (x - c == 0)
  · rw [hh] at h; exact absurd h (by decide)
  · simp only [beq_iff_eq] at hh; bv_omega

theorem fop_ne4 {fd : Nat} (h : fd < 2 ^ 31) : BitVec.ofNat 64 fd ≠ 0xfffffffffffffffc#64 := by
  intro h'; have := congrArg BitVec.toNat h'; simp at this; omega

theorem fop_err {v : BitVec 64} (h : SafeJIT.Proc.Sys.isErr v) : sysRetVal v = -1 := by
  simp [sysRetVal, (sysFailed_iff v).2 h]

theorem fop_msb_ok {fd : Nat} (h : fd < 2 ^ 31) : (BitVec.ofNat 64 fd).msb = false := by
  simp [BitVec.msb_eq_decide]; omega

theorem fop_slot : (4346344#64 : BitVec 64) = fopenSlot := by decide

theorem fop_slot4 : (4346348#64 : BitVec 64) = fopenSlot + 4 := by decide
theorem fop_slot8 : (4346352#64 : BitVec 64) = fopenSlot + 8 := by decide
theorem fop_slot16 : (4346360#64 : BitVec 64) = fopenSlot + 16 := by decide
theorem fop_slot12 : fopenSlot + 8 + BitVec.ofNat 64 4 = fopenSlot + 12 := by decide
theorem fop_z8 : bytesOf 4 (0#32) ++ bytesOf 4 (0#32) = bytesOf 8 (0#64) := by decide

theorem fop_sext {fd : Nat} (h : fd < 2 ^ 31) :
    (((BitVec.ofNat 64 fd).setWidth 32).signExtend 64).toNat = fd := by
  have hm : ((BitVec.ofNat 64 fd).setWidth 32).msb = false := by
    simp [BitVec.msb_eq_decide]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  simp; omega

theorem fop_opened {os : OS} {cs : List Byte} {fd : Nat} (hlt : fd < 2 ^ 31) (hfd : os.fds fd = none) :
    OpenedFd os { os with fds := SafeJIT.Proc.Sys.updFd os.fds fd (some (.file cs 0)) }
      ((BitVec.ofNat 64 fd).setWidth 32) := by
  rw [OpenedFd, SeekedFd, OnlyFd, FileFd, fop_sext hlt]
  refine ⟨⟨⟨rfl, fun j hj => ?_⟩, cs, 0, ?_⟩, hfd⟩
  · simp [SafeJIT.Proc.Sys.updFd, hj]
  · simp [SafeJIT.Proc.Sys.updFd]

theorem fop_ok {fd : Nat} (h : fd < 2 ^ 31) : sysRetVal (BitVec.ofNat 64 fd) = BitVec.ofNat 64 fd := by
  unfold sysRetVal sysFailed
  rw [if_neg]
  have : (BitVec.ofNat 64 fd).toNat = fd := by simp; omega
  bv_omega

variable [G : EngineGS]

/-- The bytes of `fopen`, `0x40a9e0`–`0x40aacb`. -/
def fopCode : List Byte :=
  [0x41, 0x54, 0x49, 0x89, 0xfc, 0x55, 0x53, 0x48, 0x89, 0xf3, 0xbe, 0x84, 0x80, 0x41, 0x00, 0x48,
   0x89, 0xdf, 0xe8, 0xf9, 0x03, 0x00, 0x00, 0x85, 0xc0, 0x0f, 0x85, 0xa9, 0x00, 0x00, 0x00, 0xb8,
   0xec, 0x51, 0x42, 0x00, 0xbd, 0x03, 0x00, 0x00, 0x00, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x8b, 0x08, 0x85, 0xc9, 0x74, 0x22, 0x83, 0xc5, 0x01, 0x48, 0x05, 0x18, 0x10, 0x00, 0x00, 0x83,
   0xfd, 0x0b, 0x75, 0xec, 0xc7, 0x05, 0x56, 0xd8, 0x03, 0x00, 0x18, 0x00, 0x00, 0x00, 0x31, 0xc0,
   0xeb, 0x6e, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x48, 0x83, 0xec, 0x08, 0x4c, 0x89, 0xe2, 0x45,
   0x31, 0xc9, 0x45, 0x31, 0xc0, 0x6a, 0x00, 0x31, 0xc9, 0x48, 0xc7, 0xc6, 0x9c, 0xff, 0xff, 0xff,
   0xbf, 0x01, 0x01, 0x00, 0x00, 0xe8, 0x46, 0x0c, 0x00, 0x00, 0x48, 0x89, 0xc3, 0x58, 0x5a, 0x48,
   0x83, 0xfb, 0xfc, 0x74, 0xd3, 0x48, 0x89, 0xdf, 0xe8, 0x53, 0x0c, 0x00, 0x00, 0x48, 0x85, 0xc0,
   0x78, 0xbc, 0x48, 0x63, 0xed, 0x48, 0x69, 0xed, 0x18, 0x10, 0x00, 0x00, 0x48, 0x8d, 0x85, 0xa0,
   0x21, 0x42, 0x00, 0x89, 0x9d, 0xa0, 0x21, 0x42, 0x00, 0xc7, 0x40, 0x04, 0x01, 0x00, 0x00, 0x00,
   0x48, 0xc7, 0x40, 0x08, 0x00, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x40, 0x10, 0x00, 0x00, 0x00, 0x00,
   0x5b, 0x5d, 0x41, 0x5c, 0xc3, 0x0f, 0x1f, 0x00, 0xbe, 0xe9, 0x83, 0x41, 0x00, 0x48, 0x89, 0xdf,
   0xe8, 0x3b, 0x03, 0x00, 0x00, 0x85, 0xc0, 0x0f, 0x84, 0x42, 0xff, 0xff, 0xff, 0xc7, 0x05, 0xbd,
   0xd7, 0x03, 0x00, 0x16, 0x00, 0x00, 0x00, 0x31, 0xc0, 0xeb, 0xd5]

theorem fop_code : textCode ⊢ codeAt 0x40a9e0#64 fopCode := textCode_code (by decide +kernel)

theorem fop_cstr {a : Addr} {dq : DFrac} {p : Perm} {s : List Byte} :
    cstrQ a dq p s ⊣⊢ ⌜0 ∉ s⌝ ∗ bytesQ a dq p (s ++ [0]) := .rfl

theorem fop_split {s0 : Addr} :
    ⊢ slots (s0 - 48) 6 -∗ slots (s0 - 48) 2 ∗ slots (s0 - 32) 1 ∗ slots (s0 - 24) 1 ∗
      slots (s0 - 16) 1 ∗ slots (s0 - 8) 1 := by
  iintro H
  ihave ⟨H1, H2⟩ := (slots_split (a := s0 - 48) (b := s0 - 32) 2 4 (by bv_omega)).1 $$ H
  ihave ⟨H2, H3⟩ := (slots_split (a := s0 - 32) (b := s0 - 24) 1 3 (by bv_omega)).1 $$ H2
  ihave ⟨H3, H4⟩ := (slots_split (a := s0 - 24) (b := s0 - 16) 1 2 (by bv_omega)).1 $$ H3
  ihave ⟨H4, H5⟩ := (slots_split (a := s0 - 16) (b := s0 - 8) 1 1 (by bv_omega)).1 $$ H4
  iframe H1 H2 H3 H4 H5

/-- `fopen`'s return. -/
abbrev fopK (E : CoPset) (Φ : Byte → IP) (s0 ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (os : OS) (fd0 af0 : BitVec 32) (pos0 : Nat) (dqp dqm : DFrac)
    (pp pm : Perm) (sp sm : List Byte) : IP :=
  retK E Φ s0 ra dq' pm' Gr (fun f' => iprop(∃ os', slots (s0 - 48) 6 ∗ osIs os' ∗ errno ∗
    cstrQ Gr[7]! dqp pp sp ∗ cstrQ Gr[6]! dqm pm sm ∗ foRes os fd0 af0 pos0 (f' .GPR)[0]! os'))

section fop
variable {E : CoPset} {Φ : Byte → IP} {s0 ra : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16} {os : OS} {fd0 af0 : BitVec 32} {pos0 : Nat} {dqp dqm : DFrac}
  {pp pm : Perm} {sp sm : List Byte}

set_option maxHeartbeats 4000000 in
/-- `0x40aaa0`: pop and return. -/
theorem fop_ret (hpr' : pm'.r = true) {f : Regs} {os' : OS} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40aaa0#64) (h4 : (f .GPR)[4]! = s0 - 24) (h13 : (f .GPR)[13]! = Gr[13]!)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ codeAt 0x40a9e0#64 fopCode -∗ slots (s0 - 48) 3 -∗ bytesAt (s0 - 24) rwPerm (bytesOf 8 Gr[3]!) -∗
      bytesAt (s0 - 16) rwPerm (bytesOf 8 Gr[5]!) -∗ bytesAt (s0 - 8) rwPerm (bytesOf 8 Gr[12]!) -∗
      osIs os' -∗ errno -∗ cstrQ Gr[7]! dqp pp sp -∗ cstrQ Gr[6]! dqm pm sm -∗
      foRes os fd0 af0 pos0 (f .GPR)[0]! os' -∗ bytesQ s0 dq' pm' (qword ra) -∗
      fopK E Φ s0 ra dq' pm' Gr os fd0 af0 pos0 dqp dqm pp pm sp sm -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HL H24 H16 H8 Hos He HP HM HR Hr K
  generalize hG : f .GPR = G0 at *
  have a16 : G0[4]! + 8 = s0 - 16 := by rw [h4]; exact fop_a1 s0
  have a8 : G0[4]! + 8 + 8 = s0 - 8 := by rw [h4]; exact fop_a2 s0
  have a0 : G0[4]! + 8 + 8 + 8 = s0 := by rw [h4]; exact fop_a3 s0
  xstep Hc with H24 (v := Gr[3]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; pside)
  xstep Hc with H16 (v := Gr[5]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a16]; pside)
  xstep Hc with H8 (v := Gr[12]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a8]; pside)
  xstep Hc with Hr (v := ra)
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a0]
    exact hdat.load8 hfit
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a0]
    simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hx : XRet Gr s0 ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rg; rw [a0]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rg; try assumption)
  have h0 : (f .GPR)[0]! = G0[0]! := by rg
  iapply K $$ %f %hx [HL H24 H16 H8 Hos He HP HM HR] Hr
  iexists os'
  isplitl [HL H24 H16 H8]
  · ihave HL := sf_cons (k := 3) (fop_a4 s0) $$ HL H24
    ihave HL := sf_cons (k := 4) (fop_a5 s0) $$ HL H16
    iapply sf_cons (k := 5) (fop_a6 s0) $$ HL H8
  rw [h0]; iframe Hos He HP HM HR

set_option maxHeartbeats 16000000 in
/-- The `openat` retry loop at `0x40aa38`. -/
theorem fop_loop (hpr' : pm'.r = true) (hpp : pp.r = true) :
    textCode ⊢ ∀ f, ⌜Cfg f ∧ f .RIP = 0x40aa38#64 ∧ (f .GPR)[4]! = s0 - 24 ∧ (f .GPR)[12]! = Gr[7]! ∧
      (f .GPR)[5]! = 3#64 ∧ (f .GPR)[13]! = Gr[13]! ∧ (f .GPR)[14]! = Gr[14]! ∧
      (f .GPR)[15]! = Gr[15]!⌝ -∗
      slots (s0 - 48) 3 -∗ bytesAt (s0 - 24) rwPerm (bytesOf 8 Gr[3]!) -∗
      bytesAt (s0 - 16) rwPerm (bytesOf 8 Gr[5]!) -∗ bytesAt (s0 - 8) rwPerm (bytesOf 8 Gr[12]!) -∗
      osIs os -∗ errno -∗ cstrQ Gr[7]! dqp pp sp -∗ cstrQ Gr[6]! dqm pm sm -∗
      fileAt fopenSlot fd0 0 af0 pos0 -∗ bytesQ s0 dq' pm' (qword ra) -∗
      fopK E Φ s0 ra dq' pm' Gr os fd0 af0 pos0 dqp dqm pp pm sp sm -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht
  ihave #Hc := fop_code $$ Ht
  iloeb as IH
  iintro %f %⟨hcfg, hrip, h4, h12, h5, h13, h14, h15⟩ HL H24 H16 H8 Hos He HP HM HF Hr K
  generalize hG : f .GPR = G0 at *
  ihave ⟨⟨%w48, H48⟩, HL⟩ := slots_succ.1 $$ HL
  ihave ⟨⟨%w40, H40⟩, HL⟩ := slots_succ.1 $$ HL
  ihave ⟨⟨%w32, H32⟩, -⟩ := slots_succ.1 $$ HL
  rw [fop_a14, fop_a15, ptsN_eq_bytes 8 _ w48, ptsN_eq_bytes 8 _ w40, ptsN_eq_bytes 8 _ w32]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have a40 : G0[4]! - 8#64 - 8 = s0 - 40 := by rw [h4]; exact fop_a12 s0
  xstep Hc with H40 writes (bytesOf 8 0#64)
  all_goals try (rw [a40]; pside)
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40aa5a#64 := ⟨_, rfl⟩
  have a48 : G0[4]! - 8#64 - 8 - 8 = s0 - 48 := by rw [h4]; exact fop_a13 s0
  xstep Hc with H48 writes (bytesOf 8 ra1)
  all_goals try (rw [a48]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = s0 - 48 := by rg; exact a48
  have k7 : (f .GPR)[7]! = 257#64 := by rg
  have k6 : (f .GPR)[6]! = SafeJIT.Proc.Sys.AT_FDCWD := by rg; rfl
  have k1 : (f .GPR)[1]! = 0#64 := by rg
  have k2 : (f .GPR)[2]! = Gr[7]! := by rg; exact h12
  have kK : (f .GPR)[5]! = 3#64 ∧ (f .GPR)[12]! = Gr[7]! ∧ (f .GPR)[13]! = Gr[13]! ∧
      (f .GPR)[14]! = Gr[14]! ∧ (f .GPR)[15]! = Gr[15]! := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rg; assumption)
  have M := sx_openat (E := E) (Φ := Φ) (os := os) (a6 := 0#64) (dq := .own 1) (p := rwPerm)
    (dqs := dqp) (ps := pp) (s := sp) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl rfl k7 k6 k1 hpp
  rw [k4, k2, fop_a14] at M
  generalize hGc : f .GPR = Gc at *
  ihave H48 : bytesQ (s0 - 48) (.own 1) rwPerm (qword ra1) $$ [H48]
  · rw [← bytesOf_qword ra1]; iexact H48
  iapply M $$ Ht [H40] [Hos HP] H48
  · rw [ptsN_eq_bytes]; iexact H40
  · iframe Hos HP
  iintro %f2 %hx ⟨%v, %hv, ⟨%os2, %hop, Hos, HP⟩, H40⟩ H48
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  rw [hra1] at hrip
  rw [fop_a14] at c4
  ihave H40 : bytesQ (s0 - 40) (.own 1) rwPerm (bytesOf 8 0#64) $$ [H40]
  · rw [← ptsN_eq_bytes, ← fop_a14]; iexact H40
  have dK : (f2 .GPR)[5]! = 3#64 ∧ (f2 .GPR)[12]! = Gr[7]! ∧ (f2 .GPR)[13]! = Gr[13]! ∧
      (f2 .GPR)[14]! = Gr[14]! ∧ (f2 .GPR)[15]! = Gr[15]! := by
    obtain ⟨e5, e12, e13, e14, e15⟩ := kK
    exact ⟨(cs2 5 (by decide)).trans e5, (cs2 12 (by decide)).trans e12,
      (cs2 13 (by decide)).trans e13, (cs2 14 (by decide)).trans e14, (cs2 15 (by decide)).trans e15⟩
  clear cs2 hgpr k1 k2 k4 k6 k7 kK a40 a48 h4 h5 h12 h13 h14 h15
  generalize hG2 : f2 .GPR = G2 at *
  have a32 : G2[4]! + 8 = s0 - 32 := by rw [c4]; exact fop_a15 s0
  xstep Hc
  xstep Hc with H40 (v := 0#64)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c4]; pside)
  xstep Hc with H32 (v := w32)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a32]; pside)
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hb
    have hv4 : v = 0xfffffffffffffffc#64 := by rw [← hv]; exact fop_eqb hb
    obtain ⟨-, rfl⟩ : SafeJIT.Proc.Sys.isErr v ∧ os2 = os := by
      rcases hop with h | ⟨cs, fd, -, -, hlt, rfl, -⟩
      · exact h
      · exact absurd hv4 (fop_ne4 hlt)
    obtain ⟨e5, e12, e13, e14, e15⟩ := dK
    ihave H48 := sf_oneq $$ H48
    ihave H40 := sf_one $$ H40
    ihave H32 := sf_one $$ H32
    ihave HL := slots_cat (a := s0 - 48) 1 1 (by bv_omega) $$ H48 H40
    ihave HL := slots_cat (a := s0 - 48) 2 1 (by bv_omega) $$ HL H32
    iapply IH $$ %f %⟨hcfg, hrip, by rg; rw [c4]; exact fop_a16 s0, by rg; exact e12, by rg; exact e5,
      by rg; exact e13, by rg; exact e14, by rg; exact e15⟩ HL H24 H16 H8 Hos He HP HM HF Hr K
  rename_i hb
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40aa6d#64 := ⟨_, rfl⟩
  have a32' : G2[4]! + 8 + 8 - 8 = s0 - 32 := by rw [c4]; exact fop_a17 s0
  xstep Hc with H32 writes (bytesOf 8 ra2)
  all_goals try (rw [a32']; subst hra2; pside)
  have k4 : (f .GPR)[4]! = s0 - 32 := by rg; exact a32'
  have k7 : (f .GPR)[7]! = v := by rg; exact hv
  have k3 : (f .GPR)[3]! = v := by rg; exact hv
  have kK : (f .GPR)[5]! = 3#64 ∧ (f .GPR)[12]! = Gr[7]! ∧ (f .GPR)[13]! = Gr[13]! ∧
      (f .GPR)[14]! = Gr[14]! ∧ (f .GPR)[15]! = Gr[15]! := by
    obtain ⟨e5, e12, e13, e14, e15⟩ := dK
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rg; assumption)
  have M := syscall_ret_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl
  rw [k4, k7] at M
  generalize hGc : f .GPR = Gc at *
  ihave H32 : bytesQ (s0 - 32) (.own 1) rwPerm (qword ra2) $$ [H32]
  · rw [← bytesOf_qword ra2]; iexact H32
  iapply M $$ Ht He H32
  iintro %f4 %hx ⟨%hr, He⟩ H32
  clear M
  obtain ⟨hcfg, hrip, c4', cs2⟩ := hx
  rw [hra2] at hrip
  rw [fop_a10] at c4'
  have gK : (f4 .GPR)[5]! = 3#64 ∧ (f4 .GPR)[12]! = Gr[7]! ∧ (f4 .GPR)[13]! = Gr[13]! ∧
      (f4 .GPR)[14]! = Gr[14]! ∧ (f4 .GPR)[15]! = Gr[15]! := by
    obtain ⟨e5, e12, e13, e14, e15⟩ := kK
    exact ⟨(cs2 5 (by decide)).trans e5, (cs2 12 (by decide)).trans e12,
      (cs2 13 (by decide)).trans e13, (cs2 14 (by decide)).trans e14, (cs2 15 (by decide)).trans e15⟩
  have g3 : (f4 .GPR)[3]! = v := (cs2 3 (by decide)).trans k3
  clear cs2 hgpr k3 k4 k7 kK dK a32 a32' hb hG2 c4
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hm
    obtain ⟨-, ho⟩ : SafeJIT.Proc.Sys.isErr v ∧ os2 = os := by
      rcases hop with h | ⟨cs, fd, -, -, hlt, rfl, -⟩
      · exact h
      · rw [hr, fop_ok hlt, fop_msb_ok hlt] at hm; exact absurd hm (by decide)
    subst os2
    xstep Hc
    xstep Hc
    obtain ⟨e5, e12, e13, e14, e15⟩ := gK
    ihave H48 := sf_oneq $$ H48
    ihave H40 := sf_one $$ H40
    ihave H32 := sf_oneq $$ H32
    ihave HL := slots_cat (a := s0 - 48) 1 1 (by bv_omega) $$ H48 H40
    ihave HL := slots_cat (a := s0 - 48) 2 1 (by bv_omega) $$ HL H32
    iapply (fop_ret (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd0 := fd0)
      (af0 := af0) (pos0 := pos0) (dqp := dqp) (dqm := dqm) (pp := pp) (pm := pm) (sp := sp) (sm := sm)
      (dq' := dq') (pm' := pm') hpr' hcfg hrip (by rg; exact c4') (by rg; exact e13) (by rg; exact e14)
      (by rg; exact e15)) $$ Hc HL H24 H16 H8 Hos He HP HM [HF] Hr K
    ileft; isplitr
    · ipureintro; exact ⟨by rg; rfl, rfl⟩
    iexact HF
  rename_i hm
  obtain ⟨cs, fd, hfs, hfd, hlt, rfl, rfl⟩ := hop.resolve_left (fun ⟨h, _⟩ => by
    rw [hr, fop_err h] at hm; exact hm (by decide))
  obtain ⟨e5, e12, e13, e14, e15⟩ := gK
  have q5 : (f .GPR)[5]! = 3#64 := by rw [hgpr]; exact e5
  xstep Hc
  xstep Hc
  xstep Hc
  simp only [gpr32, q5, BitVec.reduceSetWidth, BitVec.reduceSignExtend, BitVec.reduceMul,
    BitVec.reduceAdd] at hgpr
  icases HF with ⟨%hfp, Hfd, Hu, Haf, ⟨%e, Herr⟩, Hpos, Hbuf⟩
  rw [ptsN_eq_bytes 4 _ fd0]
  have q3 : (f .GPR)[3]! = BitVec.ofNat 64 fd := by rg; exact g3
  xstep Hc with Hfd writes (bytesOf 4 ((BitVec.ofNat 64 fd).setWidth 32))
  all_goals try (rw [fop_slot]; (try simp only [gpr32, q3]); pside)
  rw [ptsN_eq_bytes 4 _ 0]
  xstep Hc with Hu writes (bytesOf 4 1#32)
  all_goals try (rw [fop_slot4]; pside)
  rw [ptsN_eq_bytes 4 _ af0, ptsN_eq_bytes 4 _ e]
  ihave Hz := (bytesQ_append (bytesOf 4 af0) (bytesOf 4 e) (fopenSlot + 8)).2 $$ [Haf Herr]
  · iframe Haf; simp only [bytesOf_length]; rw [fop_slot12]; iexact Herr
  xstep Hc with Hz writes (bytesOf 8 0#64)
  all_goals try (rw [fop_slot8]; pside)
  rw [ptsN_eq_bytes 8 _ (BitVec.ofNat 64 pos0)]
  xstep Hc with Hpos writes (bytesOf 8 0#64)
  all_goals try (rw [fop_slot16]; pside)
  ihave Hz : bytesAt (fopenSlot + 8) rwPerm (bytesOf 4 (0#32) ++ bytesOf 4 (0#32)) $$ [Hz]
  · rw [fop_z8]; iexact Hz
  ihave ⟨Haf, Herr⟩ := (bytesQ_append (bytesOf 4 (0#32)) (bytesOf 4 (0#32)) (fopenSlot + 8)).1 $$ Hz
  simp only [bytesOf_length]
  rw [fop_slot12]
  ihave H48 := sf_oneq $$ H48
  ihave H40 := sf_one $$ H40
  ihave H32 := sf_oneq $$ H32
  ihave HL := slots_cat (a := s0 - 48) 1 1 (by bv_omega) $$ H48 H40
  ihave HL := slots_cat (a := s0 - 48) 2 1 (by bv_omega) $$ HL H32
  iapply (fop_ret (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd0 := fd0)
    (af0 := af0) (pos0 := pos0) (dqp := dqp) (dqm := dqm) (pp := pp) (pm := pm) (sp := sp) (sm := sm)
    (dq' := dq') (pm' := pm') hpr' hcfg hrip (by rg; exact c4') (by rg; exact e13) (by rg; exact e14)
    (by rg; exact e15)) $$ Hc HL H24 H16 H8 Hos He HP HM [Hfd Hu Haf Herr Hpos Hbuf] Hr K
  iright
  iexists (BitVec.ofNat 64 fd).setWidth 32
  isplitr
  · ipureintro; exact ⟨by rg, fop_opened hlt hfd⟩
  simp only [fileAt, ptsN_eq_bytes]
  iframe Hfd Hu Haf Hpos Hbuf
  isplitr; · ipureintro; exact ⟨hfp.1, hfp.2.1, Nat.zero_le _⟩
  iexists 0#32; rw [ptsN_eq_bytes]; iexact Herr

set_option maxHeartbeats 4000000 in
/-- `0x40a9ff`: the mode is fine; `files[3]` is free, so take it. -/
theorem fop_scan (hpr' : pm'.r = true) (hpp : pp.r = true) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40a9ff#64) (h4 : (f .GPR)[4]! = s0 - 24) (h12 : (f .GPR)[12]! = Gr[7]!)
    (h13 : (f .GPR)[13]! = Gr[13]!) (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ textCode -∗ slots (s0 - 48) 3 -∗ bytesAt (s0 - 24) rwPerm (bytesOf 8 Gr[3]!) -∗
      bytesAt (s0 - 16) rwPerm (bytesOf 8 Gr[5]!) -∗ bytesAt (s0 - 8) rwPerm (bytesOf 8 Gr[12]!) -∗
      osIs os -∗ errno -∗ cstrQ Gr[7]! dqp pp sp -∗ cstrQ Gr[6]! dqm pm sm -∗
      fileAt fopenSlot fd0 0 af0 pos0 -∗ bytesQ s0 dq' pm' (qword ra) -∗
      fopK E Φ s0 ra dq' pm' Gr os fd0 af0 pos0 dqp dqm pp pm sp sm -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht HL H24 H16 H8 Hos He HP HM ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩ Hr K
  ihave #Hc := fop_code $$ Ht
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 4 _ 0]
  xstep Hc with Hu (v := 0#32)
  all_goals try (rw [fop_slot4]; pside)
  have q1 : gpr32 f 1 = 0#32 := by simp only [gpr32]; rg <;> decide
  xstep Hc
  xstep Hc
  split at hrip
  · ihave HX := fop_loop (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd0 := fd0)
      (af0 := af0) (pos0 := pos0) (dqp := dqp) (dqm := dqm) (pp := pp) (pm := pm) (sp := sp) (sm := sm)
      (dq' := dq') (pm' := pm') hpr' hpp $$ Ht
    iapply HX $$ %f %⟨hcfg, hrip, by rg; exact h4, by rg; exact h12, by rg, by rg; exact h13,
      by rg; exact h14, by rg; exact h15⟩ HL H24 H16 H8 Hos He HP HM [Hfd Hu Haf Herr Hpos Hbuf] Hr K
    simp only [fileAt, ptsN_eq_bytes]; iframe Hfd Hu Haf Herr Hpos Hbuf; ipureintro; exact hfp
  · rename_i hb
    exfalso; apply hb; rw [q1]; decide

set_option maxHeartbeats 8000000 in
/-- `0x40aaa8`: the mode isn't `"r"`; compare it against `"rb"`. -/
theorem fop_rb {p2 : Perm} {r2 : List Byte} (hpr' : pm'.r = true) (hpp : pp.r = true)
    (hpm : pm.r = true) (hp2 : p2.r = true) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40aaa8#64) (h4 : (f .GPR)[4]! = s0 - 24) (h3 : (f .GPR)[3]! = Gr[6]!)
    (h12 : (f .GPR)[12]! = Gr[7]!)
    (h13 : (f .GPR)[13]! = Gr[13]!) (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) :
    ⊢ textCode -∗ cstrQ &"rb"#64 .discard p2 r2 -∗ slots (s0 - 48) 3 -∗
      bytesAt (s0 - 24) rwPerm (bytesOf 8 Gr[3]!) -∗
      bytesAt (s0 - 16) rwPerm (bytesOf 8 Gr[5]!) -∗ bytesAt (s0 - 8) rwPerm (bytesOf 8 Gr[12]!) -∗
      osIs os -∗ errno -∗ cstrQ Gr[7]! dqp pp sp -∗ cstrQ Gr[6]! dqm pm sm -∗
      fileAt fopenSlot fd0 0 af0 pos0 -∗ bytesQ s0 dq' pm' (qword ra) -∗
      fopK E Φ s0 ra dq' pm' Gr os fd0 af0 pos0 dqp dqm pp pm sp sm -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht #H2 HL H24 H16 H8 Hos He HP HM HF Hr K
  ihave #Hc := fop_code $$ Ht
  generalize hG : f .GPR = G0 at *
  ihave ⟨HL, H32⟩ := (slots_split (a := s0 - 48) (b := s0 - 32) 2 1 (by bv_omega)).1 $$ HL
  ihave ⟨⟨%w32, H32⟩, -⟩ := slots_succ.1 $$ H32
  rw [ptsN_eq_bytes 8 _ w32]
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40aab5#64 := ⟨_, rfl⟩
  have a32 : G0[4]! - 8 = s0 - 32 := by rw [h4]; exact fop_a18 s0
  xstep Hc with H32 writes (bytesOf 8 ra1)
  all_goals try (rw [a32]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = s0 - 32 := by rg; exact a32
  have k7 : (f .GPR)[7]! = Gr[6]! := by rg; exact h3
  have k6 : (f .GPR)[6]! = &"rb"#64 := by rg
  have kK : (f .GPR)[3]! = Gr[6]! ∧ (f .GPR)[12]! = Gr[7]! ∧ (f .GPR)[13]! = Gr[13]! ∧
      (f .GPR)[14]! = Gr[14]! ∧ (f .GPR)[15]! = Gr[15]! := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rg; assumption)
  ihave ⟨%hm0, HM⟩ := fop_cstr.1 $$ HM
  ihave ⟨%h20, #H2b⟩ := fop_cstr.1 $$ H2
  have M := strcmp_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dqa := dqm) (dqb := .discard) (pa := pm) (pb := p2) (sa := sm) (sb := r2) hcfg hrip hm0 h20
    hpm hp2 rfl
  rw [k4, k7, k6] at M
  generalize hGc : f .GPR = Gc at *
  ihave H32 : bytesQ (s0 - 32) (.own 1) rwPerm (qword ra1) $$ [H32]
  · rw [← bytesOf_qword ra1]; iexact H32
  iapply M $$ Ht HM H2b H32
  iintro %f2 %⟨hcfg, hrip, r0, r1, r2', hgpr2, -⟩ HM - H32
  clear M
  rw [hra1] at hrip
  have c4 : (f2 .GPR)[4]! = s0 - 24 := by
    rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_self]; exact fop_a10 s0
  have dK : (f2 .GPR)[3]! = Gr[6]! ∧ (f2 .GPR)[12]! = Gr[7]! ∧ (f2 .GPR)[13]! = Gr[13]! ∧
      (f2 .GPR)[14]! = Gr[14]! ∧ (f2 .GPR)[15]! = Gr[15]! := by
    obtain ⟨e3, e12, e13, e14, e15⟩ := kK
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_ne]; assumption)
  rw [k7]
  ihave HM : cstrQ Gr[6]! dqm pm sm $$ [HM]
  · iapply fop_cstr.2; isplitr; · ipureintro; exact hm0
    iexact HM
  ihave H32 := sf_oneq $$ H32
  ihave HL := slots_cat (a := s0 - 48) 2 1 (by bv_omega) $$ HL H32
  clear hgpr2 hgpr k4 k6 k7 kK a32 h3 h4 h12 h13 h14 h15
  obtain ⟨e3, e12, e13, e14, e15⟩ := dK
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (fop_scan (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd0 := fd0)
      (af0 := af0) (pos0 := pos0) (dqp := dqp) (dqm := dqm) (pp := pp) (pm := pm) (sp := sp) (sm := sm)
      (dq' := dq') (pm' := pm') hpr' hpp hcfg hrip (by rw [hgpr]; exact c4) (by rw [hgpr]; exact e12)
      (by rw [hgpr]; exact e13) (by rw [hgpr]; exact e14) (by rw [hgpr]; exact e15)) $$ Ht HL H24 H16 H8 Hos He HP HM HF Hr K
  ihave He := errno_open $$ He
  icases He with ⟨%e, He⟩
  xstep Hc with He writes (bytesOf 4 0x16#32)
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
  · exact writes_store _
  · exact hdat.store (n := 4) (by simp) (by decide) _
  ihave He := errno_intro $$ He
  xstep Hc
  xstep Hc
  iapply (fop_ret (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd0 := fd0)
    (af0 := af0) (pos0 := pos0) (dqp := dqp) (dqm := dqm) (pp := pp) (pm := pm) (sp := sp) (sm := sm)
    (dq' := dq') (pm' := pm') hpr' hcfg hrip (by rg; exact c4) (by rg; exact e13) (by rg; exact e14)
    (by rg; exact e15)) $$ Hc HL H24 H16 H8 Hos He HP HM [HF] Hr K
  ileft; isplitr
  · ipureintro; exact ⟨by rg; rfl, rfl⟩
  iexact HF

end fop

set_option maxHeartbeats 16000000 in
spec_holds fopen_spec := by
  replace hrip : f .RIP = 0x40a9e0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hs0 : Gr[4]! = s0 at *
  iintro #Ht #H1 #H2 Hs Hos He HP HM HF Hr K
  ihave #Hc := fop_code $$ Ht
  ihave ⟨HL, H32, H24, H16, H8⟩ := fop_split $$ Hs
  ihave ⟨⟨%w32, H32⟩, -⟩ := slots_succ.1 $$ H32
  ihave ⟨⟨%w24, H24⟩, -⟩ := slots_succ.1 $$ H24
  ihave ⟨⟨%w16, H16⟩, -⟩ := slots_succ.1 $$ H16
  ihave ⟨⟨%w8, H8⟩, -⟩ := slots_succ.1 $$ H8
  rw [ptsN_eq_bytes 8 _ w32, ptsN_eq_bytes 8 _ w24, ptsN_eq_bytes 8 _ w16, ptsN_eq_bytes 8 _ w8]
  have a8 : Gr[4]! - 8 = s0 - 8 := by rw [hs0]
  xstep Hc with H8 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [a8]; pside)
  xstep Hc
  have a16 : Gr[4]! - 8 - 8 = s0 - 16 := by rw [hs0]; exact fop_a7 s0
  xstep Hc with H16 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [a16]; pside)
  have a24 : Gr[4]! - 8 - 8 - 8 = s0 - 24 := by rw [hs0]; exact fop_a8 s0
  xstep Hc with H24 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [a24]; pside)
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40a9f7#64 := ⟨_, rfl⟩
  have a32 : Gr[4]! - 8 - 8 - 8 - 8 = s0 - 32 := by rw [hs0]; exact fop_a9 s0
  xstep Hc with H32 writes (bytesOf 8 ra1)
  all_goals try (rw [a32]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = s0 - 32 := by rg; exact a32
  have k7 : (f .GPR)[7]! = Gr[6]! := by rg
  have k6 : (f .GPR)[6]! = &"var"+0x2#64 := by rg
  have kK : (f .GPR)[3]! = Gr[6]! ∧ (f .GPR)[12]! = Gr[7]! ∧ (f .GPR)[13]! = Gr[13]! ∧
      (f .GPR)[14]! = Gr[14]! ∧ (f .GPR)[15]! = Gr[15]! := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rg
  ihave ⟨%hm0, HM⟩ := fop_cstr.1 $$ HM
  ihave ⟨%h10, #H1b⟩ := fop_cstr.1 $$ H1
  have M := strcmp_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (dqa := dqm) (dqb := .discard) (pa := pm) (pb := p1) (sa := sm) (sb := r1) hcfg hrip hm0 h10
    hpm hp1 rfl
  rw [k4, k7, k6] at M
  generalize hGc : f .GPR = Gc at *
  ihave H32 : bytesQ (s0 - 32) (.own 1) rwPerm (qword ra1) $$ [H32]
  · rw [← bytesOf_qword ra1]; iexact H32
  iapply M $$ Ht HM H1b H32
  iintro %f2 %⟨hcfg, hrip, r0, r1', r2', hgpr2, -⟩ HM - H32
  clear M
  rw [hra1] at hrip
  have c4 : (f2 .GPR)[4]! = s0 - 24 := by
    rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_self]; exact fop_a10 s0
  have dK : (f2 .GPR)[3]! = Gr[6]! ∧ (f2 .GPR)[12]! = Gr[7]! ∧ (f2 .GPR)[13]! = Gr[13]! ∧
      (f2 .GPR)[14]! = Gr[14]! ∧ (f2 .GPR)[15]! = Gr[15]! := by
    obtain ⟨e3, e12, e13, e14, e15⟩ := kK
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hgpr2]; simp (disch := decide) only [vector_set!_getElem!_ne]; assumption)
  rw [k7]
  ihave HM : cstrQ Gr[6]! dqm pm sm $$ [HM]
  · iapply fop_cstr.2; isplitr; · ipureintro; exact hm0
    iexact HM
  ihave H32 := sf_oneq $$ H32
  ihave HL := slots_cat (a := s0 - 48) 2 1 (by bv_omega) $$ HL H32
  clear hgpr2 hgpr k4 k6 k7 kK a8 a16 a24 a32
  obtain ⟨e3, e12, e13, e14, e15⟩ := dK
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (fop_rb (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd0 := fd0)
      (af0 := af0) (pos0 := pos0) (dqp := dqp) (dqm := dqm) (pp := pp) (pm := pm) (sp := sp) (sm := sm)
      (dq' := dq') (pm' := pm') (p2 := p2) (r2 := r2) hpr' hpp hpm hp2 hcfg hrip (by rw [hgpr]; exact c4)
      (by rw [hgpr]; exact e3) (by rw [hgpr]; exact e12) (by rw [hgpr]; exact e13) (by rw [hgpr]; exact e14) (by rw [hgpr]; exact e15))
      $$ Ht H2 HL H24 H16 H8 Hos He HP HM HF Hr K
  iapply (fop_scan (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd0 := fd0)
    (af0 := af0) (pos0 := pos0) (dqp := dqp) (dqm := dqm) (pp := pp) (pm := pm) (sp := sp) (sm := sm)
    (dq' := dq') (pm' := pm') hpr' hpp hcfg hrip (by rw [hgpr]; exact c4) (by rw [hgpr]; exact e12)
    (by rw [hgpr]; exact e13) (by rw [hgpr]; exact e14) (by rw [hgpr]; exact e15)) $$ Ht HL H24 H16 H8 Hos He HP HM HF Hr K

end SafeJIT.X86.Sep
