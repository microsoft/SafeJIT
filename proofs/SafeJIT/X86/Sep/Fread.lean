/-
`fread` (`0x40a8f0`, `src/libc/stdio.c`) in the x86 separation logic: `read` through
`__syscall` in chunks of at most `2^30` bytes (retrying on `EINTR`) until `size * n` bytes
are in, end of file, or an error.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.StdioFile
import SafeJIT.X86.Sep.LibcSys

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS Fd)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem frd_c3 (x : BitVec 64) : x - 40 = x - 64 + BitVec.ofNat 64 (8 * 3) := by bv_omega
theorem frd_c4 (x : BitVec 64) : x - 32 = x - 64 + BitVec.ofNat 64 (8 * 4) := by bv_omega
theorem frd_c5 (x : BitVec 64) : x - 24 = x - 64 + BitVec.ofNat 64 (8 * 5) := by bv_omega
theorem frd_c6 (x : BitVec 64) : x - 16 = x - 64 + BitVec.ofNat 64 (8 * 6) := by bv_omega
theorem frd_c7 (x : BitVec 64) : x - 8 = x - 64 + BitVec.ofNat 64 (8 * 7) := by bv_omega
theorem frd_pos {x : BitVec 64} (h : x ≠ 0) : 0#64 < x := by bv_omega
theorem frd_p40 (x : BitVec 64) : x - 40 + 8 = x - 32 := by bv_omega
theorem frd_p32 (x : BitVec 64) : x - 40 + 8 + 8 = x - 24 := by bv_omega
theorem frd_p24 (x : BitVec 64) : x - 40 + 8 + 8 + 8 = x - 16 := by bv_omega
theorem frd_p16 (x : BitVec 64) : x - 40 + 8 + 8 + 8 + 8 = x - 8 := by bv_omega
theorem frd_p8 (x : BitVec 64) : x - 40 + 8 + 8 + 8 + 8 + 8 = x := by bv_omega

theorem frd_chunk {L g : Nat} (hL : L < 2 ^ 64) (hg : g < L) :
    (if BitVec.ofBool ((BitVec.ofNat 64 L - BitVec.ofNat 64 g).usubOverflow 1073741824#64) = 0#1 ∧
        BitVec.ofBool (BitVec.ofNat 64 L - BitVec.ofNat 64 g - 1073741824#64 == 0) = 0#1 then
      1073741824#64 else BitVec.ofNat 64 L - BitVec.ofNat 64 g) =
      BitVec.ofNat 64 (min (L - g) 1073741824) := by
  have e : BitVec.ofNat 64 L - BitVec.ofNat 64 g = BitVec.ofNat 64 (L - g) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e]
  have h1 : (L - g) < 2 ^ 64 := by omega
  by_cases hc : 1073741824 < L - g
  · have ha : (BitVec.ofNat 64 (L - g)).usubOverflow 1073741824#64 = false := by
      simp [BitVec.usubOverflow]; omega
    have hb : (BitVec.ofNat 64 (L - g) - 1073741824#64 == 0) = false := by
      simp; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    rw [ha, hb, if_pos ⟨rfl, rfl⟩, Nat.min_eq_right (by omega)]
  · rw [if_neg, Nat.min_eq_left (by omega)]
    rintro ⟨ha, hb⟩
    by_cases he : L - g = 1073741824
    · rw [he] at hb; exact absurd hb (by decide)
    · have : (BitVec.ofNat 64 (L - g)).usubOverflow 1073741824#64 = true := by
        simp [BitVec.usubOverflow]; omega
      rw [this] at ha; exact absurd ha (by decide)
theorem frd_err_msb {v : BitVec 64} (h : SafeJIT.Proc.Sys.isErr v) : v.msb = true := by
  obtain ⟨e, h1, h2, rfl⟩ := h
  simp [BitVec.msb_eq_decide, BitVec.toNat_neg]; omega
theorem frd_ok_msb {d : Nat} (h : d ≤ 1073741824) : (BitVec.ofNat 64 d).msb = false := by
  simp [BitVec.msb_eq_decide]; omega
theorem frd_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofBool ((BitVec.ofNat 64 a).usubOverflow (BitVec.ofNat 64 b)) = 1#1) : a < b := by
  cases hh : (BitVec.ofNat 64 a).usubOverflow (BitVec.ofNat 64 b)
  · rw [hh] at h; exact absurd h (by decide)
  · simp [BitVec.usubOverflow] at hh; omega
theorem frd_cf {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofBool ((BitVec.ofNat 64 a).usubOverflow (BitVec.ofNat 64 b)) = BitVec.ofBool (decide (a < b)) := by
  simp [BitVec.usubOverflow, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem frd_hi0 {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    BitVec.extractLsb' 64 64 (BitVec.setWidth 128 a * BitVec.setWidth 128 b) = 0 := by
  have ha := a.isLt; have hb := b.isLt
  have hp : a.toNat * b.toNat < 2 ^ 128 := Nat.lt_trans h (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide : 2^64 < 2^128)),
    Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide : 2^64 < 2^128)), Nat.mod_eq_of_lt hp,
    Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  simp
theorem frd_add {a b : Nat} :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp
theorem frd_a56 (x : BitVec 64) : x - 40 - 8#64 - 8 = x - 56 := by bv_omega
theorem frd_a64 (x : BitVec 64) : x - 40 - 8#64 - 8 - 8 = x - 64 := by bv_omega
theorem frd_b16 (x : BitVec 64) : x - 8 - 8 = x - 16 := by bv_omega
theorem frd_b24 (x : BitVec 64) : x - 16 - 8 = x - 24 := by bv_omega
theorem frd_b32 (x : BitVec 64) : x - 24 - 8 = x - 32 := by bv_omega
theorem frd_b40 (x : BitVec 64) : x - 32 - 8 = x - 40 := by bv_omega
theorem frd_m56 (x : BitVec 64) : x - 64 + 8 = x - 56 := by bv_omega
theorem frd_m48 (x : BitVec 64) : x - 64 + 8 + 8 = x - 48 := by bv_omega
theorem frd_q48 (x : BitVec 64) : x - 56 + 8 = x - 48 := by bv_omega
theorem frd_q40 (x : BitVec 64) : x - 56 + 8 + 8 = x - 40 := by bv_omega

variable [G : EngineGS]

/-- The bytes of `fread`, `0x40a8f0`–`0x40a9d7`. -/
def frdCode : List Byte :=
  [0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x48, 0x85, 0xf6, 0x0f, 0x84, 0x8f, 0x00, 0x00,
   0x00, 0x49, 0x89, 0xd6, 0x48, 0x85, 0xd2, 0x0f, 0x84, 0x83, 0x00, 0x00, 0x00, 0x48, 0x89, 0xf0,
   0x49, 0x89, 0xfc, 0x48, 0x89, 0xf5, 0x48, 0x89, 0xcb, 0x49, 0xf7, 0xe6, 0x0f, 0x80, 0xa4, 0x00,
   0x00, 0x00, 0x4c, 0x0f, 0xaf, 0xf5, 0x4d, 0x85, 0xf6, 0x74, 0x53, 0x45, 0x31, 0xed, 0x66, 0x90,
   0x4c, 0x89, 0xf1, 0xb8, 0x00, 0x00, 0x00, 0x40, 0x48, 0x63, 0x33, 0x4b, 0x8d, 0x14, 0x2c, 0x4c,
   0x29, 0xe9, 0x48, 0x39, 0xc1, 0x48, 0x0f, 0x47, 0xc8, 0x48, 0x83, 0xec, 0x08, 0x45, 0x31, 0xc9,
   0x45, 0x31, 0xc0, 0x6a, 0x00, 0x31, 0xff, 0xe8, 0x44, 0x0d, 0x00, 0x00, 0x5a, 0x59, 0x48, 0x83,
   0xf8, 0xfc, 0x74, 0x0a, 0x48, 0x85, 0xc0, 0x78, 0x37, 0x74, 0x08, 0x49, 0x01, 0xc5, 0x4d, 0x39,
   0xf5, 0x72, 0xbd, 0x4c, 0x89, 0xe8, 0x31, 0xd2, 0x48, 0xf7, 0xf5, 0x49, 0x89, 0xc6, 0x5b, 0x4c,
   0x89, 0xf0, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x45, 0x31, 0xf6, 0x5b, 0x5d, 0x4c, 0x89, 0xf0, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0xc3, 0x90,
   0xf7, 0xd8, 0x31, 0xd2, 0xc7, 0x43, 0x0c, 0x01, 0x00, 0x00, 0x00, 0x5b, 0x89, 0x05, 0xd2, 0xd8,
   0x03, 0x00, 0x4c, 0x89, 0xe8, 0x48, 0xf7, 0xf5, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x49, 0x89, 0xc6,
   0x4c, 0x89, 0xf0, 0x41, 0x5e, 0xc3, 0x48, 0x83, 0xc8, 0xff, 0x31, 0xd2, 0x48, 0xf7, 0xf6, 0x49,
   0x89, 0xc6, 0xe9, 0x4b, 0xff, 0xff, 0xff]

theorem frd_code : textCode ⊢ codeAt 0x40a8f0#64 frdCode := textCode_code (by decide +kernel)

/-- `fread`'s return. -/
abbrev frdK (E : CoPset) (Φ : Byte → IP) (s0 ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (os : OS) (fd u af : BitVec 32) (p : Perm) (bs : List Byte) : IP :=
  retK E Φ s0 ra dq' pm' Gr (fun _ => iprop(∃ os' bs', ⌜SeekedFd os os' fd ∧ bs'.length = bs.length⌝ ∗
    slots (s0 - 64) 8 ∗ osIs os' ∗ errno ∗ fileAt Gr[1]! fd u af 0 ∗ bytesAt Gr[7]! p bs'))

/-- `fread`'s five spills. -/
abbrev frdSv (s0 : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (s0 - 40) rwPerm (bytesOf 8 Gr[3]!) ∗ bytesAt (s0 - 32) rwPerm (bytesOf 8 Gr[5]!) ∗
    bytesAt (s0 - 24) rwPerm (bytesOf 8 Gr[12]!) ∗ bytesAt (s0 - 16) rwPerm (bytesOf 8 Gr[13]!) ∗
    bytesAt (s0 - 8) rwPerm (bytesOf 8 Gr[14]!))

theorem frd_split3 {a : Addr} {p : Perm} (bs : List Byte) (g c : Nat) (hgc : g + c ≤ bs.length) :
    bytesAt a p bs ⊢ bytesAt a p (bs.take g) ∗ bytesAt (a + BitVec.ofNat 64 g) p ((bs.drop g).take c) ∗
      bytesAt (a + BitVec.ofNat 64 g + BitVec.ofNat 64 c) p ((bs.drop g).drop c) := by
  have e : bs = bs.take g ++ ((bs.drop g).take c ++ (bs.drop g).drop c) := by
    rw [List.take_append_drop, List.take_append_drop]
  have l1 : (bs.take g).length = g := by simp; omega
  have l2 : ((bs.drop g).take c).length = c := by simp; omega
  conv => lhs; rw [e]
  refine (bytesQ_append _ _ a).1.trans ?_
  rw [l1]
  refine sep_mono .rfl ((bytesQ_append _ _ _).1.trans ?_)
  rw [l2]

theorem frd_join3 {a : Addr} {p : Perm} (A M B : List Byte) (g c : Nat) (hA : A.length = g)
    (hM : M.length = c) :
    bytesAt a p A ∗ bytesAt (a + BitVec.ofNat 64 g) p M ∗ bytesAt (a + BitVec.ofNat 64 g + BitVec.ofNat 64 c) p B ⊢
      bytesAt a p (A ++ (M ++ B)) := by
  subst hA hM
  refine .trans ?_ (bytesQ_append _ _ a).2
  exact sep_mono .rfl (bytesQ_append _ _ _).2

section frd
variable {E : CoPset} {Φ : Byte → IP} {s0 ra : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16} {os : OS} {fd u af : BitVec 32} {p : Perm} {bs : List Byte}

theorem frd_slots {w3 w5 w12 w13 w14 : BitVec 64} :
    ⊢ slots (s0 - 64) 3 -∗ bytesAt (s0 - 40) rwPerm (bytesOf 8 w3) -∗
      bytesAt (s0 - 32) rwPerm (bytesOf 8 w5) -∗ bytesAt (s0 - 24) rwPerm (bytesOf 8 w12) -∗
      bytesAt (s0 - 16) rwPerm (bytesOf 8 w13) -∗ bytesAt (s0 - 8) rwPerm (bytesOf 8 w14) -∗
      slots (s0 - 64) 8 := by
  iintro HL H40 H32 H24 H16 H8
  ihave HL := sf_cons (k := 3) (frd_c3 s0) $$ HL H40
  ihave HL := sf_cons (k := 4) (frd_c4 s0) $$ HL H32
  ihave HL := sf_cons (k := 5) (frd_c5 s0) $$ HL H24
  ihave HL := sf_cons (k := 6) (frd_c6 s0) $$ HL H16
  iapply sf_cons (k := 7) (frd_c7 s0) $$ HL H8

set_option maxHeartbeats 4000000 in
/-- `0x40a97e`: pop and return. -/
theorem frd_ret (hpr' : pm'.r = true) {f : Regs} {os' : OS} {bs' : List Byte} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40a97e#64) (h4 : (f .GPR)[4]! = s0 - 40) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hs : SeekedFd os os' fd) (hbl : bs'.length = bs.length) :
    ⊢ codeAt 0x40a8f0#64 frdCode -∗ slots (s0 - 64) 3 -∗ frdSv s0 Gr -∗
      osIs os' -∗ errno -∗ fileAt Gr[1]! fd u af 0 -∗ bytesAt Gr[7]! p bs' -∗ bytesQ s0 dq' pm' (qword ra) -∗
      frdK E Φ s0 ra dq' pm' Gr os fd u af p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HL ⟨H40, H32, H24, H16, H8⟩ Hos He HF HB Hr K
  generalize hG : f .GPR = G0 at *
  have a32 : G0[4]! + 8 = s0 - 32 := by rw [h4]; exact frd_p40 s0
  have a24 : G0[4]! + 8 + 8 = s0 - 24 := by rw [h4]; exact frd_p32 s0
  have a16 : G0[4]! + 8 + 8 + 8 = s0 - 16 := by rw [h4]; exact frd_p24 s0
  have a8 : G0[4]! + 8 + 8 + 8 + 8 = s0 - 8 := by rw [h4]; exact frd_p16 s0
  have a0 : G0[4]! + 8 + 8 + 8 + 8 + 8 = s0 := by rw [h4]; exact frd_p8 s0
  xstep Hc with H40 (v := Gr[3]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; pside)
  xstep Hc
  xstep Hc with H32 (v := Gr[5]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a32]; pside)
  xstep Hc with H24 (v := Gr[12]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a24]; pside)
  xstep Hc with H16 (v := Gr[13]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a16]; pside)
  xstep Hc with H8 (v := Gr[14]!)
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
  iapply K $$ %f %hx [HL H40 H32 H24 H16 H8 Hos He HF HB] Hr
  iexists os', bs'
  isplitr; · ipureintro; exact ⟨hs, hbl⟩
  isplitl [HL H40 H32 H24 H16 H8]
  · iapply frd_slots $$ HL H40 H32 H24 H16 H8
  iframe Hos He HF HB

set_option maxHeartbeats 4000000 in
/-- `0x40a973`: divide and return. -/
theorem frd_div (hpr' : pm'.r = true) {f : Regs} {os' : OS} {bs' : List Byte} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40a973#64) (h4 : (f .GPR)[4]! = s0 - 40) (h15 : (f .GPR)[15]! = Gr[15]!)
    (h5 : (f .GPR)[5]! ≠ 0) (hs : SeekedFd os os' fd) (hbl : bs'.length = bs.length) :
    ⊢ codeAt 0x40a8f0#64 frdCode -∗ slots (s0 - 64) 3 -∗ frdSv s0 Gr -∗
      osIs os' -∗ errno -∗ fileAt Gr[1]! fd u af 0 -∗ bytesAt Gr[7]! p bs' -∗ bytesQ s0 dq' pm' (qword ra) -∗
      frdK E Φ s0 ra dq' pm' Gr os fd u af p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HL HS Hos He HF HB Hr K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  · exact h5
  · exact frd_pos h5
  xstep Hc
  iapply (frd_ret (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd := fd) (u := u)
    (af := af) (p := p) (bs := bs) (dq' := dq') (pm' := pm') hpr' hcfg hrip (by rg; exact h4)
    (by rg; exact h15) hs hbl) $$ Hc HL HS Hos He HF HB Hr K

set_option maxHeartbeats 4000000 in
/-- `0x40a990`: return 0. -/
theorem frd_ret0 (hpr' : pm'.r = true) {f : Regs} {os' : OS} {bs' : List Byte} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40a990#64) (h4 : (f .GPR)[4]! = s0 - 40) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hs : SeekedFd os os' fd) (hbl : bs'.length = bs.length) :
    ⊢ codeAt 0x40a8f0#64 frdCode -∗ slots (s0 - 64) 3 -∗ frdSv s0 Gr -∗
      osIs os' -∗ errno -∗ fileAt Gr[1]! fd u af 0 -∗ bytesAt Gr[7]! p bs' -∗ bytesQ s0 dq' pm' (qword ra) -∗
      frdK E Φ s0 ra dq' pm' Gr os fd u af p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HL ⟨H40, H32, H24, H16, H8⟩ Hos He HF HB Hr K
  generalize hG : f .GPR = G0 at *
  have a32 : G0[4]! + 8 = s0 - 32 := by rw [h4]; exact frd_p40 s0
  have a24 : G0[4]! + 8 + 8 = s0 - 24 := by rw [h4]; exact frd_p32 s0
  have a16 : G0[4]! + 8 + 8 + 8 = s0 - 16 := by rw [h4]; exact frd_p24 s0
  have a8 : G0[4]! + 8 + 8 + 8 + 8 = s0 - 8 := by rw [h4]; exact frd_p16 s0
  have a0 : G0[4]! + 8 + 8 + 8 + 8 + 8 = s0 := by rw [h4]; exact frd_p8 s0
  xstep Hc
  xstep Hc with H40 (v := Gr[3]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; pside)
  xstep Hc with H32 (v := Gr[5]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a32]; pside)
  xstep Hc
  xstep Hc with H24 (v := Gr[12]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a24]; pside)
  xstep Hc with H16 (v := Gr[13]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a16]; pside)
  xstep Hc with H8 (v := Gr[14]!)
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
  iapply K $$ %f %hx [HL H40 H32 H24 H16 H8 Hos He HF HB] Hr
  iexists os', bs'
  isplitr; · ipureintro; exact ⟨hs, hbl⟩
  isplitl [HL H40 H32 H24 H16 H8]
  · iapply frd_slots $$ HL H40 H32 H24 H16 H8
  iframe Hos He HF HB

set_option maxHeartbeats 4000000 in
/-- `0x40a9a0`: a failed `read`: set the error flag and `errno`, divide and return. -/
theorem frd_err (hpr' : pm'.r = true) {f : Regs} {os' : OS} {bs' : List Byte} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40a9a0#64) (h4 : (f .GPR)[4]! = s0 - 40) (h3 : (f .GPR)[3]! = Gr[1]!)
    (h15 : (f .GPR)[15]! = Gr[15]!)
    (h5 : (f .GPR)[5]! ≠ 0) (hs : SeekedFd os os' fd) (hbl : bs'.length = bs.length) :
    ⊢ codeAt 0x40a8f0#64 frdCode -∗ slots (s0 - 64) 3 -∗ frdSv s0 Gr -∗
      osIs os' -∗ errno -∗ fileAt Gr[1]! fd u af 0 -∗ bytesAt Gr[7]! p bs' -∗ bytesQ s0 dq' pm' (qword ra) -∗
      frdK E Φ s0 ra dq' pm' Gr os fd u af p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HL ⟨H40, H32, H24, H16, H8⟩ Hos He HF HB Hr K
  generalize hG : f .GPR = G0 at *
  icases HF with ⟨%hfp, Hfd, Hu, Haf, ⟨%e, Herr⟩, Hpos, Hbuf⟩
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 4 _ e]
  xstep Hc with Herr writes (bytesOf 4 1#32)
  all_goals try (rw [h3]; pside)
  xstep Hc with H40 (v := Gr[3]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; pside)
  ihave He := errno_open $$ He
  icases He with ⟨%e2, He⟩
  xstep Hc with He writes (bytesOf 4 (gpr32 f 0))
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
  · exact writes_store _
  · exact hdat.store (n := 4) (by simp) (by decide) _
  ihave He := errno_intro $$ He
  have a32 : G0[4]! + 8 = s0 - 32 := by rw [h4]; exact frd_p40 s0
  have a24 : G0[4]! + 8 + 8 = s0 - 24 := by rw [h4]; exact frd_p32 s0
  have a16 : G0[4]! + 8 + 8 + 8 = s0 - 16 := by rw [h4]; exact frd_p24 s0
  have a8 : G0[4]! + 8 + 8 + 8 + 8 = s0 - 8 := by rw [h4]; exact frd_p16 s0
  have a0 : G0[4]! + 8 + 8 + 8 + 8 + 8 = s0 := by rw [h4]; exact frd_p8 s0
  xstep Hc
  xstep Hc
  · exact h5
  · exact frd_pos h5
  xstep Hc with H32 (v := Gr[5]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a32]; pside)
  xstep Hc with H24 (v := Gr[12]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a24]; pside)
  xstep Hc with H16 (v := Gr[13]!)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a16]; pside)
  xstep Hc
  xstep Hc
  xstep Hc with H8 (v := Gr[14]!)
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
  iapply K $$ %f %hx [HL H40 H32 H24 H16 H8 Hos He Hfd Hu Haf Herr Hpos Hbuf HB] Hr
  iexists os', bs'
  isplitr; · ipureintro; exact ⟨hs, hbl⟩
  isplitl [HL H40 H32 H24 H16 H8]
  · iapply frd_slots $$ HL H40 H32 H24 H16 H8
  iframe Hos He HB
  simp only [fileAt]
  iframe Hfd Hu Haf Hpos Hbuf
  isplitr; · ipureintro; exact hfp
  iexists 1#32; rw [ptsN_eq_bytes]; iexact Herr

set_option maxHeartbeats 16000000 in
/-- The read loop at `0x40a930`, having read `g < bs.length` bytes. -/
theorem frd_loop (hpr' : pm'.r = true) (hpw : p.w = true) (hbs : bs.length < 2 ^ 64) :
    textCode ⊢ ∀ f os' bs' g, ⌜Cfg f ∧ f .RIP = 0x40a930#64 ∧ (f .GPR)[4]! = s0 - 40 ∧
      (f .GPR)[3]! = Gr[1]! ∧ (f .GPR)[5]! ≠ 0 ∧ (f .GPR)[12]! = Gr[7]! ∧
      (f .GPR)[13]! = BitVec.ofNat 64 g ∧ (f .GPR)[14]! = BitVec.ofNat 64 bs.length ∧
      (f .GPR)[15]! = Gr[15]! ∧ g < bs.length ∧ SeekedFd os os' fd ∧ bs'.length = bs.length⌝ -∗
      slots (s0 - 64) 3 -∗ frdSv s0 Gr -∗ osIs os' -∗ errno -∗ fileAt Gr[1]! fd u af 0 -∗
      bytesAt Gr[7]! p bs' -∗ bytesQ s0 dq' pm' (qword ra) -∗
      frdK E Φ s0 ra dq' pm' Gr os fd u af p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Ht
  ihave #Hc := frd_code $$ Ht
  iloeb as IH
  iintro %f %os' %bs' %g %⟨hcfg, hrip, h4, h3, h5, h12, h13, h14, h15, hg, hs, hbl⟩ HL HS Hos He HF HB Hr K
  generalize hG : f .GPR = G0 at *
  icases HF with ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩
  rw [ptsN_eq_bytes 4 _ fd]
  xstep Hc
  xstep Hc
  xstep Hc with Hfd (v := fd)
  all_goals try (rw [h3]; pside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w64, H64⟩, HL⟩ := slots_succ.1 $$ HL
  ihave ⟨⟨%w56, H56⟩, HL⟩ := slots_succ.1 $$ HL
  ihave ⟨⟨%w48, H48⟩, -⟩ := slots_succ.1 $$ HL
  rw [frd_m56, frd_q48, ptsN_eq_bytes 8 _ w64, ptsN_eq_bytes 8 _ w56, ptsN_eq_bytes 8 _ w48]
  xstep Hc
  xstep Hc
  xstep Hc
  have a56 : G0[4]! - 8#64 - 8 = s0 - 56 := by rw [h4]; exact frd_a56 s0
  xstep Hc with H56 writes (bytesOf 8 0#64)
  all_goals try (rw [a56]; pside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40a95c#64 := ⟨_, rfl⟩
  have a64 : G0[4]! - 8#64 - 8 - 8 = s0 - 64 := by rw [h4]; exact frd_a64 s0
  xstep Hc with H64 writes (bytesOf 8 ra1)
  all_goals try (rw [a64]; subst hra1; pside)
  have hc := frd_chunk hbs hg
  generalize hcd : min (bs.length - g) 1073741824 = c at hc
  have hcl : c ≤ 1073741824 ∧ 0 < c ∧ g + c ≤ bs.length := by omega
  have k4 : (f .GPR)[4]! = s0 - 64 := by rg; exact a64
  have k7 : (f .GPR)[7]! = 0#64 := by rg
  have k6 : (f .GPR)[6]! = BitVec.signExtend 64 fd := by rg
  have k1 : (f .GPR)[1]! = BitVec.ofNat 64 c := by rg; rw [h14, h13]; exact hc
  have k2 : (f .GPR)[2]! = Gr[7]! + BitVec.ofNat 64 g := by rg; rw [h12, h13]
  have kK : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rg
  obtain ⟨fcs, foff, hcs⟩ := hs.2
  ihave ⟨HB0, HB1, HB2⟩ := frd_split3 (a := Gr[7]!) (p := p) bs' g c (by omega) $$ HB
  have M := sx_read (E := E) (Φ := Φ) (os := os') (fd := .file fcs foff) (pb := p)
    (ds := (bs'.drop g).take c) (a6 := 0#64) (dq := .own 1) (p := rwPerm) (ra := ra1)
    (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl rfl k7 (by rw [k6]; exact hcs) (by simp) (by simp)
    (by rw [k1]; simp; omega) hpw
  rw [k4, k1, k2, k6, frd_m56] at M
  generalize hGc : f .GPR = Gc at *
  ihave H64 : bytesQ (s0 - 64) (.own 1) rwPerm (qword ra1) $$ [H64]
  · rw [← bytesOf_qword ra1]; iexact H64
  iapply M $$ Ht [H56] [Hos HB1] H64
  · rw [ptsN_eq_bytes]; iexact H56
  · iframe Hos HB1
  iintro %f2 %hx ⟨%v, %hv, ⟨%data, %os2, %hrr, Hos, HB1⟩, H56⟩ H64
  clear M
  obtain ⟨hcfg, hrip, c4, cs2⟩ := hx
  rw [hra1] at hrip
  rw [frd_m56] at c4
  have hct : (BitVec.ofNat 64 c).toNat = c := by simp; omega
  rw [hct] at hrr
  obtain ⟨hdl, hs2, hvr⟩ : data.length ≤ c ∧ SeekedFd os os2 fd ∧
      (SafeJIT.Proc.Sys.isErr v ∨ v = BitVec.ofNat 64 data.length) := by
    rcases ReadRes.file hs.2 hrr with ⟨he, rfl, rfl⟩ | ⟨hl, hv', hs'⟩
    · exact ⟨by simp, hs, .inl he⟩
    · exact ⟨hl, sf_seeked_trans hs hs', .inr hv'⟩
  ihave HB := frd_join3 (a := Gr[7]!) (p := p) (bs'.take g)
    (data ++ ((bs'.drop g).take c).drop data.length) ((bs'.drop g).drop c) g c
    (by simp; omega) (by simp; omega) $$ [HB0 HB1 HB2]
  · iframe HB0 HB1 HB2
  have hbl2 : (bs'.take g ++ ((data ++ ((bs'.drop g).take c).drop data.length) ++
      (bs'.drop g).drop c)).length = bs.length := by simp; omega
  generalize bs'.take g ++ ((data ++ ((bs'.drop g).take c).drop data.length) ++
      (bs'.drop g).drop c) = bs2 at hbl2
  have dK : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f2 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [cs2 i (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega)]
    exact kK i hi
  have e3 : (f2 .GPR)[3]! = Gr[1]! := (dK 3 (by simp)).trans h3
  have e5 : (f2 .GPR)[5]! ≠ 0 := by rw [dK 5 (by simp)]; exact h5
  have e12 : (f2 .GPR)[12]! = Gr[7]! := (dK 12 (by simp)).trans h12
  have e13 : (f2 .GPR)[13]! = BitVec.ofNat 64 g := (dK 13 (by simp)).trans h13
  have e14 : (f2 .GPR)[14]! = BitVec.ofNat 64 bs.length := (dK 14 (by simp)).trans h14
  have e15 : (f2 .GPR)[15]! = Gr[15]! := (dK 15 (by simp)).trans h15
  clear dK kK cs2 hgpr k1 k2 k4 k6 k7 a56 a64 h3 h5 h12 h13 h14 h15 hcs hc hrr
  generalize hG2 : f2 .GPR = G2 at *
  ihave H56 : bytesAt (s0 - 56) rwPerm (bytesOf 8 0#64) $$ [H56]
  · rw [← frd_m56, bytesAt, ← ptsN_eq_bytes]; iexact H56
  xstep Hc with H56 (v := 0#64)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c4]; pside)
  have a48 : G2[4]! + 8 = s0 - 48 := by rw [c4]; exact frd_q48 s0
  have a40 : G2[4]! + 8 + 8 = s0 - 40 := by rw [c4]; exact frd_q40 s0
  xstep Hc with H48 (v := w48)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a48]; pside)
  ihave H64 := sf_oneq $$ H64
  ihave HL := slots_cat (a := s0 - 64) (b := s0 - 56) 1 1 (by bv_omega) $$ H64 [H56]
  · iapply sf_one $$ H56
  ihave HL := sf_cons (k := 2) (by bv_omega) $$ HL H48
  ihave HF : fileAt Gr[1]! fd u af 0 $$ [Hfd Hu Haf Herr Hpos Hbuf]
  · simp only [fileAt]; iframe Hu Haf Herr Hpos Hbuf
    isplitr; · ipureintro; exact hfp
    rw [ptsN_eq_bytes]; iexact Hfd
  xstep Hc
  xstep Hc
  have gg : (f .GPR)[4]! = s0 - 40 ∧ (f .GPR)[3]! = Gr[1]! ∧ (f .GPR)[5]! ≠ 0 ∧ (f .GPR)[12]! = Gr[7]! ∧
      (f .GPR)[13]! = BitVec.ofNat 64 g ∧ (f .GPR)[14]! = BitVec.ofNat 64 bs.length ∧
      (f .GPR)[15]! = Gr[15]! ∧ (f .GPR)[0]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact ⟨a40, e3, e5, e12, e13, e14, e15, hv⟩
  obtain ⟨g4, g3, g5, g12, g13, g14, g15, g0⟩ := gg
  rw [hv] at hrip
  have hgL : g < 2 ^ 64 := by omega
  by_cases hm4 : v = 18446744073709551612#64
  · replace hrip : f .RIP = 0x40a96e#64 := by rw [hrip, hm4]; decide
    clear hgpr a40 a48 c4 e3 e5 e12 e13 e14 e15 hv
    generalize hG3 : f .GPR = G3 at *
    xstep Hc
    xstep Hc
    replace hrip : f .RIP = 0x40a930#64 := by
      rw [hrip, g13, g14, frd_cf hgL hbs, decide_eq_true hg]; decide
    iapply IH $$ %f %os2 %bs2 %g %⟨hcfg, hrip, by rw [hgpr]; exact g4, by rw [hgpr]; exact g3,
      by rw [hgpr]; exact g5, by rw [hgpr]; exact g12, by rw [hgpr]; exact g13, by rw [hgpr]; exact g14,
      by rw [hgpr]; exact g15, hg, hs2, hbl2⟩ HL HS Hos He HF HB Hr K
  · replace hrip : f .RIP = 0x40a964#64 := by
      have h' : (v - 18446744073709551612#64 == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro h; exact hm4 (by bv_omega)
      rw [hrip, h']; decide
    clear hgpr a40 a48 c4 e3 e5 e12 e13 e14 e15 hv
    generalize hG3 : f .GPR = G3 at *
    xstep Hc
    xstep Hc
    rcases hvr with herr | hvd
    · have hm : (G3[0]!).msb = true := by rw [g0]; exact frd_err_msb herr
      replace hrip : f .RIP = 0x40a9a0#64 := by rw [hrip, hm]; decide
      iapply (frd_err (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd := fd) (u := u)
        (af := af) (p := p) (bs := bs) (dq' := dq') (pm' := pm') hpr' hcfg hrip (by rw [hgpr]; exact g4)
        (by rw [hgpr]; exact g3) (by rw [hgpr]; exact g15) (by rw [hgpr]; exact g5) hs2 hbl2)
        $$ Hc HL HS Hos He HF HB Hr K
    have hm : (G3[0]!).msb = false := by rw [g0, hvd]; exact frd_ok_msb (by omega)
    replace hrip : f .RIP = 0x40a969#64 := by rw [hrip, hm]; decide
    xstep Hc
    by_cases hd0 : data.length = 0
    · replace hrip : f .RIP = 0x40a973#64 := by rw [hrip, g0, hvd, hd0]; decide
      iapply (frd_div (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd := fd) (u := u)
        (af := af) (p := p) (bs := bs) (dq' := dq') (pm' := pm') hpr' hcfg hrip (by rw [hgpr]; exact g4)
        (by rw [hgpr]; exact g15) (by rw [hgpr]; exact g5) hs2 hbl2)
        $$ Hc HL HS Hos He HF HB Hr K
    replace hrip : f .RIP = 0x40a96b#64 := by
      have h' : (G3[0]! == 0) = false := by
        rw [beq_eq_false_iff_ne, g0, hvd]; intro h
        have := congrArg BitVec.toNat h; simp at this; omega
      rw [hrip, h']; decide
    xstep Hc
    xstep Hc
    xstep Hc
    have hsum : G3[13]! + G3[0]! = BitVec.ofNat 64 (g + data.length) := by rw [g13, g0, hvd, frd_add]
    rw [hsum] at hrip hgpr
    by_cases hlt : g + data.length < bs.length
    · replace hrip : f .RIP = 0x40a930#64 := by
        rw [hrip, g14, frd_cf (by omega) hbs, decide_eq_true hlt]; decide
      iapply IH $$ %f %os2 %bs2 %(g + data.length) %⟨hcfg, hrip, by rg; exact g4, by rg; exact g3,
        by rg; exact g5, by rg; exact g12, by rg, by rg; exact g14,
        by rg; exact g15, hlt, hs2, hbl2⟩ HL HS Hos He HF HB Hr K
    replace hrip : f .RIP = 0x40a973#64 := by
      rw [hrip, g14, frd_cf (by omega) hbs, decide_eq_false hlt]; decide
    iapply (frd_div (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd := fd) (u := u)
      (af := af) (p := p) (bs := bs) (dq' := dq') (pm' := pm') hpr' hcfg hrip (by rg; exact g4)
      (by rg; exact g15) (by rg; exact g5) hs2 hbl2)
      $$ Hc HL HS Hos He HF HB Hr K

end frd

set_option maxHeartbeats 16000000 in
spec_holds fread_spec := by
  replace hrip : f .RIP = 0x40a8f0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = s0 at *
  iintro #Ht Hs Hos He HF HB Hr K
  ihave #Hc := frd_code $$ Ht
  ihave ⟨HL, Hs⟩ := (slots_split (a := s0 - 64) (b := s0 - 40) 3 5 (frd_c3 s0)).1 $$ Hs
  ihave ⟨⟨%w40, H40⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w32, H32⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w24, H24⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w16, H16⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w8, H8⟩, -⟩ := slots_succ.1 $$ Hs
  rw [frd_p16, frd_p24, frd_p32, frd_p40]
  rw [ptsN_eq_bytes 8 _ w8, ptsN_eq_bytes 8 _ w16, ptsN_eq_bytes 8 _ w24, ptsN_eq_bytes 8 _ w32,
    ptsN_eq_bytes 8 _ w40]
  have a8 : Gr[4]! - 8 = s0 - 8 := by rw [hsp]
  xstep Hc with H8 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [a8]; pside)
  have a16 : Gr[4]! - 8 - 8 = s0 - 16 := by rw [hsp]; exact frd_b16 s0
  xstep Hc with H16 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [a16]; pside)
  have a24 : Gr[4]! - 8 - 8 - 8 = s0 - 24 := by rw [a16]; exact frd_b24 s0
  xstep Hc with H24 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [a24]; pside)
  have a32 : Gr[4]! - 8 - 8 - 8 - 8 = s0 - 32 := by rw [a24]; exact frd_b32 s0
  xstep Hc with H32 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [a32]; pside)
  have a40 : Gr[4]! - 8 - 8 - 8 - 8 - 8 = s0 - 40 := by rw [a32]; exact frd_b40 s0
  xstep Hc with H40 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [a40]; pside)
  ihave HS : frdSv s0 Gr $$ [H8 H16 H24 H32 H40]
  · isplitl [H40]; · iexact H40
    isplitl [H32]; · iexact H32
    isplitl [H24]; · iexact H24
    isplitl [H16]; · iexact H16
    iexact H8
  xstep Hc
  xstep Hc
  by_cases h6 : Gr[6]! = 0
  · replace hrip : f .RIP = 0x40a990#64 := by rw [hrip, h6]; decide
    iapply (frd_ret0 (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd := fd) (u := u)
      (af := af) (p := p) (bs := bs) (dq' := dq') (pm' := pm') (os' := os) (bs' := bs) hpr' hcfg hrip
      (by rg; exact a40) (by rg) (sf_seeked_refl hfd) rfl) $$ Hc HL HS Hos He HF HB Hr K
  rw [if_neg (by rw [show (Gr[6]! == 0) = false by simpa using h6]; decide)] at hrip
  xstep Hc
  xstep Hc
  xstep Hc
  by_cases h2 : Gr[2]! = 0
  · replace hrip : f .RIP = 0x40a990#64 := by rw [hrip, h2]; decide
    iapply (frd_ret0 (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd := fd) (u := u)
      (af := af) (p := p) (bs := bs) (dq' := dq') (pm' := pm') (os' := os) (bs' := bs) hpr' hcfg hrip
      (by rg; exact a40) (by rg) (sf_seeked_refl hfd) rfl) $$ Hc HL HS Hos He HF HB Hr K
  rw [if_neg (by rw [show (Gr[2]! == 0) = false by simpa using h2]; decide)] at hrip
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [if_pos (frd_hi0 hov), if_neg (by decide)] at hrip
  xstep Hc
  xstep Hc
  xstep Hc
  have hbs : bs.length < 2 ^ 64 := hlen ▸ hov
  have hL : Gr[2]! * Gr[6]! = BitVec.ofNat 64 bs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hlen, Nat.mul_comm, Nat.mod_eq_of_lt hov]
  rw [hL] at hrip hgpr
  by_cases h0 : bs.length = 0
  · replace hrip : f .RIP = 0x40a97e#64 := by rw [hrip, h0]; decide
    iapply (frd_ret (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd := fd) (u := u)
      (af := af) (p := p) (bs := bs) (dq' := dq') (pm' := pm') (os' := os) (bs' := bs) hpr' hcfg hrip
      (by rg; exact a40) (by rg) (sf_seeked_refl hfd) rfl) $$ Hc HL HS Hos He HF HB Hr K
  replace hrip : f .RIP = 0x40a92b#64 := by
    have h' : (BitVec.ofNat 64 bs.length == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have := congrArg BitVec.toNat h; simp at this; omega
    rw [hrip, h']; decide
  xstep Hc
  xstep Hc
  have h5' : Gr[6]! ≠ 0 := h6
  have hk : (f .GPR)[4]! = s0 - 40 ∧ (f .GPR)[3]! = Gr[1]! ∧ (f .GPR)[5]! ≠ 0 ∧
      (f .GPR)[12]! = Gr[7]! ∧ (f .GPR)[13]! = BitVec.ofNat 64 0 ∧
      (f .GPR)[14]! = BitVec.ofNat 64 bs.length ∧ (f .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    refine ⟨a40, ?_, h5', ?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl | decide
  obtain ⟨k4, k3, k5, k12, k13, k14, k15⟩ := hk
  ihave HX := frd_loop (E := E) (Φ := Φ) (s0 := s0) (ra := ra) (Gr := Gr) (os := os) (fd := fd) (u := u)
    (af := af) (p := p) (bs := bs) (dq' := dq') (pm' := pm') hpr' hpw hbs $$ Ht
  iapply HX $$ %f %os %bs %0 %⟨hcfg, hrip, k4, k3, k5, k12, k13, k14, k15, by omega, sf_seeked_refl hfd, rfl⟩
    HL HS Hos He HF HB Hr K

end SafeJIT.X86.Sep
