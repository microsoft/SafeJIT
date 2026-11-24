import SafeJIT.X86.Sep.BignumLemmas

/-!
`__bn_shl` (`src/libc/bignum.c`).
-/
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The bytes of `__bn_shl`, `0x4085d0`–`0x408702`. -/
def bnShlCode : List Byte :=
  [0x8b, 0x87, 0x00, 0x02, 0x00, 0x00, 0x85, 0xc0, 0x0f, 0x84, 0x1a, 0x01, 0x00, 0x00, 0x41, 0x89,
   0xf2, 0x55, 0x49, 0x89, 0xf8, 0x41, 0xc1, 0xea, 0x05, 0x81, 0xfe, 0xff, 0x0f, 0x00, 0x00, 0x53,
   0x46, 0x8d, 0x1c, 0x10, 0x0f, 0x97, 0xc3, 0x45, 0x8d, 0x4b, 0xff, 0x83, 0xe6, 0x1f, 0x75, 0x70,
   0x41, 0x83, 0xf9, 0x7f, 0x0f, 0x8f, 0xf1, 0x00, 0x00, 0x00, 0x84, 0xdb, 0x0f, 0x85, 0xe9, 0x00,
   0x00, 0x00, 0x8d, 0x50, 0xff, 0x85, 0xd2, 0x0f, 0x88, 0x8b, 0x00, 0x00, 0x00, 0x85, 0xf6, 0x48,
   0x63, 0xc2, 0xbd, 0x20, 0x00, 0x00, 0x00, 0x0f, 0x95, 0xc3, 0x44, 0x01, 0xd2, 0x29, 0xf5, 0x48,
   0x63, 0xd2, 0x48, 0x29, 0xc2, 0x4d, 0x8d, 0x0c, 0x90, 0xeb, 0x24, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x41, 0x8b, 0x7c, 0x80, 0xfc, 0x89, 0xe9, 0xd3, 0xef, 0x41, 0x8b, 0x14, 0x80, 0x89, 0xf1, 0xd3,
   0xe2, 0x09, 0xfa, 0x41, 0x89, 0x14, 0x81, 0x48, 0x83, 0xe8, 0x01, 0x85, 0xc0, 0x78, 0x49, 0x85,
   0xc0, 0x7e, 0x04, 0x84, 0xdb, 0x75, 0xd9, 0x31, 0xff, 0xeb, 0xde, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x8d, 0x50, 0xff, 0xb9, 0x20, 0x00, 0x00, 0x00, 0x48, 0x63, 0xfa, 0x29, 0xf1, 0x41, 0x8b, 0x3c,
   0xb8, 0xd3, 0xef, 0x85, 0xff, 0x0f, 0x84, 0x75, 0xff, 0xff, 0xff, 0x41, 0x83, 0xf9, 0x7e, 0x7f,
   0x6a, 0x84, 0xdb, 0x75, 0x66, 0x49, 0x63, 0xc3, 0x41, 0x83, 0xc3, 0x01, 0x41, 0x89, 0x3c, 0x80,
   0xe9, 0x70, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x00, 0x45, 0x85, 0xd2, 0x74, 0x39, 0x4b, 0x8d, 0x14,
   0x90, 0x41, 0x83, 0xe2, 0x01, 0x4c, 0x89, 0xc0, 0x74, 0x16, 0x49, 0x8d, 0x40, 0x04, 0x41, 0xc7,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x39, 0xd0, 0x74, 0x1c, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0xc7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc0, 0x08, 0xc7, 0x40, 0xfc, 0x00, 0x00, 0x00,
   0x00, 0x48, 0x39, 0xd0, 0x75, 0xea, 0x45, 0x89, 0x98, 0x00, 0x02, 0x00, 0x00, 0x31, 0xc0, 0x5b,
   0x5d, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x31, 0xc0, 0xc3, 0xb8, 0xff, 0xff, 0xff, 0xff,
   0xeb, 0xed]

variable [G : EngineGS]

theorem bn_shl_code : textCode ⊢ codeAt 0x4085d0#64 bnShlCode := textCode_code (by decide +kernel)

theorem sh_q1 : ∀ x : BitVec 64, BitVec.ofBool (x + 4#64 - (x + BitVec.ofNat 64 (4 * 1)) == 0) = 1#1 := by
  intro x; rw [show x + 4#64 - (x + BitVec.ofNat 64 (4 * 1)) = 0#64 by bv_omega]; rfl

theorem sh_js {i : Nat} (hi : i < 128) :
    BitVec.ofBool (BitVec.setWidth 32 (BitVec.ofNat 64 i - 1#64)).msb = 1#1 ↔ i = 0 := by
  have key : ∀ x : BitVec 64, x < 128#64 → (BitVec.ofBool (BitVec.setWidth 32 (x - 1#64)).msb = 1#1 ↔ x = 0) := by
    intro x; bv_decide
  rw [key _ (by bv_omega)]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · rintro rfl; rfl

theorem sh_ns {i : Nat} (hi : i < 128) :
    ¬BitVec.ofBool (BitVec.setWidth 32 (BitVec.ofNat 64 i)).msb = 1#1 := by
  have key : ∀ x : BitVec 64, x < 128#64 → ¬BitVec.ofBool (BitVec.setWidth 32 x).msb = 1#1 := by
    intro x; bv_decide
  exact key _ (by bv_omega)

theorem sh_sx {i : Nat} (hi : i < 128) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i)) = BitVec.ofNat 64 i := by
  have key : ∀ x : BitVec 64, x < 128#64 → BitVec.signExtend 64 (BitVec.setWidth 32 x) = x := by
    intro x; bv_decide
  exact key _ (by bv_omega)

theorem sh_r9 {a : BitVec 64} {i j : Nat} (h : i + j < 128) :
    a + (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.ofNat 64 i) + BitVec.setWidth 32 (BitVec.ofNat 64 j)))) -
      BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i))) <<< 2#2 =
    a + BitVec.ofNat 64 (4 * j) := by
  have key : ∀ x y : BitVec 64, x < 128#64 → y < 128#64 → x + y < 128#64 →
      (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64
        (BitVec.setWidth 32 x + BitVec.setWidth 32 y))) -
        BitVec.signExtend 64 (BitVec.setWidth 32 x)) = y := by
    intro x y; bv_decide
  rw [key _ _ (by bv_omega) (by bv_omega) (by bv_omega), shl2_ofNat (by omega)]

theorem sh_nz {k : BitVec 32} (h : ¬k = 0#32) : ¬BitVec.ofBool (k == 0) = 1#1 := by
  revert h; bv_decide

theorem sh_jg {m : BitVec 32} {x : Nat} (hm : m ≤ 127#32) (hx : x < 2 ^ 28)
    (h : ¬(BitVec.ofBool (BitVec.setWidth 32 (BitVec.ofNat 64 x) - m == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.setWidth 32 (BitVec.ofNat 64 x) - m).msb =
        BitVec.ofBool ((BitVec.setWidth 32 (BitVec.ofNat 64 x)).ssubOverflow m))) : x ≤ m.toNat := by
  have key : ∀ y : BitVec 64, y < 268435456#64 → m ≤ 127#32 →
      ¬(BitVec.ofBool (BitVec.setWidth 32 y - m == 0) = 0#1 ∧
        BitVec.ofBool (BitVec.setWidth 32 y - m).msb = BitVec.ofBool ((BitVec.setWidth 32 y).ssubOverflow m)) →
      y ≤ BitVec.setWidth 64 m := by
    intro y; bv_decide
  have := key _ (by bv_omega) hm h
  bv_omega

theorem sh_dec {n : Nat} (h1 : 1 ≤ n) (h : n ≤ 128) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n + 18446744073709551615#64)) =
      BitVec.ofNat 64 (n - 1) := by
  have key : ∀ x : BitVec 64, 1#64 ≤ x → x ≤ 128#64 →
      BitVec.setWidth 64 (BitVec.setWidth 32 (x + 18446744073709551615#64)) = x - 1#64 := by
    intro x; bv_decide
  rw [key _ (by bv_omega) (by bv_omega)]
  bv_omega

theorem sh_q (s : BitVec 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 s) >>> (5#8 &&& 31#8)) =
      BitVec.ofNat 64 (s >>> 5).toNat := by
  have : BitVec.setWidth 32 (BitVec.setWidth 64 s) >>> (5#8 &&& 31#8) = s >>> 5 := by bv_decide
  rw [this]; apply BitVec.eq_of_toNat_eq; have := s.isLt; simp [Nat.shiftRight_eq_div_pow]; omega

theorem sh_qlt (s : BitVec 32) : (s >>> 5).toNat < 2 ^ 27 := by
  have : s >>> 5 < 134217728#32 := by bv_decide
  bv_omega

theorem sh_nq {n Q : Nat} (hn : n ≤ 128) (hQ : Q < 2 ^ 27) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n + BitVec.ofNat 64 Q)) =
      BitVec.ofNat 64 (n + Q) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem sh_nq1 {m : Nat} (h1 : 1 ≤ m) (hm : m < 2 ^ 28) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 m + 18446744073709551615#64)) =
      BitVec.ofNat 64 (m - 1) := by
  have key : ∀ x : BitVec 64, 1#64 ≤ x → x < 268435456#64 →
      BitVec.setWidth 64 (BitVec.setWidth 32 (x + 18446744073709551615#64)) = x - 1#64 := by
    intro x; bv_decide
  rw [key _ (by bv_omega) (by bv_omega)]
  bv_omega

section shl
variable {E : CoPset} {Φ : Byte → IP} {sp ra a : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16}

/-- `__bn_shl`'s frame below `sp`: the saved RBX and RBP. -/
abbrev shFr (sp : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[3]!) ∗ bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[5]!))

theorem sh_pack : ⊢ shFr sp Gr -∗ slots (sp - 16) 2 := by
  iintro ⟨H3, H5⟩
  ihave H3 := ptsN_of_bytes $$ H3
  ihave H5 := ptsN_of_bytes $$ H5
  ihave H3 := slots_of_ptsN $$ H3
  ihave H5 := slots_of_ptsN $$ H5
  iapply (slots_cat 1 1 (by bv_omega)) $$ H3 H5

/-- `__bn_shl`'s register invariant after the pushes. -/
def ShI (sp a : Addr) (Gr G : Vector (BitVec 64) 16) : Prop :=
  G[4]! = sp - 16 ∧ G[8]! = a ∧ G[12]! = Gr[12]! ∧ G[13]! = Gr[13]! ∧ G[14]! = Gr[14]! ∧ G[15]! = Gr[15]!

set_option hygiene false in
/-- `ShI` after some steps, from `hI : ShI sp a Gr G0` and `hgpr`. -/
macro "shi" : tactic => `(tactic| (
  obtain ⟨i4, i8, i12, i13, i14, i15⟩ := hI
  exact ⟨by rg; try exact i4, by rg; try exact i8, by rg; try exact i12, by rg; try exact i13, by rg; try exact i14,
    by rg; try exact i15⟩))

set_option maxHeartbeats 4000000 in
/-- `__bn_shl`'s exit (`0x4086ef`): restore RBX and RBP, return. -/
theorem sh_exit (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4086ef#64)
    (hI : ShI sp a Gr (f .GPR)) :
    ⊢ codeAt 0x4085d0#64 bnShlCode -∗ bnAt a -∗ shFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ slots (sp - 16) 2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HB ⟨H3, H5⟩ Hr K
  obtain ⟨h4, h8, h12, h13, h14, h15⟩ := hI
  generalize hG : f .GPR = G0 at *
  xstep Hc with H3 (v := Gr[3]!)
  · rw [h4]; exact hdat.load8' hfit
  · rw [h4]; simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  xstep Hc with H5 (v := Gr[5]!)
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    rw [show sp - 16 + 8 = sp - 8 by bv_omega]; exact hdat.load8' hfit
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    rw [show sp - 16 + 8 = sp - 8 by bv_omega]
    simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp)
  have g4 : (f .GPR)[4]! = sp := by rg; rw [h4]; bv_omega
  have gk : Keep Gr (f .GPR) := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rg <;> assumption
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  have hcs := gk
  subst g4
  xret
  iapply K $$ %f %(by xret_k) [HB H3 H5] Hr
  isplitl [HB]
  · iexact HB
  iapply (sh_pack (Gr := Gr)) $$ [H3 H5]
  unfold shFr; iframe H3 H5

set_option maxHeartbeats 4000000 in
/-- `__bn_shl`'s overflow exit (`0x4086fb`). -/
theorem sh_fail (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4086fb#64)
    (hI : ShI sp a Gr (f .GPR)) :
    ⊢ codeAt 0x4085d0#64 bnShlCode -∗ bnAt a -∗ shFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ slots (sp - 16) 2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HB HF Hr K
  generalize hG : f .GPR = G0 at *
  xstep Hc; xstep Hc
  iapply (sh_exit hpr' hcfg hrip (by shi)) $$ Hc HB HF Hr K

set_option maxHeartbeats 4000000 in
/-- `__bn_shl`'s count store (`0x4086e6`). -/
theorem sh_fin (hpr' : pm'.r = true) (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) {f : Regs} {c : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4086e6#64) (hI : ShI sp a Gr (f .GPR))
    (h11 : (f .GPR)[11]! = BitVec.ofNat 64 c) (hc : c ≤ 128) :
    ⊢ codeAt 0x4085d0#64 bnShlCode -∗ limbs a -∗ cnt a -∗ shFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ slots (sp - 16) 2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HL HN HF Hr K
  generalize hG : f .GPR = G0 at *
  have h8 := hI.2.1
  subst h8
  have hv : (gpr32 f 11).toNat ≤ 128 := by
    simp only [gpr32, hG, h11]
    simp [Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]; omega
  icases HN with ⟨%k, %hk, HN⟩
  rw [ptsN_eq_bytes 4 _ k]
  xstep Hc with HN writes (bytesOf 4 (gpr32 f 11))
  wstore 4
  xstep Hc
  iapply (sh_exit hpr' hcfg hrip (by shi)) $$ Hc [HL HN] HF Hr K
  iapply (bn_pack ha hv) $$ HL HN

set_option maxHeartbeats 4000000 in
/-- `__bn_shl`'s zeroing loop (`0x4086d0`), at limb `j`. -/
theorem sh_zloop (hpr' : pm'.r = true) (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) {q c : Nat}
    (hq : q ≤ 128) (hc : c ≤ 128) :
    ⊢ codeAt 0x4085d0#64 bnShlCode -∗
      ∀ f j, ⌜Cfg f ∧ f .RIP = 0x4086d0#64 ∧ ShI sp a Gr (f .GPR) ∧ (f .GPR)[11]! = BitVec.ofNat 64 c ∧
          (f .GPR)[0]! = a + BitVec.ofNat 64 (4 * j) ∧ (f .GPR)[2]! = a + BitVec.ofNat 64 (4 * q) ∧
          j + 2 ≤ q ∧ (q - j) % 2 = 0⌝ -∗
      limbs a -∗ cnt a -∗ shFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ slots (sp - 16) 2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %f %j %⟨hcfg, hrip, hI, h11, h0, h2, hj, hqj⟩ HL HN HF Hr K
  generalize hG : f .GPR = G0 at *
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G0[0]!) (4 * j) 4 (by omega) (by rw [h0]) $$ HL
  rw [ptsN_eq_bytes 4 _ w]
  xstep Hc with H0 writes (bytesOf 4 (0#32))
  wstore 4
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  xstep Hc
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G0[0]! + 8#64 + 0xfffffffffffffffc#64) (4 * (j + 1)) 4 (by omega)
    (by rw [h0]; bv_omega) $$ HL
  rw [ptsN_eq_bytes 4 _ w]
  xstep Hc with H0 writes (bytesOf 4 (0#32))
  wstore 4
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  xstep Hc; xstep Hc
  have g11 : (f .GPR)[11]! = BitVec.ofNat 64 c := by rg; exact h11
  have gI : ShI sp a Gr (f .GPR) := by shi
  by_cases hq2 : j + 2 = q
  · have hb : (G0[0]! + 8#64 - G0[2]! == 0) = true := by
      simp only [beq_iff_eq]; rw [h0, h2]; subst hq2; bv_omega
    rw [hb, if_neg (by decide)] at hrip
    iapply (sh_fin hpr' ha hcfg hrip gI g11 hc) $$ Hc HL HN HF Hr K
  have hb : (G0[0]! + 8#64 - G0[2]! == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; rw [h0, h2]; bv_omega
  rw [hb, if_pos (by decide)] at hrip
  iapply IH $$ %f %(j + 2) %⟨hcfg, hrip, gI, g11, by rg; rw [h0]; bv_omega, by rg; exact h2, by omega,
    by omega⟩ HL HN HF Hr K

set_option maxHeartbeats 4000000 in
/-- `__bn_shl`'s zeroing of the low `q` limbs (`0x4086a8`). -/
theorem sh_zero (hpr' : pm'.r = true) (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) {f : Regs} {q c : Nat}
    (hq : q ≤ 128) (hc : c ≤ 128) (hcfg : Cfg f) (hrip : f .RIP = 0x4086a8#64) (hI : ShI sp a Gr (f .GPR))
    (h11 : (f .GPR)[11]! = BitVec.ofNat 64 c) (h10 : (f .GPR)[10]! = BitVec.ofNat 64 q) :
    ⊢ codeAt 0x4085d0#64 bnShlCode -∗ limbs a -∗ cnt a -∗ shFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ slots (sp - 16) 2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HL HN HF Hr K
  generalize hG : f .GPR = G0 at *
  have h8 := hI.2.1
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, hG, h10] at hrip
  have hsw : BitVec.setWidth 32 (BitVec.ofNat 64 q) = BitVec.ofNat 32 q := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega)]
  rw [hsw] at hrip
  by_cases hq0 : q = 0
  · subst hq0
    rw [if_pos (by decide)] at hrip
    iapply (sh_fin hpr' ha hcfg hrip (by rw [hgpr]; exact hI) (by rw [hgpr]; exact h11) hc) $$ Hc HL HN HF Hr K
  have hb : (BitVec.ofNat 32 q == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; bv_omega
  rw [hb, if_neg (by decide)] at hrip
  xstep Hc
  have e := hgpr
  xstep Hc; xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, e, hG, h10, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hrip
  rw [hsw] at hrip
  have g11 : (f .GPR)[11]! = BitVec.ofNat 64 c := by rg; exact h11
  have g2 : (f .GPR)[2]! = a + BitVec.ofNat 64 (4 * q) := by
    rg; rw [h8, h10, shl2_ofNat (by omega)]
  have gI : ShI sp a Gr (f .GPR) := by
    obtain ⟨i4, i8, i12, i13, i14, i15⟩ := hI
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rg <;> assumption
  by_cases hp : q % 2 = 0
  · have hb : (BitVec.ofNat 32 q &&& 1#32 == 0) = true := by
      simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [Nat.and_one_is_mod]; omega
    rw [hb, if_pos (by decide)] at hrip
    iapply (sh_zloop (q := q) hpr' ha hq hc) $$ Hc %f %0 %⟨hcfg, hrip, gI, g11, by rg; rw [h8]; simp, g2,
      by omega, by omega⟩ HL HN HF Hr K
  have hb : (BitVec.ofNat 32 q &&& 1#32 == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h
    have := congrArg BitVec.toNat h; simp [Nat.and_one_is_mod] at this; omega
  rw [hb, if_neg (by decide)] at hrip
  clear e
  generalize hG1 : f .GPR = G1 at *
  have h8' := gI.2.1
  xstep Hc
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G1[8]!) 0 4 (by omega) (by rw [h8']; simp) $$ HL
  rw [ptsN_eq_bytes 4 _ w]
  xstep Hc with H0 writes (bytesOf 4 (0#32))
  wstore 4
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  xstep Hc; xstep Hc
  rw [h8', g2] at hrip
  have gI' : ShI sp a Gr (f .GPR) := by
    obtain ⟨i4, i8, i12, i13, i14, i15⟩ := gI
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rg <;> assumption
  by_cases hq1 : q = 1
  · subst hq1
    rw [if_pos (sh_q1 _)] at hrip
    iapply (sh_fin hpr' ha hcfg hrip gI' (by rg; exact g11) hc) $$ Hc HL HN HF Hr K
  have hb1 : (a + 4#64 - (a + BitVec.ofNat 64 (4 * q)) == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; bv_omega
  rw [hb1, if_neg (by decide)] at hrip
  xstep Hc
  have gI'' : ShI sp a Gr (f .GPR) := by
    obtain ⟨i4, i8, i12, i13, i14, i15⟩ := gI
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rg <;> assumption
  iapply (sh_zloop (q := q) hpr' ha hq hc) $$ Hc %f %1 %⟨hcfg, hrip, gI'', by rg; exact g11, by rg; rw [h8'],
    by rg; exact g2, by omega, by omega⟩ HL HN HF Hr K

set_option maxHeartbeats 8000000 in
/-- `__bn_shl`'s shifting loop (`0x40865f`), at limb `i`. -/
theorem sh_loop (hpr' : pm'.r = true) (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) {n q c : Nat}
    (hnq : n + q ≤ 128) (hc : c ≤ 128) :
    ⊢ codeAt 0x4085d0#64 bnShlCode -∗
      ∀ f i, ⌜Cfg f ∧ f .RIP = 0x40865f#64 ∧ ShI sp a Gr (f .GPR) ∧ (f .GPR)[11]! = BitVec.ofNat 64 c ∧
          (f .GPR)[10]! = BitVec.ofNat 64 q ∧ (f .GPR)[9]! = a + BitVec.ofNat 64 (4 * q) ∧
          (f .GPR)[0]! = BitVec.ofNat 64 i ∧ i < n⌝ -∗
      limbs a -∗ cnt a -∗ shFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ slots (sp - 16) 2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro %f %i %⟨hcfg, hrip, hI, h11, h10, h9, h0, hi⟩ HL HN HF Hr K
  generalize hG : f .GPR = G0 at *
  have h8 := hI.2.1
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, hG, h0] at hrip
  split at hrip
  case' isTrue =>
    xstep Hc; xstep Hc
    have gI : ShI sp a Gr (f .GPR) := by
      obtain ⟨i4, i8, i12, i13, i14, i15⟩ := hI
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rg <;> assumption
    have g0 : (f .GPR)[0]! = BitVec.ofNat 64 i := by rg; exact h0
    have g9 : (f .GPR)[9]! = a + BitVec.ofNat 64 (4 * q) := by rg; exact h9
    have g10 : (f .GPR)[10]! = BitVec.ofNat 64 q := by rg; exact h10
    have g11 : (f .GPR)[11]! = BitVec.ofNat 64 c := by rg; exact h11
    clear hI h0 h9 h10 h11 h8
    generalize hG1 : f .GPR = G1 at *
    clear hgpr
  case' isFalse =>
    rename_i hj
    have hi0 : i ≠ 0 := by rintro rfl; apply hj; left; decide
    xstep Hc; xstep Hc
    split at hrip
    case' isTrue =>
      ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G0[8]! + G0[0]! <<< 2#2 + 0xfffffffffffffffc#64) (4 * (i - 1)) 4
        (by omega) (by rw [h0, h8, shl2_ofNat (by omega)]; bv_omega) $$ HL
      rw [ptsN_eq_bytes 4 _ w]
      xstep Hc with H0 (v := w)
      wload 4
      ihave HL := HW $$ %_ [H0]
      · rw [ptsN_eq_bytes]; iexact H0
      xstep Hc; xstep Hc
      have gI : ShI sp a Gr (f .GPR) := by
        obtain ⟨i4, i8, i12, i13, i14, i15⟩ := hI
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rg <;> assumption
      have g0 : (f .GPR)[0]! = BitVec.ofNat 64 i := by rg; exact h0
      have g9 : (f .GPR)[9]! = a + BitVec.ofNat 64 (4 * q) := by rg; exact h9
      have g10 : (f .GPR)[10]! = BitVec.ofNat 64 q := by rg; exact h10
      have g11 : (f .GPR)[11]! = BitVec.ofNat 64 c := by rg; exact h11
      clear hI h0 h9 h10 h11 h8
      generalize hG1 : f .GPR = G1 at *
      clear hgpr
    case' isFalse =>
      xstep Hc; xstep Hc
      have gI : ShI sp a Gr (f .GPR) := by
        obtain ⟨i4, i8, i12, i13, i14, i15⟩ := hI
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rg <;> assumption
      have g0 : (f .GPR)[0]! = BitVec.ofNat 64 i := by rg; exact h0
      have g9 : (f .GPR)[9]! = a + BitVec.ofNat 64 (4 * q) := by rg; exact h9
      have g10 : (f .GPR)[10]! = BitVec.ofNat 64 q := by rg; exact h10
      have g11 : (f .GPR)[11]! = BitVec.ofNat 64 c := by rg; exact h11
      clear hI h0 h9 h10 h11 h8
      generalize hG1 : f .GPR = G1 at *
      clear hgpr
  all_goals
    have g8 := gI.2.1
    ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G1[8]! + G1[0]! <<< 2#2) (4 * i) 4 (by omega)
      (by rw [g0, g8, shl2_ofNat (by omega)]) $$ HL
    rw [ptsN_eq_bytes 4 _ w]
    xstep Hc with H0 (v := w)
    wload 4
    ihave HL := HW $$ %_ [H0]
    · rw [ptsN_eq_bytes]; iexact H0
    xstep Hc; xstep Hc; xstep Hc
    ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G1[9]! + G1[0]! <<< 2#2) (4 * (q + i)) 4 (by omega)
      (by rw [g0, g9, shl2_ofNat (by omega)]; bv_omega) $$ HL
    rw [ptsN_eq_bytes 4 _ w]
    xstep Hc with H0 writes (bytesOf 4 (gpr32 f 2))
    wstore 4
    ihave HL := HW $$ %_ [H0]
    · rw [ptsN_eq_bytes]; iexact H0
    xstep Hc
    have e := hgpr
    xstep Hc; xstep Hc
    simp (disch := decide) only [gpr32, e, vector_set!_getElem!_ne, vector_set!_getElem!_self, g0] at hrip
    have gI' : ShI sp a Gr (f .GPR) := by
      obtain ⟨i4, i8, i12, i13, i14, i15⟩ := gI
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rg <;> assumption
    by_cases hi0 : i = 0
    · rw [if_pos ((sh_js (by omega)).2 hi0)] at hrip
      iapply (sh_zero (q := q) (c := c) hpr' ha (by omega) hc hcfg hrip gI' (by rg; exact g11) (by rg; exact g10))
        $$ Hc HL HN HF Hr K
    rw [if_neg (fun h => hi0 ((sh_js (by omega)).1 h))] at hrip
    iapply IH $$ %f %(i - 1) %⟨hcfg, hrip, gI', by rg; exact g11, by rg; exact g10, by rg; exact g9,
      by rg; rw [g0]; bv_omega, by omega⟩ HL HN HF Hr K

set_option maxHeartbeats 4000000 in
/-- `__bn_shl`'s loop setup (`0x408615`). -/
theorem sh_setup (hpr' : pm'.r = true) (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) {f : Regs} {n q c : Nat}
    (hn : 1 ≤ n) (hnq : n + q ≤ 128) (hc : c ≤ 128) (hcfg : Cfg f) (hrip : f .RIP = 0x408615#64)
    (hI : ShI sp a Gr (f .GPR)) (h11 : (f .GPR)[11]! = BitVec.ofNat 64 c)
    (h10 : (f .GPR)[10]! = BitVec.ofNat 64 q) (h2 : (f .GPR)[2]! = BitVec.ofNat 64 (n - 1)) :
    ⊢ codeAt 0x4085d0#64 bnShlCode -∗ limbs a -∗ cnt a -∗ shFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ slots (sp - 16) 2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HL HN HF Hr K
  generalize hG : f .GPR = G0 at *
  have h8 := hI.2.1
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, hG, h2] at hrip
  rw [if_neg (sh_ns (by omega))] at hrip
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc; xstep Hc
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc
  have e5 := hgpr
  xstep Hc
  have e6 := hgpr
  xstep Hc
  have e7 := hgpr
  xstep Hc; xstep Hc
  have gI : ShI sp a Gr (f .GPR) := by
    obtain ⟨i4, i8, i12, i13, i14, i15⟩ := hI
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rg <;> assumption
  iapply (sh_loop (n := n) (q := q) hpr' ha hnq hc) $$ Hc %f %(n - 1) %⟨hcfg, hrip, gI, by rg; exact h11,
    by rg; exact h10, ?_, ?_, by omega⟩ HL HN HF Hr K
  all_goals rg
  all_goals simp (disch := decide) only [gpr32, e1, e2, e3, e4, e5, e6, e7, hG, h2, h10, h8,
    vector_set!_getElem!_ne, vector_set!_getElem!_self]
  · exact sh_r9 (by omega)
  · exact sh_sx (by omega)

set_option maxHeartbeats 4000000 in
/-- `__bn_shl`'s range checks (`0x408600`) when no carry limb is needed. -/
theorem sh_mid (hpr' : pm'.r = true) (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) {f : Regs} {n q : Nat}
    (hn : 1 ≤ n) (hn' : n ≤ 128) (hq : q < 2 ^ 27) (hcfg : Cfg f) (hrip : f .RIP = 0x408600#64)
    (hI : ShI sp a Gr (f .GPR)) (h0 : (f .GPR)[0]! = BitVec.ofNat 64 n)
    (h11 : (f .GPR)[11]! = BitVec.ofNat 64 (n + q))
    (h10 : (f .GPR)[10]! = BitVec.ofNat 64 q) (h9 : (f .GPR)[9]! = BitVec.ofNat 64 (n + q - 1)) :
    ⊢ codeAt 0x4085d0#64 bnShlCode -∗ limbs a -∗ cnt a -∗ shFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(bnAt a ∗ slots (sp - 16) 2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HL HN HF Hr K
  generalize hG : f .GPR = G0 at *
  xstep Hc; xstep Hc
  simp (disch := decide) only [gpr32, hG, h9] at hrip
  split at hrip
  · ihave HB := bn_pack' ha $$ HL HN
    iapply (sh_fail hpr' hcfg hrip (by rw [hgpr]; exact hI)) $$ Hc HB HF Hr K
  rename_i hj
  have hnq := sh_jg (by decide) (by omega) hj
  simp at hnq
  xstep Hc; xstep Hc
  split at hrip
  · ihave HB := bn_pack' ha $$ HL HN
    iapply (sh_fail hpr' hcfg hrip (by rw [hgpr]; exact hI)) $$ Hc HB HF Hr K
  xstep Hc
  have hn1 := sh_dec hn hn'
  iapply (sh_setup (n := n) (q := q) (c := n + q) hpr' ha hn hnq hnq hcfg hrip (by shi) (by rg; exact h11)
    (by rg; exact h10) ?_) $$ Hc HL HN HF Hr K
  rg
  simp (disch := decide) only [h0, hn1]

end shl

end SafeJIT.X86.Sep
