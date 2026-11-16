/-
`parse_int` (at `0x410850`, `src/libc/strtod.c`) in the separation logic: it reads a
C string and writes `*neg`, `*ovf`, `*end` (when `end` is non-null) and `errno`;
only safety is specified.  Arguments: RDI = s, RSI = end, EDX = base, RCX = neg,
R8 = max, R9 = ovf.
-/
import SafeJITX86.Sep.Intf.Strtol
import SafeJITX86.Sep.Lemmas
import SafeJITX86.Bridges

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `parse_int`, `0x410850`–`0x4109d8`. -/
def parseIntCode : List Byte :=
  [0x49, 0x89, 0xfa, 0x89, 0xd7, 0x41, 0x54, 0x49, 0x89, 0xf3, 0x41, 0x0f, 0xb6, 0x02, 0x55, 0x4c,
   0x89, 0xd6, 0x53, 0x89, 0xc2, 0x83, 0xe8, 0x09, 0x83, 0xf8, 0x04, 0x77, 0x15, 0x0f, 0x1f, 0x00,
   0x0f, 0xb6, 0x46, 0x01, 0x48, 0x83, 0xc6, 0x01, 0x89, 0xc2, 0x83, 0xe8, 0x09, 0x83, 0xf8, 0x04,
   0x76, 0xee, 0x80, 0xfa, 0x20, 0x74, 0xe9, 0xc7, 0x01, 0x00, 0x00, 0x00, 0x00, 0x41, 0xc7, 0x01,
   0x00, 0x00, 0x00, 0x00, 0x0f, 0xb6, 0x06, 0x8d, 0x50, 0xd5, 0x81, 0xe2, 0xfd, 0x00, 0x00, 0x00,
   0x75, 0x0e, 0x48, 0x83, 0xc6, 0x01, 0x3c, 0x2d, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x89, 0x01,
   0xf7, 0xc7, 0xef, 0xff, 0xff, 0xff, 0x75, 0x78, 0x80, 0x3e, 0x30, 0x0f, 0x84, 0xcf, 0x00, 0x00,
   0x00, 0x83, 0xff, 0x01, 0x19, 0xff, 0x83, 0xe7, 0xfa, 0x83, 0xc7, 0x10, 0x48, 0x89, 0xf3, 0x31,
   0xed, 0x4c, 0x63, 0xe7, 0xeb, 0x15, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x41, 0xc7, 0x01, 0x01, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc3, 0x01, 0x0f, 0xbe, 0x13, 0x8d, 0x42,
   0xd0, 0x83, 0xf8, 0x09, 0x76, 0x17, 0x8d, 0x42, 0x9f, 0x83, 0xf8, 0x19, 0x0f, 0x86, 0x86, 0x00,
   0x00, 0x00, 0x8d, 0x42, 0xbf, 0x83, 0xf8, 0x19, 0x77, 0x4e, 0x8d, 0x42, 0xc9, 0x39, 0xf8, 0x7d,
   0x47, 0x48, 0x63, 0xc8, 0x4c, 0x89, 0xc0, 0x31, 0xd2, 0x48, 0x29, 0xc8, 0x49, 0xf7, 0xf4, 0x48,
   0x39, 0xe8, 0x72, 0xbc, 0x49, 0x0f, 0xaf, 0xec, 0x48, 0x01, 0xcd, 0xeb, 0xba, 0x0f, 0x1f, 0x00,
   0x8d, 0x47, 0xfe, 0x83, 0xf8, 0x22, 0x76, 0x94, 0xc7, 0x05, 0x42, 0xc9, 0x02, 0x00, 0x16, 0x00,
   0x00, 0x00, 0x4d, 0x85, 0xdb, 0x74, 0x03, 0x4d, 0x89, 0x13, 0x31, 0xed, 0x48, 0x89, 0xe8, 0x5b,
   0x5d, 0x41, 0x5c, 0xc3, 0x0f, 0x1f, 0x40, 0x00, 0x4d, 0x85, 0xdb, 0x74, 0x0a, 0x48, 0x39, 0xf3,
   0x49, 0x0f, 0x44, 0xda, 0x49, 0x89, 0x1b, 0x41, 0x8b, 0x01, 0x85, 0xc0, 0x74, 0xde, 0xc7, 0x05,
   0x0c, 0xc9, 0x02, 0x00, 0x22, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc5, 0x5b, 0x48, 0x89, 0xe8, 0x5d,
   0x41, 0x5c, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x8d, 0x42, 0xa9, 0xeb, 0x80, 0x0f, 0x1f, 0x00,
   0x0f, 0xb6, 0x46, 0x01, 0x83, 0xe0, 0xdf, 0x3c, 0x58, 0x75, 0x2d, 0x0f, 0xb6, 0x46, 0x02, 0x83,
   0xe8, 0x30, 0x3c, 0x36, 0x77, 0x22, 0x48, 0xba, 0xff, 0x03, 0x7e, 0x00, 0x00, 0x00, 0x7e, 0x00,
   0x48, 0x0f, 0xa3, 0xc2, 0x73, 0x12, 0x48, 0x83, 0xc6, 0x02, 0xbf, 0x10, 0x00, 0x00, 0x00, 0xe9,
   0x08, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00, 0x83, 0xff, 0x01, 0x19, 0xff, 0x83, 0xe7, 0xf8,
   0x83, 0xc7, 0x10, 0xe9, 0xf4, 0xfe, 0xff, 0xff]

variable [G : EngineGS]

theorem parse_int_code : textCode ⊢ codeAt 0x410850#64 parseIntCode := textCode_code (by decide +kernel)

/-- The registers `parse_int` keeps after its prologue, relative to the entry registers `G0`. -/
structure PInv (G0 G : Vector (BitVec 64) 16) : Prop where
  h4 : G[4]! = G0[4]! - 24
  h9 : G[9]! = G0[9]!
  h10 : G[10]! = G0[7]!
  h11 : G[11]! = G0[6]!
  h13 : G[13]! = G0[13]!
  h14 : G[14]! = G0[14]!
  h15 : G[15]! = G0[15]!

theorem PInv.set {G0 G : Vector (BitVec 64) 16} {i : Nat} {v : BitVec 64} (h : PInv G0 G)
    (hi : i ∈ [0, 1, 2, 3, 5, 6, 7, 8, 12] := by decide) : PInv G0 (G.set! i v) := by
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
  constructor <;>
  · rw [vector_set!_getElem!_ne _ _ _ _ (by omega)]
    first | exact h.h4 | exact h.h9 | exact h.h10 | exact h.h11 | exact h.h13 | exact h.h14 | exact h.h15

set_option hygiene false in
/-- Prove `PInv G0 (f .GPR)` from `hgpr` and `hP` after steps writing other registers. -/
macro "pinv" hP:term : tactic => `(tactic| (
  rw [hgpr]; repeat (first | refine PInv.set ?_ | exact $hP)))

theorem load_at {μ : Mem} {a b : Addr} {n : Nat} {w : BitVec (8 * n)} (h : a = b)
    (hl : μ.load b n = some w) : μ.load a n = some w := h ▸ hl

theorem readable_at {μ : Mem} {a b : Addr} {n : Nat} (hl : μ.readable b n) (h : a = b) :
    μ.readable a n := h ▸ hl

theorem writable_at {μ : Mem} {a b : Addr} {n : Nat} (hl : μ.writable b n) (h : a = b) :
    μ.writable a n := h ▸ hl

omit G in
theorem Holds.readable8 {μ : Mem} {a : Addr} {p : Perm} {w : BitVec 64} (h : Holds μ a p (qword w))
    (hw : a.toNat + (qword w).length < 2 ^ 64) (hq : p.r = true) : μ.readable a 8 := by
  simpa using h.readable hw hq (n := 8) (off := 0) (by simp [qword])

theorem st_errno_intro {w : BitVec (8 * 4)} : bytesAt 0x43d284#64 rwPerm (bytesOf 4 w) ⊢ errno := by
  unfold errno; iintro H; iexists w; rw [ptsN_eq_bytes]; iexact H
theorem st_errno_open : errno ⊢ ∃ w : BitVec (8 * 4), bytesAt 0x43d284#64 rwPerm (bytesOf 4 w) := by
  unfold errno; iintro ⟨%w, H⟩; iexists w; rw [ptsN_eq_bytes]; iexact H

omit G in
theorem ofBool_eq_one {b : Bool} : BitVec.ofBool b = 1#1 ↔ b = true := by cases b <;> decide

theorem st_endIn_at {e s : Addr} {n k : Nat} {v : BitVec (8 * 8)} (hal : e.toNat % 8 = 0) (hk : k ≤ n)
    (hv : v = s + BitVec.ofNat 64 k) : bytesAt e rwPerm (bytesOf 8 v) ⊢ endIn e s n := by
  iintro H; iright; isplitr; · ipureintro; exact hal
  iexists k; isplitr; · ipureintro; exact hk
  rw [ptsN_eq_bytes, ← hv]; iexact H

theorem canonical_at {a b : Addr} (hl : Canonical b) (h : a = b) : Canonical a := h ▸ hl

omit G in
theorem leBytes_bytesOf4 (w : BitVec 32) : leBytes 4 (fun j => (bytesOf 4 w).getD (0 + j) 0) = w := by
  simp [bytesOf, leBytes]
  bv_decide

omit G in
theorem Holds.load4 {μ : Mem} {a : Addr} {p : Perm} {w : BitVec 32} (h : Holds μ a p (bytesOf 4 w))
    (hw : a.toNat + (bytesOf 4 w).length < 2 ^ 64) : μ.load a 4 = some w := by
  have := h.load hw (n := 4) (off := 0) (by simp)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at this
  exact this.trans (congrArg some (leBytes_bytesOf4 w))

omit G in
theorem Holds.readable4 {μ : Mem} {a : Addr} {p : Perm} {w : BitVec 32} (h : Holds μ a p (bytesOf 4 w))
    (hw : a.toNat + (bytesOf 4 w).length < 2 ^ 64) (hq : p.r = true) : μ.readable a 4 := by
  simpa using h.readable hw hq (n := 4) (off := 0) (by simp)

omit G in
theorem Holds.writable4 {μ : Mem} {a : Addr} {p : Perm} {w : BitVec 32} (h : Holds μ a p (bytesOf 4 w))
    (hw : a.toNat + (bytesOf 4 w).length < 2 ^ 64) (hq : p.w = true) : μ.writable a 4 := by
  simpa using h.writable hw hq (n := 4) (off := 0) (by simp)

omit G in
theorem Holds.writable8 {μ : Mem} {a : Addr} {p : Perm} {w : BitVec (8 * 8)}
    (h : Holds μ a p (bytesOf 8 w)) (hw : a.toNat + (bytesOf 8 w).length < 2 ^ 64) (hq : p.w = true) :
    μ.writable a 8 := by
  simpa using h.writable hw hq (n := 8) (off := 0) (by simp)

omit G in
theorem Holds.readable8' {μ : Mem} {a : Addr} {p : Perm} {w : BitVec (8 * 8)}
    (h : Holds μ a p (bytesOf 8 w)) (hw : a.toNat + (bytesOf 8 w).length < 2 ^ 64) (hq : p.r = true) :
    μ.readable a 8 := by
  simpa using h.readable hw hq (n := 8) (off := 0) (by simp)

theorem user_canonical0 {a : Addr} {n : Nat} (hn : 0 < n)
    (h : ∀ i, i < n → UserAddr (a + BitVec.ofNat 64 i)) : Canonical a := by
  simpa using (h 0 hn).canonical

set_option hygiene false in
/-- The side goals of a 4- or 8-byte access to an owned word at `b` (`he : a = b`, solved
by `rw` and `bv_omega`). -/
macro "wside" he:term : tactic => `(tactic| first
  | exact canonical_at (user_canonical0 (by simp) huser) (by rw [$he:term] <;> bv_omega)
  | exact load_at (by rw [$he:term] <;> bv_omega) (hdat.load4 hfit)
  | exact readable_at (hdat.readable4 hfit rfl) (by rw [$he:term] <;> bv_omega)
  | exact writable_at (hdat.writable4 hfit rfl) (by rw [$he:term] <;> bv_omega)
  | exact writes_store _
  | exact hdat.store (by simp) (by decide) _
  | (rw [$he:term]; exact writes_store _)
  | (rw [$he:term]; exact hdat.store (by simp) (by decide) _))

omit G in
theorem writes_store_at {μ : Mem} {a b : Addr} {n m : Nat} (w : BitVec (8 * n)) (h : a = b)
    (hm : m = n) : Writes b m μ (μ.store a n w) := by subst h hm; exact writes_store w

omit G in
theorem holds_store_at {μ : Mem} {a b : Addr} {p : Perm} {bs : List Byte} {n : Nat}
    (hd : Holds μ b p bs) (hl : bs.length = n) (hn : n < 2 ^ 64) (w : BitVec (8 * n)) (h : a = b) :
    Holds (μ.store a n w) b p (bytesOf n w) := h ▸ hd.store hl hn w

set_option hygiene false in
/-- The side goals of an 8-byte push to an owned stack word at `b` (`he : a = _`). -/
macro "pside" he:term : tactic => `(tactic| first
  | exact canonical_at (user_canonical0 (by simp) huser) (by (try rw [$he:term]) <;> bv_omega)
  | exact readable_at (hdat.readable8' hfit rfl) (by (try rw [$he:term]) <;> bv_omega)
  | exact writable_at (hdat.writable8 hfit rfl) (by (try rw [$he:term]) <;> bv_omega)
  | exact writes_store_at _ (by (try rw [$he:term]) <;> bv_omega) (by simp)
  | exact holds_store_at hdat (by simp) (by decide) _ (by (try rw [$he:term]) <;> bv_omega))

set_option hygiene false in
/-- `wside` for an 8-byte store. -/
macro "wside8" he:term : tactic => `(tactic| first
  | exact canonical_at (user_canonical0 (by simp) huser) (by rw [$he:term] <;> bv_omega)
  | exact readable_at (hdat.readable8' hfit rfl) (by rw [$he:term] <;> bv_omega)
  | exact writable_at (hdat.writable8 hfit rfl) (by rw [$he:term] <;> bv_omega)
  | exact writes_store _
  | exact hdat.store (by simp) (by decide) _
  | (rw [$he:term]; exact writes_store _)
  | (rw [$he:term]; exact hdat.store (by simp) (by decide) _))

set_option hygiene false in
/-- The side goals of an 8-byte stack load at an address `b + off`, with `he : b = _`. -/
macro "sload" he:term : tactic => `(tactic| first
  | exact load_at (by rw [$he:term] <;> bv_omega) (hdat.load8 hfit)
  | exact readable_at (hdat.readable8 hfit rfl) (by rw [$he:term] <;> bv_omega)
  | exact readable_at (hdat.readable8 hfit hpr') (by rw [$he:term] <;> bv_omega))

theorem p_slot_of_qword {a : Addr} {w : BitVec 64} : ⊢ bytesAt a rwPerm (qword w) -∗ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

/-- Reassemble three stack words as `slots a 3`. -/
theorem p_slots3 {a b c : Addr} {u v w : BitVec 64} (hb : b = a + 8) (hc : c = a + 16) :
    ⊢ bytesAt a rwPerm (qword u) -∗ bytesAt b rwPerm (qword v) -∗ bytesAt c rwPerm (qword w) -∗
      slots a 3 := by
  iintro Ha Hb Hc
  ihave Ha := p_slot_of_qword $$ Ha
  ihave Hb := p_slot_of_qword $$ Hb
  ihave Hc := p_slot_of_qword $$ Hc
  ihave H := slots_cat 1 1 (by rw [hb]; rfl) $$ Ha Hb
  iapply (slots_cat 2 1 (by rw [hc]; rfl)) $$ H Hc

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {dq : DFrac} {ps : Perm} {str : List Byte} {G0 : Vector (BitVec 64) 16}

/-- What `parse_int` gives back on return. -/
abbrev pQ (dq : DFrac) (ps : Perm) (str : List Byte) (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(errno ∗ endIn G0[6]! G0[7]! str.length ∗ word4 G0[1]! ∗ word4 G0[9]! ∗
    bytesQ G0[7]! dq ps (str ++ [0]))

/-- `parse_int`'s frame: the saved RBX, RBP, R12, the return address and the continuation. -/
abbrev pFrame (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (dq : DFrac)
    (ps : Perm) (str : List Byte) (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(ptsN (G0[4]! - 24) (.own 1) rwPerm 8 G0[3]! ∗ ptsN (G0[4]! - 16) (.own 1) rwPerm 8 G0[5]! ∗
    ptsN (G0[4]! - 8) (.own 1) rwPerm 8 G0[12]! ∗ bytesQ G0[4]! dq' pm' (qword ra) ∗
    retK E Φ G0[4]! ra dq' pm' G0 (fun _ => iprop(slots (G0[4]! - 24) 3 ∗ pQ dq ps str G0)))

set_option maxHeartbeats 4000000 in
/-- The epilogues at `0x41094c` and `0x41097b`: restore RBX, RBP, R12 and return. -/
theorem p_exit (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x41094c#64 ∨ f .RIP = 0x41097b#64) (hP : PInv G0 (f .GPR)) :
    ⊢ codeAt 0x410850#64 parseIntCode -∗ pFrame E Φ ra dq' pm' dq ps str G0 -∗
      pQ dq ps str G0 -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc ⟨Hb, Hp, H12, Hr, K⟩ HQ
  simp only [ptsN_eq_bytes, bytesOf_qword]
  have h4 := hP.h4
  generalize hG : f .GPR = Gr at *
  have g4 : Gr[4]! = G0[4]! - 24 := h4
  rcases hrip with hrip | hrip
  · xstep Hc
    xstep Hc with Hb (v := G0[3]!)
    all_goals try sload g4
    xstep Hc with Hp (v := G0[5]!)
    all_goals try sload g4
    xstep Hc with H12 (v := G0[12]!)
    all_goals try sload g4
    xstep Hc with Hr (v := ra)
    all_goals try sload g4
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ [Hb Hp H12 HQ] Hr
    · rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), g4]; bv_omega
    · simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false]
      rintro i (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · exact hP.h13
      · exact hP.h14
      · exact hP.h15
    · isplitl [Hb Hp H12]
      · iapply (p_slots3 (by bv_omega) (by bv_omega)) $$ Hb Hp H12
      · iexact HQ
  · xstep Hc with Hb (v := G0[3]!)
    all_goals try sload g4
    xstep Hc
    xstep Hc with Hp (v := G0[5]!)
    all_goals try sload g4
    xstep Hc with H12 (v := G0[12]!)
    all_goals try sload g4
    xstep Hc with Hr (v := ra)
    all_goals try sload g4
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ [Hb Hp H12 HQ] Hr
    · rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), g4]; bv_omega
    · simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false]
      rintro i (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · exact hP.h13
      · exact hP.h14
      · exact hP.h15
    · isplitl [Hb Hp H12]
      · iapply (p_slots3 (by bv_omega) (by bv_omega)) $$ Hb Hp H12
      · iexact HQ


/-- The resources of `parse_int`'s body. -/
abbrev pBody (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (dq : DFrac)
    (ps : Perm) (str : List Byte) (G0 : Vector (BitVec 64) 16) (f : Regs) : IP :=
  iprop(codeAt 0x410850#64 parseIntCode -∗ bytesQ G0[7]! dq ps (str ++ [0]) -∗ word4 G0[1]! -∗
    word4 G0[9]! -∗ endOut G0[6]! -∗ errno -∗ pFrame E Φ ra dq' pm' dq ps str G0 -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

set_option maxHeartbeats 4000000 in
/-- `0x410967`: report overflow through `errno`, return. -/
theorem p_ovf (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410967#64)
    (hP : PInv G0 (f .GPR)) :
    ⊢ codeAt 0x410850#64 parseIntCode -∗ pFrame E Φ ra dq' pm' dq ps str G0 -∗
      bytesQ G0[7]! dq ps (str ++ [0]) -∗ word4 G0[1]! -∗ word4 G0[9]! -∗
      endIn G0[6]! G0[7]! str.length -∗ errno -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HF HS Hn ⟨%w, Ho⟩ HE Herr
  rw [ptsN_eq_bytes]
  generalize hG : f .GPR = Gr at *
  have h9 := hP.h9
  xstep Hc with Ho (v := w)
  all_goals try wside h9
  xstep Hc
  xstep Hc
  split at hrip
  · iapply p_exit hpr' hcfg (.inl hrip) (by pinv hP) $$ Hc HF
    isplitl [Herr]; · iexact Herr
    isplitl [HE]; · iexact HE
    isplitl [Hn]; · iexact Hn
    isplitl [Ho]
    · iexists w; rw [ptsN_eq_bytes]; iexact Ho
    · iexact HS
  · ihave He := st_errno_open $$ Herr
    icases He with ⟨%e, He⟩
    xstep Hc with He writes (bytesOf 4 0x22#32)
    · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
    · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
    · exact writes_store _
    · exact hdat.store (n := 4) (by simp) (by decide) _
    ihave He := st_errno_intro $$ He
    xstep Hc
    iapply p_exit hpr' hcfg (.inr hrip) (by pinv hP) $$ Hc HF
    isplitl [He]; · iexact He
    isplitl [HE]; · iexact HE
    isplitl [Hn]; · iexact Hn
    isplitl [Ho]
    · iexists w; rw [ptsN_eq_bytes]; iexact Ho
    · iexact HS

set_option maxHeartbeats 4000000 in
/-- `0x410958`: store `*end` (if non-null), report overflow through `errno`, return. -/
theorem p_end (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410958#64)
    (hP : PInv G0 (f .GPR)) (k : Nat) (hk : k ≤ str.length)
    (h3 : (f .GPR)[3]! = G0[7]! + BitVec.ofNat 64 k) :
    ⊢ pBody E Φ ra dq' pm' dq ps str G0 f := by
  iintro #Hc HS Hn Ho HE Herr HF
  generalize hG : f .GPR = Gr at *
  have h11 := hP.h11
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hz
    have he : G0[6]! = 0 := by rw [← h11]; simpa [ofBool_eq_one] using hz
    iapply p_ovf hpr' hcfg hrip (by pinv hP) $$ Hc HF HS Hn Ho [HE] Herr
    ileft; ipureintro; exact he
  · rename_i hz
    have hne : G0[6]! ≠ 0 := by rw [← h11]; simpa [ofBool_eq_one] using hz
    icases HE with (%h0 | ⟨%hal, %w, HW⟩)
    · exact absurd h0 hne
    rw [ptsN_eq_bytes]
    xstep Hc
    xstep Hc
    have e1 := hgpr
    generalize hG1 : f .GPR = G1 at *
    have g6 : G1[11]! = G0[6]! := by
      rw [e1, vector_set!_getElem!_ne _ _ _ _ (by decide)]; exact h11
    xstep Hc with HW writes (bytesOf 8 G1[3]!)
    all_goals try wside8 g6
    ihave HE := st_endIn_at (s := G0[7]!) (n := str.length)
      (k := if BitVec.ofBool (Gr[3]! - Gr[6]! == 0) = 1#1 then 0 else k) hal
      (by split <;> omega) (by
        rw [e1, vector_set!_getElem!_self _ _ _ (by decide)]
        split
        · rw [hP.h10]; simp
        · exact h3) $$ HW
    iapply p_ovf hpr' hcfg hrip (by rw [hgpr, e1]; exact hP.set) $$ Hc HF HS Hn Ho HE Herr

/-- The digit loop's invariant at `0x4108eb` (RBX = `s + k`). -/
def pLoopAt (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (dq : DFrac)
    (ps : Perm) (str : List Byte) (G0 : Vector (BitVec 64) 16) (k : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x4108eb#64 → PInv G0 (f .GPR) →
    (f .GPR)[3]! = G0[7]! + BitVec.ofNat 64 k → (f .GPR)[12]! ≠ 0 →
    ⊢ pBody E Φ ra dq' pm' dq ps str G0 f

omit G in
theorem getD_len_zero (str : List Byte) : (str ++ [0]).getD str.length 0 = 0 := by simp

set_option maxHeartbeats 4000000 in
/-- `0x41090d`: compare the digit with the base; accumulate it (or flag overflow), next. -/
theorem p_cmp (hpr' : pm'.r = true) (k : Nat) (hk : k ≤ str.length)
    (hb : (str ++ [0]).getD k 0 ≠ 0)
    (hnext : k + 1 ≤ str.length → pLoopAt E Φ ra dq' pm' dq ps str G0 (k + 1))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x41090d#64) (hP : PInv G0 (f .GPR))
    (h3 : (f .GPR)[3]! = G0[7]! + BitVec.ofNat 64 k) (h12 : (f .GPR)[12]! ≠ 0) :
    ⊢ pBody E Φ ra dq' pm' dq ps str G0 f := by
  have hk' : k + 1 ≤ str.length := by
    rcases Nat.lt_or_eq_of_le hk with h | h
    · omega
    · subst h; exact absurd (getD_len_zero str) hb
  iintro #Hc HS Hn Ho HE Herr HF
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply p_end hpr' hcfg hrip (by pinv hP) k hk (by rw [hgpr]; exact h3) $$ Hc HS Hn Ho HE Herr HF
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  all_goals try (first | exact h12 | (have := h12; bv_omega))
  xstep Hc
  xstep Hc
  split at hrip
  · icases Ho with ⟨%w, Ho⟩
    rw [ptsN_eq_bytes]
    have h9 := hP.h9
    xstep Hc with Ho writes (bytesOf 4 1#32)
    all_goals try wside h9
    xstep Hc
    iapply hnext hk' f hcfg hrip (by pinv hP) ?_ ?_ $$ Hc HS Hn [Ho] HE Herr HF
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      rw [h3]; bv_omega
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      exact h12
    · iexists 1#32; rw [ptsN_eq_bytes]; iexact Ho
  · xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    iapply hnext hk' f hcfg hrip (by pinv hP) ?_ ?_ $$ Hc HS Hn Ho HE Herr HF
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      rw [h3]; bv_omega
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      exact h12

set_option hygiene false in
/-- A register the last steps did not write. -/
macro "kept" h:term : tactic => `(tactic| (
  rw [hgpr] <;> (try simp (disch := decide) only [vector_set!_getElem!_ne]) <;> exact $h))

set_option hygiene false in
/-- A branch condition that a NUL character cannot satisfy. -/
macro "nzb" h:ident : tactic => `(tactic| (
  simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_self, vector_set!_getElem!_ne] at $h:ident
  revert $h:ident; decide))

set_option maxHeartbeats 4000000 in
/-- `0x4108eb`: load the next character and classify it as a digit. -/
theorem p_dig (hpr' : pm'.r = true) (hr : ps.r = true) (k : Nat) (hk : k ≤ str.length)
    (hnext : k + 1 ≤ str.length → pLoopAt E Φ ra dq' pm' dq ps str G0 (k + 1)) :
    pLoopAt E Φ ra dq' pm' dq ps str G0 k := by
  intro f hcfg hrip hP h3 h12
  iintro #Hc HS Hn Ho HE Herr HF
  generalize hG : f .GPR = Gr at *
  xstep Hc with HS (v := (str ++ [0]).getD k 0)
  all_goals try rw [h3]
  · exact (huser k (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit hr (by simp; omega)
  generalize hv : (str ++ [0]).getD k 0 = b at *
  xstep Hc
  have e1 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc
    iapply p_cmp hpr' k hk (by rw [hv]; rintro rfl; nzb hc) hnext hcfg hrip (by pinv hP)
      (by kept h3) (by kept h12) $$ Hc HS Hn Ho HE Herr HF
  xstep Hc
  have e1 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc
    xstep Hc
    xstep Hc
    iapply p_cmp hpr' k hk (by rw [hv]; rintro rfl; nzb hc) hnext hcfg hrip (by pinv hP)
      (by kept h3) (by kept h12) $$ Hc HS Hn Ho HE Herr HF
  xstep Hc
  have e1 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · iapply p_end hpr' hcfg hrip (by pinv hP) k hk (by kept h3) $$ Hc HS Hn Ho HE Herr HF
  rename_i hc
  xstep Hc
  iapply p_cmp hpr' k hk (by rw [hv]; rintro rfl; nzb hc) hnext hcfg hrip (by pinv hP)
    (by kept h3) (by kept h12) $$ Hc HS Hn Ho HE Herr HF

theorem p_loop (hpr' : pm'.r = true) (hr : ps.r = true) :
    ∀ n k, k + n = str.length → pLoopAt E Φ ra dq' pm' dq ps str G0 k := by
  intro n
  induction n with
  | zero => intro k hk; exact p_dig hpr' hr k (by omega) (fun h => absurd h (by omega))
  | succ n ih => intro k hk; exact p_dig hpr' hr k (by omega) (fun _ => ih (k + 1) (by omega))

set_option maxHeartbeats 4000000 in
/-- `0x4108cc`: start the digit loop at RSI = `s + j`, with a nonzero base in EDI. -/
theorem p_init (hpr' : pm'.r = true) (hr : ps.r = true) (j : Nat) (hj : j ≤ str.length)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4108cc#64) (hP : PInv G0 (f .GPR))
    (h6 : (f .GPR)[6]! = G0[7]! + BitVec.ofNat 64 j) (hd : (f .GPR)[7]!.setWidth 32 ≠ 0) :
    ⊢ pBody E Φ ra dq' pm' dq ps str G0 f := by
  iintro #Hc HS Hn Ho HE Herr HF
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  have e1 := hgpr
  xstep Hc
  xstep Hc
  iapply p_loop hpr' hr (str.length - j) j (by omega) f hcfg hrip (by pinv hP) ?_ ?_
    $$ Hc HS Hn Ho HE Herr HF
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h6
  · rw [hgpr]; simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    revert hd; generalize Gr[7]! = x; bv_decide

set_option maxHeartbeats 4000000 in
/-- `0x410938`: an invalid base; `errno = EINVAL`, `*end = s`, return 0. -/
theorem p_einval (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410938#64)
    (hP : PInv G0 (f .GPR)) : ⊢ pBody E Φ ra dq' pm' dq ps str G0 f := by
  iintro #Hc HS Hn Ho HE Herr HF
  generalize hG : f .GPR = Gr at *
  have h11 := hP.h11
  ihave He := st_errno_open $$ Herr
  icases He with ⟨%e, He⟩
  xstep Hc with He writes (bytesOf 4 0x16#32)
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp)
  · exact writes_store _
  · exact hdat.store (n := 4) (by simp) (by decide) _
  ihave He := st_errno_intro $$ He
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hz
    have he : G0[6]! = 0 := by rw [← h11]; simpa [ofBool_eq_one] using hz
    xstep Hc
    iapply p_exit hpr' hcfg (.inl hrip) (by pinv hP) $$ Hc HF
    isplitl [He]; · iexact He
    isplitl [HE]; · ileft; ipureintro; exact he
    isplitl [Hn]; · iexact Hn
    isplitl [Ho]; · iexact Ho
    iexact HS
  · rename_i hz
    have hne : G0[6]! ≠ 0 := by rw [← h11]; simpa [ofBool_eq_one] using hz
    icases HE with (%h0 | ⟨%hal, %w, HW⟩)
    · exact absurd h0 hne
    rw [ptsN_eq_bytes]
    xstep Hc with HW writes (bytesOf 8 Gr[10]!)
    all_goals try wside8 h11
    ihave HE := st_endIn_at (s := G0[7]!) (n := str.length) (k := 0) hal (Nat.zero_le _)
      (by rw [hP.h10]; simp) $$ HW
    xstep Hc
    iapply p_exit hpr' hcfg (.inl hrip) (by pinv hP) $$ Hc HF
    isplitl [He]; · iexact He
    isplitl [HE]; · iexact HE
    isplitl [Hn]; · iexact Hn
    isplitl [Ho]; · iexact Ho
    iexact HS

set_option maxHeartbeats 4000000 in
/-- `0x4108c1`: base 0 without a leading `0` is 10, else keep 16. -/
theorem p_dec (hpr' : pm'.r = true) (hr : ps.r = true) (j : Nat) (hj : j ≤ str.length)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4108c1#64) (hP : PInv G0 (f .GPR))
    (h6 : (f .GPR)[6]! = G0[7]! + BitVec.ofNat 64 j) :
    ⊢ pBody E Φ ra dq' pm' dq ps str G0 f := by
  iintro #Hc HS Hn Ho HE Herr HF
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  iapply p_init hpr' hr j hj hcfg hrip (by pinv hP) (by kept h6) ?_ $$ Hc HS Hn Ho HE Herr HF
  rw [hgpr]; simp (disch := decide) only [gpr32, e1, e2, e3, vector_set!_getElem!_self]
  generalize Gr[7]! = x; bv_decide

set_option maxHeartbeats 4000000 in
/-- `0x4109c8`: base 0 with a leading `0` is 8, else keep 16. -/
theorem p_oct (hpr' : pm'.r = true) (hr : ps.r = true) (j : Nat) (hj : j ≤ str.length)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4109c8#64) (hP : PInv G0 (f .GPR))
    (h6 : (f .GPR)[6]! = G0[7]! + BitVec.ofNat 64 j) :
    ⊢ pBody E Φ ra dq' pm' dq ps str G0 f := by
  iintro #Hc HS Hn Ho HE Herr HF
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  xstep Hc
  iapply p_init hpr' hr j hj hcfg hrip (by pinv hP) (by kept h6) ?_ $$ Hc HS Hn Ho HE Herr HF
  rw [hgpr]; simp (disch := decide) only [gpr32, e1, e2, e3, vector_set!_getElem!_self]
  generalize Gr[7]! = x; bv_decide

set_option maxHeartbeats 8000000 in
/-- `0x410990`: base 0 or 16 after a leading `0`: skip a `0x`/`0X` prefix followed by a hex
digit. -/
theorem p_hex (hpr' : pm'.r = true) (hr : ps.r = true) (j : Nat) (hj : j < str.length)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410990#64) (hP : PInv G0 (f .GPR))
    (h6 : (f .GPR)[6]! = G0[7]! + BitVec.ofNat 64 j) :
    ⊢ pBody E Φ ra dq' pm' dq ps str G0 f := by
  iintro #Hc HS Hn Ho HE Herr HF
  generalize hG : f .GPR = Gr at *
  xstep Hc with HS (v := (str ++ [0]).getD (j + 1) 0)
  · exact canonical_at (huser (j + 1) (by simp; omega)).canonical (by rw [h6]; bv_omega)
  · exact load_at (by rw [h6]; bv_omega) (hdat.load1 (i := j + 1) (by simp; omega))
  · exact readable_at (hdat.readable hfit hr (off := j + 1) (n := 1) (by simp; omega))
      (by rw [h6]; bv_omega)
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · iapply p_oct hpr' hr j (by omega) hcfg hrip (by pinv hP) (by kept h6) $$ Hc HS Hn Ho HE Herr HF
  rename_i hc
  have hj1 : j + 1 < str.length := by
    rcases Nat.lt_or_ge (j + 1) str.length with hh | hh
    · exact hh
    exfalso
    have hl : j + 1 = str.length := by omega
    simp (disch := decide) only [gpr32, e1, e2, Functions.RAX, vector_set!_getElem!_self] at hc
    rw [hl, getD_len_zero] at hc
    revert hc; decide
  xstep Hc with HS (v := (str ++ [0]).getD (j + 2) 0)
  · exact canonical_at (huser (j + 2) (by simp; omega)).canonical (by rw [h6]; bv_omega)
  · exact load_at (by rw [h6]; bv_omega) (hdat.load1 (i := j + 2) (by simp; omega))
  · exact readable_at (hdat.readable hfit hr (off := j + 2) (n := 1) (by simp; omega))
      (by rw [h6]; bv_omega)
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · iapply p_oct hpr' hr j (by omega) hcfg hrip (by pinv hP) (by kept h6) $$ Hc HS Hn Ho HE Herr HF
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · iapply p_oct hpr' hr j (by omega) hcfg hrip (by pinv hP) (by kept h6) $$ Hc HS Hn Ho HE Herr HF
  xstep Hc
  xstep Hc
  xstep Hc
  iapply p_init hpr' hr (j + 2) (by omega) hcfg hrip (by pinv hP) ?_ ?_ $$ Hc HS Hn Ho HE Herr HF
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h6]; bv_omega
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    decide

set_option maxHeartbeats 8000000 in
/-- `0x4108b0`: dispatch on the base in EDI (0 and 16 detect a prefix; 2..36 are valid). -/
theorem p_base (hpr' : pm'.r = true) (hr : ps.r = true) (j : Nat) (hj : j ≤ str.length)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4108b0#64) (hP : PInv G0 (f .GPR))
    (h6 : (f .GPR)[6]! = G0[7]! + BitVec.ofNat 64 j) :
    ⊢ pBody E Φ ra dq' pm' dq ps str G0 f := by
  iintro #Hc HS Hn Ho HE Herr HF
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  split at hrip
  · xstep Hc
    have e1 := hgpr
    xstep Hc
    xstep Hc
    split at hrip
    · rename_i hc
      iapply p_init hpr' hr j hj hcfg hrip (by pinv hP) (by kept h6) ?_ $$ Hc HS Hn Ho HE Herr HF
      simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_self] at hc
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      revert hc; generalize Gr[7]! = x; bv_decide
    · iapply p_einval hpr' hcfg hrip (by pinv hP) $$ Hc HS Hn Ho HE Herr HF
  xstep Hc with HS (v := (str ++ [0]).getD j 0)
  all_goals try rw [h6]
  · exact (huser j (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit hr (by simp; omega)
  xstep Hc
  split at hrip
  · rename_i hc
    have hj1 : j < str.length := by
      rcases Nat.lt_or_ge j str.length with hh | hh
      · exact hh
      exfalso
      have hl : j = str.length := by omega
      rw [hl, getD_len_zero] at hc
      revert hc; decide
    iapply p_hex hpr' hr j hj1 hcfg hrip (by pinv hP) (by kept h6) $$ Hc HS Hn Ho HE Herr HF
  iapply p_dec hpr' hr j hj hcfg hrip (by pinv hP) (by kept h6) $$ Hc HS Hn Ho HE Herr HF

set_option maxHeartbeats 8000000 in
/-- `0x410887`: clear `*neg` and `*ovf`, skip a sign (storing `*neg`). -/
theorem p_sign (hpr' : pm'.r = true) (hr : ps.r = true) (j : Nat) (hj : j ≤ str.length)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410887#64) (hP : PInv G0 (f .GPR))
    (h6 : (f .GPR)[6]! = G0[7]! + BitVec.ofNat 64 j) (h1 : (f .GPR)[1]! = G0[1]!) :
    ⊢ pBody E Φ ra dq' pm' dq ps str G0 f := by
  iintro #Hc HS ⟨%wn, Hn⟩ ⟨%wo, Ho⟩ HE Herr HF
  rw [ptsN_eq_bytes, ptsN_eq_bytes]
  generalize hG : f .GPR = Gr at *
  have h9 := hP.h9
  xstep Hc with Hn writes (bytesOf 4 0#32)
  all_goals try wside h1
  xstep Hc with Ho writes (bytesOf 4 0#32)
  all_goals try wside h9
  xstep Hc with HS (v := (str ++ [0]).getD j 0)
  all_goals try rw [h6]
  · exact (huser j (by simp; omega)).canonical
  · exact hdat.load1 (by simp; omega)
  · exact hdat.readable hfit hr (by simp; omega)
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · iapply p_base hpr' hr j hj hcfg hrip (by pinv hP) (by kept h6) $$ Hc HS [Hn] [Ho] HE Herr HF
    · iexists 0#32; rw [ptsN_eq_bytes]; iexact Hn
    · iexists 0#32; rw [ptsN_eq_bytes]; iexact Ho
  rename_i hc
  have hj1 : j < str.length := by
    rcases Nat.lt_or_ge j str.length with hh | hh
    · exact hh
    exfalso
    have hl : j = str.length := by omega
    simp (disch := decide) only [gpr32, e1, e2, vector_set!_getElem!_self] at hc
    rw [hl, getD_len_zero] at hc
    revert hc; decide
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Hn writes (bytesOf 4 (gpr32 f 0))
  all_goals try wside h1
  iapply p_base hpr' hr (j + 1) hj1 hcfg hrip (by pinv hP) ?_ $$ Hc HS [Hn] [Ho] HE Herr HF
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h6]; bv_omega
  · iexists _; rw [ptsN_eq_bytes]; iexact Hn
  · iexists 0#32; rw [ptsN_eq_bytes]; iexact Ho

/-- The whitespace loop's invariant at `0x410870` (RSI = `s + j`, a whitespace character). -/
def pWsAt (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (dq : DFrac)
    (ps : Perm) (str : List Byte) (G0 : Vector (BitVec 64) 16) (j : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x410870#64 → PInv G0 (f .GPR) →
    (f .GPR)[6]! = G0[7]! + BitVec.ofNat 64 j → (f .GPR)[1]! = G0[1]! → j < str.length →
    ⊢ pBody E Φ ra dq' pm' dq ps str G0 f

set_option maxHeartbeats 8000000 in
/-- `0x410882`: a space continues the whitespace loop. -/
theorem p_sp (hpr' : pm'.r = true) (hr : ps.r = true) (j : Nat) (hj : j ≤ str.length)
    (hnext : j < str.length → pWsAt E Φ ra dq' pm' dq ps str G0 j)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410882#64) (hP : PInv G0 (f .GPR))
    (h6 : (f .GPR)[6]! = G0[7]! + BitVec.ofNat 64 j) (h1 : (f .GPR)[1]! = G0[1]!)
    (h2 : (f .GPR)[2]!.setWidth 8 = (str ++ [0]).getD j 0) :
    ⊢ pBody E Φ ra dq' pm' dq ps str G0 f := by
  iintro #Hc HS Hn Ho HE Herr HF
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc
    have hj1 : j < str.length := by
      rcases Nat.lt_or_ge j str.length with hh | hh
      · exact hh
      exfalso
      have hl : j = str.length := by omega
      rw [hl, getD_len_zero] at h2
      rw [h2] at hc
      revert hc; decide
    iapply hnext hj1 f hcfg hrip (by pinv hP) (by kept h6) (by kept h1) hj1
      $$ Hc HS Hn Ho HE Herr HF
  iapply p_sign hpr' hr j hj hcfg hrip (by pinv hP) (by kept h6) (by kept h1)
    $$ Hc HS Hn Ho HE Herr HF

set_option maxHeartbeats 8000000 in
/-- `0x410870`: skip a whitespace character; `\t`..`\r` continue the loop. -/
theorem p_ws (hpr' : pm'.r = true) (hr : ps.r = true) (j : Nat)
    (hnext : j + 1 < str.length → pWsAt E Φ ra dq' pm' dq ps str G0 (j + 1)) :
    pWsAt E Φ ra dq' pm' dq ps str G0 j := by
  intro f hcfg hrip hP h6 h1 hj
  iintro #Hc HS Hn Ho HE Herr HF
  generalize hG : f .GPR = Gr at *
  xstep Hc with HS (v := (str ++ [0]).getD (j + 1) 0)
  · exact canonical_at (huser (j + 1) (by simp; omega)).canonical (by rw [h6]; bv_omega)
  · exact load_at (by rw [h6]; bv_omega) (hdat.load1 (i := j + 1) (by simp; omega))
  · exact readable_at (hdat.readable hfit hr (off := j + 1) (n := 1) (by simp; omega))
      (by rw [h6]; bv_omega)
  have e1 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hc
    have hj1 : j + 1 < str.length := by
      rcases Nat.lt_or_ge (j + 1) str.length with hh | hh
      · exact hh
      exfalso
      have hl : j + 1 = str.length := by omega
      simp (disch := decide) only [gpr32, e1, e2, e3, e4, vector_set!_getElem!_self,
        vector_set!_getElem!_ne] at hc
      rw [hl, getD_len_zero] at hc
      revert hc; decide
    iapply hnext hj1 f hcfg hrip (by pinv hP) ?_ (by kept h1) hj1 $$ Hc HS Hn Ho HE Herr HF
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h6]; bv_omega
  iapply p_sp hpr' hr (j + 1) (by omega) hnext hcfg hrip (by pinv hP) ?_ (by kept h1) ?_
    $$ Hc HS Hn Ho HE Herr HF
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h6]; bv_omega
  · rw [hgpr]; simp (disch := decide) only [gpr32, e1, e2, e3, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    generalize (str ++ [0]).getD (j + 1) 0 = b; bv_decide

theorem p_wsloop (hpr' : pm'.r = true) (hr : ps.r = true) :
    ∀ n j, j + n = str.length → pWsAt E Φ ra dq' pm' dq ps str G0 j := by
  intro n
  induction n with
  | zero => intro j hj f _ _ _ _ _ hlt; omega
  | succ n ih => intro j hj; exact p_ws hpr' hr j (fun _ => ih (j + 1) (by omega))

end

end SafeJIT.X86.Sep
