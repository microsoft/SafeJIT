/-
`function_declaration` (`0x403df0`): the code, the register invariant, the frame, the syntax
errors and the tail (`expect "}"`, `finish_function`, bind the global, return).
-/
import SafeJIT.X86.Sep.CompVarDeclH
import SafeJIT.X86.Sep.CompStmtLB
import SafeJIT.X86.Sep.CompFDStos
import SafeJIT.X86.Sep.Intf.CompFD
import SafeJIT.X86.Sep.Intf.CompFin
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.X86.Sep.Intf.Memset
import SafeJIT.Sep.Model.CompFs
import SafeJIT.Sep.Model.CompFin

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

def xfdCode : List Byte :=
  [0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x4c, 0x8d, 0x9c, 0x24, 0x00, 0xa0, 0xff, 0xff, 0x48, 0x81,
   0xec, 0x00, 0x10, 0x00, 0x00, 0x48, 0x83, 0x0c, 0x24, 0x00, 0x4c, 0x39, 0xdc, 0x75, 0xef, 0x48,
   0x81, 0xec, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x87, 0x80, 0x00, 0x00, 0x00, 0x80, 0xb8, 0x5c,
   0x60, 0x00, 0x00, 0x00, 0x0f, 0x84, 0xa6, 0x01, 0x00, 0x00, 0x8b, 0x80, 0x58, 0x60, 0x00, 0x00,
   0x85, 0xc0, 0x0f, 0x85, 0x98, 0x01, 0x00, 0x00, 0x48, 0x89, 0xfb, 0x4c, 0x8d, 0x6c, 0x24, 0x30,
   0xe8, 0xdb, 0xdf, 0xff, 0xff, 0x48, 0x89, 0xc7, 0x49, 0x89, 0xc4, 0xe8, 0x40, 0x14, 0x00, 0x00,
   0x31, 0xf6, 0xba, 0x88, 0x60, 0x00, 0x00, 0x4c, 0x89, 0xef, 0x48, 0x63, 0xe8, 0xe8, 0xce, 0x6e,
   0x00, 0x00, 0x48, 0x8b, 0x83, 0x80, 0x00, 0x00, 0x00, 0xbf, 0x88, 0x00, 0x00, 0x00, 0x48, 0x89,
   0x44, 0x24, 0x30, 0xe8, 0xe8, 0x22, 0x00, 0x00, 0xbe, 0x04, 0x81, 0x41, 0x00, 0x48, 0x8d, 0x78,
   0x08, 0x48, 0x89, 0x44, 0x24, 0x38, 0x48, 0x83, 0xe7, 0xf8, 0x48, 0xc7, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x48, 0xc7, 0x80, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x29, 0xf8, 0x8d,
   0x88, 0x88, 0x00, 0x00, 0x00, 0x31, 0xc0, 0xc1, 0xe9, 0x03, 0xf3, 0x48, 0xab, 0x48, 0x89, 0xdf,
   0x48, 0x8b, 0x44, 0x24, 0x38, 0x4c, 0x89, 0x60, 0x08, 0x4c, 0x89, 0xab, 0x80, 0x00, 0x00, 0x00,
   0x48, 0xc7, 0x84, 0x24, 0x98, 0x60, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xe8, 0x5f, 0xe4, 0xff,
   0xff, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x8b, 0x43, 0x20, 0x83, 0xe8, 0x03, 0x83, 0xf8,
   0x01, 0x0f, 0x86, 0xf9, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x31, 0xdf, 0xff, 0xff, 0x48,
   0x8b, 0xbb, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0xc6, 0xe8, 0x32, 0xda, 0xff, 0xff, 0x48, 0x8b,
   0x44, 0x24, 0x38, 0x83, 0x40, 0x10, 0x01, 0x8b, 0x43, 0x20, 0x83, 0xe8, 0x03, 0x83, 0xf8, 0x01,
   0x0f, 0x86, 0xea, 0x00, 0x00, 0x00, 0xbe, 0x29, 0x85, 0x41, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x0d,
   0xe4, 0xff, 0xff, 0xbe, 0x1b, 0x81, 0x41, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x00, 0xe4, 0xff, 0xff,
   0x48, 0x8b, 0x83, 0x80, 0x00, 0x00, 0x00, 0x83, 0x80, 0x58, 0x60, 0x00, 0x00, 0x01, 0xeb, 0x2d,
   0x85, 0xc0, 0x74, 0x43, 0x8b, 0x83, 0x88, 0x00, 0x00, 0x00, 0x83, 0xc0, 0x01, 0x89, 0x83, 0x88,
   0x00, 0x00, 0x00, 0x3d, 0xe8, 0x03, 0x00, 0x00, 0x0f, 0x8f, 0x0a, 0x01, 0x00, 0x00, 0x48, 0x89,
   0xdf, 0xe8, 0x1a, 0x01, 0x00, 0x00, 0x83, 0xab, 0x88, 0x00, 0x00, 0x00, 0x01, 0x8b, 0x43, 0x20,
   0x8d, 0x50, 0xfd, 0x83, 0xfa, 0x01, 0x77, 0xc8, 0x83, 0x7b, 0x30, 0x01, 0x75, 0xc6, 0x48, 0x8b,
   0x43, 0x28, 0x80, 0x38, 0x7d, 0x75, 0xbd, 0x48, 0x89, 0xdf, 0xbe, 0x49, 0x84, 0x41, 0x00, 0xe8,
   0x9c, 0xe3, 0xff, 0xff, 0x48, 0x89, 0xdf, 0xe8, 0x64, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0x54, 0x24,
   0x30, 0x48, 0x89, 0x93, 0x80, 0x00, 0x00, 0x00, 0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xfc, 0xff, 0x48, 0x09, 0xd0, 0x48, 0x89, 0x04, 0xed, 0x20, 0x53, 0x43, 0x00, 0x48, 0x81, 0xc4,
   0xc8, 0x60, 0x00, 0x00, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0xbf, 0x98, 0x87, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0x74, 0xd3, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00,
   0x83, 0x7b, 0x30, 0x01, 0x0f, 0x85, 0xfd, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x43, 0x28, 0x80, 0x38,
   0x29, 0x0f, 0x84, 0x1f, 0xff, 0xff, 0xff, 0xe9, 0xeb, 0xfe, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00,
   0x83, 0x7b, 0x30, 0x01, 0x0f, 0x85, 0x0c, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x43, 0x28, 0x80, 0x38,
   0x2c, 0x0f, 0x85, 0xff, 0xfe, 0xff, 0xff, 0xf3, 0x0f, 0x6f, 0x43, 0x50, 0xf3, 0x0f, 0x6f, 0x4b,
   0x60, 0x48, 0x89, 0xde, 0x48, 0x89, 0xe7, 0xf3, 0x0f, 0x6f, 0x53, 0x70, 0x0f, 0x11, 0x43, 0x20,
   0x0f, 0x11, 0x4b, 0x30, 0x0f, 0x11, 0x53, 0x40, 0xe8, 0xf3, 0xd3, 0xff, 0xff, 0xf3, 0x0f, 0x6f,
   0x1c, 0x24, 0x8b, 0x43, 0x34, 0x0f, 0x11, 0x5b, 0x50, 0xf3, 0x0f, 0x6f, 0x64, 0x24, 0x10, 0x89,
   0x05, 0x6b, 0x92, 0x02, 0x00, 0x0f, 0x11, 0x63, 0x60, 0xf3, 0x0f, 0x6f, 0x6c, 0x24, 0x20, 0x0f,
   0x11, 0x6b, 0x70, 0xe9, 0x70, 0xfe, 0xff, 0xff, 0xbf, 0x06, 0x81, 0x41, 0x00, 0x31, 0xc0, 0xe8,
   0xdc, 0xd2, 0xff, 0xff, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x90]

theorem xfd_top_ro : RoHas 0x418798#64
    (cMsg "functions may only be declared at the top level" ++ [0]) := by
  decide +kernel
theorem xfd_lpar_ro : RoHas 0x418104#64 ([40] ++ [0]) := by decide +kernel
theorem xfd_rpar_ro : RoHas 0x418529#64 ([41] ++ [0]) := by decide +kernel
theorem xfd_lbr_ro : RoHas 0x41811b#64 ([123] ++ [0]) := by decide +kernel

/-! ## Registers -/

/-- The new `FnState` (`fs`, at `sp + 0x30`). -/
abbrev xfdS (G0 : Vector (BitVec 64) 16) : Addr := G0[4]! - 24760

/-- The callee-saved registers in `function_declaration`'s body: `c` in RBX, the global's index
in RBP, the name in R12, the new `FnState` in R13, and R14, R15 untouched. -/
def FdG (G0 Gr : Vector (BitVec 64) 16) (ig : Nat) (nm : Addr) : Prop :=
  Gr[3]! = G0[7]! ∧ Gr[5]! = BitVec.ofNat 64 ig ∧ Gr[12]! = nm ∧ Gr[13]! = G0[4]! - 24760 ∧
    Gr[14]! = G0[14]! ∧ Gr[15]! = G0[15]!

theorem FdG.set {G0 Gr : Vector (BitVec 64) 16} {ig : Nat} {nm : Addr} (h : FdG G0 Gr ig nm)
    {j : Nat} (hj : j ≠ 3 ∧ j ≠ 5 ∧ j ≠ 12 ∧ j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15) (v : BitVec 64) :
    FdG G0 (Gr.set! j v) ig nm := by
  obtain ⟨a3, a5, a12, a13, a14, a15⟩ := hj
  obtain ⟨h3, h5, h12, h13, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [vector_set!_getElem!_ne _ _ _ _ a3, vector_set!_getElem!_ne _ _ _ _ a5,
      vector_set!_getElem!_ne _ _ _ _ a12, vector_set!_getElem!_ne _ _ _ _ a13,
      vector_set!_getElem!_ne _ _ _ _ a14, vector_set!_getElem!_ne _ _ _ _ a15] <;>
    assumption

theorem FdG.ret {G0 Gr G' : Vector (BitVec 64) 16} {ig : Nat} {nm : Addr} (h : FdG G0 Gr ig nm)
    (hk : ∀ i ∈ calleeSaved, G'[i]! = Gr[i]!) : FdG G0 G' ig nm := by
  obtain ⟨h3, h5, h12, h13, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hk _ (by decide)] <;> assumption

set_option hygiene false in
/-- `FdG` after steps writing only scratch registers. -/
macro "xfdg" : tactic => `(tactic| (rw [hgpr]; repeat (first | assumption |
  refine FdG.set ?_ (by decide) _)))

set_option hygiene false in
/-- A register after a run of moves. -/
macro "xfdreg" : tactic =>
  `(tactic| (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

variable [G : EngineGS]

/-- Bumping a fresh function's parameter count. -/
theorem xfd_fnFresh_np (p nm : Addr) (k : Nat) : fnFresh p nm k ⊢
    ⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat⌝ ∗ ptsN (p + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 k) ∗
    (ptsN (p + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (k + 1)) -∗ fnFresh p nm (k + 1)) := by
  unfold fnFresh
  iintro ⟨%h1, H2, H3, H4, H5⟩
  isplitr; · ipureintro; exact h1
  iframe H4
  iintro H4
  isplitr; · ipureintro; exact h1
  iframe

theorem xfd_code : textCode ⊢ codeAt 0x403df0#64 xfdCode := textCode_code (by decide +kernel)

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem xfd_gaddr (i : Nat) (hi : i < 4096) :
    BitVec.ofNat 64 i <<< 3#2 + 4412192#64 = gVals + BitVec.ofNat 64 (8 * i) := by
  have : BitVec.ofNat 64 i <<< 3#2 = BitVec.ofNat 64 (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [this, BitVec.add_comm]


/-- What `function_declaration` returns with. -/
abbrev xfdPost (fa src : Addr) (bs : List Byte) (s : Addr) (e : Em) (B : List (Nat × Nat))
    (L : List Lp) (n : Nat) (tb : BitVec 8) (G0 : Vector (BitVec 64) 16) : Regs → IP :=
  fun _ => iprop(slots (G0[4]! - BitVec.ofNat 64 (8 * stS n tb)) (stS n tb) ∗
    stPost fa G0[7]! src bs s e B L n tb)

/-- `function_declaration`'s frame: the saved registers, the padding, the return address, the
continuation, the old `fs` (at `sp + 0x30`) and the outer function's state. -/
abbrev xfdB (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e : Em) (B : List (Nat × Nat)) (L : List Lp) (ls : List Loc)
    (n : Nat) (tb : BitVec 8) (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (G0[4]! - 8) rwPerm (bytesOf 8 G0[13]!) ∗
    bytesAt (G0[4]! - 16) rwPerm (bytesOf 8 G0[12]!) ∗
    bytesAt (G0[4]! - 24) rwPerm (bytesOf 8 G0[5]!) ∗
    bytesAt (G0[4]! - 32) rwPerm (bytesOf 8 G0[3]!) ∗ slots (G0[4]! - 48) 2 ∗
    bytesQ G0[4]! dq' pm' (qword ra) ∗
    retK E Φ G0[4]! ra dq' pm' G0 (xfdPost fa src bs s e B L n tb G0) ∗
    ptsN (xfdS G0) (.own 1) rwPerm 8 s ∗ emAt s e ∗ lvCs s e ∗ lcAt s ls e.nlocals ∗ tlAt s tb ∗
    lpAt s L)

/-- The stack below `function_declaration`'s frame (the callees' stack). -/
abbrev xfdLo (G0 : Vector (BitVec 64) 16) (n : Nat) (tb : BitVec 8) : IP :=
  slots (G0[4]! - BitVec.ofNat 64 (8 * stS n tb)) (stS n tb - 3101)

/-- What the body of `function_declaration` carries besides the new function's `pStX`. -/
abbrev xfdR (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e : Em) (B : List (Nat × Nat)) (L : List Lp) (ls : List Loc)
    (n : Nat) (tb : BitVec 8) (G0 : Vector (BitVec 64) 16) (p nm : Addr) (np : Nat) : IP :=
  iprop(xfdB E Φ ra dq' pm' fa src bs s e B L ls n tb G0 ∗ xfdLo G0 n tb ∗
    tokW (G0[4]! - 24808) ∗ ptsN (xfdS G0 + 8#64) (.own 1) rwPerm 8 p ∗ fnFresh p nm np ∗
    tlAt (xfdS G0) 0#8 ∗ lpAt (xfdS G0) [] ∗ fsPad (xfdS G0) ∗ rtWorld ∗ globalsInv ∗
    cpVarsF fa ∗ nestAt G0[7]! n ∗ cxX G0[7]!)

/-- The callees' stack, with `m` words for a callee below its return address `G0[4] - 24816`. -/
theorem xfd_lo_open (m : Nat) (hm : m + 1 ≤ stS n tb - 3101)
    (hsl : 8 * stS n tb + 8 ≤ G0[4]!.toNat) {a : Addr}
    (ha : a = G0[4]! - 24816 - BitVec.ofNat 64 (8 * m)) :
    xfdLo G0 n tb ⊢ slots (G0[4]! - BitVec.ofNat 64 (8 * stS n tb)) (stS n tb - 3101 - 1 - m) ∗
      slots a m ∗ slots (G0[4]! - 24816) 1 := by
  subst ha
  have := stS_le n tb
  obtain ⟨K, hK⟩ : ∃ K, K = stS n tb - 3101 - 1 - m := ⟨_, rfl⟩
  unfold xfdLo
  rw [← hK, show stS n tb - 3101 = K + m + 1 by omega]
  iintro H
  ihave ⟨H, H1⟩ := (slots_split (b := G0[4]! - 24816) (K + m) 1 (by bv_omega)).1 $$ H
  ihave ⟨H, H2⟩ := (slots_split (b := G0[4]! - 24816 - BitVec.ofNat 64 (8 * m)) K m
    (by bv_omega)).1 $$ H
  iframe

theorem xfd_lo_close (m : Nat) (hm : m + 1 ≤ stS n tb - 3101)
    (hsl : 8 * stS n tb + 8 ≤ G0[4]!.toNat) {a : Addr}
    (ha : a = G0[4]! - 24816 - BitVec.ofNat 64 (8 * m)) :
    ⊢ slots (G0[4]! - BitVec.ofNat 64 (8 * stS n tb)) (stS n tb - 3101 - 1 - m) -∗
      slots a m -∗ slots (G0[4]! - 24816) 1 -∗ xfdLo G0 n tb := by
  subst ha
  have := stS_le n tb
  obtain ⟨K, hK⟩ : ∃ K, K = stS n tb - 3101 - 1 - m := ⟨_, rfl⟩
  unfold xfdLo
  rw [← hK, show stS n tb - 3101 = K + m + 1 by omega]
  iintro H H2 H1
  ihave H := slots_cat K m (by bv_omega) $$ H H2
  iapply slots_cat (K + m) 1 (by bv_omega) $$ H H1

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- The two syntax errors `function_declaration` raises from its frame. -/
theorem xfd_err (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * stS n tb + 8 ≤ G0[4]!.toNat)
    {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x403fd0#64 ∨ f .RIP = 0x404068#64) (h4 : (f .GPR)[4]! = G0[4]! - 24808) :
    ⊢ codeAt 0x403df0#64 xfdCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ xfdLo G0 n tb -∗
      rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ HV Lo HW
  have := stS_ge n tb
  have := stS_le n tb
  ihave ⟨-, Hsp, S1⟩ := xfd_lo_open 224 (by omega) hsl (a := G0[4]! - 24816 - 1792) (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24816) w0]
  generalize hG : f .GPR = Gr at *
  rcases hrip with hrip | hrip
  · xstep Hc
    xstep Hc
    have s6 := hgpr
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403fdc#64 := ⟨_, rfl⟩
    xstep Hc with S0 writes (bytesOf 8 ra1)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
    all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
    all_goals try (rw [h4])
    all_goals try (rw [show G0[4]! - (24808 : BitVec 64) - (8 : Addr) = G0[4]! - (24816 : Addr) by bv_omega])
    all_goals try (subst hra1; mside)
    have c4 : (f .GPR)[4]! = G0[4]! - 24816 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
      rw [h4]; bv_omega
    have c7 : (f .GPR)[7]! = 0x418798#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
      (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) (by rw [c7]; exact xfd_top_ro) (by decide)
      (by decide)
    rw [c4] at M
    iapply M $$ HC HV Hsp HW HΦ
  · xstep Hc
    xstep Hc
    have s6 := hgpr
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404074#64 := ⟨_, rfl⟩
    xstep Hc with S0 writes (bytesOf 8 ra1)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
    all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
    all_goals try (rw [h4])
    all_goals try (rw [show G0[4]! - (24808 : BitVec 64) - (8 : Addr) = G0[4]! - (24816 : Addr) by bv_omega])
    all_goals try (subst hra1; mside)
    have c4 : (f .GPR)[4]! = G0[4]! - 24816 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
      rw [h4]; bv_omega
    have c7 : (f .GPR)[7]! = 0x418106#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
      (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) (by rw [c7]; exact nest_msg) (by decide)
      (by decide)
    rw [c4] at M
    iapply M $$ HC HV Hsp HW HΦ

end

end SafeJIT.X86.Sep
