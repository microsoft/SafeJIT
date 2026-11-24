/-
`var_declaration` (`0x4038d0`): the code, the register invariant, the frame, the loop head (the
Löb hypothesis) and the epilogue.
-/
import SafeJIT.X86.Sep.CompObjLitA
import SafeJIT.X86.Sep.CompFinLemmas
import SafeJIT.X86.Sep.Intf.CompVarDecl
import SafeJIT.X86.Sep.Intf.CompIdent
import SafeJIT.X86.Sep.Intf.CompLocals
import SafeJIT.X86.Sep.Intf.CompConst
import SafeJIT.X86.Sep.Intf.Globals

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

def xvdCode : List Byte :=
  [0x41, 0x55, 0x49, 0xbd, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0x41, 0x54, 0x41, 0x89,
   0xf4, 0x55, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x38, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0x89, 0xdf, 0xe8, 0x28, 0xe5, 0xff, 0xff, 0x48, 0x89, 0xc5, 0x8b, 0x43, 0x20, 0x83, 0xe8,
   0x03, 0x83, 0xf8, 0x01, 0x0f, 0x86, 0x86, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x83, 0x80, 0x00, 0x00,
   0x00, 0x80, 0xb8, 0x5c, 0x60, 0x00, 0x00, 0x00, 0x0f, 0x85, 0xb2, 0x01, 0x00, 0x00, 0x48, 0x89,
   0xdf, 0x4c, 0x89, 0xee, 0xe8, 0xf7, 0xe5, 0xff, 0xff, 0x48, 0x8b, 0xbb, 0x80, 0x00, 0x00, 0x00,
   0x48, 0x89, 0xee, 0xe8, 0xf8, 0xdf, 0xff, 0xff, 0x31, 0xc9, 0xba, 0x01, 0x00, 0x00, 0x00, 0xbe,
   0x05, 0x00, 0x00, 0x00, 0x89, 0xc5, 0x48, 0x89, 0xdf, 0xe8, 0x32, 0xe1, 0xff, 0xff, 0x48, 0x8b,
   0xbb, 0x80, 0x00, 0x00, 0x00, 0x40, 0x0f, 0xb6, 0xf5, 0xe8, 0x62, 0xe0, 0xff, 0xff, 0x89, 0xe8,
   0x48, 0x8b, 0xbb, 0x80, 0x00, 0x00, 0x00, 0x0f, 0xb6, 0xf4, 0xe8, 0x51, 0xe0, 0xff, 0xff, 0x8b,
   0x43, 0x20, 0x83, 0xe8, 0x03, 0x83, 0xf8, 0x01, 0x0f, 0x86, 0xe2, 0x00, 0x00, 0x00, 0x48, 0x83,
   0xc4, 0x38, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x83, 0x7b, 0x30, 0x01, 0x0f, 0x85, 0x70, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x43, 0x28, 0x80, 0x38,
   0x3d, 0x0f, 0x85, 0x63, 0xff, 0xff, 0xff, 0xf3, 0x0f, 0x6f, 0x43, 0x50, 0xf3, 0x0f, 0x6f, 0x4b,
   0x60, 0x48, 0x89, 0xde, 0x48, 0x89, 0xe7, 0xf3, 0x0f, 0x6f, 0x53, 0x70, 0x0f, 0x11, 0x43, 0x20,
   0x0f, 0x11, 0x4b, 0x30, 0x0f, 0x11, 0x53, 0x40, 0xe8, 0x63, 0xda, 0xff, 0xff, 0xf3, 0x0f, 0x6f,
   0x1c, 0x24, 0x8b, 0x43, 0x34, 0x0f, 0x11, 0x5b, 0x50, 0xf3, 0x0f, 0x6f, 0x64, 0x24, 0x10, 0x89,
   0x05, 0xdb, 0x98, 0x02, 0x00, 0x8b, 0x83, 0x88, 0x00, 0x00, 0x00, 0x0f, 0x11, 0x63, 0x60, 0xf3,
   0x0f, 0x6f, 0x6c, 0x24, 0x20, 0x83, 0xc0, 0x01, 0x89, 0x83, 0x88, 0x00, 0x00, 0x00, 0x0f, 0x11,
   0x6b, 0x70, 0x3d, 0xe8, 0x03, 0x00, 0x00, 0x0f, 0x8f, 0xfb, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf,
   0xbe, 0x01, 0x00, 0x00, 0x00, 0xe8, 0x36, 0xf4, 0xff, 0xff, 0x48, 0x8b, 0xbb, 0x80, 0x00, 0x00,
   0x00, 0x83, 0xab, 0x88, 0x00, 0x00, 0x00, 0x01, 0x80, 0xbf, 0x5c, 0x60, 0x00, 0x00, 0x00, 0x0f,
   0x84, 0xfb, 0xfe, 0xff, 0xff, 0x8b, 0x97, 0x58, 0x60, 0x00, 0x00, 0x85, 0xd2, 0x0f, 0x85, 0xed,
   0xfe, 0xff, 0xff, 0x48, 0x89, 0xef, 0xe8, 0x45, 0x18, 0x00, 0x00, 0x89, 0xc5, 0x31, 0xc9, 0xba,
   0x01, 0x00, 0x00, 0x00, 0xbe, 0x07, 0x00, 0x00, 0x00, 0xe9, 0xe8, 0xfe, 0xff, 0xff, 0x66, 0x90,
   0x83, 0x7b, 0x30, 0x01, 0x0f, 0x85, 0x14, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x43, 0x28, 0x80, 0x38,
   0x2c, 0x0f, 0x85, 0x07, 0xff, 0xff, 0xff, 0xf3, 0x0f, 0x6f, 0x73, 0x50, 0xf3, 0x0f, 0x6f, 0x7b,
   0x60, 0x48, 0x89, 0xde, 0x48, 0x89, 0xe7, 0xf3, 0x0f, 0x6f, 0x43, 0x70, 0x0f, 0x11, 0x73, 0x20,
   0x0f, 0x11, 0x7b, 0x30, 0x0f, 0x11, 0x43, 0x40, 0xe8, 0x93, 0xd9, 0xff, 0xff, 0xf3, 0x0f, 0x6f,
   0x0c, 0x24, 0x8b, 0x43, 0x34, 0x0f, 0x11, 0x4b, 0x50, 0xf3, 0x0f, 0x6f, 0x54, 0x24, 0x10, 0x89,
   0x05, 0x0b, 0x98, 0x02, 0x00, 0x0f, 0x11, 0x53, 0x60, 0xf3, 0x0f, 0x6f, 0x5c, 0x24, 0x20, 0x0f,
   0x11, 0x5b, 0x70, 0xe9, 0x28, 0xfe, 0xff, 0xff, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x8b, 0x80, 0x58, 0x60, 0x00, 0x00, 0x85, 0xc0, 0x0f, 0x85, 0x40, 0xfe, 0xff, 0xff, 0x48, 0x89,
   0xef, 0xe8, 0xaa, 0x17, 0x00, 0x00, 0x89, 0xc5, 0x45, 0x84, 0xe4, 0x0f, 0x85, 0x7e, 0xfe, 0xff,
   0xff, 0x48, 0xbe, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0x48, 0x89, 0xdf, 0xe8, 0x1d,
   0xe4, 0xff, 0xff, 0xe9, 0x45, 0xff, 0xff, 0xff, 0xbf, 0x06, 0x81, 0x41, 0x00, 0x31, 0xc0, 0xe8,
   0x3c, 0xd8, 0xff, 0xff]

theorem xvd_eq_ro : RoHas 0x418106#64 (cMsg "nesting too deep" ++ [0]) := by decide +kernel

/-! ## Emitter facts (as on RV64, `SafeJIT.Sep.CompVarDecl`) -/

theorem xvd_st_trans {e0 e e' : Em} {opn : List (Nat × Nat)} (h1 : StOk e0 e opn) (h2 : StOk e e' opn) :
    StOk e0 e' opn :=
  ⟨h1.1.trans h2.1, h2.2.1, h2.2.2.trans h1.2.2⟩

theorem xvd_inv_nl {e : Em} {opn : List (Nat × Nat)} {k : Nat} (h : e.Inv opn) (hk : e.nlocals ≤ k) :
    ({ e with nlocals := k } : Em).Inv opn := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, fun pc hpc hd => ?_, a10, a11, a12, a13⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := a9 pc hpc hd
  exact ⟨b1, b2, b3, b4, b5, b6, b7, fun h => Nat.lt_of_lt_of_le (b8 h) hk, b9⟩

theorem xvd_ext_nl {e : Em} {k : Nat} (hk : e.nlocals ≤ k) : e.Ext { e with nlocals := k } :=
  ⟨Nat.le_refl _, fun _ _ h => h, fun _ _ h => h, Nat.le_refl _, hk, Nat.le_refl _⟩

/-- Storing the expression's value into a variable (`SET_LOCAL`/`SET_GLOBAL`). -/
theorem xvd_set_ok {e e1 : Em} {opn : List (Nat × Nat)} {op i : Nat} (hx : e.Ext e1) (hI : e1.Inv opn)
    (hsp : e1.sp = e.sp + 1) (hop : op = Op.SET_LOCAL ∨ op = Op.SET_GLOBAL)
    (hl : op = Op.SET_LOCAL → i < e1.nlocals) (hg : op = Op.SET_GLOBAL → i < 4096) (hi : i < 65536)
    (hm : (e1.emitIns op 1 0 (Em.u16b i)).maxSp ≤ 30000)
    (hL : (e1.emitIns op 1 0 (Em.u16b i)).len ≤ 65535) :
    StOk e (e1.emitIns op 1 0 (Em.u16b i)) opn := by
  have hu := u16l_u16b i hi
  have he := eff_u16 i
  obtain ⟨I', X'⟩ := e1.emitIns_inv' hI (op := op) (pops := 1) (pushes := 0) (args := Em.u16b i)
    (by rcases hop with rfl | rfl <;> decide) (by rcases hop with rfl | rfl <;> decide)
    (by rcases hop with rfl | rfl <;> rfl) (by rcases hop with rfl | rfl <;> simp [he])
    (by omega) hm hL (fun h => by rcases hop with rfl | rfl <;> exact absurd h (by decide))
    (fun h => by rw [hu]; exact hl (by rcases hop with rfl | rfl <;> simp_all [Op.SET_LOCAL, Op.GET_LOCAL, Op.SET_GLOBAL]))
    (fun h => by rw [hu]; exact hg (by rcases hop with rfl | rfl <;> simp_all [Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL]))
    (fun h => by rcases hop with rfl | rfl <;> exact absurd h (by decide))
  exact ⟨hx.trans X', I', by rw [emitIns_sp]; omega⟩

/-! ## Registers -/

/-- The callee-saved registers in `var_declaration`'s loop: `c` in RBX, `is_var` in R12B, the
`undefined` constant in R13, and R14, R15 untouched (RBP holds the name or the slot). -/
def VdG (G0 Gr : Vector (BitVec 64) 16) : Prop :=
  Gr[3]! = G0[7]! ∧ Gr[12]!.setWidth 8 = G0[6]!.setWidth 8 ∧ Gr[13]! = 0xfffa000000000003#64 ∧
    Gr[14]! = G0[14]! ∧ Gr[15]! = G0[15]!

theorem VdG.set {G0 Gr : Vector (BitVec 64) 16} (h : VdG G0 Gr) {j : Nat}
    (hj : j ≠ 3 ∧ j ≠ 12 ∧ j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15) (v : BitVec 64) : VdG G0 (Gr.set! j v) := by
  obtain ⟨a3, a12, a13, a14, a15⟩ := hj
  obtain ⟨h3, h12, h13, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [vector_set!_getElem!_ne _ _ _ _ a3, vector_set!_getElem!_ne _ _ _ _ a12,
      vector_set!_getElem!_ne _ _ _ _ a13, vector_set!_getElem!_ne _ _ _ _ a14,
      vector_set!_getElem!_ne _ _ _ _ a15] <;>
    assumption

theorem VdG.ret {G0 Gr G' : Vector (BitVec 64) 16} (h : VdG G0 Gr)
    (hk : ∀ i ∈ calleeSaved, G'[i]! = Gr[i]!) : VdG G0 G' := by
  obtain ⟨h3, h12, h13, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hk _ (by decide)] <;> assumption

set_option hygiene false in
/-- `VdG` after steps writing only scratch registers. -/
macro "xvdg" : tactic => `(tactic| (rw [hgpr]; repeat (first | assumption |
  refine VdG.set ?_ (by decide) _)))

set_option hygiene false in
/-- A register after a run of moves. -/
macro "xvdreg" : tactic =>
  `(tactic| (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

variable [G : EngineGS]

theorem xvd_code : textCode ⊢ codeAt 0x4038d0#64 xvdCode := textCode_code (by decide +kernel)

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls0 : List Loc} {n : Nat} {tb : BitVec 8} {G0 : Vector (BitVec 64) 16}
  {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem xvd_lc_sd {ls : List Loc} {nl : Nat} : lcAt s ls nl ⊢
    ∃ sd : BitVec 32, ptsN (s + 24664#64) (.own 1) rwPerm 4 sd ∗
      (ptsN (s + 24664#64) (.own 1) rwPerm 4 sd -∗ lcAt s ls nl) := by
  iintro H
  unfold lcAt
  icases H with ⟨%h, A, B, C, D, ⟨%sd, E⟩, #F⟩
  iexists sd
  iframe E
  iintro E
  isplitr
  · ipureintro; exact h
  iframe
  iexact F

/-- What `var_declaration` returns with. -/
abbrev xvdPost (fa src : Addr) (bs : List Byte) (s : Addr) (e0 : Em) (opn : List (Nat × Nat))
    (ls0 : List Loc) (n : Nat) (tb : BitVec 8) (G0 : Vector (BitVec 64) 16) : Regs → IP :=
  fun _ => iprop(slots (G0[4]! - BitVec.ofNat 64 (8 * vdS n)) (vdS n) ∗
    ∃ e' ls', ⌜StOk e0 e' opn ∧ ls0 <+: ls'⌝ ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗
      pStX G0[7]! src bs s e' ls' ∗ nestAt G0[7]! n ∗ tlAt s tb)

/-- `var_declaration`'s frame: the four saved registers, the scratch token (and a pad slot), the
return address and the continuation. -/
abbrev xvdFr (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e0 : Em) (opn : List (Nat × Nat)) (ls0 : List Loc) (n : Nat)
    (tb : BitVec 8) (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (G0[4]! - 8) rwPerm (bytesOf 8 G0[13]!) ∗
    bytesAt (G0[4]! - 16) rwPerm (bytesOf 8 G0[12]!) ∗
    bytesAt (G0[4]! - 24) rwPerm (bytesOf 8 G0[5]!) ∗
    bytesAt (G0[4]! - 32) rwPerm (bytesOf 8 G0[3]!) ∗ slots (G0[4]! - 88) 7 ∗
    bytesQ G0[4]! dq' pm' (qword ra) ∗
    retK E Φ G0[4]! ra dq' pm' G0 (xvdPost fa src bs s e0 opn ls0 n tb G0))

/-- The stack below `var_declaration`'s frame (the callees' stack). -/
abbrev xvdLo (G0 : Vector (BitVec 64) 16) (n : Nat) : IP :=
  slots (G0[4]! - BitVec.ofNat 64 (8 * vdS n)) (ppS (n + 1) + 5)

/-- The callees' stack, with `m` words for a callee below its return address `G0[4] - 96`. -/
theorem xvd_lo_open (m : Nat) (hm : m ≤ ppS (n + 1) + 4) (hsl : 8 * vdS n + 8 ≤ G0[4]!.toNat)
    {a : Addr} (ha : a = G0[4]! - 96 - BitVec.ofNat 64 (8 * m)) :
    xvdLo G0 n ⊢ slots (G0[4]! - BitVec.ofNat 64 (8 * vdS n)) (ppS (n + 1) + 4 - m) ∗
      slots a m ∗ slots (G0[4]! - 96) 1 := by
  subst ha
  have := ppS_le (n + 1)
  have hv : vdS n = ppS (n + 1) + 16 := rfl
  iintro H
  ihave ⟨H, H1⟩ := (slots_split (b := G0[4]! - 96) (ppS (n + 1) + 4) 1 (by bv_omega)).1 $$ H
  rw [show ppS (n + 1) + 4 = (ppS (n + 1) + 4 - m) + m by omega]
  ihave ⟨H, H2⟩ := (slots_split (b := G0[4]! - 96 - BitVec.ofNat 64 (8 * m)) (ppS (n + 1) + 4 - m) m
    (by bv_omega)).1 $$ H
  rw [show ppS (n + 1) + 4 - m + m - m = ppS (n + 1) + 4 - m by omega]
  iframe

theorem xvd_lo_close (m : Nat) (hm : m ≤ ppS (n + 1) + 4) (hsl : 8 * vdS n + 8 ≤ G0[4]!.toNat)
    {a : Addr} (ha : a = G0[4]! - 96 - BitVec.ofNat 64 (8 * m)) :
    ⊢ slots (G0[4]! - BitVec.ofNat 64 (8 * vdS n)) (ppS (n + 1) + 4 - m) -∗
      slots a m -∗ slots (G0[4]! - 96) 1 -∗ xvdLo G0 n := by
  subst ha
  have := ppS_le (n + 1)
  have hv : vdS n = ppS (n + 1) + 16 := rfl
  iintro H H2 H1
  ihave H := slots_cat (ppS (n + 1) + 4 - m) m (by bv_omega) $$ H H2
  rw [show ppS (n + 1) + 4 - m + m = ppS (n + 1) + 4 by omega]
  iapply slots_cat (ppS (n + 1) + 4) 1 (by bv_omega) $$ H H1

/-- The loop head `0x4038f0` (the Löb hypothesis). -/
abbrev xvdH (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e0 : Em) (opn : List (Nat × Nat)) (ls0 : List Loc) (n : Nat)
    (tb : BitVec 8) (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(∀ (f : Regs) (e : Em) (ls : List Loc), ⌜Cfg f ∧ f .RIP = 0x4038f0#64 ∧ VdG G0 (f .GPR) ∧
      (f .GPR)[4]! = G0[4]! - 88 ∧ StOk e0 e opn ∧ ls0 <+: ls⌝ -∗
    xvdFr E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ xvdLo G0 n -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗ tlAt s tb -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x40397e`: the epilogue. -/
theorem xvd_exit (hpr' : pm'.r = true) (hsl : 8 * vdS n + 8 ≤ G0[4]!.toNat) {e : Em} {ls : List Loc}
    (hok : StOk e0 e opn) (hls : ls0 <+: ls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40397e#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 88) (hG : VdG G0 (f .GPR)) :
    ⊢ codeAt 0x4038d0#64 xvdCode -∗
      xvdFr E Φ ra dq' pm' fa src bs s e0 opn ls0 n tb G0 -∗ xvdLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗ tlAt s tb -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HF Lo HW HGl HV HP HN HT
  icases HF with ⟨H13, H12, H5, H3, Ht, Hra, K⟩
  have hp1 := ppS_le (n + 1)
  have hv : vdS n = ppS (n + 1) + 16 := rfl
  generalize hG0 : f .GPR = Gr at *
  xstep Hc
  have g4 : (f .GPR)[4]! = G0[4]! - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have g14 : (f .GPR)[14]! = G0[14]! ∧ (f .GPR)[15]! = G0[15]! := by
    constructor <;> rw [hgpr] <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    · exact hG.2.2.2.1
    · exact hG.2.2.2.2
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H3 (v := G0[3]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc with H5 (v := G0[5]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc with H12 (v := G0[12]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc with H13 (v := G0[13]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc with Hra (v := ra)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  rw [bytesOf_qword G0[3]!, bytesOf_qword G0[5]!, bytesOf_qword G0[12]!, bytesOf_qword G0[13]!]
  ihave H3 := p_slot_of_qword $$ H3
  ihave H5 := p_slot_of_qword $$ H5
  ihave H12 := p_slot_of_qword $$ H12
  ihave H13 := p_slot_of_qword $$ H13
  ihave Hs := slots_cat (ppS (n + 1) + 5) 7 (by bv_omega) $$ Lo Ht
  ihave Hs := slots_cat (ppS (n + 1) + 12) 1 (by bv_omega) $$ Hs H3
  ihave Hs := slots_cat (ppS (n + 1) + 13) 1 (by bv_omega) $$ Hs H5
  ihave Hs := slots_cat (ppS (n + 1) + 14) 1 (by bv_omega) $$ Hs H12
  ihave Hs := slots_cat (ppS (n + 1) + 15) 1 (by bv_omega) $$ Hs H13
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ [Hs HW HGl HV HP HN HT] Hra
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]; bv_omega
  · simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g14.1, g14.2]
  rw [show ppS (n + 1) + 15 + 1 = vdS n by omega]
  isplitl [Hs]
  · iexact Hs
  iexists e, ls
  iframe
  ipureintro; exact ⟨hok, hls⟩

end

end SafeJIT.X86.Sep
