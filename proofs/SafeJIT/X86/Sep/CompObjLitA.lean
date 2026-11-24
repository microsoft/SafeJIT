/-
`object_literal` (`0x403794`): the code, its frame, the loop invariant and the exit (the tail
call `expect(c, "}")`).
-/
import SafeJIT.X86.Sep.CompPPrec
import SafeJIT.X86.Sep.CompPropName
import SafeJIT.X86.Sep.CompTokIsX
import SafeJIT.X86.Sep.RepMovs
import SafeJIT.X86.Sep.Intf.CompOps
import SafeJIT.X86.Sep.Intf.CompProp
import SafeJIT.X86.Sep.Intf.Strlen
import SafeJIT.Sep.Model.CompPPLoop
import SafeJIT.Sep.CompEm

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

def olCode : List Byte :=
  [0x41, 0x55, 0xbe, 0x2a, 0x00, 0x00, 0x00, 0x41, 0x54, 0x55, 0x53, 0x48, 0x89, 0xfb, 0x4c, 0x8d,
   0x63, 0x20, 0x48, 0x83, 0xec, 0x38, 0xe8, 0x51, 0xe3, 0xff, 0xff, 0xbe, 0x49, 0x84, 0x41, 0x00,
   0x4c, 0x89, 0xe7, 0xe8, 0x44, 0xdb, 0xff, 0xff, 0x84, 0xc0, 0x0f, 0x85, 0xf2, 0x00, 0x00, 0x00,
   0x83, 0x7b, 0x20, 0x02, 0x0f, 0x85, 0x86, 0x00, 0x00, 0x00, 0x8b, 0x43, 0x48, 0x8d, 0x78, 0x01,
   0x48, 0x63, 0xff, 0xe8, 0x84, 0x29, 0x00, 0x00, 0x48, 0x63, 0x4b, 0x48, 0x48, 0x8b, 0x73, 0x40,
   0x48, 0x89, 0xc7, 0x48, 0x89, 0xc5, 0xf3, 0xa4, 0x48, 0x89, 0xef, 0x48, 0x63, 0x43, 0x48, 0xc6,
   0x44, 0x05, 0x00, 0x00, 0xe8, 0xc3, 0x75, 0x00, 0x00, 0x48, 0x89, 0xc2, 0x48, 0x63, 0x43, 0x48,
   0x48, 0x39, 0xc2, 0x74, 0x0c, 0xbf, 0x38, 0x87, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0x3b, 0xdb, 0xff,
   0xff, 0x48, 0x89, 0xef, 0x49, 0x89, 0xe5, 0xe8, 0x70, 0x47, 0x00, 0x00, 0x48, 0x8d, 0x73, 0x50,
   0xb9, 0x0c, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xe7, 0xf3, 0xa5, 0x48, 0x89, 0xde, 0x4c, 0x89, 0xef,
   0x89, 0xc5, 0xe8, 0xf5, 0xdb, 0xff, 0xff, 0x8b, 0x43, 0x34, 0x48, 0x8d, 0x7b, 0x50, 0x4c, 0x89,
   0xee, 0xb9, 0x0c, 0x00, 0x00, 0x00, 0xf3, 0xa5, 0x89, 0x05, 0x6e, 0x9a, 0x02, 0x00, 0xeb, 0x0a,
   0x48, 0x89, 0xdf, 0xe8, 0x14, 0xe5, 0xff, 0xff, 0x89, 0xc5, 0xbe, 0x51, 0x81, 0x41, 0x00, 0x48,
   0x89, 0xdf, 0xe8, 0xc5, 0xea, 0xff, 0xff, 0xbe, 0x02, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8,
   0x88, 0xe2, 0xff, 0xff, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0xdb, 0xfe, 0xff,
   0xff, 0x89, 0xea, 0xbe, 0x2c, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x8c, 0xe3, 0xff, 0xff,
   0xbe, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0x5f, 0xe2, 0xff, 0xff, 0xbe, 0x19, 0x81,
   0x41, 0x00, 0x48, 0x89, 0xdf, 0xe8, 0xd2, 0xe8, 0xff, 0xff, 0x84, 0xc0, 0x0f, 0x85, 0xf9, 0xfe,
   0xff, 0xff, 0x48, 0x83, 0xc4, 0x38, 0x48, 0x89, 0xdf, 0xbe, 0x49, 0x84, 0x41, 0x00, 0x5b, 0x5d,
   0x41, 0x5c, 0x41, 0x5d, 0xe9, 0x63, 0xea, 0xff, 0xff]

theorem ol_rbrace : RoHas 0x418449#64 ([125] ++ [0]) := by decide +kernel
theorem ol_colon : RoHas 0x418151#64 ([58] ++ [0]) := by decide +kernel
theorem ol_comma : RoHas 0x418119#64 ([44] ++ [0]) := by decide +kernel
theorem ol_msg : RoHas 0x418738#64 (cMsg "property name contains a NUL character" ++ [0]) := by
  decide +kernel

/-! ## Emitted code (as on RV64, `SafeJIT.Sep.Intf.CompPPLoop`) -/

macro "onset" : tactic => `(tactic| first | decide |
  (simp only [Em.IsSet, Op.SET_LOCAL, Op.SET_GLOBAL]; omega))
macro "onop" : tactic => `(tactic| (intro h; first | exact absurd h (by decide) |
  (simp only [Op.CONST, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL] at h; omega)))

theorem oins_ok {e0 e : Em} {opn : List (Nat × Nat)} {k op po pu : Nat} {args : List (BitVec 8)}
    (h : ExprOk e0 e opn k) (hop : op < Op.COUNT) (hnj : ¬ IsJmp op)
    (hargs : args.length = opArgBytes op) (heff : effOf op args = (po, pu)) (hpo : po ≤ k)
    (hm : (e.emitIns op po pu args).maxSp ≤ 30000) (hL : (e.emitIns op po pu args).len ≤ 65535)
    (hc : op = Op.CONST → u16l args < e.nconsts)
    (hl : op = Op.GET_LOCAL ∨ op = Op.SET_LOCAL → u16l args < e.nlocals)
    (hg : op = Op.GET_GLOBAL ∨ op = Op.SET_GLOBAL → u16l args < 4096)
    (hns : ¬ IsSet op ∨ ¬ (e.byte (e.len - 1) = Op.INC ∨ e.byte (e.len - 1) = Op.DEC) := by
      exact Or.inl (by onset))
    (hp : op = Op.GET_PROP ∨ op = Op.SET_PROP → u16l args < e.nics := by nprop) :
    ExprOk e0 (e.emitIns op po pu args) opn (k - po + pu) := by
  obtain ⟨X, I, hs, hn, -⟩ := h
  obtain ⟨I', X'⟩ := e.emitIns_inv' I hop hnj hargs heff (by omega) hm hL hc hl hg hp
  have h256 : op < 256 := Nat.lt_trans hop (by decide)
  refine ⟨X.trans X', I', by rw [emitIns_sp]; omega, by rw [emitIns_nl]; exact hn, Or.inl ?_⟩
  rcases hns with h | h
  · exact eI_popSafe _ h256 h
  · exact eI_popSafe' _ h256 h

/-! ## Registers -/

/-- The callee-saved registers in `object_literal`'s loop: `c` in RBX, `&c->cur` in R12, and
R14, R15 untouched (RBP and R13 are scratch). -/
def OlG (G0 Gr : Vector (BitVec 64) 16) : Prop :=
  Gr[3]! = G0[7]! ∧ Gr[12]! = G0[7]! + 32#64 ∧ Gr[14]! = G0[14]! ∧ Gr[15]! = G0[15]!

theorem OlG.set {G0 Gr : Vector (BitVec 64) 16} (h : OlG G0 Gr) {j : Nat}
    (hj : j ≠ 3 ∧ j ≠ 12 ∧ j ≠ 14 ∧ j ≠ 15) (v : BitVec 64) : OlG G0 (Gr.set! j v) := by
  obtain ⟨a3, a12, a14, a15⟩ := hj
  obtain ⟨h3, h12, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [vector_set!_getElem!_ne _ _ _ _ a3, vector_set!_getElem!_ne _ _ _ _ a12,
      vector_set!_getElem!_ne _ _ _ _ a14, vector_set!_getElem!_ne _ _ _ _ a15] <;>
    assumption

theorem OlG.ret {G0 Gr G' : Vector (BitVec 64) 16} (h : OlG G0 Gr)
    (hk : ∀ i ∈ calleeSaved, G'[i]! = Gr[i]!) : OlG G0 G' := by
  obtain ⟨h3, h12, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hk _ (by decide)] <;> assumption

set_option hygiene false in
/-- `OlG` after steps writing only scratch registers. -/
macro "olg" : tactic => `(tactic| (rw [hgpr]; repeat (first | assumption |
  refine OlG.set ?_ (by decide) _)))

set_option hygiene false in
/-- A register after a run of moves. -/
macro "oreg" : tactic =>
  `(tactic| (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

variable [G : EngineGS]

theorem ol_code : textCode ⊢ codeAt 0x403794#64 olCode := textCode_code (by decide +kernel)

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem ol_lit {a : Addr} {l : List Byte} (h : RoHas a (l ++ [0])) (h0 : 0 ∉ l) :
    cCtx pm fa fn ⊢ cstrQ a .discard pm l := by
  iintro #HC
  ihave #H := lx_ro h $$ HC
  unfold cstrQ
  isplitr
  · ipureintro; exact h0
  iexact H

theorem ol_props : globalsInv ⊢ propsInv ∗ (propsInv -∗ globalsInv) := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %hl, Hc, Hn, Hv, #Hns, #Hvs, HP, HR⟩
  iframe HP
  iintro HP
  iexists ns, rest, vals
  isplitl []; · ipureintro; exact hl
  iframe Hc Hn Hv HP HR
  isplit <;> imodintro <;> iassumption

/-- `object_literal`'s frame: the four saved registers, the scratch token (and a pad slot), the
return address and the continuation. -/
abbrev olFr (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e0 : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat)
    (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (G0[4]! - 8) rwPerm (bytesOf 8 G0[13]!) ∗
    bytesAt (G0[4]! - 16) rwPerm (bytesOf 8 G0[12]!) ∗
    bytesAt (G0[4]! - 24) rwPerm (bytesOf 8 G0[5]!) ∗
    bytesAt (G0[4]! - 32) rwPerm (bytesOf 8 G0[3]!) ∗ slots (G0[4]! - 88) 7 ∗
    bytesQ G0[4]! dq' pm' (qword ra) ∗
    retK E Φ G0[4]! ra dq' pm' G0 (fun _ => iprop(
      slots (G0[4]! - BitVec.ofNat 64 (8 * (ppS (n + 1) + 14))) (ppS (n + 1) + 14) ∗
      ppiPost fa G0[7]! src bs s e0 opn ls n)))

/-- The stack below `object_literal`'s frame (the callees' stack). -/
abbrev olLo (G0 : Vector (BitVec 64) 16) (n : Nat) : IP := slots (G0[4]! - BitVec.ofNat 64 (8 * (ppS (n + 1) + 14))) (ppS (n + 1) + 3)

/-- The callees' stack, with `m` words for a callee below its return address `G0[4] - 96`. -/
theorem lo_open (m : Nat) (hm : m ≤ ppS (n + 1) + 2) (hsl : 8 * (ppS (n + 1) + 14) + 8 ≤ G0[4]!.toNat)
    {a : Addr} (ha : a = G0[4]! - 96 - BitVec.ofNat 64 (8 * m)) :
    olLo G0 n ⊢ slots (G0[4]! - BitVec.ofNat 64 (8 * (ppS (n + 1) + 14))) (ppS (n + 1) + 2 - m) ∗
      slots a m ∗ slots (G0[4]! - 96) 1 := by
  subst ha
  have := ppS_le (n + 1)
  iintro H
  ihave ⟨H, H1⟩ := (slots_split (b := G0[4]! - 96) (ppS (n + 1) + 2) 1 (by bv_omega)).1 $$ H
  rw [show ppS (n + 1) + 2 = (ppS (n + 1) + 2 - m) + m by omega]
  ihave ⟨H, H2⟩ := (slots_split (b := G0[4]! - 96 - BitVec.ofNat 64 (8 * m)) (ppS (n + 1) + 2 - m) m
    (by bv_omega)).1 $$ H
  rw [show ppS (n + 1) + 2 - m + m - m = ppS (n + 1) + 2 - m by omega]
  iframe

theorem lo_close (m : Nat) (hm : m ≤ ppS (n + 1) + 2) (hsl : 8 * (ppS (n + 1) + 14) + 8 ≤ G0[4]!.toNat)
    {a : Addr} (ha : a = G0[4]! - 96 - BitVec.ofNat 64 (8 * m)) :
    ⊢ slots (G0[4]! - BitVec.ofNat 64 (8 * (ppS (n + 1) + 14))) (ppS (n + 1) + 2 - m) -∗
      slots a m -∗ slots (G0[4]! - 96) 1 -∗ olLo G0 n := by
  subst ha
  have := ppS_le (n + 1)
  iintro H H2 H1
  ihave H := slots_cat (ppS (n + 1) + 2 - m) m (by bv_omega) $$ H H2
  rw [show ppS (n + 1) + 2 - m + m = ppS (n + 1) + 2 by omega]
  iapply slots_cat (ppS (n + 1) + 2) 1 (by bv_omega) $$ H H1

/-- The loop head `0x4037af` (the invariant). -/
abbrev olH (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e0 : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat)
    (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(∀ (f : Regs) (e : Em), ⌜Cfg f ∧ f .RIP = 0x4037af#64 ∧ OlG G0 (f .GPR) ∧
      (f .GPR)[4]! = G0[4]! - 88 ∧ ExprOk e0 e opn 1⌝ -∗
    olFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ olLo G0 n -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x4038b6`: the closing `}`: pop the frame and tail-call `expect(c, "}")`. -/
theorem ol_end (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * (ppS (n + 1) + 14) + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {e : Em} (hok : ExprOk e0 e opn 1)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4038b6#64) (h4 : (f .GPR)[4]! = G0[4]! - 88)
    (hG : OlG G0 (f .GPR)) :
    ⊢ codeAt 0x403794#64 olCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      olFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 -∗ olLo G0 n -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX G0[7]! src bs s e ls -∗ nestAt G0[7]! n -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc HF Lo HW HGl HV HP HN
  icases HF with ⟨H13, H12, H5, H3, Ht, Hra, K⟩
  ihave %hpm := lx_pm' $$ HC
  ihave #Hrb := ol_lit ol_rbrace (by decide) $$ HC
  have hp1 := ppS_le (n + 1)
  have hp0 := ppS_ge (n + 1)
  generalize hG0 : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  xstep Hc
  have g4 : (f .GPR)[4]! = G0[4]! - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    bv_omega
  have g7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact hG.1
  have g14 : (f .GPR)[14]! = G0[14]! ∧ (f .GPR)[15]! = G0[15]! := by
    constructor <;> rw [hgpr] <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    · exact hG.2.2.1
    · exact hG.2.2.2
  have g6 : (f .GPR)[6]! = 0x418449#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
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
  xstep Hc
  have d4 : (f .GPR)[4]! = G0[4]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
    bv_omega
  have d7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g7]
  have d6 : (f .GPR)[6]! = 0x418449#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g6]
  have dk : ∀ j ∈ calleeSaved, (f .GPR)[j]! = G0[j]! := by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g14.1, g14.2]
  rw [bytesOf_qword G0[3]!, bytesOf_qword G0[5]!, bytesOf_qword G0[12]!, bytesOf_qword G0[13]!]
  ihave H3 := p_slot_of_qword $$ H3
  ihave H5 := p_slot_of_qword $$ H5
  ihave H12 := p_slot_of_qword $$ H12
  ihave H13 := p_slot_of_qword $$ H13
  ihave Hs := slots_cat (ppS (n + 1) + 3) 7 (by bv_omega) $$ Lo Ht
  ihave Hs := slots_cat (ppS (n + 1) + 10) 1 (by bv_omega) $$ Hs H3
  ihave Hs := slots_cat (ppS (n + 1) + 11) 1 (by bv_omega) $$ Hs H5
  ihave Hs := slots_cat (ppS (n + 1) + 12) 1 (by bv_omega) $$ Hs H12
  ihave Hs := slots_cat (ppS (n + 1) + 13) 1 (by bv_omega) $$ Hs H13
  rw [show ppS (n + 1) + 13 + 1 = (ppS (n + 1) + 14 - 246) + 246 by omega]
  ihave ⟨Hsp, Hs⟩ := (slots_split (b := G0[4]! - 1968) (ppS (n + 1) + 14 - 246) 246
    (by bv_omega)).1 $$ Hs
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  have M := expect_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (p := pm) (s := [125]) hcfg hrip hpr' hpm
    (by rw [d4]; exact hal) (by rw [d4]; omega) hbs (by rw [d6]; decide) (by decide) hsrc
  rw [d4, d7, d6] at M
  iapply M $$ HC HΦ Hsrc Hrb Hs HW HV HT Hra
  iintro %f' %hret ⟨Hs, HW, HV, HT⟩ Hra
  iapply K $$ %f' %(hret.mono dk) [Hsp Hs HW HGl HV HT Hfs HE Hcs Hlc HN] Hra
  isplitl [Hsp Hs]
  · ihave Hs := slots_cat (ppS (n + 1) + 14 - 246) 246 (by bv_omega) $$ Hsp Hs
    rw [show ppS (n + 1) + 14 - 246 + 246 = ppS (n + 1) + 14 by omega]
    iexact Hs
  unfold ppiPost
  iexists e
  isplitr
  · ipureintro; exact hok
  iframe HW HGl HV HN
  unfold pStX
  iframe

end

end SafeJIT.X86.Sep
