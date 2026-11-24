/-
`increment` (`0x4024d0`): the code, the frame, the pure lemmas, the error path and the paths on
a local or global (kind `1`/`2`) after `load_lv`.
-/
import SafeJIT.X86.Sep.Intf.CompInc
import SafeJIT.X86.Sep.Intf.CompLv
import SafeJIT.X86.Sep.Intf.CompOps
import SafeJIT.X86.Sep.Intf.CompState
import SafeJIT.X86.Sep.Intf.CompPop
import SafeJIT.X86.Sep.Intf.CompErr
import SafeJIT.X86.Sep.StrtolParse
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.Sep.Model.CompInc

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

def incCode : List Byte :=
[0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x85, 0xf6, 0x0f, 0x84, 0x29, 0x01, 0x00, 0x00,
   0x44, 0x0f, 0xb6, 0xe2, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0xfd, 0x48, 0x89, 0xf3, 0x44,
   0x29, 0xe0, 0x41, 0x89, 0xcd, 0x41, 0x89, 0xc6, 0x83, 0xfe, 0x03, 0x0f, 0x84, 0x8f, 0x00, 0x00,
   0x00, 0x83, 0xfe, 0x04, 0x0f, 0x84, 0xde, 0x00, 0x00, 0x00, 0xe8, 0xd1, 0xfe, 0xff, 0xff, 0x45,
   0x84, 0xed, 0x74, 0x24, 0x44, 0x89, 0xf6, 0x48, 0x89, 0xef, 0xe8, 0xe1, 0xf5, 0xff, 0xff, 0x48,
   0x89, 0xde, 0x48, 0x89, 0xef, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0xe9, 0xfe, 0xfc,
   0xff, 0xff, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x48, 0x89, 0xef, 0xb9, 0x01, 0x00, 0x00, 0x00,
   0xba, 0x01, 0x00, 0x00, 0x00, 0xbe, 0x1e, 0x00, 0x00, 0x00, 0xe8, 0x31, 0xf5, 0xff, 0xff, 0xb9,
   0x02, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xef, 0xbe, 0x02, 0x00, 0x00,
   0x00, 0xe8, 0x1a, 0xf5, 0xff, 0xff, 0x44, 0x89, 0xf6, 0x48, 0x89, 0xef, 0xe8, 0x8f, 0xf5, 0xff,
   0xff, 0x48, 0x89, 0xef, 0x48, 0x89, 0xde, 0xe8, 0xb4, 0xfc, 0xff, 0xff, 0x5b, 0x48, 0x89, 0xef,
   0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0xe9, 0x84, 0xfa, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00,
   0xb9, 0x04, 0x00, 0x00, 0x00, 0xba, 0x02, 0x00, 0x00, 0x00, 0xbe, 0x03, 0x00, 0x00, 0x00, 0x48,
   0x89, 0xef, 0xe8, 0xd9, 0xf4, 0xff, 0xff, 0x48, 0x89, 0xde, 0x48, 0x89, 0xef, 0xe8, 0x2e, 0xfe,
   0xff, 0xff, 0x44, 0x89, 0xf6, 0x48, 0x89, 0xef, 0xe8, 0x43, 0xf5, 0xff, 0xff, 0x48, 0x89, 0xde,
   0x48, 0x89, 0xef, 0xe8, 0x68, 0xfc, 0xff, 0xff, 0x45, 0x84, 0xed, 0x75, 0x33, 0x5b, 0x41, 0x8d,
   0x74, 0x24, 0x1f, 0x48, 0x89, 0xef, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0xe9, 0x1e, 0xf5,
   0xff, 0xff, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0xb9, 0x02, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00,
   0x00, 0x00, 0xbe, 0x02, 0x00, 0x00, 0x00, 0xeb, 0xa6, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0xc3, 0xbf, 0xd0, 0x80, 0x41, 0x00, 0x31, 0xc0,
   0xe8, 0x3b, 0xed, 0xff, 0xff]

theorem inc_msg : RoHas 0x4180d0#64 (cMsg "invalid increment operand" ++ [0]) := by decide +kernel

macro "xinc_inv" : tactic => `(tactic| (
  simp only [Em.emitIns_maxSp, Em.emitIns_sp, Em.eI_len, Em.emitIns_nl, Em.u16b, List.length_cons,
    List.length_nil] at *; omega))
macro "xnop" : tactic => `(tactic| (intro h; first | exact absurd h (by decide) |
  (simp only [Op.CONST, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL] at h; omega)))

/-- The code of a postfix `x++`/`x--` on a local or global is well formed (as on RV64). -/
theorem xincPre_inv {e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i b : Nat} (hI : e.Inv opn)
    (hb : b ≤ 1) (hi16 : i < 2 ^ 16) (hk : kd = 1#32 ∨ kd = 2#32) (hl : kd = 1#32 → i < e.nlocals)
    (hg : kd = 2#32 → i < 4096) (hL : (incPre e kd i b).len ≤ 65535)
    (hm : (incPre e kd i b).maxSp ≤ 30000) :
    (incPre e kd i b).Inv opn ∧ 1 ≤ (incPre e kd i b).sp := by
  obtain ⟨o1, o2, o3, o4, o5, o6, -, o8, o9, o10, -⟩ := eff_ops b hb
  obtain ⟨u1, u2, u3, u4⟩ := eff_u16 i
  have hu := u16l_u16b i (by omega)
  have ee : ∀ (e : Em) op po pu, e.emitOpEffect op po pu = e.emitIns op po pu [] := fun _ _ _ _ => rfl
  rcases hk with k | k
  · have hl := hl k
    simp only [incPre, lvLoad, lvStore, k, if_true, ee] at hL hm ⊢
    obtain ⟨I1, -⟩ := e.emitIns_inv' hI (by decide) (by decide) rfl u1 (Nat.zero_le _) (by xinc_inv) (by xinc_inv)
      (by xnop) (fun _ => by rw [hu]; exact hl) (by xnop)
    obtain ⟨I2, -⟩ := Em.emitIns_inv' _ I1 (by decide) (by decide) rfl o1 (by xinc_inv) (by xinc_inv) (by xinc_inv)
      (by xnop) (by xnop) (by xnop)
    obtain ⟨I3, -⟩ := Em.emitIns_inv' _ I2 (by decide) (by decide) rfl o2 (by xinc_inv) (by xinc_inv) (by xinc_inv)
      (by xnop) (by xnop) (by xnop)
    obtain ⟨I4, -⟩ := Em.emitIns_inv' _ I3 (args := []) o8 o9 (by rw [o10]; rfl) o6 (by xinc_inv) (by xinc_inv) (by xinc_inv)
      (by xnop) (by xnop) (by xnop)
    obtain ⟨I5, -⟩ := Em.emitIns_inv' _ I4 (by decide) (by decide) rfl o2 (by xinc_inv) (by xinc_inv) (by xinc_inv)
      (by xnop) (by xnop) (by xnop)
    obtain ⟨I6, -⟩ := Em.emitIns_inv' _ I5 (by decide) (by decide) rfl u3 (by xinc_inv) (by xinc_inv) (by xinc_inv)
      (by xnop) (fun _ => by rw [hu]; xinc_inv) (by xnop)
    exact ⟨I6, by xinc_inv⟩
  · have k1 : kd ≠ 1#32 := by rw [k]; decide
    simp only [incPre, lvLoad, lvStore, k, if_true, if_false, ee,
      show ((2#32 : BitVec 32) = 1#32) = False by decide] at hL hm ⊢
    obtain ⟨I1, -⟩ := e.emitIns_inv' hI (by decide) (by decide) rfl u2 (Nat.zero_le _) (by xinc_inv) (by xinc_inv)
      (by xnop) (by xnop) (fun _ => by rw [hu]; exact hg k)
    obtain ⟨I2, -⟩ := Em.emitIns_inv' _ I1 (by decide) (by decide) rfl o1 (by xinc_inv) (by xinc_inv) (by xinc_inv)
      (by xnop) (by xnop) (by xnop)
    obtain ⟨I3, -⟩ := Em.emitIns_inv' _ I2 (by decide) (by decide) rfl o2 (by xinc_inv) (by xinc_inv) (by xinc_inv)
      (by xnop) (by xnop) (by xnop)
    obtain ⟨I4, -⟩ := Em.emitIns_inv' _ I3 (args := []) o8 o9 (by rw [o10]; rfl) o6 (by xinc_inv) (by xinc_inv) (by xinc_inv)
      (by xnop) (by xnop) (by xnop)
    obtain ⟨I5, -⟩ := Em.emitIns_inv' _ I4 (by decide) (by decide) rfl o2 (by xinc_inv) (by xinc_inv) (by xinc_inv)
      (by xnop) (by xnop) (by xnop)
    obtain ⟨I6, -⟩ := Em.emitIns_inv' _ I5 (by decide) (by decide) rfl u4 (by xinc_inv) (by xinc_inv) (by xinc_inv)
      (by xnop) (by xnop) (fun _ => by rw [hu]; exact hg k)
    exact ⟨I6, by xinc_inv⟩

theorem xcp_inc {b : Nat} (hb : b ≤ 1) : cPops (32 - b) = 1 ∧ cPushes (32 - b) = 1 ∧
    cPops (31 + b) = 1 ∧ cPushes (31 + b) = 1 := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide

theorem xlvLoad4_sp (e : Em) (i : Nat) (h : 1 ≤ e.sp) : (lvLoad e 4#32 i).sp = e.sp := by
  unfold lvLoad; repeat' split
  all_goals simp_all [Em.emitOpEffect, emitIns_sp]
  all_goals omega

theorem xeOE_sp (e : Em) (op po pu : Nat) : (e.emitOpEffect op po pu).sp = e.sp - po + pu := by
  simp [Em.emitOpEffect]

/-- The callee-saved registers in the body of `increment`: `c` in RBP, `lv` in RBX, `b` in
R12, `pre` in R13B, `32 - b` in R14. -/
def IncG (G0 Gr : Vector (BitVec 64) 16) (b : Nat) (pre : Bool) : Prop :=
  Gr[5]! = G0[7]! ∧ Gr[3]! = G0[6]! ∧ Gr[12]! = BitVec.ofNat 64 b ∧
    Gr[13]!.setWidth 8 = (if pre then 1#8 else 0#8) ∧ Gr[14]! = BitVec.ofNat 64 (32 - b) ∧
    Gr[15]! = G0[15]!

theorem IncG.set {G0 Gr : Vector (BitVec 64) 16} {b : Nat} {pre : Bool} (h : IncG G0 Gr b pre)
    {j : Nat} (hj : j ∉ calleeSaved) (v : BitVec 64) : IncG G0 (Gr.set! j v) b pre := by
  simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false, not_or] at hj
  obtain ⟨a3, a5, a12, a13, a14, a15⟩ := hj
  obtain ⟨h5, h3, h12, h13, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [vector_set!_getElem!_ne _ _ _ _ a3, vector_set!_getElem!_ne _ _ _ _ a5,
      vector_set!_getElem!_ne _ _ _ _ a12, vector_set!_getElem!_ne _ _ _ _ a13,
      vector_set!_getElem!_ne _ _ _ _ a14, vector_set!_getElem!_ne _ _ _ _ a15] <;>
    assumption

theorem IncG.ret {G0 Gr G' : Vector (BitVec 64) 16} {b : Nat} {pre : Bool} (h : IncG G0 Gr b pre)
    (hk : ∀ i ∈ calleeSaved, G'[i]! = Gr[i]!) : IncG G0 G' b pre := by
  obtain ⟨h5, h3, h12, h13, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hk _ (by decide)] <;> assumption

set_option hygiene false in
/-- `IncG` after steps writing only caller-saved registers. -/
macro "incg" : tactic => `(tactic| (rw [hgpr]; repeat (first | assumption | refine IncG.set ?_ (by decide) _)))

variable [G : EngineGS]

theorem inc_code : textCode ⊢ codeAt 0x4024d0#64 incCode := textCode_code (by decide +kernel)

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {s : Addr} {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- What `increment` gives back, with the emitter `ef` and the fact `P`. -/
abbrev incQ (P : Prop) (fa s : Addr) (G0 : Vector (BitVec 64) 16) (ef : Em) (_ : Regs) : IP :=
  iprop(⌜P⌝ ∗ slots (G0[4]! - 1976) 247 ∗ rtWorld ∗ cpVarsF fa ∗
    ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s ∗ emAt s ef ∗ lvCs s ef)

/-- `increment`'s frame: the five saved registers, the return address and the continuation. -/
abbrev incFr (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm)
    (G0 : Vector (BitVec 64) 16) (Q : Regs → IP) : IP :=
  iprop(bytesAt (G0[4]! - 8) rwPerm (bytesOf 8 G0[14]!) ∗ bytesAt (G0[4]! - 16) rwPerm (bytesOf 8 G0[13]!) ∗
    bytesAt (G0[4]! - 24) rwPerm (bytesOf 8 G0[12]!) ∗ bytesAt (G0[4]! - 32) rwPerm (bytesOf 8 G0[5]!) ∗
    bytesAt (G0[4]! - 40) rwPerm (bytesOf 8 G0[3]!) ∗ bytesQ G0[4]! dq' pm' (qword ra) ∗
    retK E Φ G0[4]! ra dq' pm' G0 Q)

/-- Give the frame's saved-register words back as slots. -/
theorem incFr_slots :
    ⊢ slots (G0[4]! - 1976) 242 -∗ bytesAt (G0[4]! - 8) rwPerm (qword G0[14]!) -∗
      bytesAt (G0[4]! - 16) rwPerm (qword G0[13]!) -∗ bytesAt (G0[4]! - 24) rwPerm (qword G0[12]!) -∗
      bytesAt (G0[4]! - 32) rwPerm (qword G0[5]!) -∗ bytesAt (G0[4]! - 40) rwPerm (qword G0[3]!) -∗
      slots (G0[4]! - 1976) 247 := by
  iintro Hs H14 H13 H12 H5 H3
  ihave H3 := p_slot_of_qword $$ H3
  ihave H5 := p_slot_of_qword $$ H5
  ihave H12 := p_slot_of_qword $$ H12
  ihave H13 := p_slot_of_qword $$ H13
  ihave H14 := p_slot_of_qword $$ H14
  ihave Hs := slots_cat 242 1 (by bv_omega) $$ Hs H3
  ihave Hs := slots_cat 243 1 (by bv_omega) $$ Hs H5
  ihave Hs := slots_cat 244 1 (by bv_omega) $$ Hs H12
  ihave Hs := slots_cat 245 1 (by bv_omega) $$ Hs H13
  iapply slots_cat 246 1 (by bv_omega) $$ Hs H14

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x402609`: `syntax_error("invalid increment operand")`. -/
theorem inc_err (hal : G0[4]!.toNat % 16 = 8) (hsl : 1984 ≤ G0[4]!.toNat) {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x402609#64) (h4 : (f .GPR)[4]! = G0[4]! - 40) :
    ⊢ codeAt 0x4024d0#64 incCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗
      slots (G0[4]! - 1976) 242 -∗ rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ HV Hs HW
  generalize hG : f .GPR = Gr at *
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := G0[4]! - 48) 241 1 (by bv_omega)).1 $$ Hs
  ihave ⟨-, Hs⟩ := (slots_split (b := G0[4]! - 1840) 17 224 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (G0[4]! - 48) w0]
  xstep Hc
  xstep Hc
  have hs48 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 48 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x402615#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = G0[4]! - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
  have h7c : (f .GPR)[7]! = 0x4180d0#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) (by rw [h7c]; exact inc_msg) (by decide) (by decide)
  rw [h4c, show (G0[4]! - 48 - 1792 : BitVec 64) = G0[4]! - 1840 by bv_omega] at M
  iapply M $$ HC HV Hs HW HΦ

variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.store_lv_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `0x402514`: prefix `++`/`--` on a local or global after `load_lv`: `emit_op(c, 32 - b)`, then
tail-call `store_lv(c, lv)`. -/
theorem inc_C (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hsl : 1984 ≤ G0[4]!.toNat)
    {e : Em} {kd : BitVec 32} {i b : Nat} {pre : Bool} {P : Prop} (hP : P) (hb : b ≤ 1)
    (hi16 : i < 2 ^ 16) (hk : G0[6]!.extractLsb' 0 32 = kd)
    (hi : G0[6]!.extractLsb' 32 32 = BitVec.ofNat 32 i) (hs1 : 1 ≤ e.sp) (k3 : kd ≠ 3#32)
    (k4 : kd ≠ 4#32) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402514#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 40) (hG : IncG G0 (f .GPR) b pre) :
    ⊢ codeAt 0x4024d0#64 incCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ cpVarsF fa -∗
      slots (G0[4]! - 1976) 242 -∗ rtWorld -∗ ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗
      emAt s e -∗ lvCs s e -∗
      incFr E Φ ra dq' pm' G0 (incQ P fa s G0 (lvStore (e.emitOpEffect (32 - b) 1 1) kd i)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #HPN HV Hs HW Hfs HE Hcs HF
  icases HF with ⟨H14, H13, H12, H5, H3, Hra, K⟩
  generalize hG' : f .GPR = Gr at *
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := G0[4]! - 48) 241 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs10, Hs⟩ := (slots_split (b := G0[4]! - 1912) 8 233 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (G0[4]! - 48) w0]
  xstep Hc
  xstep Hc
  have hs48 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 48 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40251f#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs48])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : IncG G0 (f .GPR) b pre := by incg
  have c4 : (f .GPR)[4]! = G0[4]! - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact hG.1
  have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (32 - b) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [gpr32, hG']
    rw [hG.2.2.2.2.1]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide
  have M := emit_op_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e) (op := 32 - b) hcfg hrip rfl (by rw [c4]; bv_omega)
    (by rw [c4]; bv_omega) c6 (by omega) (by rw [(xcp_inc hb).1]; exact hs1)
  rw [c4, c7, show (G0[4]! - 48 - 1864 : BitVec 64) = G0[4]! - 1912 by bv_omega] at M
  iapply M $$ HC HΦ HV Hs HW Hfs HE S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%hle, Hs, HW, HV, Hfs, HE⟩ S0
  subst hra1
  clear M
  have hG2 : IncG G0 (f2 .GPR) b pre := hG1.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 40 := by rw [h42]; bv_omega
  rw [(xcp_inc hb).1, (xcp_inc hb).2.1]
  clear hk2 hgpr h42 c4 c6 c7 hG1 hcfg hrip
  generalize hG2' : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc with H3 (v := G0[3]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc with H5 (v := G0[5]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc with H12 (v := G0[12]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc with H13 (v := G0[13]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc with H14 (v := G0[14]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4)
  xstep Hc
  have d4 : (f2 .GPR)[4]! = G0[4]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
    bv_omega
  have d6 : (f2 .GPR)[6]! = G0[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact hG2.2.1
  have d7 : (f2 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact hG2.1
  have dk : ∀ j ∈ calleeSaved, (f2 .GPR)[j]! = G0[j]! := by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
      exact hG2.2.2.2.2.2
  rw [bytesOf_qword G0[3]!, bytesOf_qword G0[5]!, bytesOf_qword G0[12]!, bytesOf_qword G0[13]!,
    bytesOf_qword G0[14]!]
  ihave Hs := slots_cat 8 233 (by bv_omega) $$ Hs10 Hs
  ihave S0 := p_slot_of_qword $$ S0
  ihave Hs := slots_cat 241 1 (by bv_omega) $$ Hs S0
  ihave Hs := incFr_slots $$ Hs H14 H13 H12 H5 H3
  ihave ⟨Hs6, Hs⟩ := (slots_split (b := G0[4]! - 1928) 6 241 (by bv_omega)).1 $$ Hs
  ihave Hcs := lvCs_mono (s := s) (e := e) (e' := e.emitOpEffect (32 - b) 1 1) rfl rfl $$ Hcs
  have M := store_lv_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (fa := fa) (fn := fn) (s := s) (e := e.emitOpEffect (32 - b) 1 1) (kd := kd) (i := i) hcfg hrip
    hpr' (by rw [d4]; exact hal) (by rw [d4]; omega) (by rw [d6]; exact hk) (by rw [d6]; exact hi)
    hi16 (by rw [xeOE_sp]; omega) (fun h => absurd h k3) (fun h => absurd h k4)
  rw [d4, d7] at M
  iapply M $$ HC HΦ HPN Hcs HV Hs HW Hfs HE Hra
  iintro %f' %hret ⟨Hs, HW, HV, Hfs, HE, Hcs⟩ Hra
  iapply K $$ %f' %(hret.mono dk) [Hs6 Hs HW HV Hfs HE Hcs] Hra
  isplitr
  · ipureintro; exact hP
  ihave Hs := slots_cat 6 241 (by bv_omega) $$ Hs6 Hs
  iframe

end

end SafeJIT.X86.Sep
