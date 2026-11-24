import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.XG.InsnModel
import SafeJIT.X86.Jit.Intf.XGenLeaf
import SafeJIT.X86.Jit.Intf.XGenOps
import SafeJIT.X86.Jit.Intf.XGenTop
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState
import SafeJIT.Sep.Model.Object

/-! `gen_insn` (`src/x86_64/jit.c`): proof of `gen_insn_spec`. The prologue saves five registers
and reserves two slots; the opcode dispatches (feedback check, then the jump table at
`0x419ab0`, or the object operations / binary and unary operations) to a call of the
instruction's generator, after which every path joins the epilogue `0x41118c` (`xgins_epi`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `gen_insn`, `0x411100`–`0x41135c`. -/
def xginsCode : List Byte :=
  [0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x89, 0xf3, 0x89, 0xce, 0x48, 0x63, 0xca, 0x48,
   0x83, 0xec, 0x10, 0x48, 0x8b, 0x07, 0x8b, 0x2c, 0x8d, 0xa0, 0x90, 0x41, 0x00, 0x4c, 0x8b, 0x48,
   0x20, 0x83, 0xfa, 0x29, 0x77, 0x3a, 0x49, 0xb8, 0x00, 0xff, 0xff, 0xff, 0x8d, 0x03, 0x00, 0x00,
   0x48, 0x63, 0xcb, 0x49, 0x0f, 0xa3, 0xd0, 0x73, 0x0b, 0x4c, 0x8b, 0x40, 0x50, 0x41, 0x80, 0x3c,
   0x08, 0x00, 0x74, 0x3c, 0x49, 0x8d, 0x4c, 0x09, 0x01, 0x83, 0xfa, 0x29, 0x77, 0x52, 0x41, 0x89,
   0xd0, 0x42, 0xff, 0x24, 0xc5, 0xb0, 0x9a, 0x41, 0x00, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x8d, 0x42, 0xd6, 0x83, 0xf8, 0x02, 0x0f, 0x87, 0xac, 0x00, 0x00, 0x00, 0x89, 0xf2, 0x89, 0xde,
   0xe8, 0x8b, 0xed, 0xff, 0xff, 0x31, 0xc0, 0xeb, 0x13, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0xbe, 0xff, 0xff, 0xff, 0xff, 0xe8, 0x16, 0xb0, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x83, 0xc4, 0x10,
   0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x8d, 0x4a, 0xf8, 0x83, 0xf9, 0x12, 0x77, 0x70, 0x83, 0xc5, 0x01, 0x44, 0x8d, 0x24, 0x2b, 0x44,
   0x39, 0x60, 0x28, 0x7e, 0x2b, 0x8d, 0x4a, 0xed, 0x83, 0xf9, 0x07, 0x77, 0x23, 0x4d, 0x63, 0xec,
   0x47, 0x0f, 0xb6, 0x34, 0x29, 0x41, 0x8d, 0x4e, 0xde, 0x83, 0xf9, 0x01, 0x77, 0x12, 0x48, 0x8b,
   0x40, 0x48, 0x42, 0x80, 0x3c, 0x28, 0x00, 0x0f, 0x84, 0x41, 0x01, 0x00, 0x00, 0x0f, 0x1f, 0x00,
   0x89, 0xf1, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0xff, 0xff, 0xff, 0xff, 0x89, 0xde, 0xe8, 0x7e, 0xfe,
   0xff, 0xff, 0x31, 0xc0, 0xeb, 0x96, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x44, 0x0f, 0xb7, 0x01, 0x89, 0xf1, 0x89, 0xde, 0xe8, 0xb3, 0xf0, 0xff, 0xff, 0x31, 0xc0, 0xe9,
   0x78, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00, 0x89, 0xf1, 0x89, 0xde, 0xe8, 0x0f, 0xf0, 0xff,
   0xff, 0x31, 0xc0, 0xe9, 0x64, 0xff, 0xff, 0xff, 0x89, 0xf2, 0x89, 0xde, 0xe8, 0xaf, 0xe6, 0xff,
   0xff, 0x31, 0xc0, 0xe9, 0x54, 0xff, 0xff, 0xff, 0x0f, 0xb7, 0x01, 0x89, 0xf2, 0x89, 0xc6, 0xe8,
   0x1c, 0xda, 0xff, 0xff, 0x31, 0xc0, 0xe9, 0x41, 0xff, 0xff, 0xff, 0xe8, 0x60, 0xd9, 0xff, 0xff,
   0x31, 0xc0, 0xe9, 0x35, 0xff, 0xff, 0xff, 0x0f, 0xb7, 0x01, 0x89, 0xf2, 0x89, 0xc6, 0xe8, 0x1d,
   0xa8, 0xff, 0xff, 0x31, 0xc0, 0xe9, 0x22, 0xff, 0xff, 0xff, 0x89, 0xf2, 0x89, 0xde, 0xe8, 0x5d,
   0xe4, 0xff, 0xff, 0x31, 0xc0, 0xe9, 0x12, 0xff, 0xff, 0xff, 0x89, 0xf2, 0x89, 0xde, 0xe8, 0x2d,
   0xe5, 0xff, 0xff, 0x31, 0xc0, 0xe9, 0x02, 0xff, 0xff, 0xff, 0x0f, 0xb7, 0x01, 0x89, 0xf2, 0x89,
   0xc6, 0xe8, 0xca, 0xc4, 0xff, 0xff, 0x31, 0xc0, 0xe9, 0xef, 0xfe, 0xff, 0xff, 0x0f, 0xb7, 0x01,
   0x89, 0xf2, 0x89, 0xc6, 0xe8, 0x27, 0xe2, 0xff, 0xff, 0x31, 0xc0, 0xe9, 0xdc, 0xfe, 0xff, 0xff,
   0x0f, 0xb7, 0x11, 0xbe, 0xff, 0xff, 0xff, 0xff, 0xe8, 0x33, 0xaf, 0xff, 0xff, 0x31, 0xc0, 0xe9,
   0xc8, 0xfe, 0xff, 0xff, 0xe8, 0xc7, 0xde, 0xff, 0xff, 0x31, 0xc0, 0xe9, 0xbc, 0xfe, 0xff, 0xff,
   0x0f, 0xb7, 0x01, 0x89, 0xf2, 0x89, 0xc6, 0xe8, 0x04, 0xc7, 0xff, 0xff, 0x31, 0xc0, 0xe9, 0xa9,
   0xfe, 0xff, 0xff, 0x0f, 0xb6, 0x01, 0x89, 0xf2, 0x89, 0xc6, 0xe8, 0x71, 0xc6, 0xff, 0xff, 0x31,
   0xc0, 0xe9, 0x96, 0xfe, 0xff, 0xff, 0x0f, 0xb7, 0x11, 0x48, 0x8b, 0x40, 0x30, 0x48, 0x8b, 0x04,
   0xd0, 0x89, 0xf2, 0x48, 0x89, 0xc6, 0xe8, 0xf5, 0xa6, 0xff, 0xff, 0x31, 0xc0, 0xe9, 0x7a, 0xfe,
   0xff, 0xff, 0xe8, 0x19, 0xd8, 0xff, 0xff, 0x31, 0xc0, 0xe9, 0x6e, 0xfe, 0xff, 0xff, 0x47, 0x0f,
   0xb7, 0x4c, 0x29, 0x01, 0x89, 0xf1, 0x45, 0x89, 0xf0, 0x89, 0xde, 0x48, 0x89, 0x7c, 0x24, 0x08,
   0xe8, 0x3b, 0xfd, 0xff, 0xff, 0x48, 0x8b, 0x7c, 0x24, 0x08, 0x48, 0x8b, 0x47, 0x18, 0x42, 0xc7,
   0x04, 0xa8, 0xff, 0xff, 0xff, 0xff, 0x42, 0x8b, 0x04, 0xb5, 0xa0, 0x90, 0x41, 0x00, 0x41, 0x8d,
   0x44, 0x04, 0x01, 0x29, 0xd8, 0x29, 0xe8, 0xe9, 0x30, 0xfe, 0xff, 0xff]

/-- The jump table at `0x419ab0`: the code of each opcode `0`–`41`. -/
def xginsJt : List Nat :=
  [0x4112f6, 0x411175, 0x411312, 0x41124b, 0x411257, 0x411238, 0x41128a, 0x41129d,
   0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0,
   0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0,
   0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0, 0x4111a0,
   0x4111a0, 0x4112b0, 0x411200, 0x411200, 0x4112e3, 0x4112c4, 0x4112d0, 0x41126a,
   0x41127a, 0x411228]

theorem xgins_jt_has : ∀ op, op < 42 →
    RoHas (BitVec.ofNat 64 (0x419ab0 + 8 * op)) (qword (BitVec.ofNat 64 (xginsJt.getD op 0))) := by
  decide +kernel

/-- `op_operand_bytes` at `0x4190a0`. -/
theorem xgins_ob_has : ∀ op, op < 45 →
    RoHas (BitVec.ofNat 64 (0x4190a0 + 4 * op)) (bytesOf 4 (BitVec.ofNat 32 (opArgBytes op))) := by
  decide +kernel

/-- The opcodes that collect type feedback, as the bit mask `0x38dffffff00`. -/
theorem xgins_mask : ∀ op, op < 42 →
    (((0x38dffffff00 : Nat) >>> op) % 2 = 1 ↔ Jit.collectsFeedback op = true) := by
  decide +kernel

variable [G : EngineGS]

theorem xgins_code : textCode ⊢ codeAt 0x411100#64 xginsCode := textCode_code (by decide +kernel)

theorem xgins_jt {pm : Perm} {op : Nat} (h : op < 42) :
    rtCtx pm ⊢ bytesQ (BitVec.ofNat 64 (0x419ab0 + 8 * op)) .discard pm
      (qword (BitVec.ofNat 64 (xginsJt.getD op 0))) :=
  rtCtx_ro.trans (roImg_bytes (xgins_jt_has op h))

theorem xgins_ob {pm : Perm} {op : Nat} (h : op < 45) :
    rtCtx pm ⊢ bytesQ (BitVec.ofNat 64 (0x4190a0 + 4 * op)) .discard pm
      (bytesOf 4 (BitVec.ofNat 32 (opArgBytes op))) :=
  rtCtx_ro.trans (roImg_bytes (xgins_ob_has op h))

/-! ## The function's read-only data -/

theorem xgins_u16_bytes (b1 b2 : Byte) :
    bytesOf 2 (BitVec.ofNat 16 (b1.toNat + 256 * b2.toNat)) = [b1, b2] := by
  have h1 := b1.isLt; have h2 := b2.isLt
  simp only [bytesOf, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · apply BitVec.eq_of_toNat_eq; simp; omega



theorem xgins_fnro {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ⌜fi.fc.CodeWF ∧ fi.fc.WalkWF ∧
    fi.consts.length = fi.fc.nconsts ∧ fi.tgts.length = fi.fc.len ∧ 1 ≤ fi.fc.maxStack ∧
    fi.fc.nconsts ≤ 65535 ∧ fi.constsP.toNat % 8 = 0 ∧ fi.fc.TgtWF fi.tgts⌝ := by
  unfold fnRo; iintro ⟨%h, -⟩; ipureintro
  exact ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2,
    h.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem xgins_fn_codeP {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ptsN (p + 32#64) .discard rwPerm 8 fi.codeP := by
  unfold fnRo; iintro ⟨-, -, -, -, H, -⟩; iexact H

theorem xgins_fn_len {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.len) := by
  unfold fnRo; iintro ⟨-, -, -, -, -, H, -⟩; iexact H

theorem xgins_fn_constsP {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 48#64) .discard rwPerm 8 fi.constsP := by
  unfold fnRo; iintro ⟨-, -, -, -, -, -, H, -⟩; iexact H

theorem xgins_fn_tgtP {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 72#64) .discard rwPerm 8 fi.tgtP := by
  unfold fnRo; iintro ⟨-, -, -, -, -, -, -, -, -, H, -⟩; iexact H

theorem xgins_fn_fbP {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 80#64) .discard rwPerm 8 fi.fbP := by
  unfold fnRo; iintro ⟨-, -, -, -, -, -, -, -, -, -, H, -⟩; iexact H

/-- A byte of the function's code. -/
theorem xgins_code_c {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.fc.len) :
    fnRo p fi ⊢ (fi.codeP + BitVec.ofNat 64 i) ↦ₘ{.discard} ⟨rwPerm, fi.fc.code.getD i 0⟩ := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, Hc, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ i _ h $$ Hc
  iexact Hb

theorem xgins_code_b {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.fc.len) :
    fnRo p fi ⊢ bytesQ (fi.codeP + BitVec.ofNat 64 i) .discard rwPerm [fi.fc.code.getD i 0] := by
  iintro #Hf
  ihave #Hb := xgins_code_c h $$ Hf
  simp only [bytesQ]
  iframe Hb

/-- A `u16` operand of the function's code. -/
theorem xgins_code_u16 {p : Addr} {fi : FnInfo} {i : Nat} (h : i + 1 < fi.fc.len) :
    fnRo p fi ⊢ bytesQ (fi.codeP + BitVec.ofNat 64 i) .discard rwPerm
      (bytesOf 2 (BitVec.ofNat 16 (fi.fc.u16 i))) := by
  iintro #Hf
  ihave #H1 := xgins_code_c (i := i) (by omega) $$ Hf
  ihave #H2 := xgins_code_c (i := i + 1) h $$ Hf
  unfold FnCode.u16 FnCode.byte
  rw [xgins_u16_bytes, bytesQ_cons, bytesQ_cons, show fi.codeP + BitVec.ofNat 64 i + 1 =
    fi.codeP + BitVec.ofNat 64 (i + 1) by rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl]
  iframe H1 H2
  simp only [bytesQ]; iempintro

/-- A byte of the jump-target flags. -/
theorem xgins_tgt_b {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.tgts.length) :
    fnRo p fi ⊢ bytesQ (fi.tgtP + BitVec.ofNat 64 i) .discard rwPerm [fi.tgts.getD i 0] := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, Ht, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ i _ h $$ Ht
  simp only [bytesQ]
  iframe Hb

/-- A constant. -/
theorem xgins_const {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.consts.length) :
    fnRo p fi ⊢ bytesQ (fi.constsP + BitVec.ofNat 64 (8 * i)) .discard rwPerm (bytesOf 8 fi.consts[i]) := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, H, -⟩
  have e := arr_elem (HG := ⟨default⟩) (dq := .discard) (p := rwPerm) fi.consts [] i fi.constsP h
  rw [List.append_nil] at e
  ihave ⟨H, -⟩ := e $$ H
  rw [ptsN_eq_bytes]
  iexact H

/-! ## The epilogue -/

/-- `gen_insn`'s frame below the entry `sp`: the two reserved slots, the five saved registers,
the return address and the continuation. -/
def xginsFr (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq : DFrac) (pm : Perm) (Gr : Vector (BitVec 64) 16)
    (Q : Regs → IP) : IP :=
  iprop(slots (sp - 56) 2 ∗ ptsN (sp - 40) (.own 1) rwPerm 8 Gr[3]! ∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[5]! ∗
    ptsN (sp - 24) (.own 1) rwPerm 8 Gr[12]! ∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[13]! ∗
    ptsN (sp - 8) (.own 1) rwPerm 8 Gr[14]! ∗ bytesQ sp dq pm (qword ra) ∗ retK E Φ sp ra dq pm Gr Q)

set_option maxHeartbeats 16000000 in
theorem xgins_epi {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {r : Nat}
    (hn : 7 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x41118c#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 r)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes r f'⌝ ∗ xgW e n sp s)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold xginsFr
  iintro #Hc HW ⟨Hs, P3, P5, P12, P13, P14, Hr, Hk⟩
  generalize hG : f .GPR = G0 at *
  -- add $0x10,%rsp
  xstep Hc
  have h4a : (f .GPR)[4]! = sp - 40 := by xreg; rw [h4]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 40) Gr[3]!, ptsN_eq_bytes 8 (sp - 32) Gr[5]!, ptsN_eq_bytes 8 (sp - 24) Gr[12]!,
    ptsN_eq_bytes 8 (sp - 16) Gr[13]!, ptsN_eq_bytes 8 (sp - 8) Gr[14]!]
  have hp1 : sp - 40 + 8 = sp - 32 := by bv_omega
  have hp2 : sp - 32 + 8 = sp - 24 := by bv_omega
  have hp3 : sp - 24 + 8 = sp - 16 := by bv_omega
  have hp4 : sp - 16 + 8 = sp - 8 := by bv_omega
  have hp5 : sp - 8 + 8 = sp := by bv_omega
  have hp0 : sp - 56 + 16#64 = sp - 40 := by bv_omega
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [h4, hp0])
  all_goals try mside
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (simp only [h4, hp0, hp1])
  all_goals try mside
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (simp only [h4, hp0, hp1, hp2])
  all_goals try mside
  xstep Hc with P13 (v := Gr[13]!)
  all_goals try (simp only [h4, hp0, hp1, hp2, hp3])
  all_goals try mside
  xstep Hc with P14 (v := Gr[14]!)
  all_goals try (simp only [h4, hp0, hp1, hp2, hp3, hp4])
  all_goals try mside
  -- ret
  have hpr : G0[4]! + 16#64 + 8 + 8 + 8 + 8 + 8 = sp := by rw [h4]; bv_omega
  xstep Hc with Hr (v := ra)
  all_goals try (simp only [hpr])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [hpr]
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
  have hres : eaxRes r f := by
    unfold eaxRes; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h0
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  ihave P14 := ptsN_of_bytes $$ P14
  iapply Hk $$ %f %hret [HW Hs P3 P5 P12 P13 P14] Hr
  isplitr
  · ipureintro; exact hres
  iapply (xgW_pop (e := e) 7 hn (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 7) = sp - 56 from rfl]
  iframe HW
  have hs := slots_split (a := sp - 56) (b := sp - 40) 2 5 (by bv_omega)
  iapply hs.2
  iframe Hs
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  rw [hp1]
  iapply slots_succ.2
  isplitl [P5]
  · iexists _; iexact P5
  rw [hp2]
  iapply slots_succ.2
  isplitl [P12]
  · iexists _; iexact P12
  rw [hp3]
  iapply slots_succ.2
  isplitl [P13]
  · iexists _; iexact P13
  rw [hp4]
  iapply slots_succ.2
  isplitl [P14]
  · iexists _; iexact P14
  iapply slots_zero

/-- The return addresses of the calls (and the `POP` case), each followed by
`xor %eax,%eax; jmp 0x41118c` (`0x41118a`: `xor %eax,%eax` falling into the epilogue). -/
def xginsRets : List Addr :=
  [0x411175#64, 0x41118a#64, 0x4111f2#64, 0x41120d#64, 0x411221#64, 0x411231#64, 0x411244#64, 0x411250#64,
   0x411263#64, 0x411273#64, 0x411283#64, 0x411296#64, 0x4112a9#64, 0x4112bd#64, 0x4112c9#64, 0x4112dc#64,
   0x4112ef#64, 0x41130b#64, 0x411317#64]

set_option maxHeartbeats 16000000 in
theorem xgins_post {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {R : Nat × Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hn : 7 ≤ n) (hcfg : Cfg f) (hrip : f .RIP ∈ xginsRets) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (hR : R.1 = 0) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ xgW e (n - 7) (sp - 56) R.2 -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨r, s⟩ := R
  dsimp only at hR ⊢
  subst hR
  iintro #Hc HW Hf
  generalize hG : f .GPR = G0 at *
  simp only [xginsRets, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hrip
  rcases hrip with hrip | hrip | hrip | hrip | hrip | hrip | hrip | hrip | hrip | hrip | hrip | hrip |
    hrip | hrip | hrip | hrip | hrip | hrip | hrip
  all_goals
    xstep Hc
    first
    | (iapply (xgins_epi (r := 0) hn hcfg hrip (by xreg; exact h4) hsp hs8 (by xreg; rfl) (by xreg; exact h15) hpm)
         $$ Hc HW Hf)
    | (xstep Hc
       iapply (xgins_epi (r := 0) hn hcfg hrip (by xreg; exact h4) hsp hs8 (by xreg; rfl) (by xreg; exact h15) hpm)
         $$ Hc HW Hf)

/-- The call sites followed by `xgins_post` (call site, callee). -/
def xginsCalls : List (Addr × Addr) :=
  [(0x411170#64, &gen_obj_op#64), (0x411185#64, &deopt_if#64), (0x4111ed#64, &gen_binop#64),
   (0x411208#64, &gen_cond_jump#64), (0x41121c#64, &gen_unop#64), (0x41122c#64, &gen_get_length#64),
   (0x41123f#64, &gen_set_local#64), (0x41124b#64, &gen_dup2#64), (0x41125e#64, &gen_get_local#64),
   (0x41126e#64, &gen_get_elem#64), (0x41127e#64, &gen_set_elem#64), (0x411291#64, &gen_get_global#64),
   (0x4112a4#64, &gen_set_global#64), (0x4112b8#64, &jump_to_pc_if#64), (0x4112c4#64, &gen_return#64),
   (0x4112d7#64, &gen_new_array#64), (0x4112ea#64, &gen_call#64), (0x411306#64, &gen_const#64),
   (0x411312#64, &gen_dup#64)]

set_option maxHeartbeats 16000000 in
/-- A call to a generator followed by `xgins_post`. -/
theorem xgins_call {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra c X : Addr} {dq : DFrac} {pm : Perm} {m : Jit.JM α}
    {r : α → Regs → Prop} {R : Nat × Jit.JS}
    (hc : (c, X) ∈ xginsCalls) (hn : 8 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = c) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (ht : R = (0, (Jit.jexec m e.i s).2))
    (hS : ∀ f1 : Regs, Cfg f1 → f1 .RIP = X → (f1 .GPR)[4]! = sp - 64 →
      (∀ i, i ≠ 4 → (f1 .GPR)[i]! = (f .GPR)[i]!) → ⊢ XGSpec e Φ E (n - 8) f1 s m r) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst ht
  iintro #Hc #HP HW Hf
  rw [show n - 7 = n - 8 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) w0]
  have he : sp - 56 - 8 = sp - 64 := by bv_omega
  generalize hG : f .GPR = G0 at *
  simp only [xginsCalls, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = f .RIP + 5 := ⟨_, rfl⟩
    rw [hrip] at hra1
    xstep Hc with P0 writes (bytesOf 8 ra1)
    all_goals try (rw [h4])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f .GPR)[4]! = sp - 56 - 8 := by xreg; rw [h4]
    have HS := hS f hcfg hrip (by rw [h4d, he]) (fun i hi => by rw [hgpr]; exact vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi))
    ihave HS := HS
    iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
    iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
    rw [show n - 8 + 1 = n - 7 by omega]
    iapply (xgins_post (n := n) (R := (0, (Jit.jexec m e.i s).2)) (by omega) hcfg2 (by rw [hrip2, hra1]; simp [xginsRets])
      (by rw [h42]; bv_omega) hsp hs8 (by rw [hk2 15 (by decide), hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact h15) hpm rfl)
      $$ Hc HW Hf

/-! ## The cases of the jump table -/

theorem xgins_zx16 (x : Nat) (h : x < 2 ^ 16) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 16 x))) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem xgins_w32 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp

/-- The calls with a `u16` operand in `esi` and the depth in `edx`: `GET_LOCAL`, `SET_LOCAL`,
`GET_GLOBAL`, `SET_GLOBAL`, `NEW_ARRAY` (jump-table target, call site, callee). -/
def xginsU16 : List (Addr × Addr × Addr) :=
  [(0x411257#64, 0x41125e#64, &gen_get_local#64), (0x411238#64, 0x41123f#64, &gen_set_local#64),
   (0x41128a#64, 0x411291#64, &gen_get_global#64), (0x41129d#64, 0x4112a4#64, &gen_set_global#64),
   (0x4112d0#64, 0x4112d7#64, &gen_new_array#64)]

set_option maxHeartbeats 16000000 in
theorem xgins_u16 {α} {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra T c X : Addr} {dq : DFrac} {pm : Perm} {m : Jit.JM α}
    {r : α → Regs → Prop} {R : Nat × Jit.JS} {pc : Nat} {d : Int}
    (hT : (T, c, X) ∈ xginsU16) (hn : 8 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = T) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (h1 : (f .GPR)[1]! = e.fi.codeP + BitVec.ofNat 64 (pc + 1)) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d)
    (h7 : (f .GPR)[7]! = e.j) (hpc : pc + 2 < e.fi.fc.len)
    (ht : R = (0, (Jit.jexec m e.i s).2))
    (hS : ∀ f1 : Regs, Cfg f1 → f1 .RIP = X → (f1 .GPR)[4]! = sp - 64 → (f1 .GPR)[7]! = e.j →
      (f1 .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (e.fi.fc.u16 (pc + 1)) →
      (f1 .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d → ⊢ XGSpec e Φ E (n - 8) f1 s m r) :
    ⊢ codeAt 0x411100#64 xginsCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      xginsFr E Φ sp ra dq pm Gr (fun f' => iprop(⌜eaxRes R.1 f'⌝ ∗ xgW e n sp R.2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hf
  ihave #Hfn := gP_fn $$ HP
  ihave #Hu := xgins_code_u16 (i := pc + 1) (by omega) $$ Hfn
  have hu : e.fi.fc.u16 (pc + 1) < 2 ^ 16 := by
    unfold FnCode.u16 FnCode.byte
    have := (e.fi.fc.code.getD (pc + 1) 0).isLt; have := (e.fi.fc.code.getD (pc + 1 + 1) 0).isLt; omega
  generalize hG : f .GPR = G0 at *
  simp only [xginsU16, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at hT
  have hcX : (c, X) ∈ xginsCalls := by
    rcases hT with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp [xginsCalls]
  rcases hT with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    xstep Hc with Hu (v := BitVec.ofNat 16 (e.fi.fc.u16 (pc + 1)))
    all_goals try (rw [h1])
    all_goals try pside
    have e6 : gpr32 f 6 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h6
    xstep Hc
    rw [e6] at hgpr
    have e0 : gpr32 f 0 = BitVec.ofNat 32 (e.fi.fc.u16 (pc + 1)) := by unfold gpr32; xreg; exact xgins_zx16 _ hu
    xstep Hc
    rw [e0] at hgpr
    iapply (xgins_call hcX hn hcfg hrip (by xreg; exact h4) hsp hs8
      (by xreg; exact h15) hpm ht ?_) $$ Hc HP HW Hf
    intro f1 hc1 hr1 h41 hk1
    refine hS f1 hc1 hr1 h41 (by rw [hk1 7 (by decide)]; xreg; exact h7) ?_ ?_
    · rw [hk1 6 (by decide)]; xreg; exact xgins_w32 _
    · rw [hk1 2 (by decide)]; xreg; exact xgins_w32 _

end SafeJIT.X86.Sep
