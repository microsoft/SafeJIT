import SafeJIT.X86.Jit.XG.GetPropE
import SafeJIT.X86.Jit.XG.Strat
import SafeJIT.X86.Sep.PrintfBase

/-! `gen_get_prop` (`src/x86_64/jit.c`), part F: frame and code-operand lemmas for the main
proof. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit

theorem xgrow_genIcCheck (obj ic : Nat) : XGrow 256 (genIcCheck obj ic) :=
  xgrow_of (by unfold genIcCheck; xgrow) (by omega)

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xgpMid_len (ms : List Nat) (i : Jit.JIn) (s : Jit.JS) :
    (xgpMid ms i s).buf.length ≤ s.buf.length + 256 := by
  dsimp only [xgpMid]
  rw [xpatchHere_len]
  have l1 := xg_emit_len 0 1 0x8b 1 true 6 8 i s
  generalize (Jit.jexec (Jit.emit 0 1 0x8b 1 true 6 8) i s).2 = s1 at *
  have l2 := xg_emit_len 0 1 0x85 1 false 1 0 i s1
  generalize (Jit.jexec (Jit.emit 0 1 0x85 1 false 1 0) i s1).2 = s2 at *
  have l3 := Jit.xgrow_branchFwd (some 5) i s2
  generalize Jit.jexec (Jit.branchFwd (some 5)) i s2 = B at *
  have l4 := xg_emit_len 0 0 0x8b 1 true 6 0x14 i B.2
  generalize (Jit.jexec (Jit.emit 0 0 0x8b 1 true 6 0x14) i B.2).2 = s3 at *
  have l5 := xg_emit_len 0 1 0x8b 11 true 11 0x10 i s3
  generalize (Jit.jexec (Jit.emit 0 1 0x8b 11 true 11 0x10) i s3).2 = s4 at *
  have l6 := xg_emit_len 0 1 0xc1 4 false 1 0 i s4
  generalize (Jit.jexec (Jit.emit 0 1 0xc1 4 false 1 0) i s4).2 = s5 at *
  have l7 : ({ s5 with buf := s5.buf ++ [3#8] } : Jit.JS).buf.length = s5.buf.length + 1 := by simp
  generalize ({ s5 with buf := s5.buf ++ [3#8] } : Jit.JS) = s6 at *
  have l8 := xg_emit_len 0 1 1 1 false 11 0 i s6
  generalize (Jit.jexec (Jit.emit 0 1 1 1 false 11 0) i s6).2 = s7 at *
  have l9 := xg_emit_len 0 1 0x8b 0 true 11 0 i s7
  generalize (Jit.jexec (Jit.emit 0 1 0x8b 0 true 11 0) i s7).2 = s8 at *
  have l10 := Jit.xgrow_branchFwd none i s8
  generalize Jit.jexec (Jit.branchFwd none) i s8 = D at *
  have l11 := Jit.xgrow_callHelper 9 i (Jit.jexec (Jit.patchAll (ms ++ [B.1])) i D.2).2
  have l12 := xpatchAll_len (ms ++ [B.1]) i D.2
  omega

theorem xgp_u16_bytes (b1 b2 : Byte) :
    bytesOf 2 (BitVec.ofNat 16 (b1.toNat + 256 * b2.toNat)) = [b1, b2] := by
  have h1 := b1.isLt; have h2 := b2.isLt
  simp only [bytesOf, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · apply BitVec.eq_of_toNat_eq; simp; omega

variable [G : EngineGS]

theorem xgp_code_u16 {fi : FnInfo} {pc : Nat} (h : pc + 3 ≤ fi.fc.len) :
    bytesQ fi.codeP .discard rwPerm fi.fc.code ⊢ bytesQ (fi.codeP + BitVec.ofNat 64 (pc + 1)) .discard rwPerm
      (bytesOf 2 (BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))) := by
  iintro #Hcb
  ihave ⟨#H1, -⟩ := bytesQ_read _ (pc + 1) fi.codeP (by unfold FnCode.len at h; omega) $$ Hcb
  ihave ⟨#H2, -⟩ := bytesQ_read _ (pc + 2) fi.codeP (by unfold FnCode.len at h; omega) $$ Hcb
  unfold FnCode.u16 FnCode.byte
  rw [show pc + 1 + 1 = pc + 2 from rfl, xgp_u16_bytes, bytesQ_cons, bytesQ_cons, show fi.codeP + BitVec.ofNat 64 (pc + 1) + 1 =
    fi.codeP + BitVec.ofNat 64 (pc + 2) by rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp]
  iframe H1 H2
  simp only [bytesQ]; iempintro

theorem xq6_fnRo_icsP {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 120#64) .discard rwPerm 8 fi.icsP := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Hc⟩
  iexact Hc

/-- The two local slots of `gen_get_prop`'s frame as `miss[0..2]` and `miss[3]`. -/
theorem xgp_frame_open {a : Addr} {w0 w1 : BitVec 64} :
    ptsN a (.own 1) rwPerm 8 w0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 w1 ⊢
      anyBytes a 12 ∗ ∃ x : BitVec 32, ptsN (a + BitVec.ofNat 64 (4 * 3)) (.own 1) rwPerm 4 x := by
  iintro ⟨H0, H1⟩
  ihave ⟨H1a, H1b⟩ := (ptsN8_split (dq := .own 1) (p := rwPerm) (a + 8) w1).1 $$ H1
  isplitl [H0 H1a]
  · unfold anyBytes
    iexists bytesOf 8 w0 ++ bytesOf 4 (w1.extractLsb' 0 32)
    isplitr
    · ipureintro; simp
    iapply (bytesQ_append _ _ a).2
    simp only [bytesOf_length, ← ptsN_eq_bytes]
    iframe H0
    rw [show a + BitVec.ofNat 64 8 = a + 8 from rfl]
    iexact H1a
  · iexists _
    rw [show a + BitVec.ofNat 64 (4 * 3) = a + 8 + 4 by bv_omega]
    iexact H1b

theorem xgp_miss_open {a : Addr} {x y z : BitVec 32} :
    bytesAt a rwPerm (xjI32 [x, y, z]) ⊢ ptsN (a + BitVec.ofNat 64 (4 * 0)) (.own 1) rwPerm 4 x ∗
      ptsN (a + BitVec.ofNat 64 (4 * 1)) (.own 1) rwPerm 4 y ∗ ptsN (a + BitVec.ofNat 64 (4 * 2)) (.own 1) rwPerm 4 z := by
  have hx : xjI32 [x, y, z] = bytesOf 4 x ++ (bytesOf 4 y ++ bytesOf 4 z) := by simp [xjI32]
  rw [hx]
  iintro H
  ihave ⟨H0, H⟩ := (bytesQ_append _ _ a).1 $$ H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
  simp only [ptsN_eq_bytes, bytesOf_length]
  rw [show a + BitVec.ofNat 64 (4 * 0) = a by simp, show a + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 =
    a + BitVec.ofNat 64 (4 * 2) by bv_omega]
  iframe

theorem xgp_frame_close {a : Addr} :
    xgpCells a ⊢ ∃ w0 w1 : BitVec 64, ptsN a (.own 1) rwPerm 8 w0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 w1 := by
  iintro ⟨%w0, %w1, %w2, %w3, H0, H1, H2, H3⟩
  rw [show a + BitVec.ofNat 64 (4 * 0) = a by simp, show a + BitVec.ofNat 64 (4 * 1) = a + 4 from rfl,
    show a + BitVec.ofNat 64 (4 * 2) = a + 8 from rfl, show a + BitVec.ofNat 64 (4 * 3) = a + 8 + 4 by bv_omega]
  ihave P0 := ptsN8_join (dq := .own 1) (p := rwPerm) a _ _ $$ [H0 H1]
  · iframe
  ihave P1 := ptsN8_join (dq := .own 1) (p := rwPerm) (a + 8) _ _ $$ [H2 H3]
  · iframe
  iexists _, _
  iframe

end SafeJIT.X86.Sep
