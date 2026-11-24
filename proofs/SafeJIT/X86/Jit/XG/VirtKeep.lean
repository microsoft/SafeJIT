import SafeJIT.X86.Jit.XG.VirtKeepBV
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.Intf.XGenTop
import SafeJIT.X86.BridgeJmpIndRex
import SafeJIT.X86.Sep.LeafPtsN

/-! `virt_keep` (`0x40bd40`, `src/x86_64/jit.c`): proof of `virt_keep_spec` (group VSBOX). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def vsbVkCode : List Byte :=
  [0x89, 0xd0, 0x41, 0x89, 0xca, 0x48, 0x8b, 0x17, 0x48, 0x63, 0xce, 0x83, 0xf8, 0x29, 0x77, 0x1f,
   0x49, 0xb8, 0x00, 0xff, 0xff, 0xff, 0x8d, 0x03, 0x00, 0x00, 0x49, 0x0f, 0xa3, 0xc0, 0x73, 0x0f,
   0x4c, 0x8b, 0x42, 0x50, 0x41, 0x80, 0x3c, 0x08, 0x00, 0x0f, 0x84, 0xa9, 0x00, 0x00, 0x00, 0x4c,
   0x8b, 0x42, 0x50, 0x4c, 0x8b, 0x4a, 0x20, 0x45, 0x0f, 0xb6, 0x04, 0x08, 0x4d, 0x8d, 0x1c, 0x09,
   0x45, 0x85, 0xc0, 0x0f, 0x84, 0xd7, 0x00, 0x00, 0x00, 0x41, 0x0f, 0xb6, 0x0b, 0x80, 0xf9, 0x23,
   0x76, 0x2e, 0x83, 0xe9, 0x27, 0x80, 0xf9, 0x02, 0x0f, 0x87, 0x82, 0x01, 0x00, 0x00, 0x31, 0xd2,
   0x41, 0x83, 0xf8, 0x08, 0x0f, 0x94, 0xc2, 0xc1, 0xe2, 0x02, 0x83, 0xf8, 0x29, 0x77, 0x69, 0xff,
   0x24, 0xc5, 0xa0, 0x97, 0x41, 0x00, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x80, 0xf9, 0x21, 0x77, 0x5b, 0x80, 0xf9, 0x1c, 0x74, 0x56, 0x41, 0x83, 0xf8, 0x01, 0x0f, 0x84,
   0x5c, 0x01, 0x00, 0x00, 0x41, 0x83, 0xe8, 0x01, 0x41, 0x83, 0xf8, 0x02, 0x0f, 0x87, 0x44, 0x01,
   0x00, 0x00, 0x80, 0xf9, 0x20, 0x0f, 0x87, 0x3b, 0x01, 0x00, 0x00, 0x49, 0xb8, 0x00, 0x0f, 0xf8,
   0xcf, 0x01, 0x00, 0x00, 0x00, 0x49, 0x0f, 0xa3, 0xc8, 0x0f, 0x83, 0x27, 0x01, 0x00, 0x00, 0xb9,
   0x02, 0x00, 0x00, 0x00, 0x83, 0xf8, 0x2c, 0x77, 0x7b, 0x41, 0x89, 0xc0, 0x42, 0xff, 0x24, 0xc5,
   0xf0, 0x98, 0x41, 0x00, 0x0f, 0x1f, 0x40, 0x00, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x89, 0xc8, 0xc3,
   0x41, 0x83, 0xf8, 0x04, 0x0f, 0x84, 0xde, 0x01, 0x00, 0x00, 0x41, 0x83, 0xf8, 0x01, 0x41, 0x0f,
   0x94, 0xc0, 0x83, 0xf8, 0x23, 0x7f, 0x69, 0x45, 0x0f, 0xb6, 0xc0, 0x45, 0x89, 0xc3, 0x83, 0xf8,
   0x21, 0x0f, 0x8f, 0xa1, 0x00, 0x00, 0x00, 0x83, 0xf8, 0x07, 0x0f, 0x8f, 0x10, 0x01, 0x00, 0x00,
   0x44, 0x89, 0xd1, 0x85, 0xc0, 0x79, 0xc6, 0xeb, 0x5c, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0xb9, 0xff, 0xff, 0xff, 0xff, 0x83, 0xf8, 0x23, 0x7f, 0xb3, 0x83, 0xf8, 0x21, 0x0f, 0x8f, 0x8d,
   0x00, 0x00, 0x00, 0x83, 0xf8, 0x07, 0x0f, 0x8f, 0x7c, 0x01, 0x00, 0x00, 0x85, 0xc0, 0x41, 0x0f,
   0x49, 0xca, 0xeb, 0x99, 0x44, 0x8d, 0x41, 0xff, 0x8d, 0x48, 0xf8, 0x83, 0xf9, 0x12, 0x0f, 0x86,
   0xea, 0x00, 0x00, 0x00, 0x44, 0x89, 0xd1, 0x89, 0xc8, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x83, 0xe8, 0x24, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x83, 0xf8, 0x08, 0x0f, 0x86, 0x6c, 0xff, 0xff,
   0xff, 0x45, 0x0f, 0xb6, 0xc0, 0x41, 0x83, 0xe8, 0x01, 0x41, 0x83, 0xf8, 0x03, 0xb9, 0xff, 0xff,
   0xff, 0xff, 0x41, 0x0f, 0x42, 0xca, 0xe9, 0x52, 0xff, 0xff, 0xff, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x83, 0xfa, 0x04, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x41, 0x0f, 0x44, 0xca, 0x89, 0xc8, 0xc3, 0x83,
   0xe1, 0xfd, 0x41, 0x89, 0xcb, 0x0f, 0x1f, 0x00, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0x83, 0xfb,
   0x01, 0x0f, 0x84, 0x26, 0xff, 0xff, 0xff, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x8b, 0x87, 0x40, 0x01, 0x00, 0x00, 0x49, 0x63, 0xca, 0x80, 0x7c, 0x08, 0xff, 0x03, 0x0f,
   0x94, 0xc1, 0x0f, 0xb6, 0xc9, 0x8d, 0x4c, 0x09, 0xff, 0xe9, 0xff, 0xfe, 0xff, 0xff, 0x66, 0x90,
   0x41, 0x83, 0xf8, 0x01, 0x74, 0x0a, 0x31, 0xd2, 0xe9, 0x7d, 0xfe, 0xff, 0xff, 0x0f, 0x1f, 0x00,
   0x83, 0xf8, 0x23, 0x0f, 0x8f, 0xa7, 0x00, 0x00, 0x00, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x83, 0xf8,
   0x21, 0x0f, 0x8f, 0xd6, 0xfe, 0xff, 0xff, 0x83, 0xf8, 0x07, 0x0f, 0x8e, 0x44, 0xff, 0xff, 0xff,
   0x41, 0xbb, 0x01, 0x00, 0x00, 0x00, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xb9, 0xff, 0xff, 0xff, 0xff, 0x83, 0xf8, 0x21, 0x0f, 0x84, 0xaf, 0xfe, 0xff, 0xff, 0x8d, 0x48,
   0xf8, 0x45, 0x8d, 0x43, 0xff, 0x83, 0xf9, 0x12, 0x0f, 0x87, 0x3b, 0xff, 0xff, 0xff, 0x41, 0x83,
   0xf8, 0x01, 0x0f, 0x87, 0x90, 0xfe, 0xff, 0xff, 0x48, 0x63, 0xc8, 0x8b, 0x0c, 0x8d, 0xa0, 0x90,
   0x41, 0x00, 0x8d, 0x74, 0x0e, 0x01, 0x44, 0x89, 0xd1, 0x39, 0x72, 0x28, 0x0f, 0x8e, 0x7b, 0xfe,
   0xff, 0xff, 0x83, 0xe8, 0x13, 0x83, 0xf8, 0x07, 0x0f, 0x87, 0x6f, 0xfe, 0xff, 0xff, 0x48, 0x63,
   0xf6, 0x41, 0x0f, 0xb6, 0x04, 0x31, 0x83, 0xe8, 0x22, 0x83, 0xf8, 0x01, 0x0f, 0x87, 0x5b, 0xfe,
   0xff, 0xff, 0x48, 0x8b, 0x42, 0x48, 0x80, 0x3c, 0x30, 0x00, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x0f,
   0x44, 0xc8, 0xe9, 0x46, 0xfe, 0xff, 0xff, 0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x83, 0xe8, 0x24, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x83, 0xf8, 0x09, 0x41, 0x0f, 0x43, 0xca, 0xe9,
   0x29, 0xfe, 0xff, 0xff, 0x0f, 0x1f, 0x40, 0x00, 0x41, 0xbb, 0x05, 0x00, 0x00, 0x00, 0xe9, 0x5d,
   0xff, 0xff, 0xff, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0xb9, 0x03, 0x00, 0x00, 0x00, 0xe9, 0xf2, 0xfd,
   0xff, 0xff]

/-- The jump table at `0x4197a0` (`op ≤ 0x29`). -/
def vsbVkT1 : List Nat :=
  [0x40be94, 0x40be94, 0x40be94, 0x40be94, 0x40be94, 0x40be94, 0x40be94, 0x40be94,
   0x40be18, 0x40be18, 0x40be18, 0x40be18, 0x40be18, 0x40be18, 0x40be18, 0x40be18,
   0x40be18, 0x40be18, 0x40be18, 0x40be18, 0x40be18, 0x40be18, 0x40be18, 0x40be18,
   0x40be18, 0x40be18, 0x40be18, 0x40be18, 0x40be18, 0x40be18, 0x40be18, 0x40be18,
   0x40be18, 0x40be18, 0x40bf00, 0x40bf00, 0x40be18, 0x40be18, 0x40be18, 0x40bed0,
   0x40bed0, 0x40bed0]

/-- The jump table at `0x4198f0` (`op ≤ 0x2c`). -/
def vsbVkT2 : List Nat :=
  [0x40be94, 0x40be94, 0x40be94, 0x40be94, 0x40be94, 0x40be94, 0x40be94, 0x40be94,
   0x40be84, 0x40be84, 0x40be84, 0x40be84, 0x40be84, 0x40be84, 0x40be84, 0x40be84,
   0x40be84, 0x40be84, 0x40be84, 0x40be84, 0x40be84, 0x40be84, 0x40be84, 0x40be84,
   0x40be84, 0x40be84, 0x40be84, 0x40be84, 0x40be84, 0x40be84, 0x40be84, 0x40be84,
   0x40be84, 0x40be18, 0x40bedf, 0x40bedf, 0x40be18, 0x40be18, 0x40be18, 0x40be18,
   0x40be18, 0x40be18, 0x40be18, 0x40be18, 0x40be18]

theorem vsb_vk_t1_has : ∀ op, op < 42 →
    RoHas (BitVec.ofNat 64 (0x4197a0 + 8 * op)) (qword (BitVec.ofNat 64 (vsbVkT1.getD op 0))) := by
  decide +kernel

theorem vsb_vk_t2_has : ∀ op, op < 45 →
    RoHas (BitVec.ofNat 64 (0x4198f0 + 8 * op)) (qword (BitVec.ofNat 64 (vsbVkT2.getD op 0))) := by
  decide +kernel

/-- `op_operand_bytes` at `0x4190a0`. -/
theorem vsb_vk_ob_has : ∀ op, op < 45 →
    RoHas (BitVec.ofNat 64 (0x4190a0 + 4 * op)) (bytesOf 4 (BitVec.ofNat 32 (opArgBytes op))) := by
  decide +kernel

theorem vsb_vk_t1_val : ∀ c : BitVec 8, c ≤ 41#8 →
    BitVec.ofNat 64 (vsbVkT1.getD c.toNat 0) =
      if c ≤ 7#8 then 0x40be94#64 else if c = 34#8 ∨ c = 35#8 then 0x40bf00#64
      else if 39#8 ≤ c then 0x40bed0#64 else 0x40be18#64 := by decide +kernel

theorem vsb_vk_t2_val : ∀ c : BitVec 8, c ≤ 44#8 →
    BitVec.ofNat 64 (vsbVkT2.getD c.toNat 0) =
      if c ≤ 7#8 then 0x40be94#64 else if c ≤ 32#8 then 0x40be84#64
      else if c = 34#8 ∨ c = 35#8 then 0x40bedf#64 else 0x40be18#64 := by decide +kernel

variable [G : EngineGS]

theorem vsb_vk_code : textCode ⊢ codeAt 0x40bd40#64 vsbVkCode := textCode_code (by decide +kernel)

theorem vsb_vk_t1 {pm : Perm} {op : Nat} (h : op < 42) :
    rtCtx pm ⊢ bytesQ (BitVec.ofNat 64 (0x4197a0 + 8 * op)) .discard pm
      (qword (BitVec.ofNat 64 (vsbVkT1.getD op 0))) :=
  rtCtx_ro.trans (roImg_bytes (vsb_vk_t1_has op h))

theorem vsb_vk_t2 {pm : Perm} {op : Nat} (h : op < 45) :
    rtCtx pm ⊢ bytesQ (BitVec.ofNat 64 (0x4198f0 + 8 * op)) .discard pm
      (qword (BitVec.ofNat 64 (vsbVkT2.getD op 0))) :=
  rtCtx_ro.trans (roImg_bytes (vsb_vk_t2_has op h))

theorem vsb_vk_ob {pm : Perm} {op : Nat} (h : op < 45) :
    rtCtx pm ⊢ bytesQ (BitVec.ofNat 64 (0x4190a0 + 4 * op)) .discard pm
      (bytesOf 4 (BitVec.ofNat 32 (opArgBytes op))) :=
  rtCtx_ro.trans (roImg_bytes (vsb_vk_ob_has op h))

/-! ## The function's read-only fields -/

theorem vsb_vk_b1 (b : Byte) : bytesOf 1 b = [b] := by
  simp only [bytesOf, List.cons.injEq, and_true]; apply BitVec.eq_of_toNat_eq; simp

theorem vsb_vk_fnro {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ⌜fi.fc.CodeWF ∧ fi.tgts.length = fi.fc.len⌝ := by
  unfold fnRo; iintro ⟨%h, -⟩; ipureintro
  exact ⟨h.1, h.2.2.2.1⟩

theorem vsb_vk_fn_codeP {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ptsN (p + 32#64) .discard rwPerm 8 fi.codeP := by
  unfold fnRo; iintro ⟨-, -, -, -, H, -⟩; iexact H

theorem vsb_vk_fn_len {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.len) := by
  unfold fnRo; iintro ⟨-, -, -, -, -, H, -⟩; iexact H

theorem vsb_vk_fn_tgtP {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 72#64) .discard rwPerm 8 fi.tgtP := by
  unfold fnRo; iintro ⟨-, -, -, -, -, -, -, -, -, H, -⟩; iexact H

theorem vsb_vk_fn_fbP {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 80#64) .discard rwPerm 8 fi.fbP := by
  unfold fnRo; iintro ⟨-, -, -, -, -, -, -, -, -, -, H, -⟩; iexact H

theorem vsb_vk_code_b {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.fc.len) :
    fnRo p fi ⊢ bytesQ (fi.codeP + BitVec.ofNat 64 i) .discard rwPerm (bytesOf 1 (fi.fc.code.getD i 0)) := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, Hc, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ i _ h $$ Hc
  rw [vsb_vk_b1]
  simp only [bytesQ]
  iframe Hb

theorem vsb_vk_tgt_b {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.tgts.length) :
    fnRo p fi ⊢ bytesQ (fi.tgtP + BitVec.ofNat 64 i) .discard rwPerm (bytesOf 1 (fi.tgts.getD i 0)) := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, Ht, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ i _ h $$ Ht
  rw [vsb_vk_b1]
  simp only [bytesQ]
  iframe Hb

theorem vsb_vk_wf {m : FnCode} {pc k : Nat} (hw : m.CodeWF) (hd : (k : Int) = m.depthAt pc) : m.InstWF pc k := by
  have := hw.2.2.2.2.2 pc (by rw [← hd]; omega)
  rw [← hd] at this; simpa using this

/-- The owned resources `virt_keep` reads, out of `xgW`. -/
theorem vsb_vk_open {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} {pc k : Nat}
    (hpc : pc < e.fi.fc.len) (hk : k < s.stype.length) :
    xgW e n sp s ⊢ ∃ ps : Addr, ⌜s.stype.getD k 0 < 256⌝ ∗
      bytesQ e.j (.own 1) rwPerm (bytesOf 8 e.fp) ∗
      bytesQ (e.fi.fbP + BitVec.ofNat 64 pc) (.own 1) rwPerm (bytesOf 1 (e.i.fb.getD pc 0)) ∗
      bytesQ (e.j + 320#64) (.own 1) rwPerm (bytesOf 8 ps) ∗
      bytesQ (ps + BitVec.ofNat 64 k) (.own 1) rwPerm (bytesOf 1 (BitVec.ofNat 8 (s.stype.getD k 0))) ∗
      (bytesQ e.j (.own 1) rwPerm (bytesOf 8 e.fp) -∗
       bytesQ (e.fi.fbP + BitVec.ofNat 64 pc) (.own 1) rwPerm (bytesOf 1 (e.i.fb.getD pc 0)) -∗
       bytesQ (e.j + 320#64) (.own 1) rwPerm (bytesOf 8 ps) -∗
       bytesQ (ps + BitVec.ofNat 64 k) (.own 1) rwPerm (bytesOf 1 (BitVec.ofNat 8 (s.stype.getD k 0))) -∗
       xgW e n sp s) := by
  unfold xgW xgR xjSt xjTypes
  iintro ⟨%hk0, Hs, Hos, ⟨%hfx, Hb, Hpm, Hfx, Hde, Hg, ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩, Hf⟩,
    Hfn, HL, Hfb, HV, %ht⟩
  ihave ⟨Hc, Hfbw⟩ := bytesQ_read _ pc _ (by rw [e.hfbl]; exact hpc) $$ Hfb
  have hgk : (s.stype.map (BitVec.ofNat 8))[k]'(by simp; omega) = BitVec.ofNat 8 (s.stype.getD k 0) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have h256 : s.stype.getD k 0 < 256 := by
    have := hinv.2.2.2.2.1 (s.stype[k]'hk) (List.getElem_mem hk)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using this
  have hm := xg_mset8 (p := ps) (n := s.stype.length) (L := s.stype.map (BitVec.ofNat 8)) (k := k)
    (by simp; omega)
  have hset : (s.stype.map (BitVec.ofNat 8)).set k (BitVec.ofNat 8 (s.stype.getD k 0)) =
      s.stype.map (BitVec.ofNat 8) := by
    rw [← hgk, List.set_getElem_self]
  simp only [hgk] at hm
  ihave ⟨Pk, Msw⟩ := hm $$ Ms
  ihave Hc := cell_ptsN1 $$ Hc
  iexists ps
  isplitr; · ipureintro; exact h256
  rw [ptsN_eq_bytes 8 e.j e.fp, ptsN_eq_bytes 8 (e.j + 320#64) ps,
    ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 k) _, ptsN_eq_bytes 1 (e.fi.fbP + BitVec.ofNat 64 pc) _]
  iframe Hfn Pps Pk Hc
  iintro Hfn Hc Pps Pk
  ihave Pk := (ptsN_of_bytes (n := 1)) $$ Pk
  ihave Ms := Msw $$ %(BitVec.ofNat 8 (s.stype.getD k 0)) Pk
  rw [hset]
  ihave Hc := (ptsN_of_bytes (n := 1)) $$ Hc
  ihave Hc := ptsN1_cell $$ Hc
  ihave Hfb := Hfbw $$ Hc
  ihave Pps := (ptsN_of_bytes (n := 8)) $$ Pps
  isplitr; · ipureintro; exact hk0
  iframe Hs Hos
  isplitl [Hb Hpm Hfx Hde Hg Pps Ppq Ppl Ms Mq Ml Hf]
  · isplitr; · ipureintro; exact hfx
    iframe Hb Hpm Hfx Hde Hg Hf
    iexists ps, pq, pl
    iframe Pps Ppq Ppl Ms Mq Ml
    ipureintro; exact hinv
  iframe Hfn HL Hfb HV
  ipureintro; exact ht

open Lean Elab Tactic Meta in
/-- Clears the (shadowed) hypotheses of the earlier machine states. -/
elab "vsb_vk_clean" : tactic => withMainContext do
  let pre := [`hgpr, `hzf, `hcf, `hsf, `hof, `hpf, `hzmm, `hrip, `hcfg, `f]
  let ds := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
  let mut g ← getMainGoal
  for nm in pre do
    let xs := ds.filter (·.userName == nm)
    for d in xs.dropLast.reverse do
      g ← g.tryClear d.fvarId
  replaceMainGoal [g]

set_option hygiene false in
macro "vk_fix" : tactic => `(tactic| (
  try simp (disch := decide) only [gpr32, gprAt, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hgpr
  try simp (disch := decide) only [gpr32, gprAt, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hzf
  try simp (disch := decide) only [gpr32, gprAt, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hcf
  try simp (disch := decide) only [gpr32, gprAt, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hsf
  try simp (disch := decide) only [gpr32, gprAt, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hof
  try simp (disch := decide) only [gpr32, gprAt, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hpf
  vsb_vk_clean))

set_option hygiene false in
macro "vk_rd" : tactic => `(tactic| first
  | (guard_hyp hrip : f .RIP = 0x40bd60#64
     xstep Hc with Hfbp (v := e.fi.fbP)
     all_goals try pside
     vk_fix)
  | (guard_hyp hrip : f .RIP = 0x40bd73#64
     xstep Hc with Hcp (v := e.fi.codeP)
     all_goals try pside
     vk_fix)
  | (guard_hyp hrip : f .RIP = 0x40bd64#64
     xstep Hc with Hfb (v := e.i.fb.getD pc 0)
     all_goals try pside
     vk_fix)
  | (guard_hyp hrip : f .RIP = 0x40bd77#64
     xstep Hc with Hfb (v := e.i.fb.getD pc 0)
     all_goals try pside
     vk_fix)
  | (guard_hyp hrip : f .RIP = 0x40bd89#64
     xstep Hc with Hcb (v := c)
     all_goals try pside
     vk_fix))

set_option hygiene false in
macro "vk_step" : tactic => `(tactic| first
  | vk_rd
  | (split at hrip <;> (rename_i hq; try simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hq))
  | ((fail_if_success first
        | guard_hyp hrip : f .RIP = 0x40bd60#64
        | guard_hyp hrip : f .RIP = 0x40bd64#64
        | guard_hyp hrip : f .RIP = 0x40bd6f#64
        | guard_hyp hrip : f .RIP = 0x40bd73#64
        | guard_hyp hrip : f .RIP = 0x40bd77#64
        | guard_hyp hrip : f .RIP = 0x40bd89#64
        | guard_hyp hrip : f .RIP = 0x40bdaf#64
        | guard_hyp hrip : f .RIP = 0x40be0c#64
        | guard_hyp hrip : f .RIP = 0x40bf00#64
        | guard_hyp hrip : f .RIP = 0x40bf0a#64
        | guard_hyp hrip : f .RIP = 0x40bf8b#64
        | guard_hyp hrip : f .RIP = 0x40bf99#64
        | guard_hyp hrip : f .RIP = 0x40bfb1#64
        | guard_hyp hrip : f .RIP = 0x40bfc2#64
        | guard_hyp hrip : f .RIP = 0x40bfc6#64
        | guard_hyp hrip : f .RIP = 0x40be1f#64
        | guard_hyp hrip : f .RIP = 0x40be99#64
        | guard_hyp hrip : f .RIP = 0x40bede#64
        | guard_hyp hrip : f .RIP = 0x40bf7e#64
        | guard_hyp hrip : f .RIP = 0x40bf60#64
        | guard_hyp hrip : f .RIP = 0x40bdaa#64
        | guard_hyp hrip : f .RIP = 0x40be04#64
        | guard_hyp hrip : f .RIP = 0x40be20#64
        | guard_hyp hrip : f .RIP = 0x40be60#64
        | guard_hyp hrip : f .RIP = 0x40bf30#64
        | guard_hyp hrip : f .RIP = 0x40beb9#64)
     xstep Hc
     vk_fix))

/-! ## The blocks of `virt_keep` -/

/-- The owned cells `virt_keep` reads. -/
abbrev vkOwn (e : XGEnv) (ps : Addr) (pc k : Nat) (s : Jit.JS) : IP :=
  iprop(bytesQ e.j (.own 1) rwPerm (bytesOf 8 e.fp) ∗
    bytesQ (e.fi.fbP + BitVec.ofNat 64 pc) (.own 1) rwPerm (bytesOf 1 (e.i.fb.getD pc 0)) ∗
    bytesQ (e.j + 320#64) (.own 1) rwPerm (bytesOf 8 ps) ∗
    bytesQ (ps + BitVec.ofNat 64 (k - 1)) (.own 1) rwPerm (bytesOf 1 (BitVec.ofNat 8 (s.stype.getD (k - 1) 0))))

/-- A block of `virt_keep` from `f` returns `T` in `eax`. -/
abbrev vkGoal (e : XGEnv) (Φ : Byte → IP) (E : CoPset) (sp ra : Addr) (dq : DFrac) (pm : Perm)
    (Gr : Vector (BitVec 64) 16) (ps : Addr) (pc k : Nat) (s : Jit.JS) (T : BitVec 32) (f : Regs) : IP :=
  iprop(gP e Φ -∗ vkOwn e ps pc k s -∗ bytesQ sp dq pm (qword ra) -∗
    retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜(f' .GPR)[0]!.setWidth 32 = T⌝ ∗ vkOwn e ps pc k s)) -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

theorem vsb_vk_sx {k : Nat} (hk : k < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem vsb_vk_km1 {p : Addr} {k : Nat} (hk1 : 1 ≤ k) (hk : k < 2 ^ 31) :
    p + BitVec.signExtend 64 (BitVec.ofNat 32 k) + 18446744073709551615#64 = p + BitVec.ofNat 64 (k - 1) := by
  have h : BitVec.ofNat 64 k + 18446744073709551615#64 = BitVec.ofNat 64 (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc]
    have : (BitVec.ofNat 64 1 + 18446744073709551615#64) = 0#64 := rfl
    rw [this, BitVec.add_zero]
  rw [vsb_vk_sx hk, BitVec.add_assoc, h]

def vkB9 (x K : BitVec 32) : BitVec 32 := if x.ult 3#32 then K else -1#32

def vkB00 (sb : BitVec 8) : BitVec 32 := if sb = 3#8 then 1#32 else -1#32

def vkTail (x : BitVec 32) (c nb tb : BitVec 8) (N L K : BitVec 32) : BitVec 32 :=
  if (1#32).ult x then -1#32 else if L.sle N then K
  else if (7#32).ult (c.setWidth 32 - 19#32) then K
  else if (1#32).ult (nb.setWidth 32 - 34#32) then K
  else if tb = 0#8 then 2#32 else K

/-- The block at `0x40bf60`, `r11d = y`. -/
def vkB60 (y : BitVec 32) (c nb tb : BitVec 8) (N L K : BitVec 32) : BitVec 32 :=
  if c.setWidth 32 = 33#32 then -1#32
  else if (18#32).ult (c.setWidth 32 - 8#32) then vkB9 (y - 1#32) K
  else vkTail (y - 1#32) c nb tb N L K

/-- The block at `0x40bdaa` (the first jump table), `edx = D`. -/
def vkDaa (D : BitVec 32) (c sb : BitVec 8) (K : BitVec 32) : BitVec 32 :=
  if (41#32).ult (c.setWidth 32) then -1#32 else if c ≤ 7#8 then K
  else if c = 34#8 ∨ c = 35#8 then vkB00 sb
  else if 39#8 ≤ c then (if D = 4#32 then K else -1#32) else -1#32

/-- The block at `0x40be04` (the second jump table), `ecx = X`. -/
def vkE04 (X : BitVec 32) (c sb nb tb : BitVec 8) (N L K : BitVec 32) : BitVec 32 :=
  if (44#32).ult (c.setWidth 32) ∨ (7#8 < c ∧ c ≤ 32#8) then
    (if (c.setWidth 32 - 8#32).ule 18#32 then vkTail (X - 1#32) c nb tb N L K else K)
  else if c ≤ 7#8 then K
  else if c = 34#8 ∨ c = 35#8 then (if X &&& 0xfffffffd#32 = 1#32 then 1#32 else vkB00 sb)
  else -1#32

/-- The block at `0x40be60` (feedback `0`). -/
def vkBe60 (c sb nb tb : BitVec 8) (N L K : BitVec 32) : BitVec 32 :=
  if (35#32).slt (c.setWidth 32) then -1#32
  else if (33#32).slt (c.setWidth 32) then vkB00 sb
  else if (7#32).slt (c.setWidth 32) then vkB60 5#32 c nb tb N L K
  else if (0#32).sle (c.setWidth 32) then K else -1#32

/-- The block at `0x40bf30` (feedback `1`). -/
def vkBf30 (c nb tb : BitVec 8) (N L K : BitVec 32) : BitVec 32 :=
  if (35#32).slt (c.setWidth 32) then (if (9#32).ule (c.setWidth 32 - 36#32) then K else -1#32)
  else if (33#32).slt (c.setWidth 32) then 1#32
  else if (c.setWidth 32).sle 7#32 then K
  else vkB60 1#32 c nb tb N L K

/-- The block at `0x40be20`, `r8d = b`, `eax = o`. -/
def vkBe20 (b : BitVec 32) (c sb nb tb : BitVec 8) (N L K : BitVec 32) : BitVec 32 :=
  let y : BitVec 32 := if b = 1#32 then 1#32 else 0#32
  if b = 4#32 then vkE04 3#32 c sb nb tb N L K
  else if (35#32).slt (c.setWidth 32) then
    (if (c.setWidth 32 - 36#32).ule 8#32 then -1#32 else vkB9 (y - 1#32) K)
  else if (33#32).slt (c.setWidth 32) then (if y = 1#32 then 1#32 else vkB00 sb)
  else if (7#32).slt (c.setWidth 32) then vkB60 y c nb tb N L K
  else if (0#32).sle (c.setWidth 32) then K else vkB9 (y - 1#32) K

/-- The block at `0x40bd6f`: feedback `b`, code byte `c`. -/
def vkBd6f (b c sb nb tb : BitVec 8) (N L K : BitVec 32) : BitVec 32 :=
  let b32 := b.setWidth 32
  let mask : BitVec 64 := 0x1cff80f00#64
  if b = 0#8 then vkBe60 c sb nb tb N L K
  else if c ≤ 35#8 then
    (if 33#8 < c ∨ c = 28#8 then vkBe20 b32 c sb nb tb N L K
     else if b32 = 1#32 then vkBf30 c nb tb N L K
     else if (2#32).ult (b32 - 1#32) ∨ 32#8 < c ∨ ((mask >>> (c.setWidth 64)) &&& 1#64) = 0#64 then
       vkDaa 0#32 c sb K
     else vkE04 2#32 c sb nb tb N L K)
  else if (2#8).ult (c - 39#8) then
    (if b32 = 1#32 then vkBf30 c nb tb N L K else vkDaa 0#32 c sb K)
  else vkDaa (if b32 = 8#32 then 4#32 else 0#32) c sb K

theorem vsb_vk_sxc (c : BitVec 8) : BitVec.signExtend 64 (BitVec.setWidth 32 c) = BitVec.ofNat 64 c.toNat := by
  have : BitVec.ofNat 64 c.toNat = c.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [this]; bv_decide

theorem vsb_vk_t1_addr {k : Nat} (hk : k < 64) :
    BitVec.ofNat 64 k <<< 3#2 + 4298656#64 = BitVec.ofNat 64 (0x4197a0 + 8 * k) := by
  rw [BitVec.shiftLeft_eq']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  have : 2 ^ (3 % 2 ^ 2) = 8 := rfl
  rw [this]; omega

theorem vsb_vk_t2_addr {k : Nat} (hk : k < 64) :
    BitVec.ofNat 64 k <<< 3#2 + 4298992#64 = BitVec.ofNat 64 (0x4198f0 + 8 * k) := by
  rw [BitVec.shiftLeft_eq']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  have : 2 ^ (3 % 2 ^ 2) = 8 := rfl
  rw [this]; omega

theorem vsb_vk_ob_addr {k : Nat} (hk : k < 64) :
    BitVec.ofNat 64 k <<< 2#2 + 4296864#64 = BitVec.ofNat 64 (0x4190a0 + 4 * k) := by
  rw [BitVec.shiftLeft_eq']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  have : 2 ^ (2 % 2 ^ 2) = 4 := rfl
  rw [this]; omega

theorem vsb_vk_own_ps {e : XGEnv} {ps : Addr} {pc k : Nat} {s : Jit.JS} :
    vkOwn e ps pc k s ⊢ bytesQ (e.j + 320#64) (.own 1) rwPerm (bytesOf 8 ps) ∗
      (bytesQ (e.j + 320#64) (.own 1) rwPerm (bytesOf 8 ps) -∗ vkOwn e ps pc k s) := by
  unfold vkOwn
  iintro ⟨A, B, C, D⟩
  iframe C
  iintro C
  iframe A B C D

theorem vsb_vk_own_st {e : XGEnv} {ps : Addr} {pc k : Nat} {s : Jit.JS} :
    vkOwn e ps pc k s ⊢
      bytesQ (ps + BitVec.ofNat 64 (k - 1)) (.own 1) rwPerm (bytesOf 1 (BitVec.ofNat 8 (s.stype.getD (k - 1) 0))) ∗
      (bytesQ (ps + BitVec.ofNat 64 (k - 1)) (.own 1) rwPerm
        (bytesOf 1 (BitVec.ofNat 8 (s.stype.getD (k - 1) 0))) -∗ vkOwn e ps pc k s) := by
  unfold vkOwn
  iintro ⟨A, B, C, D⟩
  iframe D
  iintro D
  iframe A B C D

theorem vsb_vk_own_fb {e : XGEnv} {ps : Addr} {pc k : Nat} {s : Jit.JS} :
    vkOwn e ps pc k s ⊢
      bytesQ (e.fi.fbP + BitVec.ofNat 64 pc) (.own 1) rwPerm (bytesOf 1 (e.i.fb.getD pc 0)) ∗
      (bytesQ (e.fi.fbP + BitVec.ofNat 64 pc) (.own 1) rwPerm (bytesOf 1 (e.i.fb.getD pc 0)) -∗
        vkOwn e ps pc k s) := by
  unfold vkOwn
  iintro ⟨A, B, C, D⟩
  iframe B
  iintro B
  iframe A B C D

set_option hygiene false in
macro "vk_ctx" : tactic => `(tactic| (
  ihave #Hc := (gP_text.trans vsb_vk_code) $$ HP
  ihave #Hfn := gP_fn $$ HP))

theorem vsb_vk_zz (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by bv_decide

theorem vsb_vk_swa (x y : BitVec 64) :
    BitVec.setWidth 32 (x + y) = BitVec.setWidth 32 x + BitVec.setWidth 32 y := by bv_decide

set_option hygiene false in
/-- Closes a block's result goal; the register atoms are generalized first, since `bv_decide` may see
two differently elaborated copies of the same `Gr0[i]!`. -/
macro "vk_bv" : tactic => `(tactic| (
  (try rw [hT])
  all_goals (try simp only [vkB9, vkB00, vkTail, vkB60, vkDaa, vkE04, vkBe60, vkBf30, vkBe20, vkBd6f,
    vsbVkBV, xgStratBV])
  all_goals (try simp only [vsb_vk_zz, vsb_vk_swa])
  all_goals (try generalize BitVec.setWidth 32 Gr0[10]! = vkK at *)
  all_goals (try generalize BitVec.setWidth 32 Gr0[8]! = vkX at *)
  all_goals (try generalize BitVec.setWidth 32 Gr0[11]! = vkY at *)
  all_goals (try generalize BitVec.setWidth 32 Gr0[1]! = vkC at *)
  all_goals (try generalize BitVec.setWidth 32 Gr0[2]! = vkD at *)
  all_goals (try generalize BitVec.setWidth 32 Gr0[0]! = vkA at *)
  all_goals bv_decide))

set_option hygiene false in
macro "vk_ret" : tactic => `(tactic| (
  xstep Hc with Hra (v := ra)
  · simp (disch := decide) only [vector_set!_getElem!_ne, h4]; exact hdat.load8 hfit
  · simp (disch := decide) only [vector_set!_getElem!_ne, h4]
    simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
    · intro i hi
      have := hcs i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact this
  iapply K $$ %f %hret [Ho] Hra
  isplitr
  · ipureintro
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    vk_bv
  · iexact Ho))

theorem vsb_vk_b9 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {Gr : Vector (BitVec 64) 16} {ps : Addr} {pc k : Nat} {s : Jit.JS} {T : BitVec 32} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40beb9#64) (h4 : (f .GPR)[4]! = sp)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true)
    (hT : T = vkB9 ((f .GPR)[8]!.setWidth 32) ((f .GPR)[10]!.setWidth 32)) :
    ⊢ vkGoal e Φ E sp ra dq pm Gr ps pc k s T f := by
  generalize hG : f .GPR = Gr0 at *
  iintro #HP Ho Hra K
  vk_ctx
  xstep Hc
  vk_fix
  repeat' vk_step
  all_goals vk_ret

theorem vsb_vk_b00 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {Gr : Vector (BitVec 64) 16} {ps : Addr} {pc k : Nat} {s : Jit.JS} {T : BitVec 32} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf00#64) (h4 : (f .GPR)[4]! = sp)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true)
    (h7 : (f .GPR)[7]! = e.j) (e10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 k)
    (hk1 : 1 ≤ k) (hkb : k ≤ 30001)
    (hT : T = vkB00 (BitVec.ofNat 8 (s.stype.getD (k - 1) 0))) :
    ⊢ vkGoal e Φ E sp ra dq pm Gr ps pc k s T f := by
  generalize hG : f .GPR = Gr0 at *
  iintro #HP Ho Hra K
  vk_ctx
  ihave ⟨Pps, Hw⟩ := vsb_vk_own_ps $$ Ho
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h7])
  all_goals try pside
  vk_fix
  ihave Ho := Hw $$ Pps
  xstep Hc
  vk_fix
  ihave ⟨Pst, Hw⟩ := vsb_vk_own_st $$ Ho
  xstep Hc with Pst (v := BitVec.ofNat 8 (s.stype.getD (k - 1) 0))
  all_goals try (rw [vsb_vk_km1 hk1 (by omega)])
  all_goals try pside
  vk_fix
  ihave Ho := Hw $$ Pst
  repeat' vk_step
  all_goals vk_ret

end SafeJIT.X86.Sep
