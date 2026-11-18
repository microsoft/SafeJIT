import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpBase
import SafeJITX86.Jit.PutBase

/-! # `xji_case`: calls of `emit` from `jit_compile`'s `switch`

`xjo5_emit` is `emit_os_spec` on the whole compiler state `xjSt`, with the stack arguments and
the return address as cells of a block of slots; `xjo5_lay`/`xjo5_unlay` cut such a block out of
the slots borrowed below `S`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xjo5_st_buf {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjBuf j s.buf ∗ (∀ b, xjBuf j b -∗ xjSt j pmp { s with buf := b }) := by
  unfold xjSt
  iintro ⟨%hf, Hb, Hr⟩
  iframe Hb
  iintro %b Hb
  isplitr
  · ipureintro; exact hf
  iframe

theorem xjo5_cell {a : Addr} : slots a 1 ⊢ ∃ w : BitVec 64, bytesAt a rwPerm (bytesOf 8 w) := by
  iintro Hs
  ihave ⟨⟨%w, H⟩, -⟩ := slots_succ.1 $$ Hs
  rw [ptsN_eq_bytes]
  iexists w
  iexact H

theorem xjo5_uncell {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (bytesOf 8 w) ⊢ slots a 1 := by
  iintro H
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

theorem xjo5_slots3 {a : Addr} : slots a 1 ∗ slots (a + 8#64) 1 ∗ slots (a + 16#64) 1 ⊢ slots a 3 := by
  iintro ⟨H0, H1, H2⟩
  ihave H1 := (slots_split (a := a + 8#64) (b := a + 16#64) 1 1 (by bv_omega)).2 $$ [H1 H2]
  · iframe
  iapply (slots_split (a := a) (b := a + 8#64) 1 2 (by bv_omega)).2
  iframe

/-- A block of `m` slots below `S`, cut for a call at `rsp = S - 8q` (return address at `S - 8q`,
two stack arguments above it, `28` slots for the callee below). -/
theorem xjo5_lay {S : Addr} (m q : Nat) (hq : 3 ≤ q) (hm : q + 28 ≤ m) :
    slots (S - BitVec.ofNat 64 (8 * m)) m ⊢
      slots (S - BitVec.ofNat 64 (8 * m)) (m - (q + 28)) ∗ slots (S - BitVec.ofNat 64 (8 * (q + 28))) 28 ∗
      (∃ w : BitVec 64, bytesAt (S - BitVec.ofNat 64 (8 * q)) rwPerm (bytesOf 8 w)) ∗
      (∃ w : BitVec 64, bytesAt (S - BitVec.ofNat 64 (8 * q) + 8#64) rwPerm (bytesOf 8 w)) ∗
      (∃ w : BitVec 64, bytesAt (S - BitVec.ofNat 64 (8 * q) + 16#64) rwPerm (bytesOf 8 w)) ∗
      slots (S - BitVec.ofNat 64 (8 * q) + 24#64) (q - 3) := by
  iintro Hs
  rw [show m = (m - (q + 28)) + (28 + (1 + (1 + (1 + (q - 3))))) by omega]
  ihave ⟨H0, Hs⟩ := (slots_split (b := S - BitVec.ofNat 64 (8 * (q + 28))) _ _
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).1 $$ Hs
  ihave ⟨H1, Hs⟩ := (slots_split (b := S - BitVec.ofNat 64 (8 * q)) _ _
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).1 $$ Hs
  ihave ⟨H2, Hs⟩ := (slots_split (b := S - BitVec.ofNat 64 (8 * q) + 8#64) _ _
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).1 $$ Hs
  ihave ⟨H3, Hs⟩ := (slots_split (b := S - BitVec.ofNat 64 (8 * q) + 16#64) _ _
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).1 $$ Hs
  ihave ⟨H4, Hs⟩ := (slots_split (b := S - BitVec.ofNat 64 (8 * q) + 24#64) _ _
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).1 $$ Hs
  ihave H2 := xjo5_cell $$ H2
  ihave H3 := xjo5_cell $$ H3
  ihave H4 := xjo5_cell $$ H4
  rw [show m - (q + 28) + (28 + (1 + (1 + (1 + (q - 3))))) - (q + 28) = m - (q + 28) by omega]
  iframe

theorem xjo5_unlay {S : Addr} (m q : Nat) (hq : 3 ≤ q) (hm : q + 28 ≤ m) :
    slots (S - BitVec.ofNat 64 (8 * m)) (m - (q + 28)) ∗ slots (S - BitVec.ofNat 64 (8 * (q + 28))) 31 ∗
      slots (S - BitVec.ofNat 64 (8 * q) + 24#64) (q - 3) ⊢ slots (S - BitVec.ofNat 64 (8 * m)) m := by
  iintro ⟨H0, H1, H2⟩
  ihave H1 := (slots_split (a := S - BitVec.ofNat 64 (8 * (q + 28))) (b := S - BitVec.ofNat 64 (8 * q) + 24#64) 31 (q - 3)
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).2 $$ [H1 H2]
  · iframe
  ihave H := (slots_split (a := S - BitVec.ofNat 64 (8 * m)) (b := S - BitVec.ofNat 64 (8 * (q + 28))) (m - (q + 28)) (31 + (q - 3))
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).2 $$ [H0 H1]
  · iframe
  rw [show m - (q + 28) + (31 + (q - 3)) = m by omega]
  iexact H

/-- Opening `jit_compile`'s frame: `j.fn`, the spill slot at `S + 8` and `m` slots below `S`. -/
theorem xjo5_fr_open {S : Addr} {f : Regs} {p : Addr} (m : Nat) (hm : m ≤ 257) :
    xjcFr0 S f p ⊢ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) ∗ slots (S + 8#64) 1 ∗
      slots (S - BitVec.ofNat 64 (8 * m)) m ∗
      (bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ slots (S + 8#64) 1 -∗
        slots (S - BitVec.ofNat 64 (8 * m)) m -∗ xjcFr0 S f p) := by
  have e := slots_split_top (a := S - 2056#64) (b := S - BitVec.ofNat 64 (8 * m)) (k := 257) m hm
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega)
  have e2 := slots_split (a := S + 8#64) (b := S + 16#64) 1 10 (by bv_omega)
  unfold xjcFr0 xjcFr1
  iintro ⟨Ha, Hs, Hp, Hr⟩
  ihave ⟨Hs1, Hs2⟩ := e.1 $$ Hs
  ihave ⟨Ha1, Ha2⟩ := e2.1 $$ Ha
  rw [ptsN_eq_bytes]
  iframe Hs2 Hp Ha1
  iintro Hp Ha1 Hs2
  isplitl [Ha1 Ha2]
  · iapply e2.2; iframe
  isplitl [Hs1 Hs2]
  · iapply e.2; iframe
  iframe

/-- `fn->nlocals`. -/
theorem xjo5_nlocals {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ bytesQ (p + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 fi.fc.nlocals)) := by
  unfold fnRo
  iintro ⟨-, -, H, -⟩
  rw [ptsN_eq_bytes]
  iexact H

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

/-- `emit` on the compiler state: appends `emitB …` to the code (`Jit.emit`). -/
theorem xjo5_emit {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {j pmp : Addr}
    {i : Jit.JIn} {s : Jit.JS} {ra va vd : BitVec 64} {pfx w opc reg rm : Nat} {mem : Bool} {disp : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &emit#64)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 232 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pfx)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 w) (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 reg)
    (h9 : (f .GPR)[9]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hva : va.setWidth 32 = BitVec.ofNat 32 rm) (hvd : vd.setWidth 32 = BitVec.ofInt 32 disp)
    (hpfx : pfx < 256) (hw : w < 2) (hopc : opc < 65536) (hreg : reg < 16) (hrm : rm < 16)
    (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 224#64) 28 -∗ xjOs os -∗ xjSt j pmp s -∗
      bytesAt (f .GPR)[4]! rwPerm (bytesOf 8 ra) -∗
      bytesAt ((f .GPR)[4]! + 8#64) rwPerm (bytesOf 8 va) -∗
      bytesAt ((f .GPR)[4]! + 16#64) rwPerm (bytesOf 8 vd) -∗
      (∀ f', ⌜XRet (f .GPR) (f .GPR)[4]! ra f'⌝ -∗ slots ((f .GPR)[4]! - 224#64) 31 -∗ xjOs os -∗
        xjSt j pmp (Jit.jexec (Jit.emit pfx w opc reg mem rm disp) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos Hst Hra Hva Hvd K
  ihave ⟨Hb, Hst⟩ := xjo5_st_buf $$ Hst
  rw [bytesOf_qword ra]
  ihave Hva := ptsN_of_bytes $$ Hva
  ihave Hvd := ptsN_of_bytes $$ Hvd
  iapply xp_emit_os (os := os) (pm := pm) (dqa := .own 1) (pa := rwPerm) (va := va) (vd := vd) (ra := ra)
    (dq' := .own 1) (pm' := rwPerm) (E := E) (Φ := Φ)
    hcfg hrip rfl rfl hal hsl h7 h6 h2 h1 h8 h9 hva hvd hpfx hw hopc hreg hrm hd1 hd2 hl
    $$ HR HΦ Hs Hos Hb Hra Hva Hvd
  iintro %f' %hr ⟨Hs, Hos, Hb, Hva, Hvd⟩ Hra
  ihave Hst := Hst $$ %_ Hb
  ihave Hra := xji_slot $$ Hra
  ihave Hva := slots_of_ptsN $$ Hva
  ihave Hvd := slots_of_ptsN $$ Hvd
  ihave H3 := xjo5_slots3 (a := (f .GPR)[4]!) $$ [Hra Hva Hvd]
  · iframe
  ihave Hs := (slots_split (a := (f .GPR)[4]! - 224#64) (b := (f .GPR)[4]!) 28 3 (by bv_omega)).2 $$ [Hs H3]
  · iframe
  iapply K $$ %f' %hr Hs Hos
  rw [Jit.jexec_emit]
  iexact Hst

end

end SafeJIT.X86.Sep
