import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Bignum
import SafeJIT.Sep.Model.Fmt
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.FmtE`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit LY J in
/-- A bound on the length of `fmt_e`'s output. -/
def eMax (width : BitVec 64) (prec : BitVec 32) : Nat := max width.toNat (14 + prec.toInt.toNat)
omit LY J in
omit G in
/-- The buffer facts after `put(b)` stored `b` (room left). -/
theorem sinkBuf_put_st {acc ws : List Byte} {r cap : Nat} (b : Byte) (hr : 1 ≤ r)
    (hlr : acc.length + r + 1 < 2 ^ 64) (hws : ws.length = min (acc.length + r) (cap - 1))
    (hpre : ∀ j, j < acc.length → j < cap - 1 → ws.getD j 0 = acc.getD j 0) (hc : acc.length + 1 < cap) :
    acc.length < ws.length ∧ (acc ++ [b]).length + (r - 1) + 1 < 2 ^ 64 ∧
      (ws.set acc.length b).length = min ((acc ++ [b]).length + (r - 1)) (cap - 1) ∧
      ∀ j, j < (acc ++ [b]).length → j < cap - 1 → (ws.set acc.length b).getD j 0 = (acc ++ [b]).getD j 0 := by
  have hk : acc.length < ws.length := by rw [hws]; omega
  refine ⟨hk, by simp; omega, by simp [hws]; omega, ?_⟩
  have := getD_set_ext (b := b) (Q := fun j => j < cap - 1) (L := acc ++ [b]) hk
    (fun j h1 h2 => by rw [hpre j h1 h2, getD_append_l h1]) (by rw [getD_append_r (by omega)]; simp)
  simpa using this
omit LY J in
omit G in
/-- The buffer facts after `put(b)` skipped the store (buffer full). -/
theorem sinkBuf_put_skip {acc ws : List Byte} {r cap : Nat} (b : Byte) (hr : 1 ≤ r)
    (hlr : acc.length + r + 1 < 2 ^ 64) (hws : ws.length = min (acc.length + r) (cap - 1))
    (hpre : ∀ j, j < acc.length → j < cap - 1 → ws.getD j 0 = acc.getD j 0) (hc : ¬ acc.length + 1 < cap) :
    (acc ++ [b]).length + (r - 1) + 1 < 2 ^ 64 ∧ ws.length = min ((acc ++ [b]).length + (r - 1)) (cap - 1) ∧
      ∀ j, j < (acc ++ [b]).length → j < cap - 1 → ws.getD j 0 = (acc ++ [b]).getD j 0 := by
  refine ⟨by simp; omega, by simp [hws]; omega, fun j h1 h2 => ?_⟩
  rw [hpre j (by omega) h2, getD_append_l (by omega)]
omit LY J in
/-- Close a buffer-mode sink. -/
theorem sinkAt_buf {os : OS} {o : Addr} {acc : List Byte} {r : Nat} {buf cap : BitVec 64} {ws : List Byte}
    (ho : o.toNat % 8 = 0 ∧ o.toNat + 32 < 2 ^ 64) (hlr : acc.length + r + 1 < 2 ^ 64)
    (hws : ws.length = min (acc.length + r) (cap.toNat - 1))
    (hpre : ∀ j, j < acc.length → j < cap.toNat - 1 → ws.getD j 0 = acc.getD j 0) :
    ptsN o sinkQ rwPerm 8 0 ∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) ∗
      ptsN (o + 8) sinkQ rwPerm 8 buf ∗ ptsN (o + 8 + 8) sinkQ rwPerm 8 cap ∗ bytesAt buf rwPerm ws ⊢
      sinkAt os o acc r := by
  iintro ⟨Hfp, Hlen, Hbuf, Hcap, Hws⟩
  unfold sinkAt
  isplitr; · ipureintro; exact ho
  iexists 0
  isplitl [Hfp]; · iexact Hfp
  isplitl [Hlen]; · iexact Hlen
  ileft; isplitr; · ipureintro; rfl
  iexists buf, cap, ws
  isplitl [Hbuf]; · iexact Hbuf
  isplitl [Hcap]; · iexact Hcap
  isplitr; · ipureintro; exact ⟨hlr, hws, hpre⟩
  iexact Hws
omit LY J in
/-- Close a `FILE`-mode sink. -/
theorem sinkAt_file {os : OS} {o : Addr} {acc : List Byte} {r : Nat} {fp : BitVec 64} {fd u af : BitVec 32}
    {pos : Nat} (ho : o.toNat % 8 = 0 ∧ o.toNat + 32 < 2 ^ 64) (hfp : fp ≠ 0) (hout : OutFd os fd) :
    ptsN o sinkQ rwPerm 8 fp ∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) ∗
      word8 (o + 8) ∗ word8 (o + 8 + 8) ∗ fileAt fp fd u af pos ⊢ sinkAt os o acc r := by
  iintro ⟨Hfp, Hlen, Hw1, Hw2, HF⟩
  unfold sinkAt
  isplitr; · ipureintro; exact ho
  iexists fp
  isplitl [Hfp]; · iexact Hfp
  isplitl [Hlen]; · iexact Hlen
  iright; isplitr; · ipureintro; exact hfp
  isplitl [Hw1]; · iexact Hw1
  isplitl [Hw2]; · iexact Hw2
  iexists fd, u, af, pos
  isplitr; · ipureintro; exact hout
  iexact HF
section
variable {x f : Nat → BitVec 64} {left : BitVec 32} {width : BitVec 64} {prec : BitVec 32} {Φ : Byte → IP}
omit LY J in
theorem slots_four' (a : Addr) : slots a 4 ⊢ word8 a ∗ word8 (a + 8) ∗ word8 (a + 8 + 8) ∗ word8 (a + 8 + 8 + 8) :=
  slots_four a
end

omit LY J in
theorem anyBytes_open (a : Addr) (n : Nat) :
    anyBytes a n ⊢ ∃ bs : List Byte, ⌜bs.length = n⌝ ∗ bytesAt a rwPerm bs := by
  unfold anyBytes; exact .rfl
omit LY J in
theorem sinkAt_open (os : OS) (o : Addr) (acc : List Byte) (r : Nat) :
    sinkAt os o acc r ⊢ ⌜o.toNat % 8 = 0 ∧ o.toNat + 32 < 2 ^ 64⌝ ∗ ∃ fp : BitVec 64,
      ptsN o sinkQ rwPerm 8 fp ∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) ∗
      ((⌜fp = 0⌝ ∗ sinkBuf o acc r) ∨ (⌜fp ≠ 0⌝ ∗ sinkFile os o fp)) := by
  unfold sinkAt; exact .rfl
omit LY J in
theorem slot_close (a : Addr) (k : Nat) (bs : List Byte) (h : bs.length = 8) :
    bytesAt a rwPerm bs ∗ slots (a + 8) k ⊢ slots a (k + 1) := by
  iintro ⟨Hb, Hs⟩
  ihave Hb := bytes_slots 1 a bs (by simp [h]) $$ Hb
  ihave ⟨Hw, -⟩ := slots_succ.1 $$ Hb
  iapply slots_succ.2; isplitl [Hw]; · iexact Hw
  iexact Hs

end SafeJIT.Sep
