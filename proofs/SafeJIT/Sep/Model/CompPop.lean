import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompOps
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompPop`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit LY J in
/-- `emAt` with the buffer pointers and capacity fixed, without its pure part. -/
def emAtU (s : Addr) (e : Em) (pc pd pt : Addr) (cap : Nat) : IP :=
  iprop(ptsN (s + 16#64) (.own 1) rwPerm 8 pc ∗ ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.code.length) ∗
    ptsN (s + 28#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ ptsN (s + 32#64) (.own 1) rwPerm 8 pd ∗
    ptsN (s + 40#64) (.own 1) rwPerm 8 pt ∗
    gbuf pc cap e.code ∗ gbuf pd (2 * cap) (halfsBytes e.depth) ∗ gbuf pt cap e.tgt ∗
    ptsN (s + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.sp) ∗
    ptsN (s + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.maxSp) ∗
    ptsN (s + 56#64) (.own 1) rwPerm 1 (if e.pt then 1#8 else 0#8) ∗
    ptsN (s + 24680#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.lastOp) ∗
    ptsN (s + 24684#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.prevOp) ∗
    ptsN (s + 24688#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.barrier))
omit LY J in
/-- The pure part of `emAt`. -/
def emOk (e : Em) (cap : Nat) : Prop :=
  (e.sp ≤ 30000 ∧ e.maxSp ≤ 30000 ∧ -1 ≤ e.lastOp ∧ e.lastOp < 2 ^ 16 ∧ -1 ≤ e.prevOp ∧
      e.prevOp < 2 ^ 16 ∧ e.barrier < 2 ^ 16) ∧
  (e.code.length ≤ cap ∧ cap < 2 ^ 17 ∧ e.code.length ≤ 0xffff ∧ e.depth.length = e.code.length ∧
    e.tgt.length = e.code.length)
omit LY J in
omit HG in
theorem emAt_open {s : Addr} {e : Em} :
    emAt s e ⊢ ∃ pc pd pt cap, ⌜emOk e cap⌝ ∗ emAtU s e pc pd pt cap := by
  unfold emAt bufAt emAtU
  iintro ⟨%hb, ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  iexists pc, pd, pt, cap
  isplitr; · ipureintro; exact ⟨hb, hinv⟩
  iframe
omit LY J in
omit HG in
theorem emAt_close {s : Addr} {e : Em} {pc pd pt : Addr} {cap : Nat} (h : emOk e cap) :
    emAtU s e pc pd pt cap ⊢ emAt s e := by
  unfold emAt bufAt emAtU
  iintro ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  isplitr; · ipureintro; exact h.1
  isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
  · iexists pc, pd, pt, cap; isplitr; · ipureintro; exact h.2
    iframe
  iframe
omit LY J in
open Classical in
omit G HG in
theorem emitPop_p2 {e : Em} {p : Nat} (h1 : ¬ e.P1) (h2 : e.P2) (hp : e.prevOp = p) :
    e.emitPop = e.peep2 p := by
  unfold Em.emitPop; rw [if_neg h1, if_pos h2, hp]; rfl

end SafeJIT.Sep
