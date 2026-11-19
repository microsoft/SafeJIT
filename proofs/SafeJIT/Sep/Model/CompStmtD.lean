import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompStmtC
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompStmtD`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em
omit LY J in
omit G HG in
theorem cs_decw {k : Nat} (h : k + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (k + 1) + 18446744073709551615#64)) =
      BitVec.ofNat 64 k := by
  have e1 : ∀ v : BitVec 64, 1#64 ≤ v → v < 0x80000000#64 → BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (v + 18446744073709551615#64)) = v - 1#64 := by
    intro v; bv_decide
  rw [e1 _ (by apply BitVec.le_def.2; simp; omega) (by apply BitVec.lt_def.2; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
omit LY J in
omit HG in
theorem lcAt_eq {s : Addr} {ls : List Loc} {nl : Nat} : lcAt s ls nl ⊣⊢
    ⌜LocOk ls nl⌝ ∗ locArr s 0 ls ∗ slots (lcE s ls.length) (3 * (1024 - ls.length)) ∗
    ptsN (s + 24656#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ls.length) ∗
    ptsN (s + 24660#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 nl) ∗
    (∃ sd : BitVec 32, ptsN (s + 24664#64) (.own 1) rwPerm 4 sd) ∗
    □ ([∗list] l ∈ ls, cstrQ l.p .discard rwPerm l.name) := .rfl
omit LY J in
omit HG in
/-- A dropped `Local` entry is three free slots again. -/
theorem entAt_slots (a : Addr) (l : Loc) : entAt a l ⊢ slots a 3 := by
  unfold entAt
  iintro ⟨E0, E1, E2, E3, ⟨%w, E4⟩⟩
  simp only [slots]
  isplitl [E0]; · iexists _; iexact E0
  isplitl [E1 E2]
  · iexists _
    ihave E1 := ptsN_mv (show a + 8#64 = a + 8 by rfl) $$ E1
    ihave E2 := ptsN_mv (show a + 12#64 = a + 8 + 4 by bv_omega) $$ E2
    iapply ptsN_join8 (v := ((BitVec.ofNat 32 l.slot ++ BitVec.ofNat 32 l.name.length).cast (by decide)))
    isplitl [E1]
    · iapply ptsN_cong rfl ?_ $$ E1; bv_decide
    · iapply ptsN_cong rfl ?_ $$ E2; bv_decide
  isplitl [E3 E4]
  · iexists _
    ihave E3 := ptsN_mv (show a + 16#64 = a + 8 + 8 by bv_omega) $$ E3
    ihave E4 := ptsN_mv (show a + 20#64 = a + 8 + 8 + 4 by bv_omega) $$ E4
    iapply ptsN_join8 (v := ((w ++ l.dep).cast (by decide)))
    isplitl [E3]
    · iapply ptsN_cong rfl ?_ $$ E3; bv_decide
    · iapply ptsN_cong rfl ?_ $$ E4; bv_decide
  iempintro
omit J in
/-- The current token's kind, text pointer and length words. -/
theorem pSt_tk {c src : Addr} {bs : List Byte} {s : Addr} {e : Em} {ls : List Loc} :
    pSt c src bs s e ls ⊢ ∃ (k l : BitVec 32) (off : Nat), ⌜off ≤ bs.length⌝ ∗
      ptsN (c + 32#64) (.own 1) rwPerm 4 k ∗
      ptsN (c + 32#64 + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 off) ∗
      ptsN (c + 32#64 + 16#64) (.own 1) rwPerm 4 l ∗
      (ptsN (c + 32#64) (.own 1) rwPerm 4 k -∗
        ptsN (c + 32#64 + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 off) -∗
        ptsN (c + 32#64 + 16#64) (.own 1) rwPerm 4 l -∗ pSt c src bs s e ls) := by
  iintro HP
  ihave ⟨HT, HR⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, HX⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  iexists _, _, t1.off
  isplitr; · ipureintro; omega
  isplitl [K0a]; · iexact K0a
  isplitl [K1]; · iexact K1
  isplitl [K2a]; · iexact K2a
  iintro A B C
  iapply pSt_eq.2; isplitr [HR]
  · iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL HX
    iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
    ihave K0 := ptsN_join8 _ _ $$ [A K0b]; · iframe
    ihave K2 := ptsN_join8 _ _ $$ [C K2b]; · iframe
    iframe
  · iexact HR

end SafeJIT.Sep
