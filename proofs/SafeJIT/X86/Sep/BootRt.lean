/-
Start-up: the runtime's resources, carved out of the data segment.

As on RV64 (`SafeJIT.Sep.BootData`, `SafeJIT.Sep.Boot`): `.data` becomes `opt`, the
standard streams, the `fopen` slot and `gc_limit`; the zeroed `.bss` becomes the
runtime's globals and buffers; the static stack becomes `main`'s stack and its
return-address slot (`bt_seg3_boot`).
-/
import SafeJIT.X86.Sep.BootSeg3
import SafeJIT.X86.Sep.Intf.Main
import SafeJIT.X86.Sep.Intf.Globals
import SafeJIT.X86.Sep.Intf.ToStr
import SafeJIT.Sep.Model.MainTail
import SafeJIT.Sep.Model.Malloc
import SafeJIT.Sep.Model.Fmt
import SafeJIT.Sep.Model.BinopF

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The first part of a `FILE`: `fd`, `u`, `af`, padding and `pos = 0`. -/
def btFileHdr (fd u af : BitVec 32) : List Byte :=
  bytesOf 4 fd ++ (bytesOf 4 u ++ (bytesOf 4 af ++ (bytesOf 4 0 ++ bytesOf 8 0)))

theorem bt_file_boot {fp : Addr} {fd u af : BitVec 32} (h : fp.toNat % 8 = 0 ∧ fp.toNat + 4120 < 2 ^ 64) :
    bytesAt fp rwPerm (btFileHdr fd u af) ∗ bytesAt (fp + 24) rwPerm (List.replicate 4096 0) ⊢
      fileAt fp fd u af 0 := by
  unfold btFileHdr
  iintro ⟨H, Hb⟩
  ihave ⟨H1, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H2, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H3, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H4, H5⟩ := (bytesQ_append _ _ _).1 $$ H
  simp only [bytesOf_length, add_ofNat_add]
  isplitl []; · ipureintro; exact ⟨h.1, h.2, by omega⟩
  isplitl [H1]; · rw [ptsN_eq_bytes]; iexact H1
  isplitl [H2]; · rw [ptsN_eq_bytes, show fp + 4 = fp + BitVec.ofNat 64 4 from rfl]; iexact H2
  isplitl [H3]; · rw [ptsN_eq_bytes, show fp + 8 = fp + BitVec.ofNat 64 (4 + 4) from rfl]; iexact H3
  isplitl [H4]
  · iexists 0; rw [ptsN_eq_bytes, show fp + 12 = fp + BitVec.ofNat 64 (4 + (4 + 4)) from rfl]; iexact H4
  isplitl [H5]
  · rw [ptsN_eq_bytes, show fp + 16 = fp + BitVec.ofNat 64 (4 + (4 + (4 + 4))) from rfl]; iexact H5
  iapply zeros_any $$ Hb

theorem bt_opt_split :
    bytesAt &opt#64 rwPerm (optOb 1 200 8 0 0 0) ⊢ optSt ∗ optRest := by
  unfold optOb optSt optRest
  iintro H
  ihave ⟨H1, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H2, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H3, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H4, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H5, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H6, H⟩ := (bytesQ_append _ _ _).1 $$ H
  ihave ⟨H7, H8⟩ := (bytesQ_append _ _ _).1 $$ H
  simp only [bytesOf_length, List.length_cons, List.length_nil, add_ofNat_add, Nat.reduceAdd,
    BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  isplitl [H1 H3 H4 H5 H6 H7]
  · iexists 1, 200, 8, 0, 0, 0
    simp only [ptsN_eq_bytes]
    isplitl [H1]; · iexact H1
    isplitl [H3]; · iexact H3
    isplitl [H4]; · iexact H4
    isplitl [H5]; · iexact H5
    isplitl [H6]; · iexact H6
    iexact H7
  · isplitl [H2]; · iexact H2
    iexact H8

theorem bt_wordsBytes_zero : ∀ k, wordsBytes (List.replicate k 0) = List.replicate (8 * k) 0
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, wordsBytes, List.flatMap_cons, ← wordsBytes, bt_wordsBytes_zero k, bytesOf_zero,
      List.replicate_append_replicate]; congr 1; omega

theorem bt_bnAt_zero {a : Addr} (h : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) :
    bytesAt a rwPerm (List.replicate 512 0) ∗ bytesAt (a + 512) rwPerm (List.replicate 4 0) ⊢ bnAt a := by
  iintro ⟨H1, H2⟩
  isplitl []; · ipureintro; exact h
  isplitl [H1]; · iexists List.replicate 512 0; isplitl []; · ipureintro; exact List.length_replicate
                  iexact H1
  iexists 0; isplitl []; · ipureintro; decide
  iapply zeros_ptsN 4 $$ H2

/-- The collector's zeroed globals in `.bss`. -/
def btGcBss : IP := iprop(word8 gcCapA ∗ word8 gcNA ∗ word8 gcStkA ∗ word8 gcCountA ∗
  ptsN gcFnsA (.own 1) rwPerm 8 0 ∗ ptsN gcObjsA (.own 1) rwPerm 8 0)

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem bt_valOks_zero : ∀ k : Nat, ⊢ [∗list] v ∈ List.replicate k (0 : BitVec 64), valOk v
  | 0 => by iintro; simp only [List.replicate, BigSepL.bigSepL_nil]; iempintro
  | k + 1 => by
    iintro
    simp only [List.replicate]
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · iapply isNum_valOk; unfold IsNum; decide
    iapply bt_valOks_zero k

/-- The collector's state at start-up: no objects, no functions. -/
theorem bt_gcSt_boot : btGcBss ∗ word8 gcLimitA ⊢ gcSt (∅ : MemF Kind) [] [] := by
  unfold btGcBss gcSt
  iintro ⟨⟨Hk, Hn, Hs, Hc, Hf, Ho⟩, Hl⟩
  isplitl []
  · ipureintro
    refine ⟨List.nodup_nil, fun p => ?_, fun p fi h => ?_, fun p h => ?_, fun p h => ?_⟩
    · simp [get?_empty]
    · simp [get?_empty] at h
    · cases h
    · cases h
  iframe Hk Hn Hs Hc Hl
  isplitl [Ho]; · rw [show gcHead [] = 0 from rfl]; iexact Ho
  iexists 0; iframe Hf; unfold fnReg; ipureintro; rfl

end heap

end SafeJIT.X86.Sep
