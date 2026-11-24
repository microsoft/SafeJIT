import SafeJIT.X86.Sep.SetElemBase

set_option linter.unusedSectionVars false
/-! `rt_set_elem`'s array helpers: opening an array with the allocator's state, and
reassembling it after an append. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- Open the heap at the array `a`, also exposing the allocator's state. -/
theorem rtWorld_arrA {a : Addr} :
    ⊢ objAt a .arr -∗ rtWorld -∗ ∃ os vs, arrRaw a vs ∗ ([∗list] v ∈ vs, valOk v) ∗ osIs os ∗
      stdStreams os ∗ errno ∗ allocInv ∗
      (arrBody a -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, HR⟩
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  ihave ⟨%vs, Hr, Hvs⟩ := (show objBody a .arr ⊢ iprop(∃ vs, arrRaw a vs ∗ [∗list] v ∈ vs, valOk v)
    from .rfl) $$ Hb
  iexists os, vs; iframe Hr Hvs Hos HS He HA
  iintro Hb Hos HS He HA
  ihave HH := Hcl $$ [Hb]
  · unfold objBody; iexact Hb
  iexists os; iframe

theorem valOks_ext (vs : List (BitVec 64)) (k : Nat) (w : BitVec 64) :
    ([∗list] v ∈ vs, valOk v) ∗ □ valOk w ⊢ [∗list] v ∈ vs ++ List.replicate k undefV ++ [w], valOk v := by
  iintro ⟨Hvs, #Hw⟩
  iapply BigSepL.bigSepL_snoc.2
  isplitl [Hvs]
  · iapply BigSepL.bigSepL_append.2
    iframe Hvs
    iapply valOks_undef k
  iexact Hw

/-- Reassemble an array after appending `undefined`s up to index `i` and storing `w` there. -/
theorem arr_ext_body {a d : Addr} {vs : List (BitVec 64)} {cap : Nat} {rest : List Byte} {i : Nat}
    {w : BitVec 64}
    (hli : vs.length ≤ i) (hic : i < cap) (hcap : cap < 2 ^ 28) (hr : (wordsBytes vs ++ rest).length = 8 * cap)
    (hdm : d.toNat % 16 = 0 ∧ 16 ≤ d.toNat ∧ d.toNat + 8 * cap < 2 ^ 64) :
    ptsN (a + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (i + 1)) ∗
      ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ anyBytes (a + 12#64) 4 ∗
      ptsN (a + 16#64) (.own 1) rwPerm 8 d ∗ ptsN (d - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * cap)) ∗
      mpad d (8 * cap) ∗ bytesAt d rwPerm (wordsBytes vs) ∗
      bytesAt (d + BitVec.ofNat 64 (8 * vs.length)) rwPerm (wordsBytes (List.replicate (i - vs.length) undefV)) ∗
      ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w ∗
      bytesAt (d + BitVec.ofNat 64 (8 * i) + 8#64) rwPerm (rest.drop (8 * (i - vs.length) + 8)) ∗
      ([∗list] v ∈ vs, valOk v) ∗ □ valOk w ⊢ arrBody a := by
  have hlen : (vs ++ List.replicate (i - vs.length) undefV ++ [w]).length = i + 1 := by simp; omega
  simp only [List.length_append, wordsBytes_length] at hr
  iintro ⟨Hal, Hacap, Hpad, Hd, Hdh, Hdp, Hb1, Hb2, Hs, Hb4, Hvs, #Hw⟩
  unfold arrBody arrRaw
  iexists vs ++ List.replicate (i - vs.length) undefV ++ [w]
  isplitl [Hal Hacap Hpad Hd Hdh Hdp Hb1 Hb2 Hs Hb4]
  · iexists cap, d, rest.drop (8 * (i - vs.length) + 8)
    rw [hlen]
    isplitr; · ipureintro; omega
    iframe Hal Hacap Hpad Hd
    unfold mblock
    isplitr
    · ipureintro; refine ⟨hdm.1, hdm.2.1, hdm.2.2, ?_⟩
      simp only [List.length_append, wordsBytes_length, List.length_drop, hlen]; omega
    iframe Hdh Hdp
    iapply arr_ext_close vs _ d (i - vs.length) w
    rw [show vs.length + (i - vs.length) = i by omega]
    iframe
  iapply (valOks_ext vs (i - vs.length) w)
  isplitl [Hvs]; · iexact Hvs
  iexact Hw

end SafeJIT.X86.Sep
