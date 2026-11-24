import SafeJIT.X86.Sep.Intf.Gc
import SafeJIT.X86.Sep.Intf.Free
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.Sep.Model.GcSweep
import SafeJIT.Sep.Model.GcRoots
import SafeJIT.Sep.Model.GcDrain
import SafeJIT.Sep.Model.GcEpoch
import SafeJIT.Sep.Model.SetElem
import SafeJIT.X86.Sep.HeapLemmas
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Bridges

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
/-! Helpers for the proof of `gc` (`SafeJIT.X86.Sep.Gc*`): its code, and the model-level lemmas of
the RV64 proof (`SafeJIT.Sep.GcRoots`, `GcDrain`, `GcSweep`, `GcEpoch`, `GcSpec`), copied. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The code of `gc` (`0x404f60`). -/
def gcCode : List Byte :=
  [0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x48, 0x89, 0xf5, 0x53, 0x48, 0x89, 0xfb, 0xbf, 0x00,
   0x08, 0x00, 0x00, 0x48, 0xc7, 0x05, 0x5a, 0x83, 0x02, 0x00, 0x00, 0x01, 0x00, 0x00, 0x48, 0xc7,
   0x05, 0x57, 0x83, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0xe8, 0xd2, 0x11, 0x00, 0x00, 0x48, 0x89,
   0xdf, 0x48, 0x89, 0x05, 0x50, 0x83, 0x02, 0x00, 0xe8, 0xd3, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x1d,
   0x64, 0x83, 0x02, 0x00, 0x48, 0x39, 0xeb, 0x73, 0x18, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x8b, 0x3b, 0x48, 0x83, 0xc3, 0x08, 0xe8, 0xb4, 0xfe, 0xff, 0xff, 0x48, 0x39, 0xeb, 0x72,
   0xef, 0xbb, 0x20, 0x53, 0x43, 0x00, 0xbd, 0x20, 0xd3, 0x43, 0x00, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0x8b, 0x3b, 0x48, 0x83, 0xc3, 0x08, 0xe8, 0x94, 0xfe, 0xff, 0xff, 0x48, 0x39, 0xdd, 0x75,
   0xef, 0x48, 0x8b, 0x2d, 0x08, 0x83, 0x02, 0x00, 0x48, 0x85, 0xed, 0x74, 0x3b, 0x0f, 0x1f, 0x00,
   0x48, 0x8b, 0x45, 0x00, 0x31, 0xdb, 0x8b, 0x70, 0x38, 0x85, 0xf6, 0x7e, 0x1d, 0x0f, 0x1f, 0x00,
   0x48, 0x8b, 0x40, 0x30, 0x48, 0x8b, 0x3c, 0xd8, 0x48, 0x83, 0xc3, 0x01, 0xe8, 0x5f, 0xfe, 0xff,
   0xff, 0x48, 0x8b, 0x45, 0x00, 0x39, 0x58, 0x38, 0x7f, 0xe6, 0x48, 0x8b, 0x6d, 0x08, 0x48, 0x85,
   0xed, 0x75, 0xcd, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x48, 0x8b, 0x05, 0xb1, 0x82, 0x02, 0x00, 0x48,
   0x8b, 0x3d, 0xb2, 0x82, 0x02, 0x00, 0x48, 0x85, 0xc0, 0x74, 0x6d, 0x48, 0x83, 0xe8, 0x01, 0x48,
   0x8b, 0x2c, 0xc7, 0x48, 0x89, 0x05, 0x96, 0x82, 0x02, 0x00, 0x83, 0x7d, 0x00, 0x01, 0x74, 0x30,
   0x48, 0x8b, 0x55, 0x08, 0x31, 0xdb, 0x8b, 0x4a, 0x0c, 0x85, 0xc9, 0x74, 0xd9, 0x0f, 0x1f, 0x00,
   0x48, 0x8b, 0x45, 0x10, 0x48, 0x8b, 0x3c, 0xd8, 0x48, 0x83, 0xc3, 0x01, 0xe8, 0xff, 0xfd, 0xff,
   0xff, 0x48, 0x8b, 0x45, 0x08, 0x3b, 0x58, 0x0c, 0x72, 0xe6, 0xeb, 0xac, 0x0f, 0x1f, 0x40, 0x00,
   0x8b, 0x55, 0x04, 0x85, 0xd2, 0x74, 0xaf, 0x31, 0xdb, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x8b, 0x45, 0x10, 0x48, 0x8b, 0x3c, 0xd8, 0x48, 0x83, 0xc3, 0x01, 0xe8, 0xcf, 0xfd, 0xff,
   0xff, 0x3b, 0x5d, 0x04, 0x72, 0xea, 0xeb, 0x80, 0xe8, 0x83, 0x4f, 0x00, 0x00, 0x4c, 0x8b, 0x25,
   0x44, 0x82, 0x02, 0x00, 0x4d, 0x85, 0xe4, 0x0f, 0x84, 0x98, 0x00, 0x00, 0x00, 0x41, 0xbd, 0xf8,
   0xd2, 0x42, 0x00, 0x45, 0x31, 0xf6, 0xeb, 0x1a, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x49, 0x89, 0x6d, 0x00, 0x49, 0x83, 0xc6, 0x01, 0x4c, 0x8d, 0x6d, 0xf8, 0x48, 0x83, 0xfb, 0x01,
   0x76, 0x2f, 0x49, 0x8b, 0x5c, 0x24, 0xf8, 0x4c, 0x89, 0xe5, 0x49, 0x89, 0xdc, 0x49, 0x83, 0xe4,
   0xfe, 0xf6, 0xc3, 0x01, 0x75, 0xda, 0x8b, 0x45, 0x00, 0x83, 0xf8, 0x01, 0x74, 0x49, 0x83, 0xf8,
   0x04, 0x74, 0x39, 0x48, 0x89, 0xef, 0xe8, 0x25, 0x4f, 0x00, 0x00, 0x48, 0x83, 0xfb, 0x01, 0x77,
   0xd1, 0x4b, 0x8d, 0x84, 0x36, 0xa0, 0x86, 0x01, 0x00, 0x49, 0xc7, 0x45, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x5b, 0x48, 0xc7, 0x05, 0xa3, 0x81, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x5d, 0x48, 0x89,
   0x05, 0x33, 0xd0, 0x01, 0x00, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0xc3, 0x48, 0x8b, 0x7d, 0x10,
   0xe8, 0xeb, 0x4e, 0x00, 0x00, 0xeb, 0xbc, 0x48, 0x8b, 0x7d, 0x10, 0xe8, 0xe0, 0x4e, 0x00, 0x00,
   0x8b, 0x45, 0x00, 0xeb, 0xa9, 0xb8, 0xa0, 0x86, 0x01, 0x00, 0x41, 0xbd, 0xf8, 0xd2, 0x42, 0x00,
   0xeb, 0xb7]

variable [G : EngineGS]

theorem gc_code : textCode ⊢ codeAt 0x404f60#64 gcCode := textCode_code (by decide +kernel)

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- Value `i` on the VM stack. -/
theorem gcx_vstk_acc : ∀ (R : List (BitVec 64)) (a : Addr) (i : Nat) (h : i < R.length),
    vstk a R ⊢ ptsN (a + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 R[i] ∗ □ valOk R[i] ∗
      (ptsN (a + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 R[i] -∗ vstk a R)
  | [], _, _, h => absurd h (by simp)
  | v :: vs, a, 0, _ => by
    simp only [vstk, List.getElem_cons_zero]
    iintro ⟨H, #Hv, Hr⟩
    ihave H := ptsN_at (b := a + BitVec.ofNat 64 (8 * 0)) (by simp) $$ H
    iframe H Hv
    iintro H; iframe Hr
    iapply ptsN_at (by simp) $$ H
  | v :: vs, a, i + 1, h => by
    simp only [vstk, List.getElem_cons_succ]
    iintro ⟨H, #Hv, Hr⟩
    have e : a + 8 + BitVec.ofNat 64 (8 * i) = a + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    ihave ⟨Hi, #Hiv, Hc⟩ := gcx_vstk_acc vs (a + 8) i (by simp at h; omega) $$ Hr
    rw [e]
    iframe Hi Hiv
    iintro Hi; iframe H Hv; iapply Hc; iexact Hi


/-- A function's read-only fields and the validity of its constants, from its entry. -/
theorem gcx_mEnt_fn {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {C : Option Addr}
    {p : Addr} {fi : FnInfo} (hk : get? M p = some (.fn fi)) :
    ([∗map] q ↦ k ∈ M, mEnt M H S T C q k) ⊢
      □ (fnRo p fi ∗ [∗list] v ∈ fi.consts, valOk v) ∗ [∗map] q ↦ k ∈ M, mEnt M H S T C q k := by
  iintro Hm
  icases (BigSepM.bigSepM_lookup_acc hk).1 $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, Hb, Hk⟩
  simp only [mBody, objBody, fnBody, objRo, objRest]
  icases Hb with ⟨⟨%fb, %ca, %lo, %de, %j, %nj, Hb1, Hb2, Hb3, Hb4, Hb5, Hb6, Hb7, Hb8, #Hcs⟩, Hi⟩
  icases Hro with ⟨#Hty, #Hn, #Hf, #Hic⟩
  isplitr
  · imodintro; iframe Hf Hcs
  iapply Hcl
  iframe Hty Hn Hf Hic Hmem Hk
  isplitr [Hi]; rotate_left; · iexact Hi
  iexists fb, ca, lo, de, j, nj; iframe; imodintro; iexact Hcs


theorem gcx_heapEnt_mEnt {M : MemF Kind} {L : List Addr} {p : Addr} {k : Kind} :
    heapEnt [] (gcNext L) p k ⊢ mEnt M (mhdr L []) [] [] none p k := by
  unfold heapEnt mEnt
  iintro ⟨Hr, Hm, Hb, Hk⟩
  simp only [List.count_nil, hpow, mhdr_nil]
  iframe Hr Hm Hk
  cases k with
  | arr =>
    unfold mBody objBody arrBody
    icases Hb with ⟨%vs, Hraw, Hv⟩
    iright; iexists vs; iframe; ipureintro; simp
  | obj =>
    unfold mBody objBody objBodyO
    icases Hb with ⟨%sh, %ns, %vs, Hraw, Hs, Hv⟩
    iright; iexists sh, ns, vs; iframe; ipureintro; simp
  | _ => unfold mBody; iexact Hb


/-- Take the body of the array `a` popped off the mark stack, to scan it. -/
theorem gcx_drain_open {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {a : Addr}
    (hk : get? M a = some .arr) :
    ([∗map] q ↦ k ∈ M, mEnt M H S (T ++ [a]) none q k) ⊢
      (∃ vs, arrRaw a vs ∗ □ ([∗list] v ∈ vs, valOk v)) ∗
        [∗map] q ↦ k ∈ M, mEnt M H S T (some a) q k := by
  iintro Hm
  icases BigSepM.bigSepM_lookup_acc_impl hk $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, Hb, Hk⟩
  simp only [mBody]
  icases Hb with (%h | ⟨%vs, Hr, #Hv, -⟩)
  · cases h
  isplitl [Hr]
  · iexists vs; iframe Hr; imodintro; iexact Hv
  iapply Hcl $$ [] [Hmem Hk]
  · imodintro; iintro %q %v %_ %hne Hq
    iapply mEnt_scan (C := none) (by simp)
    iapply mEnt_mono (S := S) (T := T ++ [a]) (fun _ h => h) ?_ rfl $$ Hq
    intro h1 h2; refine ⟨h1, ?_⟩
    simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨h2, hne⟩
  · rw [mEnt_eq]; simp only [mBody]; iframe Hro Hmem Hk; ileft; ipureintro; trivial

/-- Put back the body of the scanned array `a`, whose elements are now marked. -/
theorem gcx_drain_close {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {a : Addr}
    {vs : List (BitVec 64)} (hk : get? M a = some .arr) (hm : ∀ v ∈ vs, MarkedV M S v) :
    ([∗map] q ↦ k ∈ M, mEnt M H S T (some a) q k) ⊢ arrRaw a vs -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      [∗map] q ↦ k ∈ M, mEnt M H S T none q k := by
  iintro Hm Hr #Hv
  icases BigSepM.bigSepM_lookup_acc_impl hk $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, -, Hk⟩
  iapply Hcl $$ [] [Hmem Hk Hr]
  · imodintro; iintro %q %v %_ %hne Hq
    iapply mEnt_scan (C := some a) (fun h => hne (Option.some.inj h).symm) $$ Hq
  · rw [mEnt_eq]; simp only [mBody]; iframe Hro Hmem Hk; iright; iexists vs; iframe Hr Hv
    ipureintro; exact fun _ _ => hm

/-- Take the body of the object `a` popped off the mark stack, to scan it. -/
theorem gcx_drain_openO {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {a : Addr}
    (hk : get? M a = some .obj) :
    ([∗map] q ↦ k ∈ M, mEnt M H S (T ++ [a]) none q k) ⊢
      (∃ sh ns vs, objRaw a sh ns vs ∗ □ shapeAt sh ns ∗ □ ([∗list] v ∈ vs, valOk v)) ∗
        [∗map] q ↦ k ∈ M, mEnt M H S T (some a) q k := by
  iintro Hm
  icases BigSepM.bigSepM_lookup_acc_impl hk $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, Hb, Hk⟩
  simp only [mBody]
  icases Hb with (%h | ⟨%sh, %ns, %vs, Hr, #Hs, #Hv, -⟩)
  · cases h
  isplitl [Hr]
  · iexists sh, ns, vs; iframe Hr; isplitl
    · imodintro; iexact Hs
    · imodintro; iexact Hv
  iapply Hcl $$ [] [Hmem Hk]
  · imodintro; iintro %q %v %_ %hne Hq
    iapply mEnt_scan (C := none) (by simp)
    iapply mEnt_mono (S := S) (T := T ++ [a]) (fun _ h => h) ?_ rfl $$ Hq
    intro h1 h2; refine ⟨h1, ?_⟩
    simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨h2, hne⟩
  · rw [mEnt_eq]; simp only [mBody]; iframe Hro Hmem Hk; ileft; ipureintro; trivial

/-- Put back the body of the scanned object `a`, whose properties are now marked. -/
theorem gcx_drain_closeO {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {a sh : Addr}
    {ns : List Nat} {vs : List (BitVec 64)} (hk : get? M a = some .obj) (hm : ∀ v ∈ vs, MarkedV M S v) :
    ([∗map] q ↦ k ∈ M, mEnt M H S T (some a) q k) ⊢ objRaw a sh ns vs -∗ □ shapeAt sh ns -∗
      □ ([∗list] v ∈ vs, valOk v) -∗ [∗map] q ↦ k ∈ M, mEnt M H S T none q k := by
  iintro Hm Hr #Hs #Hv
  icases BigSepM.bigSepM_lookup_acc_impl hk $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, -, Hk⟩
  iapply Hcl $$ [] [Hmem Hk Hr]
  · imodintro; iintro %q %v %_ %hne Hq
    iapply mEnt_scan (C := some a) (fun h => hne (Option.some.inj h).symm) $$ Hq
  · rw [mEnt_eq]; simp only [mBody]; iframe Hro Hmem Hk; iright; iexists sh, ns, vs; iframe Hr Hs Hv
    ipureintro; exact fun _ _ => hm


theorem gcx_ofNat_pred (n : Nat) :
    BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  bv_omega

theorem gcx_wordsBytes_pop (T : List Addr) (a : Addr) (rest : List Byte) :
    wordsBytes (T ++ [a]) ++ rest = wordsBytes T ++ (bytesOf 8 a ++ rest) := by
  simp [wordsBytes, List.flatMap_append]

/-- Borrow the type word of the array `a`. -/
theorem gcx_mEnt_ty {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {C : Option Addr} {a : Addr}
    (hk : get? M a = some .arr) :
    ([∗map] q ↦ k ∈ M, mEnt M H S T C q k) ⊢ ptsN a (.own 1) rwPerm 4 1 ∗
      (ptsN a (.own 1) rwPerm 4 1 -∗ [∗map] q ↦ k ∈ M, mEnt M H S T C q k) := by
  iintro Hm
  icases BigSepM.bigSepM_lookup_acc_impl hk $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, Hb, Hk⟩
  simp only [objMem]
  iframe Hmem
  iintro H0
  iapply Hcl $$ [] [H0 Hb Hk]
  · imodintro; iintro %q %v %_ %_ Hq; iexact Hq
  · rw [mEnt_eq]; simp only [objMem]; iframe Hro; iframe

/-- Borrow the type word of the object `a`. -/
theorem gcx_mEnt_tyO {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {C : Option Addr} {a : Addr}
    (hk : get? M a = some .obj) :
    ([∗map] q ↦ k ∈ M, mEnt M H S T C q k) ⊢ ptsN a (.own 1) rwPerm 4 4 ∗
      (ptsN a (.own 1) rwPerm 4 4 -∗ [∗map] q ↦ k ∈ M, mEnt M H S T C q k) := by
  iintro Hm
  icases BigSepM.bigSepM_lookup_acc_impl hk $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, Hb, Hk⟩
  simp only [objMem]
  iframe Hmem
  iintro H0
  iapply Hcl $$ [] [H0 Hb Hk]
  · imodintro; iintro %q %v %_ %_ Hq; iexact Hq
  · rw [mEnt_eq]; simp only [objMem]; iframe Hro; iframe

/-! ## Turning a dead object back into `malloc` blocks -/

theorem gcx_sw_pany {a : Addr} {n : Nat} {w : BitVec (8 * n)} :
    ptsN a (.own 1) rwPerm n w ⊢ anyBytes a n := by
  rw [ptsN_eq_bytes]; exact anyBytes_of (bytesOf_length _ _)

theorem gcx_sw_aapp {a b : Addr} (n m : Nat) (hb : b = a + BitVec.ofNat 64 n) :
    anyBytes a n ∗ anyBytes b m ⊢ anyBytes a (n + m) := by
  iintro ⟨H1, H2⟩; rw [hb]; iapply anyB_app; iframe H1 H2

theorem gcx_sw_papp {a b : Addr} (n m : Nat) {w : BitVec (8 * m)} (hb : b = a + BitVec.ofNat 64 n) :
    anyBytes a n ∗ ptsN b (.own 1) rwPerm m w ⊢ anyBytes a (n + m) := by
  iintro ⟨H1, H2⟩
  ihave H2 := gcx_sw_pany $$ H2
  iapply gcx_sw_aapp n m hb $$ [H1 H2]; iframe H1 H2

/-- A block's header and contents make a `malloc` block `free` accepts. -/
theorem gcx_blk_freeable {p : Addr} {n : Nat} {h : BitVec 64} (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat) :
    blkHdr p n h ∗ anyBytes p n ⊢ freeable p := by
  unfold blkHdr freeable
  iintro ⟨⟨%hn, Hh, H8, Hr⟩, Hb⟩
  ihave ⟨%bs, %hl, Hb⟩ := (show anyBytes p n ⊢
    iprop(∃ bs : List Byte, ⌜bs.length = n⌝ ∗ bytesAt p rwPerm bs) from .rfl) $$ Hb
  have := (mclass_spec hn.1).2.1
  ihave H8 := gcx_sw_pany $$ H8
  iexists n, bs; iright; unfold mblock mpad
  iframe Hh H8 Hr Hb
  ipureintro; refine ⟨⟨hp.1, hp.2, by omega, hl⟩, hn⟩

/-- A dead string's memory. -/
theorem gcx_str_any {p : Addr} {cs : List Byte} :
    objMem p 1 (.str cs) ⊢ anyBytes p (cs.length + 9) := by
  unfold objMem
  iintro ⟨H0, H4, Hb⟩
  ihave H0 := gcx_sw_pany $$ H0
  ihave H := gcx_sw_papp 4 4 rfl $$ [H0 H4]; · iframe H0 H4
  ihave Hb := anyBytes_of (n := cs.length + 1) (by simp) $$ Hb
  iapply anyB_cast (n := 8 + (cs.length + 1)) rfl (by omega) $$ [H Hb]
  iapply gcx_sw_aapp 8 (cs.length + 1) rfl; iframe H Hb

/-- A dead array: its data block, and its own memory once the data pointer was read. -/
theorem gcx_arr_any {p : Addr} {vs : List (BitVec 64)} :
    arrRaw p vs ⊢ ∃ d : Addr, ptsN (p + 16#64) (.own 1) rwPerm 8 d ∗ freeable d ∗
      (ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ objMem p 1 .arr -∗ anyBytes p 24) := by
  unfold objMem arrRaw
  iintro ⟨%cap, %d, %rest, %-, H4, H8, H12, H16, Hd⟩
  iexists d; iframe H16
  isplitl [Hd]; · iapply mblock_freeable $$ Hd
  iintro H16 H0
  ihave H0 := gcx_sw_pany $$ H0
  ihave H := gcx_sw_papp 4 4 rfl $$ [H0 H4]; · iframe H0 H4
  ihave H := gcx_sw_papp 8 4 rfl $$ [H H8]; · iframe H H8
  ihave H := gcx_sw_aapp 12 4 rfl $$ [H H12]; · iframe H H12
  iapply gcx_sw_papp 16 8 rfl $$ [H H16]; iframe H H16

/-- A dead object: its slots block, and its own memory once the slots pointer was read. -/
theorem gcx_obj_any {p sh : Addr} {ns : List Nat} {vs : List (BitVec 64)} :
    objRaw p sh ns vs ⊢ ∃ d : Addr, ptsN (p + 16#64) (.own 1) rwPerm 8 d ∗ freeable d ∗
      (ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ objMem p 1 .obj -∗ anyBytes p 24) := by
  unfold objMem objRaw
  iintro ⟨%cap, %d, %rest, %-, H4, H8, H16, Hd⟩
  iexists d; iframe H16
  isplitl [Hd]; · iapply mblock_freeable $$ Hd
  iintro H16 H0
  ihave H0 := gcx_sw_pany $$ H0
  ihave H := gcx_sw_papp 4 4 rfl $$ [H0 H4]; · iframe H0 H4
  ihave H := gcx_sw_papp 8 8 rfl $$ [H H8]; · iframe H H8
  iapply gcx_sw_papp 16 8 rfl $$ [H H16]; iframe H H16

/-! ## The kept objects -/

/-- The GC header word of a collectible block. -/
theorem gcx_gcBlk_hdr {p : Addr} {h : BitVec 64} {k : Kind} (hk : k.Coll) :
    gcBlk p h k ⊢ ptsN (p - 8) (.own 1) rwPerm 8 h ∗
      ∀ h', ptsN (p - 8) (.own 1) rwPerm 8 h' -∗ gcBlk p h' k := by
  cases k with
  | str cs =>
    unfold gcBlk blkHdr
    iintro ⟨%hn, Hh, H8, Hr⟩; iframe H8; iintro %h' H8
    isplitr; · ipureintro; exact hn
    iframe Hh H8 Hr
  | arr =>
    unfold gcBlk blkHdr
    iintro ⟨%hn, Hh, H8, Hr⟩; iframe H8; iintro %h' H8
    isplitr; · ipureintro; exact hn
    iframe Hh H8 Hr
  | obj =>
    unfold gcBlk blkHdr
    iintro ⟨%hn, Hh, H8, Hr⟩; iframe H8; iintro %h' H8
    isplitr; · ipureintro; exact hn
    iframe Hh H8 Hr
  | _ => cases hk

theorem gcx_mEnt_hdr {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {C : Option Addr}
    {p : Addr} {k : Kind} (hk : k.Coll) :
    mEnt M H S T C p k ⊢ ptsN (p - 8) (.own 1) rwPerm 8 (H p) ∗
      ∀ H' : Addr → BitVec 64, ptsN (p - 8) (.own 1) rwPerm 8 (H' p) -∗ mEnt M H' S T C p k := by
  unfold mEnt
  iintro ⟨Hr, Hm, Hb, Hk⟩
  ihave ⟨H8, Hk⟩ := gcx_gcBlk_hdr hk $$ Hk
  iframe H8; iintro %H' H8
  iframe Hr Hm Hb; iapply Hk $$ H8

/-- The GC headers of the kept list `K`: the last one is still `v`. -/
def gcx_kh (K : List Addr) (v : BitVec 64) (r : Addr) : BitVec 64 :=
  if K.getLast? = some r then v else gcNext K r

/-- Where the sweep links the next kept object: `gc_objs`, or the last kept object's header. -/
def gcx_linkA (K : List Addr) : Addr :=
  match K.getLast? with
  | none => gcObjsA
  | some l => l - 8

theorem gcx_linkA_al {K : List Addr} (h : ∀ q ∈ K, q.toNat % 16 = 0 ∧ 16 ≤ q.toNat) :
    (gcx_linkA K).toNat % 8 = 0 := by
  unfold gcx_linkA
  split
  · decide
  · rename_i l hl
    have := h l (List.mem_of_getLast? hl)
    rw [BitVec.toNat_sub_of_le (by bv_omega)]; simp; omega

/-- The kept objects `K`, linked up but for the last header (or `gc_objs`). -/
def gcx_keptSeg (M : MemF Kind) (S K : List Addr) : IP := iprop(∃ v : BitVec 64,
  ptsN gcObjsA (.own 1) rwPerm 8 (if K = [] then v else gcHead K) ∗
  [∗list] q ∈ K, collE M (gcx_kh K v) S q)

theorem gcx_collL_mono {M : MemF Kind} {S : List Addr} {H H' : Addr → BitVec 64} {K : List Addr}
    (h : ∀ q ∈ K, H' q = H q) :
    ([∗list] q ∈ K, collE M H S q) ⊢ [∗list] q ∈ K, collE M H' S q := by
  apply BigSepL.bigSepL_mono
  intro i q hq
  have hq := h q (List.mem_of_getElem? hq)
  iintro ⟨%k, %hk, H⟩; iexists k; isplitr; · ipureintro; exact hk
  iapply mEnt_mono (fun _ h => h) (fun h h' => ⟨h, h'⟩) hq $$ H

theorem gcx_getLast?_ne_of_nodup {K0 : List Addr} {l q : Addr} (hn : (K0 ++ [l]).Nodup) (hq : q ∈ K0) :
    q ≠ l := by
  rintro rfl
  have := List.nodup_append.1 hn
  exact this.2.2 q hq q (by simp) rfl

/-- Linking the marked object `o` after the kept objects `K`. -/
theorem gcx_kept_snoc {M : MemF Kind} {L S K : List Addr} {o : Addr} {k : Kind}
    (hn : (K ++ [o]).Nodup) (hk : get? M o = some k) (hc : k.Coll) :
    gcx_keptSeg M S K ∗ mEnt M (mhdr L S) S [] none o k ⊢ ∃ v : BitVec 64,
      ptsN (gcx_linkA K) (.own 1) rwPerm 8 v ∗
      (ptsN (gcx_linkA K) (.own 1) rwPerm 8 o -∗ gcx_keptSeg M S (K ++ [o])) := by
  have hnK : K.Nodup := (List.nodup_append.1 hn).1
  have hoK : o ∉ K := fun h => (List.nodup_append.1 hn).2.2 o h o (by simp) rfl
  unfold gcx_keptSeg
  iintro ⟨⟨%v, Hg, Hl⟩, Ho⟩
  have hlo : ∀ q ∈ K, q ≠ o := fun q hq e => hoK (e ▸ hq)
  -- the new list's headers
  have hkh : ∀ q ∈ K, gcx_kh (K ++ [o]) (mhdr L S o) q =
      (if K.getLast? = some q then o else gcx_kh K v q) := by
    intro q hq
    simp only [gcx_kh, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    rw [if_neg (fun h => hlo q hq (Option.some.inj h).symm), gcNext_snoc hnK hq]
    split <;> rfl
  rcases List.eq_nil_or_concat K with rfl | ⟨K0, l, rfl⟩
  · simp only [gcx_linkA, List.getLast?_nil, if_true]
    iexists v; iframe Hg; iintro Hg
    iexists mhdr L S o
    simp only [List.nil_append, if_neg (List.cons_ne_nil o []), gcHead, List.head?_cons,
      Option.getD_some]
    iframe Hg
    iapply (BigSepL.bigSepL_singleton).2
    iexists k; isplitr; · ipureintro; exact ⟨hk, hc⟩
    iapply mEnt_mono (fun _ h => h) (fun h h' => ⟨h, h'⟩) (by simp [gcx_kh]) $$ Ho
  · have hl : (K0.concat l).getLast? = some l := by simp
    simp only [gcx_linkA, hl]
    rw [List.concat_eq_append] at hn hnK hkh hlo ⊢
    have hl' : (K0 ++ [l]).getLast? = some l := by simp
    ihave ⟨HK0, Hlast⟩ := (BigSepL.bigSepL_snoc).1 $$ Hl
    icases Hlast with ⟨%kl, %⟨hkl, hcl⟩, Hlast⟩
    ihave ⟨H8, Hlast⟩ := gcx_mEnt_hdr hcl $$ Hlast
    iexists gcx_kh (K0 ++ [l]) v l; iframe H8
    iintro H8
    iexists mhdr L S o
    rw [if_neg (by simp), if_neg (by simp), gcHead_snoc (K := K0 ++ [l]) (by simp)]
    iframe Hg
    iapply (BigSepL.bigSepL_snoc).2
    isplitl [HK0 H8 Hlast]
    · iapply (BigSepL.bigSepL_snoc).2
      isplitl [HK0]
      · iapply gcx_collL_mono ?_ $$ HK0
        intro q hq
        have hne := gcx_getLast?_ne_of_nodup hnK hq
        rw [hkh q (by simp [hq]), hl', if_neg (fun h => hne (Option.some.inj h).symm)]
      · iexists kl; isplitr; · ipureintro; exact ⟨hkl, hcl⟩
        iapply Hlast; rw [hkh l (by simp), if_pos hl']; iexact H8
    · iexists k; isplitr; · ipureintro; exact ⟨hk, hc⟩
      iapply mEnt_mono (fun _ h => h) (fun h h' => ⟨h, h'⟩) (by simp [gcx_kh]) $$ Ho

/-- Ending the list of kept objects `K`. -/
theorem gcx_kept_final {M : MemF Kind} {S K : List Addr} (hnK : K.Nodup) :
    gcx_keptSeg M S K ⊢ ∃ v : BitVec 64, ptsN (gcx_linkA K) (.own 1) rwPerm 8 v ∗
      (ptsN (gcx_linkA K) (.own 1) rwPerm 8 0 -∗ ptsN gcObjsA (.own 1) rwPerm 8 (gcHead K) ∗
        [∗list] q ∈ K, collE M (gcNext K) S q) := by
  unfold gcx_keptSeg
  iintro ⟨%v, Hg, Hl⟩
  rcases List.eq_nil_or_concat K with rfl | ⟨K0, l, rfl⟩
  · simp only [gcx_linkA, List.getLast?_nil, if_true]
    iexists v; iframe Hg; iintro Hg
    simp only [gcHead, List.head?_nil, Option.getD_none]
    iframe Hg; iempintro
  · have hl : (K0.concat l).getLast? = some l := by simp
    simp only [gcx_linkA, hl]
    rw [List.concat_eq_append] at hnK ⊢
    have hl' : (K0 ++ [l]).getLast? = some l := by simp
    ihave ⟨HK0, Hlast⟩ := BigSepL.bigSepL_snoc.1 $$ Hl
    icases Hlast with ⟨%kl, %⟨hkl, hcl⟩, Hlast⟩
    ihave ⟨H8, Hlast⟩ := gcx_mEnt_hdr hcl $$ Hlast
    iexists gcx_kh (K0 ++ [l]) v l; iframe H8
    iintro H8
    rw [if_neg (by simp)]
    iframe Hg
    iapply BigSepL.bigSepL_snoc.2
    isplitl [HK0]
    · iapply gcx_collL_mono ?_ $$ HK0
      intro q hq
      have hne := gcx_getLast?_ne_of_nodup hnK hq
      rw [gcx_kh, hl', if_neg (fun h => hne (Option.some.inj h).symm)]
    · iexists kl; isplitr; · ipureintro; exact ⟨hkl, hcl⟩
      iapply Hlast
      rw [gcNext_snoc_self (fun h => (List.nodup_append.1 hnK).2.2 l h l (by simp) rfl)]
      iexact H8

/-! ## The sweep loop -/

theorem gcx_gcNext_mid {Ld Lr : List Addr} {o : Addr} (hn : (Ld ++ o :: Lr).Nodup) :
    gcNext (Ld ++ o :: Lr) o = gcHead Lr := by
  rw [gcNext_append hn List.mem_cons_self]; simp [gcNext]

theorem gcx_hdr_lt (g b : BitVec 64) (hg : g &&& 15#64 = 0#64) (hg' : g = 0#64 ∨ 16#64 ≤ g)
    (hb : b = 0#64 ∨ b = 1#64) : (1#64 < (g ||| b)) ↔ g ≠ 0#64 := by
  bv_decide


/-- The heap's collectible entries, as a list. -/
theorem gcx_heap_split {M : MemF Kind} {L FS S : List Addr} (hok : GcOk M L FS) :
    ([∗map] p ↦ k ∈ M, mEnt M (mhdr L S) S [] none p k) ⊢
      ([∗list] q ∈ L, collE M (mhdr L S) S q) ∗
      [∗map] p ↦ k ∈ PartialMap.filter (fun p _ => decide (p ∉ L)) M, mEnt M (mhdr L S) S [] none p k := by
  refine (bigSepM_list (M0 := M) L M hok.1 (fun q hq => ⟨rfl, ?_⟩)).1.trans (sep_mono ?_ .rfl)
  · obtain ⟨k, hk, -⟩ := (hok.2.1 q).1 hq; exact ⟨k, hk⟩
  · apply BigSepL.bigSepL_mono
    intro i q hq
    have hq := List.mem_of_getElem? hq
    iintro ⟨%k, %hk, H⟩; iexists k; iframe H; ipureintro
    obtain ⟨k', hk', hc⟩ := (hok.2.1 q).1 hq
    rw [hk] at hk'; cases hk'; exact ⟨hk, hc⟩

theorem gcx_keptSeg_nil {M : MemF Kind} {S : List Addr} {v : BitVec 64} :
    ptsN gcObjsA (.own 1) rwPerm 8 v ⊢ gcx_keptSeg M S (keptL [] S) := by
  unfold gcx_keptSeg; simp only [keptL, List.filter_nil, if_pos]
  iintro H; iexists v; iframe H
  iapply BigSepL.bigSepL_nil.2; iempintro

theorem gcx_swDone_nil {M : MemF Kind} {S : List Addr} :
    iprop(ptsN gcObjsA (.own 1) rwPerm 8 0 ∗
      [∗map] p ↦ k ∈ PartialMap.filter (fun p _ => decide (p ∉ ([] : List Addr))) M,
        mEnt M (mhdr [] S) S [] none p k) ⊢ swDone M [] S := by
  unfold swDone; simp only [keptL, List.filter_nil, gcHead, List.head?_nil, Option.getD_none]
  iintro ⟨H, H'⟩; iframe H H'
  iapply BigSepL.bigSepL_nil.2; iempintro

end

section
variable [J : SafeJIT.Sep.JitModel] {HG HG' : HeapGS} {M : MemF Kind} {L FS S : List Addr}

/-- **The new epoch**: the swept heap forms the heap of a fresh epoch, which keeps the marked and
the immortal objects. -/
theorem gcx_gc_epoch (hok : GcOk M L FS)
    (hfs : ∀ g ∈ FS, ∀ fi, get? M g = some (.fn fi) → ∀ v ∈ fi.consts, MarkedV M S v) :
    ⊢ hAuth (HG := HG) M -∗ swDone (HG := HG) M L S -∗ gcRest FS ==∗ ∃ HG' : HeapGS,
      heapInv (HG := HG') ∗ epK M S HG HG' ∗ □ hAuthD (HG := HG) M := by
  iintro Hauth ⟨Hg, Hl, Hrest⟩ HR
  imod (ghost_map_alloc_empty (GF := EngineS) (K := Addr) (V := Kind) (H := MemF)) with ⟨%γ, Ha⟩
  imod ghost_map_insert_persist_big (keepM M L S)
    ((Iris.Std.LawfulPartialMap.disjoint_empty_right _)) $$ Ha with ⟨Ha, #Hf⟩
  imod ghost_map_auth_persist $$ Hauth with #Hold
  rw [Iris.Std.LawfulPartialMap.union_empty_right]
  let HG' : HeapGS := ⟨γ⟩
  ihave #T : epK M S HG HG' $$ []
  · iintro !> %p %k Ht %hc
    ihave %h := tyIs_lookup (HG := HG) $$ Hold Ht
    have h' : get? (keepM M L S) p = some k := by
      refine keepM_get.2 ⟨h, ?_⟩
      by_cases hL : p ∈ L
      · obtain ⟨k', hk', hcl⟩ := (hok.2.1 p).1 hL
        rw [h] at hk'; cases hk'
        exact .inr (hc h hcl)
      · exact .inl hL
    simp only [tyIs]
    iapply (BigSepM.bigSepM_lookup (Φ := fun p k => iprop(γ ↪◯MAP[p]{.discard} k)) h') $$ Hf
  imodintro
  iexists HG'
  iframe T Hold
  have hok' := keepM_ok (S := S) hok
  unfold heapInv heapL gcSt
  iexists keepM M L S, keptL L S, FS
  iframe Ha HR Hg
  isplitl [Hl Hrest]; rotate_left; · ipureintro; exact hok'
  have hK : ∀ q ∈ keptL L S, get? (keepM M L S) q = get? (keepM M L S) q ∧
      ∃ k, get? (keepM M L S) q = some k := fun q hq => by
    obtain ⟨k, hk, -⟩ := (hok'.2.1 q).1 hq; exact ⟨rfl, k, hk⟩
  iapply (bigSepM_list (M0 := keepM M L S) (keptL L S) (keepM M L S) hok'.1 hK).2
  isplitl [Hl]
  · iapply BigSepL.bigSepL_impl $$ Hl
    iintro !> %i %q %hi ⟨%k, %⟨hk, hc⟩, H⟩
    have hq := List.mem_of_getElem? hi
    have hqS := (List.mem_filter.1 hq).2
    simp only [decide_eq_true_eq] at hqS
    iexists k
    isplitr; · ipureintro; exact keepM_get.2 ⟨hk, .inr hqS⟩
    iapply mEnt_epoch (fun _ => hqS) (fun _ => rfl) (fun fi h => by subst h; exact hc.elim) $$ T H
  have hperm : PartialMap.equiv (PartialMap.filter (fun p _ => decide (p ∉ keptL L S)) (keepM M L S))
      (PartialMap.filter (fun p _ => decide (p ∉ L)) M) := by
    intro p
    simp only [LawfulPartialMap.get?_filter]
    cases h : get? M p with
    | none => simp
    | some k =>
      simp only [Option.bind_some]
      by_cases hL : p ∈ L
      · by_cases hS : p ∈ S
        · have : p ∈ keptL L S := List.mem_filter.2 ⟨hL, by simpa using hS⟩
          simp [hL, this]
        · simp [hL, hS]
      · have : p ∉ keptL L S := fun h' => hL (List.mem_filter.1 h').1
        simp [hL, this]
  iapply (BigSepM.bigSepM_eqv_of_perm hperm).2
  iapply BigSepM.bigSepM_impl $$ Hrest
  iintro !> %p %k %hp H
  rw [LawfulPartialMap.get?_filter] at hp
  cases hM : get? M p with
  | none => rw [hM] at hp; cases hp
  | some k' =>
    rw [hM] at hp
    simp only [Option.bind_some] at hp
    split at hp
    · next hL =>
      cases hp
      simp only [decide_eq_true_eq] at hL
      have hnc : ¬k.Coll := fun hc => hL ((hok.2.1 p).2 ⟨k, hM, hc⟩)
      iapply mEnt_epoch (fun hc => (hnc hc).elim) (fun hc => (hnc hc).elim)
        (fun fi h => hfs p (hok.2.2.1 p fi (h ▸ hM)) fi (h ▸ hM)) $$ T H
    · cases hp

end

end SafeJIT.X86.Sep
