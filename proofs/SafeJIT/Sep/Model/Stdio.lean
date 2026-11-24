import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Strtol
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Stdio`, shared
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
/-- A `FILE` at `fp`: descriptor `fd`, `used` flag `u`, `autoflush` flag `af`, the error flag,
`pos ≤ 4096` pending bytes, and the 4096-byte buffer. -/
abbrev fileAt (fp : Addr) (fd u af : BitVec 32) (pos : Nat) : IP :=
  iprop(⌜fp.toNat % 8 = 0 ∧ fp.toNat + 4120 < 2 ^ 64 ∧ pos ≤ 4096⌝ ∗
    ptsN fp (.own 1) rwPerm 4 fd ∗ ptsN (fp + 4) (.own 1) rwPerm 4 u ∗
    ptsN (fp + 8) (.own 1) rwPerm 4 af ∗ word4 (fp + 12) ∗
    ptsN (fp + 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 pos) ∗ anyBytes (fp + 24) 4096)
omit LY J in
/-- `fd` (as loaded by `lw`) is an output stream of `os`. -/
def OutFd (os : OS) (fd : BitVec 32) : Prop := ∃ s, os.fds (fd.signExtend 64).toNat = some (.out s)
omit LY J in
/-- `os'` only differs from `os` in what was written. -/
def SameFds (os os' : OS) : Prop := os'.fds = os.fds ∧ os'.fs = os.fs
omit LY J in
omit G in
theorem SameFds.refl (os : OS) : SameFds os os := ⟨rfl, rfl⟩
omit LY J in
omit G in
theorem SameFds.trans {a b c : OS} (h : SameFds a b) (h' : SameFds b c) : SameFds a c :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩
omit LY J in
omit G in
theorem OutFd.of_same {os os' : OS} {fd : BitVec 32} (h : OutFd os fd) (hs : SameFds os os') :
    OutFd os' fd := by
  obtain ⟨s, hs'⟩ := h; exact ⟨s, hs.1 ▸ hs'⟩
omit LY J in
omit G in
theorem isErr_not_pos {v : BitVec 64} (h : Sys.isErr v) : ¬ BitVec.slt 0 v := by
  obtain ⟨e, h1, h2, rfl⟩ := h
  have h1' : 1#64 ≤ BitVec.ofNat 64 e := by bv_omega
  have h2' : BitVec.ofNat 64 e ≤ 4095#64 := by bv_omega
  generalize BitVec.ofNat 64 e = w at h1' h2'
  bv_decide
omit LY J in
omit G in
/-- A successful (positive) `write` result: `k` bytes. -/
theorem WriteRes.pos {os os' : OS} {s : Nat} {bs : List Byte} {v : BitVec 64}
    (h : WriteRes os s bs v os') (hv : BitVec.slt 0 v) :
    ∃ k, 0 < k ∧ k ≤ bs.length ∧ v = BitVec.ofNat 64 k := by
  rcases h with ⟨he, -⟩ | ⟨k, hk, -, rfl, -⟩
  · exact absurd hv (isErr_not_pos he)
  · refine ⟨k, ?_, hk, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd hv (by decide)
    · exact h
omit LY J in
theorem fileAt_mv {a b : Addr} {fd u af : BitVec 32} {pos : Nat} (h : a = b) :
    fileAt a fd u af pos ⊢ fileAt b fd u af pos := h ▸ .rfl
omit LY J in
/-- An 8-byte cell is seven bytes followed by one more. -/
theorem word8_last (a : Addr) : word8 a ⊣⊢
    (∃ bs : List Byte, ⌜bs.length = 7⌝ ∗ bytesAt a rwPerm bs) ∗ ∃ b, bytesAt (a + 7) rwPerm [b] := by
  constructor
  · iintro ⟨%w, H⟩
    rw [ptsN_eq_bytes]
    ihave ⟨H1, H2⟩ := (bytesQ_split (bytesOf 8 w) 7 a).1 $$ H
    have hl : ((bytesOf 8 w).drop 7).length = 1 := by simp
    obtain ⟨b, hb⟩ : ∃ b, (bytesOf 8 w).drop 7 = [b] := by
      match h : (bytesOf 8 w).drop 7, hl with
      | [b], _ => exact ⟨b, rfl⟩
    rw [hb]
    isplitl [H1]
    · iexists ((bytesOf 8 w).take 7); isplitr
      · ipureintro; simp
      · iexact H1
    · iexists b
      ihave H2 := bytesAt_mv (b := a + 7) (by simp only [bytesOf_length]; rfl) $$ H2
      iexact H2
  · iintro ⟨⟨%bs, %hl, H1⟩, ⟨%b, H2⟩⟩
    obtain ⟨w, h⟩ := bytesOf_surj (n := 8) (bs := bs ++ [b]) (by simp [hl])
    iexists w
    rw [ptsN_eq_bytes 8 a w, h]
    iapply (bytesQ_append _ _ a).2
    isplitl [H1]
    · iexact H1
    · ihave H2 := bytesAt_mv (b := a + BitVec.ofNat 64 bs.length) (by rw [hl]; rfl) $$ H2
      iexact H2
omit LY J in
theorem bytesAt_one {a : Addr} {p : Perm} {b : Byte} : bytesAt a p [b] ⊣⊢ a ↦ₘ ⟨p, b⟩ := sep_emp
omit LY J in
/-- `fd` (as loaded by `lw`) is a regular file of `os`. -/
def FileFd (os : OS) (fd : BitVec 32) : Prop :=
  ∃ cs off, os.fds (fd.signExtend 64).toNat = some (.file cs off)
omit LY J in
/-- `os'` only differs from `os` in the state of descriptor `fd`. -/
def OnlyFd (os os' : OS) (fd : BitVec 32) : Prop :=
  os'.fs = os.fs ∧ ∀ j, j ≠ (fd.signExtend 64).toNat → os'.fds j = os.fds j
omit LY J in
/-- `os'` only differs from `os` in the offset of the regular file `fd`. -/
def SeekedFd (os os' : OS) (fd : BitVec 32) : Prop := OnlyFd os os' fd ∧ FileFd os' fd
omit LY J in
omit G in
theorem FileFd.not_out {os : OS} {fd : BitVec 32} (h : FileFd os fd) {s : Nat} :
    os.fds (fd.signExtend 64).toNat ≠ some (.out s) := by
  obtain ⟨cs, off, h⟩ := h; rw [h]; simp
omit LY J in
omit G in
/-- A `read` on the regular file `fd`: an error, or `data.length ≤ len` bytes with only `fd`'s
offset changed. -/
theorem ReadRes.file {os os' : OS} {fd : BitVec 32} {len : Nat} {v : BitVec 64} {data : List Byte}
    (hf : FileFd os fd) (h : ReadRes os (fd.signExtend 64).toNat len v data os') :
    (Sys.isErr v ∧ data = [] ∧ os' = os) ∨
      (data.length ≤ len ∧ v = BitVec.ofNat 64 data.length ∧ SeekedFd os os' fd) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨hin, -⟩ | ⟨cs, off, hcs, k, hk, hk2, -, rfl, rfl, rfl⟩
  · exact .inl ⟨h1, h2, h3⟩
  · obtain ⟨cs, off, h⟩ := hf; rw [h] at hin; cases hin
  · refine .inr ⟨by simp; omega, by simp; congr 1; omega,
      ⟨rfl, fun j hj => by simp [Sys.updFd, hj]⟩, cs, off + k, by simp [Sys.updFd]⟩
omit LY J in
/-- An 8-byte word is two 4-byte words. -/
theorem ptsN_8_split {a : Addr} {dq : DFrac} {p : Perm} (w : BitVec 64) :
    ptsN a dq p 8 w ⊣⊢ ptsN a dq p 4 (w.extractLsb' 0 32) ∗ ptsN (a + 4) dq p 4 (w.extractLsb' 32 32) := by
  rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes]
  have : bytesOf 8 w = bytesOf 4 (w.extractLsb' 0 32) ++ bytesOf 4 (w.extractLsb' 32 32) := by
    simp only [bytesOf, Nat.reduceMul, List.cons_append, List.nil_append, List.cons.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> bv_decide
  rw [this]
  exact (bytesQ_append _ _ _).trans (by simp only [bytesOf_length]; exact .rfl)
omit LY J in
/-- Two adjacent 4-byte words are one 8-byte word. -/
theorem ptsN_4_4 {a : Addr} {dq : DFrac} {p : Perm} (w1 w2 : BitVec 32) :
    ptsN a dq p 4 w1 ∗ ptsN (a + 4) dq p 4 w2 ⊢ ptsN a dq p 8 (w2 ++ w1) := by
  refine .trans ?_ (ptsN_8_split (w2 ++ w1)).2
  rw [show (w2 ++ w1).extractLsb' 0 32 = w1 by bv_decide,
    show (w2 ++ w1).extractLsb' 32 32 = w2 by bv_decide]
omit LY J in
theorem cstrQ_mv {a b : Addr} {dq : DFrac} {p : Perm} {s : List Byte} (h : a = b) :
    cstrQ a dq p s ⊢ cstrQ b dq p s := by subst h; exact .rfl
omit LY J in
/-- `fd` was free in `os` and is now a regular file of `os'`; nothing else changed. -/
def OpenedFd (os os' : OS) (fd : BitVec 32) : Prop :=
  SeekedFd os os' fd ∧ os.fds (fd.signExtend 64).toNat = none

end SafeJIT.Sep
