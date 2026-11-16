import SafeJITX86.Sep.Intf.Bignum
import SafeJITX86.Sep.Lemmas
import SafeJITX86.Bridges

/-! Helpers for the proofs of `strtod`'s bignum routines (`SafeJITX86.Sep.Bignum*`):
access to the limbs of a `bn` and 4-byte loads and stores. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false

/-- Limb `i` of the limb bytes `ds`. -/
def limb (ds : List Byte) (i : Nat) (h : 4 * i + 4 ≤ ds.length) : BitVec (8 * 4) :=
  wordOf ((ds.drop (4 * i)).take 4) |>.cast (by simp; omega)

/-- `ds` with limb `i` replaced by `w`. -/
def setLimb (ds : List Byte) (i : Nat) (w : BitVec (8 * 4)) : List Byte :=
  ds.take (4 * i) ++ bytesOf 4 w ++ ds.drop (4 * i + 4)

@[simp] theorem setLimb_length {ds : List Byte} {i : Nat} {w : BitVec (8 * 4)}
    (h : 4 * i + 4 ≤ ds.length) : (setLimb ds i w).length = ds.length :=
  bytes_set_word ds (4 * i) 4 w h

theorem leBytes_bytesOf4 (w : BitVec (8 * 4)) : leBytes 4 (fun j => (bytesOf 4 w).getD j 0) = w := by
  have key : ∀ w : BitVec 32, leBytes 4 (fun j => (bytesOf 4 w).getD j 0) = w := by
    intro w; simp [bytesOf, leBytes]; bv_decide
  exact key w

/-- A 4-byte word held at `a` loads. -/
theorem Holds.load4 {μ : Mem} {a : Addr} {p : Perm} {w : BitVec (8 * 4)} (h : Holds μ a p (bytesOf 4 w))
    (hw : a.toNat + (bytesOf 4 w).length < 2 ^ 64) : μ.load a 4 = some w := by
  have := h.load hw (n := 4) (off := 0) (by simp)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.zero_add] at this
  exact this.trans (congrArg some (leBytes_bytesOf4 w))

theorem leBytes_bytesOf8 (w : BitVec (8 * 8)) : leBytes 8 (fun j => (bytesOf 8 w).getD j 0) = w := by
  have key : ∀ w : BitVec 64, leBytes 8 (fun j => (bytesOf 8 w).getD j 0) = w := by
    intro w; simp [bytesOf, leBytes]; bv_decide
  exact key w

/-- An 8-byte word held at `a` loads. -/
theorem Holds.load8' {μ : Mem} {a : Addr} {p : Perm} {w : BitVec (8 * 8)} (h : Holds μ a p (bytesOf 8 w))
    (hw : a.toNat + (bytesOf 8 w).length < 2 ^ 64) : μ.load a 8 = some w := by
  have := h.load hw (n := 8) (off := 0) (by simp)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.zero_add] at this
  exact this.trans (congrArg some (leBytes_bytesOf8 w))

set_option hygiene false in
/-- The side conditions of an `n`-byte store to owned bytes `bytesOf n w` (`n` = 4, 8). -/
macro "wstore " n:num : tactic => `(tactic| (
  · simpa using (huser 0 (by simp)).canonical
  · simpa using hdat.readable hfit rfl (n := $n) (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (n := $n) (off := 0) (by simp)
  · exact writes_store _
  · exact hdat.store (n := $n) (by simp) (by decide) _))

variable [G : EngineGS]

/-- Read/write access to limb `i`. -/
theorem limb_acc {a : Addr} (ds : List Byte) (i : Nat) (h : 4 * i + 4 ≤ ds.length) :
    bytesAt a rwPerm ds ⊢ ptsN (a + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 (limb ds i h) ∗
      (∀ w, ptsN (a + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗ bytesAt a rwPerm (setLimb ds i w)) := by
  iintro H
  ihave ⟨H1, Hw, H2⟩ := (bytes_word ds (4 * i) 4 a h).1 $$ H
  isplitl [Hw]; · unfold limb; iexact Hw
  iintro %w Hw
  unfold setLimb
  iapply (bytesQ_set_word ds (4 * i) 4 a w h).1
  isplitl [H1]; · iexact H1
  isplitl [Hw]; · iexact Hw
  iexact H2

/-- Packed limbs of a `bn` at `a`. -/
abbrev limbs (a : Addr) : IP := iprop(∃ ds : List Byte, ⌜ds.length = 512⌝ ∗ bytesAt a rwPerm ds)

/-- Read/write access to limb `i < 128` of packed limbs. -/
theorem limbs_acc {a : Addr} (i : Nat) (hi : i < 128) :
    limbs a ⊢ (∃ w, ptsN (a + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w) ∗
      (∀ w, ptsN (a + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 w -∗ limbs a) := by
  iintro ⟨%ds, %hl, HD⟩
  ihave ⟨H0, HW⟩ := limb_acc ds i (by omega) $$ HD
  isplitl [H0]; · iexists _; iexact H0
  iintro %w Hw
  ihave HD := HW $$ %w Hw
  iexists _; isplitr; · ipureintro; rw [setLimb_length (ds := ds) (i := i) (w := w) (by omega)]; exact hl
  iexact HD

/-- Read/write access to the `n`-byte word at offset `off` of packed limbs. -/
theorem limbs_word {a b : Addr} (off n : Nat) (h : off + n ≤ 512) (hb : b = a + BitVec.ofNat 64 off) :
    limbs a ⊢ (∃ w, ptsN b (.own 1) rwPerm n w) ∗ (∀ w, ptsN b (.own 1) rwPerm n w -∗ limbs a) := by
  subst hb
  iintro ⟨%ds, %hl, HD⟩
  ihave ⟨H1, Hw, H2⟩ := (bytes_word ds off n a (by omega)).1 $$ HD
  isplitl [Hw]; · iexists _; iexact Hw
  iintro %w Hw
  iexists (ds.take off ++ bytesOf n w ++ ds.drop (off + n))
  isplitr; · ipureintro; rw [bytes_set_word ds off n w (by omega)]; exact hl
  iapply (bytesQ_set_word ds off n a w (by omega)).1
  isplitl [H1]; · iexact H1
  isplitl [Hw]; · iexact Hw
  iexact H2

/-- The callee-saved registers of `G` are those of `Gr`. -/
def Keep (Gr G : Vector (BitVec 64) 16) : Prop := ∀ i ∈ calleeSaved, G[i]! = Gr[i]!

theorem keep_set {Gr G : Vector (BitVec 64) 16} {j : Nat} (v : BitVec 64) (h : Keep Gr G)
    (hj : j ∉ calleeSaved := by decide) : Keep Gr (G.set! j v) := by
  intro i hi
  rw [vector_set!_getElem!_ne _ _ _ _ (by rintro rfl; exact hj hi)]
  exact h i hi

theorem keep_refl (Gr : Vector (BitVec 64) 16) : Keep Gr Gr := fun _ _ => rfl

set_option hygiene false in
/-- `Keep Gr (f .GPR)` from `hgpr` and `hcs : Keep Gr G0`. -/
macro "keep" : tactic => `(tactic| (
  rw [hgpr]; repeat (first | refine keep_set _ ?_ | exact hcs | exact keep_refl _)))

set_option hygiene false in
/-- A register of `f` from `hgpr`. -/
macro "rg" : tactic => `(tactic| (
  rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

set_option hygiene false in
/-- The `XRet` of a function returning after `ret`, with `hcs : Keep Gr G0`. -/
macro "xret_k" : tactic => `(tactic| (
  refine ⟨hcfg, hrip, ?_, ?_⟩
  · rg
  · intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rg; try exact hcs _ (by decide))))

set_option hygiene false in
/-- The side conditions of an `n`-byte load from owned bytes `bytesOf n w` (`n` = 4, 8). -/
macro "wload " n:num : tactic => `(tactic| (
  · simpa using (huser 0 (by simp)).canonical
  · first | exact hdat.load4 hfit | exact hdat.load8' hfit
  · simpa using hdat.readable hfit rfl (n := $n) (off := 0) (by simp)))

/-- The packed limb count of a `bn` at `a`. -/
abbrev cnt (a : Addr) : IP :=
  iprop(∃ k : BitVec (8 * 4), ⌜k.toNat ≤ 128⌝ ∗ ptsN (a + 512) (.own 1) rwPerm 4 k)

theorem shl2_ofNat {j : Nat} (h : j < 2 ^ 62) : BitVec.ofNat 64 j <<< 2#2 = BitVec.ofNat 64 (4 * j) := by
  apply BitVec.eq_of_toNat_eq
  have : j < 2 ^ 64 := by omega
  have : 4 * j < 2 ^ 64 := by omega
  simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt, *]; omega

theorem toNat_le128 {x : BitVec 32} (h : x ≤ 128#32) : x.toNat ≤ 128 := by
  rw [BitVec.le_def] at h; simpa using h

/-- Reassemble a `bn`. -/
theorem bn_pack {a : Addr} {v : BitVec (8 * 4)} (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64)
    (hv : v.toNat ≤ 128) : ⊢ limbs a -∗ bytesAt (a + 512) rwPerm (bytesOf 4 v) -∗ bnAt a := by
  iintro HL HN
  isplitr; · ipureintro; exact ha
  isplitl [HL]; · iexact HL
  iexists v; isplitr; · ipureintro; exact hv
  rw [ptsN_eq_bytes]; iexact HN

/-- Reassemble a `bn` from its limbs and count. -/
theorem bn_pack' {a : Addr} (ha : a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64) :
    ⊢ limbs a -∗ cnt a -∗ bnAt a := by
  iintro HL HN
  isplitr; · ipureintro; exact ha
  isplitl [HL]; · iexact HL
  iexact HN

set_option hygiene false in
/-- `ret` to `ra` from the return-address slot `Hr`, with `hpr'` its readability. -/
macro "xret" : tactic => `(tactic| (
  xstep Hc with Hr (v := ra)
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])))

set_option hygiene false in
/-- The `XRet` of a function returning after `ret`, `hgpr` describing its registers. -/
macro "xret_ok" : tactic => `(tactic| (
  refine ⟨hcfg, hrip, ?_, ?_⟩
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  · intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])))

end SafeJIT.X86.Sep
