import SafeJIT.Holds
import SafeJIT.Sep.Intf.GcMark

/-! The interface of `SafeJIT.Sep.GcRoots`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

omit HG in
theorem ptsN_at {a b : Addr} {dq : DFrac} {p : Perm} {n : Nat} {w : BitVec (8 * n)} (h : a = b) :
    ptsN a dq p n w ⊢ ptsN b dq p n w := h ▸ .rfl
/-- The VM-stack loop at `0x400045e0`: marks every value of `Rs`, which lies at `s0`. -/
spec_theorem gc_stk_loop {M : MemF Kind} {L FS : List Addr} {f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} (hok : GcOk M L FS) : ∀ (Rs : List (BitVec 64)) (y : Nat → BitVec 64) (S T : List Addr),
    Rs ≠ [] → y 0 = 0 → y 3 = gpAddr → (y 2).toNat % 16 = 0 →
    y 9 = y 8 + BitVec.ofNat 64 (8 * Rs.length) → (y 8).toNat + 8 * Rs.length < 2 ^ 64 → (y 8).toNat % 8 = 0 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ vstk (y 8) Rs -∗ slots (y 2 - 192) 24 -∗ allocW -∗
      markSt M L S T none -∗
      (∀ y' S' T', ⌜Clobbers y y' (1 :: 8 :: callerSaved) ∧ y' 8 = y 9 ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ v ∈ Rs, MarkedV M S' v⌝ -∗
        vstk (y 8) Rs -∗ slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run ⟨0x40004ac4#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004ab4#64, y, f⟩) {{ Φ }}

omit HG in
theorem words_cons_iff {dq : DFrac} {p : Perm} (a : Addr) (w : BitVec 64) (ws : List (BitVec 64)) :
    bytesQ a dq p (wordsBytes (w :: ws)) ⊣⊢ ptsN a dq p 8 w ∗ bytesQ (a + 8) dq p (wordsBytes ws) := by
  unfold wordsBytes
  rw [List.flatMap_cons, ptsN_eq_bytes]
  have := bytesQ_append (a := a) (dq := dq) (p := p) (bytesOf 8 w) (ws.flatMap fun w => bytesOf 8 w)
  rw [bytesOf_length] at this; exact this
/-- Words with valid values are a `vstk`. -/
theorem vstk_words : ∀ (a : Addr) (vs : List (BitVec 64)),
    bytesQ a (.own 1) rwPerm (wordsBytes vs) ∗ □ ([∗list] v ∈ vs, valOk v) ⊣⊢ vstk a vs
  | a, [] => by
    simp only [vstk, wordsBytes, List.flatMap_nil, bytesQ_nil]
    constructor
    · iintro ⟨-, -⟩; iempintro
    · iintro -; isplitl []; · iempintro
      imodintro; iempintro
  | a, v :: vs => by
    simp only [vstk]
    constructor
    · iintro ⟨Hb, #Hv, #Hvs⟩
      ihave ⟨Hp, Hr⟩ := (words_cons_iff a v vs).1 $$ Hb
      iframe Hp Hv; iapply (vstk_words (a + 8) vs).1; iframe Hr Hvs
    · iintro ⟨Hp, #Hv, Hr⟩
      ihave ⟨Hr, #Hvs⟩ := (vstk_words (a + 8) vs).2 $$ Hr
      isplitl [Hp Hr]
      · iapply (words_cons_iff a v vs).2; iframe Hp Hr
      imodintro; iframe Hv Hvs
/-- The globals loop at `0x40004600`: marks every value of `Rs`, which lies at `s0`. -/
spec_theorem gc_glob_loop {M : MemF Kind} {L FS : List Addr} {f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} (hok : GcOk M L FS) : ∀ (Rs : List (BitVec 64)) (y : Nat → BitVec 64) (S T : List Addr),
    Rs ≠ [] → y 0 = 0 → y 3 = gpAddr → (y 2).toNat % 16 = 0 →
    y 9 = y 8 + BitVec.ofNat 64 (8 * Rs.length) → (y 8).toNat + 8 * Rs.length < 2 ^ 64 → (y 8).toNat % 8 = 0 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ vstk (y 8) Rs -∗ slots (y 2 - 192) 24 -∗ allocW -∗
      markSt M L S T none -∗
      (∀ y' S' T', ⌜Clobbers y y' (1 :: 8 :: callerSaved) ∧ y' 8 = y 9 ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ v ∈ Rs, MarkedV M S' v⌝ -∗
        vstk (y 8) Rs -∗ slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run ⟨0x40004ae4#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004ad4#64, y, f⟩) {{ Φ }}

omit HG in
theorem fnReg_nil {c : Addr} : fnReg c [] ⊢ ⌜c = 0⌝ := by rw [fnReg]
omit HG in
theorem fnReg_ne {c : Addr} {g : Addr} {fs : List Addr} : fnReg c (g :: fs) ⊢ ⌜c ≠ 0⌝ := by
  rw [fnReg]; iintro ⟨%c', %h, -⟩; ipureintro; exact h.1
/-- The loop over the function registry at `0x40004618`, from the cell `s1`, listing `FS'`. -/
spec_theorem gc_reg_loop {M : MemF Kind} {L FS : List Addr} {f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} (hok : GcOk M L FS) : ∀ (FS' : List Addr) (y : Nat → BitVec 64) (S T : List Addr),
    FS' ≠ [] → y 0 = 0 → y 3 = gpAddr → (y 2).toNat % 16 = 0 →
    (∀ g ∈ FS', ∃ fi, get? M g = some (.fn fi)) →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnReg (y 9) FS' -∗ slots (y 2 - 192) 24 -∗ allocW -∗
      markSt M L S T none -∗
      (∀ y' S' T', ⌜Clobbers y y' (1 :: 8 :: 9 :: callerSaved) ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ g ∈ FS', ∀ fi, get? M g = some (.fn fi) → ∀ v ∈ fi.consts, MarkedV M S' v⌝ -∗
        slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S' T' none -∗
        WP (AExpr.run ⟨0x40004b2c#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004aec#64, y, f⟩) {{ Φ }}

end SafeJIT.Sep
