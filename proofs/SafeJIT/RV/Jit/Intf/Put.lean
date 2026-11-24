import SafeJIT.Holds
import SafeJIT.RV.Jit.Size
import SafeJIT.RV.Jit.Intf.Dispatch

/-! The interface of `SafeJIT.Jit.Put`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# The JIT compiler's code buffer: `put`
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of a list of instruction words. -/
def codeBytes (ws : List W) : List Byte := ws.flatMap (bytesOf 4)
theorem codeBytes_length (ws : List W) : (codeBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [codeBytes, List.flatMap_cons, List.length_append, bytesOf_length] at ih ⊢; rw [ih]; simp; omega
theorem codeBytes_append (ws vs : List W) : codeBytes (ws ++ vs) = codeBytes ws ++ codeBytes vs := by
  simp [codeBytes]
theorem shl2 (n : Nat) : BitVec.ofNat 64 n <<< 2#6 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
theorem sext_ofNat {a : Nat} (ha : a < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 a := by
  have e : ∀ v : BitVec 32, v < 0x80000000#32 → BitVec.signExtend 64 v = BitVec.setWidth 64 v := by
    intro v hv; bv_decide
  rw [e _ (by apply BitVec.lt_def.2; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega
theorem sext_ofNat_inj {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31)
    (h : BitVec.signExtend 64 (BitVec.ofNat 32 a) = BitVec.signExtend 64 (BitVec.ofNat 32 b)) : a = b := by
  rw [sext_ofNat ha, sext_ofNat hb] at h
  have := congrArg BitVec.toNat h; simp at this; omega
theorem slliw_ofNat {n : Nat} (hn : n < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 n)) <<< 1#5) =
      BitVec.ofNat 64 (2 * n) := by
  have e : ∀ v : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v) = v := by intro v; bv_decide
  rw [e, show BitVec.ofNat 32 n <<< 1#5 = BitVec.ofNat 32 (2 * n) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega]
  exact sext_ofNat (by omega)
theorem sext_ofNat_ne {n : Nat} (hn : n < 2 ^ 31) (h : ¬BitVec.signExtend 64 (BitVec.ofNat 32 n) = 0) :
    n ≠ 0 := by
  rintro rfl; exact h (by decide)
variable [G : EngineGS]

/-- The code buffer of the `struct J` at `j` (`buf`, `len`, `cap`), holding the words `ws`. -/
def jBuf (j : Addr) (ws : List W) : IP := iprop(∃ (b : Addr) (cap : Nat) (rest : List Byte),
  ⌜ws.length ≤ cap ∧ cap ≤ max 1024 (2 * ws.length) ∧ ws.length < 2 ^ 28 ∧
    (codeBytes ws ++ rest).length = 4 * cap⌝ ∗
  ptsN (j + 8#64) (.own 1) rwPerm 8 b ∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ws.length) ∗
  ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ oldBlk b (codeBytes ws ++ rest))
/-- Store the next word into the free part of the buffer. -/
theorem code_ext (ws : List W) (rest : List Byte) (b : Addr) (hr : 4 ≤ rest.length) :
    bytesAt b rwPerm (codeBytes ws ++ rest) ⊢
      (∃ v : BitVec (8 * 4), ptsN (b + BitVec.ofNat 64 (4 * ws.length)) (.own 1) rwPerm 4 v) ∗
      (∀ w : W, ptsN (b + BitVec.ofNat 64 (4 * ws.length)) (.own 1) rwPerm 4 w -∗
        bytesAt b rwPerm (codeBytes (ws ++ [w]) ++ rest.drop 4)) := by
  obtain ⟨v, hv⟩ := bytesOf_surj (n := 4) (bs := rest.take 4) (by simp; omega)
  have e : rest = bytesOf 4 v ++ rest.drop 4 := by rw [hv, List.take_append_drop]
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ b).1 $$ H
  rw [e]
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [← ptsN_eq_bytes, codeBytes_length]
  isplitl [H2]; · iexists v; iexact H2
  iintro %w Hw
  rw [codeBytes_append, List.append_assoc, ← e]
  iapply (bytesQ_append _ _ b).2
  iframe H1
  iapply (bytesQ_append _ _ _).2
  rw [codeBytes_length, show codeBytes [w] = bytesOf 4 w by simp [codeBytes], ← ptsN_eq_bytes]
  iframe Hw
  simp only [bytesOf_length]
  iexact H3
/-- Close the code buffer after a `put`. -/
theorem jBuf_close {j b : Addr} {ws : List W} {bs : List Byte} {cap : Nat} (w : W)
    (h1 : ws.length + 1 ≤ cap) (h2 : cap ≤ max 1024 (2 * (ws.length + 1))) (h3 : ws.length + 1 < 2 ^ 28)
    (h4 : (codeBytes (ws ++ [w]) ++ bs).length = 4 * cap)
    (hm : b.toNat % 16 = 0 ∧ 16 ≤ b.toNat ∧ b.toNat + 4 * cap < 2 ^ 64) :
    ptsN (j + 8#64) (.own 1) rwPerm 8 b ∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (ws.length + 1)) ∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗
      ptsN (b - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (4 * cap)) ∗ mpad b (4 * cap) ∗
      bytesAt b rwPerm (codeBytes (ws ++ [w]) ++ bs) ⊢ jBuf j (ws ++ [w]) := by
  iintro ⟨Hbp, Hlen, Hcap, Hm1, Hm2, Hb⟩
  unfold jBuf oldBlk mblock
  iexists b; iexists cap; iexists bs
  rw [show (ws ++ [w]).length = ws.length + 1 by simp, h4]
  isplitr
  · ipureintro; exact ⟨by omega, by omega, by omega, rfl⟩
  iframe Hbp; iframe Hlen; iframe Hcap; iright
  isplitr
  · ipureintro; exact ⟨hm.1, hm.2.1, hm.2.2, rfl⟩
  iframe Hm1; iframe Hm2; iexact Hb
/-- The continuation of `put(j, insn)`. -/
abbrev putK (x f : Nat → BitVec 64) (os : OS) (ws : List W) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 192) 24 -∗ osIs os -∗ stdStreams os -∗
    errno -∗ allocInv -∗ jBuf (x 10) (ws ++ [(x 11).setWidth 32]) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `put(j, insn)` (`40005100`): append `insn` to the code buffer, growing it if full. -/
spec_theorem put_bin {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (hl : ws.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 192) 24 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ jBuf (x 10) ws -∗ putK x f os ws Φ -∗ WP (AExpr.run ⟨&put#64, x, f⟩) {{ Φ }}

end SafeJIT.Jit
