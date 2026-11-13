import SafeJIT.Jit.Put

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The `fix` array as a list of words. -/
def fixWords (F : List (Nat × Nat)) : List W := F.flatMap fun e => [BitVec.ofNat 32 e.1, BitVec.ofNat 32 e.2]

theorem fixWords_length (F : List (Nat × Nat)) : (fixWords F).length = 2 * F.length := by
  induction F with
  | nil => rfl
  | cons e F ih => simp [fixWords] at *; omega

theorem fixWords_append (F : List (Nat × Nat)) (a t : Nat) :
    fixWords (F ++ [(a, t)]) = fixWords F ++ [BitVec.ofNat 32 a] ++ [BitVec.ofNat 32 t] := by
  simp [fixWords]

variable [G : EngineGS]

/-- `fix`/`nfix`/`cap_fix` of the `struct J` at `j`. -/
def jFix (j : Addr) (F : List (Nat × Nat)) : IP := iprop(∃ (p : Addr) (cap : Nat) (rest : List Byte),
  ⌜F.length ≤ cap ∧ cap ≤ max 64 (2 * F.length) ∧ F.length < 2 ^ 28 ∧
    (codeBytes (fixWords F) ++ rest).length = 8 * cap⌝ ∗
  ptsN (j + 32#64) (.own 1) rwPerm 8 p ∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) ∗
  ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ oldBlk p (codeBytes (fixWords F) ++ rest))

/-- Open the two free words after `ws` in a buffer. -/
theorem code_ext2 (ws : List W) (rest : List Byte) (b : Addr) (hr : 8 ≤ rest.length) :
    bytesAt b rwPerm (codeBytes ws ++ rest) ⊢
      (∃ v : BitVec (8 * 4), ptsN (b + BitVec.ofNat 64 (4 * ws.length)) (.own 1) rwPerm 4 v) ∗
      (∃ v : BitVec (8 * 4), ptsN (b + BitVec.ofNat 64 (4 * ws.length) + 4#64) (.own 1) rwPerm 4 v) ∗
      (∀ w1 : W, ∀ w2 : W, ptsN (b + BitVec.ofNat 64 (4 * ws.length)) (.own 1) rwPerm 4 w1 -∗
        ptsN (b + BitVec.ofNat 64 (4 * ws.length) + 4#64) (.own 1) rwPerm 4 w2 -∗
        bytesAt b rwPerm (codeBytes (ws ++ [w1, w2]) ++ rest.drop 8)) := by
  obtain ⟨v1, hv1⟩ := bytesOf_surj (n := 4) (bs := rest.take 4) (by simp; omega)
  obtain ⟨v2, hv2⟩ := bytesOf_surj (n := 4) (bs := (rest.drop 4).take 4) (by simp; omega)
  have e : rest = bytesOf 4 v1 ++ (bytesOf 4 v2 ++ rest.drop 8) := by
    rw [hv1, hv2, show rest.drop 8 = (rest.drop 4).drop 4 by simp [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  have e2 : ∀ w1 w2 : W, codeBytes (ws ++ [w1, w2]) ++ rest.drop 8 =
      codeBytes ws ++ (bytesOf 4 w1 ++ (bytesOf 4 w2 ++ rest.drop 8)) := by
    intro w1 w2; simp [codeBytes, List.append_assoc]
  iintro H
  have conv : ∀ a, bytesAt a rwPerm rest ⊢
      bytesAt a rwPerm (bytesOf 4 v1 ++ (bytesOf 4 v2 ++ rest.drop 8)) := fun a => by
    (rw [← e]) <;> exact .rfl
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ b).1 $$ H
  ihave H2 := conv _ $$ H2
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  ihave ⟨H3, H4⟩ := (bytesQ_append _ _ _).1 $$ H3
  rw [← ptsN_eq_bytes, ← ptsN_eq_bytes, codeBytes_length]
  isplitl [H2]; · iexists v1; iexact H2
  isplitl [H3]; · iexists v2; iapply ptsN_mv (by simp) $$ H3
  iintro %w1 %w2 Hw1 Hw2
  rw [e2 w1 w2]
  iapply (bytesQ_append _ _ b).2
  iframe H1
  iapply (bytesQ_append _ _ _).2
  rw [codeBytes_length, ← ptsN_eq_bytes]
  iframe Hw1
  iapply (bytesQ_append _ _ _).2
  rw [← ptsN_eq_bytes]
  isplitl [Hw2]; · iapply ptsN_mv (by simp) $$ Hw2
  have bmv : ∀ a a' : Addr, a = a' → bytesAt a rwPerm (rest.drop 8) ⊢ bytesAt a' rwPerm (rest.drop 8) :=
    fun _ _ h => h ▸ .rfl
  iapply bmv _ _ (by simp) $$ H4

/-- Open the `fix` block at the free entry `F.length`. -/
theorem fix_open {j p : Addr} {F : List (Nat × Nat)} {rest : List Byte} {cap : Nat}
    (hlt : F.length < cap) (hc : cap ≤ max 64 (2 * (F.length + 1))) (hF : F.length + 1 < 2 ^ 28)
    (hL : (codeBytes (fixWords F) ++ rest).length = 8 * cap) :
    ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ ptsN (j + 32#64) (.own 1) rwPerm 8 p ∗
      mblock p (8 * cap) (codeBytes (fixWords F) ++ rest) ⊢
    ⌜p.toNat % 16 = 0⌝ ∗
      (∃ v, ptsN (p + BitVec.ofNat 64 (8 * F.length)) (.own 1) rwPerm 4 v) ∗
      (∃ v, ptsN (p + BitVec.ofNat 64 (8 * F.length) + 4#64) (.own 1) rwPerm 4 v) ∗
      (∀ a : Nat, ∀ t : Nat, ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (F.length + 1)) -∗
        ptsN (p + BitVec.ofNat 64 (8 * F.length)) (.own 1) rwPerm 4 (BitVec.ofNat 32 a) -∗
        ptsN (p + BitVec.ofNat 64 (8 * F.length) + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t) -∗
        jFix j (F ++ [(a, t)])) := by
  have hr : 8 ≤ rest.length := by
    rw [List.length_append, codeBytes_length, fixWords_length] at hL; omega
  have h4 : 4 * (fixWords F).length = 8 * F.length := by rw [fixWords_length]; omega
  iintro ⟨Hcap, Hp, Hm⟩
  unfold mblock
  icases Hm with ⟨%hm, Hm1, Hm2, Hb⟩
  ihave ⟨Ha, Hb2, Hk⟩ := code_ext2 (fixWords F) rest p hr $$ Hb
  rw [h4]
  isplitr; · ipureintro; exact hm.1
  iframe Ha; iframe Hb2
  iintro %a %t Hn Ha Hb2
  unfold jFix
  iexists p; iexists cap; iexists rest.drop 8
  have hL2 : (codeBytes (fixWords (F ++ [(a, t)])) ++ rest.drop 8).length = 8 * cap := by
    simp only [List.length_append, codeBytes_length, fixWords_length, List.length_drop,
      List.length_singleton] at hL ⊢; omega
  isplitr
  · ipureintro; refine ⟨by simp; omega, by simp; omega, by simp; omega, hL2⟩
  iframe Hp
  rw [show (F ++ [(a, t)]).length = F.length + 1 by simp]
  iframe Hn; iframe Hcap
  unfold oldBlk mblock
  iright
  rw [hL2]
  isplitr; · ipureintro; exact ⟨hm.1, hm.2.1, hm.2.2.1, rfl⟩
  iframe Hm1; iframe Hm2
  rw [fixWords_append, List.append_assoc, List.singleton_append]
  iapply Hk $$ Ha Hb2

theorem shl3 (n : Nat) : BitVec.ofNat 64 n <<< 3#6 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem slliw64 {n : Nat} (hn : n < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) <<< 1#5) = BitVec.ofNat 64 (2 * n) := by
  rw [← sext_ofNat (show n < 2 ^ 31 by omega)]; exact slliw_ofNat hn

end SafeJIT.Jit
