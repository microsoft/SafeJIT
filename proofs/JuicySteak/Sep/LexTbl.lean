/-
`lex`'s punctuator table `puncts` (`4000f5d8`): 48 strings and a `NULL`.
-/
import JuicySteak.Sep.BinopT
import JuicySteak.Sep.CompState
import JuicySteak.Sep.Main

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The table's words. -/
def pcL : List (BitVec 64) :=
  [0x4000e090, 0x4000e4d8, 0x4000e4e0, 0x4000e518, 0x4000e490, 0x4000e498, 0x4000e4c8, 0x4000e4d0,
   0x4000e4f0, 0x4000e500, 0x4000e4a8, 0x4000e4a0, 0x4000e538, 0x4000e540, 0x4000e450, 0x4000e458,
   0x4000e460, 0x4000e468, 0x4000e470, 0x4000e478, 0x4000e480, 0x4000e488, 0x4000e508, 0x4000e510,
   0x4000e398, 0x4000e3a0, 0x4000e1e0, 0x4000e200, 0x4000e208, 0x4000e218, 0x4000e3a8, 0x4000e210,
   0x4000e548, 0x4000e2e8, 0x4000e2f0, 0x4000e520, 0x4000e528, 0x4000e530, 0x4000e4e8, 0x4000e4f8,
   0x4000e2c8, 0x4000e2d8, 0x4000e4c0, 0x4000e4b0, 0x4000e4b8, 0x4000e2e0, 0x4000e2d0, 0x4000e2f8, 0]

def pcW (i : Nat) : BitVec 64 := pcL.getD i 0

/-- The offset of entry `i`'s string in the read-only data. -/
def pcOff (i : Nat) : Nat := (pcW i).toNat - 0x4000e074

/-- Entry `i`'s string. -/
def pcS (i : Nat) : List Byte := (postText.drop (pcOff i)).takeWhile (· ≠ 0)

theorem pc_words : ∀ i < 49, (postText.drop (5476 + 8 * i)).take 8 = bytesOf 8 (pcW i) := by
  decide +kernel

theorem pc_strs : ∀ i < 48, pcW i ≠ 0 ∧ 0x4000e074#64 + BitVec.ofNat 64 (pcOff i) = pcW i ∧
    pcOff i ≤ 18560 ∧ (postText.drop (pcOff i)).take ((pcS i).length + 1) = pcS i ++ [0] ∧
    0 ∉ pcS i ∧ (pcS i).length ≤ 4 := by
  decide +kernel

theorem pc_end : pcW 48 = 0 := by decide

theorem pc_len0 : (pcS 0).length = 4 := by decide +kernel

theorem pc_w0 : pcW 0 = 0x4000e090#64 := rfl

/-- `"unexpected character '"`, `%c`, `"'"`. -/
def ucA : List Byte := cMsg "unexpected character '"

theorem uc_img : (postText.drop 60).take ((ucA ++ 37 :: [99, 39]).length + 1) = (ucA ++ 37 :: [99, 39]) ++ [0] := by
  decide +kernel

theorem uc_fmt (args : List (BitVec 64)) (h : 1 ≤ args.length) :
    ∃ mr, FmtS (ucA ++ 37 :: [99, 39]) args [] mr ∧ mr < 2 ^ 64 := by
  obtain ⟨a, args, rfl⟩ : ∃ a r, args = a :: r := by
    cases args with
    | nil => simp at h
    | cons a r => exact ⟨a, r, rfl⟩
  exact ⟨_, FmtS.lits ucA (by decide) (FmtS.dC (r := [39]) rfl (FmtS.lit _ _ _ _ _ (by decide) (FmtS.nil _))),
    by simp [ucA, cMsg]⟩

variable [G : JuicyGS] [HG : HeapGS]

omit HG in
/-- Table word `i`. -/
theorem pc_rd {pm : Perm} (i : Nat) (hi : i < 49) :
    roImg pm ⊢ ptsN (0x4000f5d8#64 + BitVec.ofNat 64 (8 * i)) .discard pm 8 (pcW i) := by
  rw [ptsN_eq_bytes, show 0x4000f5d8#64 + BitVec.ofNat 64 (8 * i) =
    0x4000e074#64 + BitVec.ofNat 64 (5476 + 8 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
  exact roImg_bytes _ _ (by rw [bytesOf_length]; exact pc_words i hi) (by omega)

/-- Entry `i`'s string. -/
theorem pc_cstr {pm : Perm} (i : Nat) (hi : i < 48) :
    roImg pm ⊢ cstrQ (pcW i) .discard pm (pcS i) :=
  have h := pc_strs i hi
  ro_cstr (pcOff i) (pcS i) _ h.2.1 h.2.2.2.1 h.2.2.1 h.2.2.2.2.1

end JuicySteak.Sep
