import JuicySteakX86.BridgeAluBase
namespace JuicySteak.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

/-! Helpers for 8-bit register operands (`read_gpr_ref`). Kept out of
`BridgeAluBase` so that other walks keep their current `twalk_simp` set. -/

/-- The low byte of register `i`, read as `read_gpr_ref` does it: at index
type `gpr_idx`. `gpr_idx` is reducible, so simp can't rewrite it to `Nat`, but
`bv_decide` would treat a `Nat`-indexed read as a different atom. -/
def gpr8 (f : Regs) (i : Nat) : BitVec 8 :=
  (@getElem! (RegisterType GPR) gpr_idx (BitVec 64) _ _ _ (f GPR) i).setWidth 8

/-- The high byte (bits 15..8) of register `i`, as `read_gpr_ref` reads
`AH`..`BH` (`r/m` 4-7 without REX, `i` = `r/m` - 4). -/
def gpr8h (f : Regs) (i : Nat) : BitVec 8 :=
  (@getElem! (Vector (BitVec 64) 16) Nat (BitVec 64) _ _ _ (f GPR) i).extractLsb' 8 8

/-- `read_gpr_ref` indexes `AH`..`BH` with the `Int` difference `idx -i 4`. -/
theorem getElem!_int_sub4 {α} [Inhabited α] {k : Nat} (v : Vector α k) (n : Nat) :
    (GetElem?.getElem! v ((n : Int) - 4) : α) = (GetElem?.getElem! v (n - 4 : Nat) : α) := by
  unfold instGetElem?IntToNatOfNat_sail
  simp only [getElem!_def]
  rw [show ((n : Int) - 4).toNat = n - 4 by omega]
  cases v[n - 4]? <;> rfl

/-- The `AH`..`BH` test on the `reg` field (no REX) needs the plain index. -/
@[twalk_simp] theorem idx_reg_walk (b : BitVec 8) :
    (Functions.modrm_reg b (Functions.default_prefixes ())).gpr_idx = (b.extractLsb' 3 3).toNat := by
  simpa [Functions.sail_mask, Sail.BitVec.truncate] using idx_reg b

end JuicySteak.X86
