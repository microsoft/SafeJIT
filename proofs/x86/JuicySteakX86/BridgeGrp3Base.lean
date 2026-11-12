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

/-- The `AH`..`BH` test on the `reg` field (no REX) needs the plain index. -/
@[twalk_simp] theorem idx_reg_walk (b : BitVec 8) :
    (Functions.modrm_reg b (Functions.default_prefixes ())).gpr_idx = (b.extractLsb' 3 3).toNat := by
  simpa [Functions.sail_mask, Sail.BitVec.truncate] using idx_reg b

end JuicySteak.X86
