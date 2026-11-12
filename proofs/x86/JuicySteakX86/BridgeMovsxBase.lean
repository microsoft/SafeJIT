import JuicySteakX86.BridgeMemBase
import JuicySteakX86.BridgeGrp3Base
namespace JuicySteak.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

/-! Closer for `movsx` (`0F BE`/`0F BF`) register writes: the model's
`sign_extend`/`zero_extend` chain needs `bv_decide` after the no-REX
`default_prefixes` index is reduced. -/

macro "movsx_close" : tactic => `(tactic| (
  (try simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
    Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate,
    Sail.BitVec.length])
  (try twalk_fold)
  (try twalk_norm)
  (try twalk_fold)
  (try simp only [Functions.default_prefixes])
  (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
  simp only [vectorUpdate]; congr 1
  all_goals first | rfl | bv_decide))

end JuicySteak.X86
