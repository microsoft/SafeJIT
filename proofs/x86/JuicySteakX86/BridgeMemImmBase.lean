import JuicySteakX86.BridgeMemBase

/-! Helpers for the bridge lemmas that store an immediate to memory. -/
namespace JuicySteak.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

/-- `mem_close` for stores of an immediate. The stored value is a same-width
`signExtend`, which the normalisation leaves under an `HEq` that `bv_decide`
can't handle, so such conjuncts go through `heq_of_eq`. -/
macro "memi_close" : tactic => `(tactic| (
  (try simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
    Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate,
    Functions.juicy_access_kind, List.cons.injEq, MemEv.read.injEq, MemEv.write.injEq,
    Sail.BitVec.length])
  (try twalk_fold)
  (try twalk_norm)
  (try twalk_fold)
  (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
  all_goals first | trivial | exact HEq.rfl | (and_intros <;> first | trivial | exact HEq.rfl | bv_decide |
    (apply heq_of_eq; bv_decide))))

end JuicySteak.X86
