import SafeJIT.X86.BridgeMemImmBase

/-! Helpers for the bridge lemmas of ALU instructions with a memory operand. -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

/-! A read-modify-write accesses memory twice. Before each access the model
asks whether the segment is FS/GS (whose base comes from the segment cache).
Without these lemmas the discharger leaves that undecided, and in the
impossible FS/GS branch it then "decides" the canonical check from the
contradiction and walks into the fault path. -/

@[twalk_simp] theorem resolve_seg_default (s : Nat) :
    Functions.resolve_seg (Functions.default_prefixes ()) s = s := rfl

@[twalk_simp] theorem default_prefixes_seg_override :
    (Functions.default_prefixes ()).seg_override = none := rfl

/-- REX-prefixed instructions use a record literal for the prefixes. -/
@[twalk_simp] theorem resolve_seg_none (p : Prefixes) (s : Nat) (h : p.seg_override = none) :
    Functions.resolve_seg p s = s := by
  unfold Functions.resolve_seg; rw [h]

@[twalk_simp] theorem base_default_seg_ne_FS (x : BitVec 3) (m : Nat) (p : Prefixes) :
    (Functions.base_default_seg x m p != Functions.FS) = true := by
  unfold Functions.base_default_seg; split <;> decide

@[twalk_simp] theorem base_default_seg_ne_GS (x : BitVec 3) (m : Nat) (p : Prefixes) :
    (Functions.base_default_seg x m p != Functions.GS) = true := by
  unfold Functions.base_default_seg; split <;> decide

/-- The model's group-1 opcode selector has width `5 - 3 + 1`, which simp
cannot fold (it is a dependent argument); identify it with the `hop`/`hcmp` form. -/
@[twalk_simp] theorem group1_op_reg (b : BitVec 8) :
    Functions.group1_op (BitVec.extractLsb' 3 (5 - 3 + 1) b).toNat =
      Functions.group1_op (b.extractLsb' 3 3).toNat := rfl

/-- One conjunct of an ALU leaf goal. -/
macro "alum_leaf" : tactic => `(tactic|
  first | trivial | exact HEq.rfl | bv_decide_ac | (apply heq_of_eq; bv_decide_ac) | (congr 1 <;> bv_decide_ac))

/-- `memi_close` that also closes `compute_PF x = compute_PF y` goals, whose
arguments the normalisation can leave in different forms (`compute_PF` is
opaque to `bv_decide`). -/
macro "alum_close" : tactic => `(tactic| (
  (try simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
    Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate,
    Functions.juicy_access_kind, List.cons.injEq, MemEv.read.injEq, MemEv.write.injEq,
    Sail.BitVec.length])
  (try twalk_fold)
  (try twalk_norm)
  (try twalk_fold)
  (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
  all_goals first | trivial | exact HEq.rfl | (and_intros <;> alum_leaf)))

end SafeJIT.X86
