import JuicySteakX86.BridgeAluBase

/-! Shared helpers for the bridge lemmas with memory operands. -/
namespace JuicySteak.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

/-- A canonical 48-bit linear address (bits 63…47 all equal). Data accesses at
other addresses raise `#GP`. -/
def Canonical (a : BitVec 64) : Prop :=
  a.extractLsb' 47 17 = 0#17 ∨ a.extractLsb' 47 17 = BitVec.allOnes 17

/-! Let the discharger see through the model's extension helpers, so effective
addresses match the `Canonical` hypotheses. Kept out of `WalkSimp` so the
lemmas proved before them are unaffected. -/

@[twalk_simp] theorem sign_extend_eq {n m : Nat} (v : BitVec n) :
    Functions.sign_extend (m := m) v = v.signExtend m := rfl
@[twalk_simp] theorem zero_extend_eq {n m : Nat} (v : BitVec n) :
    Functions.zero_extend (m := m) v = v.setWidth m := rfl

@[twalk_simp] theorem shiftl_eq {n : Nat} (v : BitVec n) (k : Nat) :
    Sail.shiftl v k = v <<< k := rfl

/-- Every cached segment has base 0, so the segment chosen for a memory operand
(DS, or SS for rbp/rsp bases) does not affect the linear address. -/
@[twalk_simp] theorem segCache_base (i : Nat) :
    (#v[nullSeg, userCS, userDS, nullSeg, nullSeg, nullSeg][i]!).seg_base = 0#64 := by
  rcases i with _|_|_|_|_|_|i <;> first | rfl | (simp [getElem!_def]; rfl)

/-- `alu_close` that also understands memory write events. -/
macro "mem_close" : tactic => `(tactic| (
  (try simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
    Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate,
    Functions.juicy_access_kind, List.cons.injEq, MemEv.read.injEq, MemEv.write.injEq,
    Sail.BitVec.length])
  (try twalk_fold)
  (try twalk_norm)
  (try twalk_fold)
  (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
  all_goals first | trivial | exact HEq.rfl | (and_intros <;> first | trivial | exact HEq.rfl | bv_decide)))

/-- Like `mem_close`, but for a register write whose value needs `bv_decide`
after normalisation (e.g. 32-bit `lea`'s truncated address): normalise first,
then strip `vectorUpdate`/`set!`. -/
macro "mem_close_upd" : tactic => `(tactic| (
  (try simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
    Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate,
    Sail.BitVec.length])
  (try twalk_fold)
  (try twalk_norm)
  (try twalk_fold)
  (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
  simp only [vectorUpdate]; congr 1; bv_decide))

end JuicySteak.X86
