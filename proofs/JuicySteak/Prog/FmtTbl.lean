import JuicySteak.Prog.FmtE
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! # `__fmt`'s jump tables in `.rodata` -/

/-- The little-endian word at `.rodata` offset `j`. -/
def roW (j : Nat) : BitVec 32 :=
  postText.getD (j + 3) 0 ++ postText.getD (j + 2) 0 ++ postText.getD (j + 1) 0 ++ postText.getD j 0

theorem app4 (b0 b1 b2 b3 : BitVec 8) : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 8 = b0 ∧
    (b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 8 = b1 ∧ (b3 ++ b2 ++ b1 ++ b0).extractLsb' 16 8 = b2 ∧
    (b3 ++ b2 ++ b1 ++ b0).extractLsb' 24 8 = b3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem rodata_w4 {ν : Mem} (hs : textSegment.loaded ν) (j : Nat) (hj : j + 4 ≤ 18560) (hal : j % 4 = 0)
    {a : Addr} (ha : a = &_etext#64 + BitVec.ofNat 64 j) :
    DataAddr a 4 ∧ ν.load a 4 = some (roW j) ∧ ν.readable a 4 := by
  subst ha
  have hb : ∀ i < 4, ν (&_etext#64 + BitVec.ofNat 64 j + BitVec.ofNat 64 i) =
      some ⟨⟨true, false, true⟩, postText.getD (j + i) 0⟩ := fun i hi => by
    rw [ofNat_add_ofNat]; exact rodata_byte hs (j + i) (by omega)
  refine ⟨?_, ?_, ?_, fun i hi => ⟨_, hb i hi, rfl⟩⟩
  · unfold DataAddr
    have : j < 18560 := by omega
    constructor
    · apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_umod]; omega
    · right; constructor <;> bv_omega
  · refine load_of_bytes (n := 4) (roW j) fun i hi => ⟨_, hb i hi, ?_⟩
    have := app4 (postText.getD j 0) (postText.getD (j + 1) 0) (postText.getD (j + 2) 0)
      (postText.getD (j + 3) 0)
    rcases i with _ | _ | _ | _ | i
    · exact this.1.symm
    · exact this.2.1.symm
    · exact this.2.2.1.symm
    · exact this.2.2.2.symm
    · omega
  · simp; omega

/-- Jump-table targets (as words), indexed by the conversion byte `c` (`c - 69 < 52`). -/
def tgt0 (c : Byte) : BitVec 32 :=
  if c = 69 ∨ c = 101 then &__fmt+0x4f4#32 else if c = 99 then &__fmt+0x5f8#32
  else if c = 115 then &__fmt+0x58c#32 else if c = 88 ∨ c = 117 ∨ c = 120 then &__fmt+0x3ac#32
  else if c = 105 then &__fmt+0x650#32 else &__fmt+0x2c8#32

def tgtH (c : Byte) : BitVec 32 :=
  if c = 69 ∨ c = 101 then &__fmt+0x4f4#32 else if c = 99 then &__fmt+0x5f8#32
  else if c = 115 then &__fmt+0x58c#32 else if c = 88 ∨ c = 117 ∨ c = 120 then &__fmt+0x4d4#32
  else if c = 105 then &__fmt+0x528#32 else &__fmt+0x2c8#32

def tgtL (c : Byte) : BitVec 32 :=
  if c = 69 ∨ c = 101 then &__fmt+0x4f4#32 else if c = 99 then &__fmt+0x5f8#32
  else if c = 115 then &__fmt+0x58c#32 else if c = 88 ∨ c = 117 ∨ c = 120 then &__fmt+0x518#32
  else if c = 105 then &__fmt+0x3ec#32 else &__fmt+0x2c8#32

set_option maxRecDepth 100000 in
theorem tbl0_eq : ∀ k < 52, roW (8972 + 4 * k) = tgt0 (BitVec.ofNat 8 (k + 69)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem tblH_eq : ∀ k < 52, roW (9180 + 4 * k) = tgtH (BitVec.ofNat 8 (k + 69)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem tblL_eq : ∀ k < 52, roW (9388 + 4 * k) = tgtL (BitVec.ofNat 8 (k + 69)) := by decide +kernel

end JuicySteak.Image
