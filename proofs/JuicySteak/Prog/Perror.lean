import JuicySteak.Prog.FmtArgs
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! # `perror` -/

/-- The little-endian doubleword at `.rodata` offset `j`. -/
def roD (j : Nat) : BitVec 64 := roW (j + 4) ++ roW j

theorem app8 (w0 w1 : BitVec 32) : ∀ i < 8, (w1 ++ w0).extractLsb' (8 * i) 8 =
    if i < 4 then w0.extractLsb' (8 * i) 8 else w1.extractLsb' (8 * (i - 4)) 8 := by
  intro i hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> first | omega | bv_decide

theorem rodata_w8 {ν : Mem} (hs : textSegment.loaded ν) (j : Nat) (hj : j + 8 ≤ 18560) (hal : j % 8 = 4)
    {a : Addr} (ha : a = &_etext#64 + BitVec.ofNat 64 j) :
    DataAddr a 8 ∧ ν.load a 8 = some (roD j) ∧ ν.readable a 8 := by
  subst ha
  have hb : ∀ i < 8, ν (&_etext#64 + BitVec.ofNat 64 j + BitVec.ofNat 64 i) =
      some ⟨⟨true, false, true⟩, postText.getD (j + i) 0⟩ := fun i hi => by
    rw [ofNat_add_ofNat]; exact rodata_byte hs (j + i) (by omega)
  refine ⟨?_, ?_, ?_, fun i hi => ⟨_, hb i hi, rfl⟩⟩
  · unfold DataAddr
    have : j < 18560 := by omega
    constructor
    · apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_umod]; omega
    · right; constructor <;> bv_omega
  · refine load_of_bytes (n := 8) (roD j) fun i hi => ⟨_, hb i hi, ?_⟩
    unfold roD; rw [app8 _ _ i hi]
    have h0 := app4 (postText.getD j 0) (postText.getD (j + 1) 0) (postText.getD (j + 2) 0)
      (postText.getD (j + 3) 0)
    have h1 := app4 (postText.getD (j + 4) 0) (postText.getD (j + 4 + 1) 0) (postText.getD (j + 4 + 2) 0)
      (postText.getD (j + 4 + 3) 0)
    unfold roW
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    · exact h0.1.symm
    · exact h0.2.1.symm
    · exact h0.2.2.1.symm
    · exact h0.2.2.2.symm
    · exact h1.1.symm
    · exact h1.2.1.symm
    · exact h1.2.2.1.symm
    · exact h1.2.2.2.symm
    · omega
  · simp; omega

/-- `.rodata` bytes `[5040, 5472)`: `perror`'s strings. -/
def perrSegA : List Byte := [0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x3a#8, 0x20#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x55#8, 0x6e#8, 0x6b#8, 0x6e#8, 0x6f#8, 0x77#8, 0x6e#8, 0x20#8, 0x65#8, 0x72#8, 0x72#8, 0x6f#8, 0x72#8, 0x20#8, 0x25#8, 0x64#8, 0x0a#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x4e#8, 0x6f#8, 0x20#8, 0x73#8, 0x75#8, 0x63#8, 0x68#8, 0x20#8, 0x66#8, 0x69#8, 0x6c#8, 0x65#8, 0x20#8, 0x6f#8, 0x72#8, 0x20#8, 0x64#8, 0x69#8, 0x72#8, 0x65#8, 0x63#8, 0x74#8, 0x6f#8, 0x72#8, 0x79#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x49#8, 0x6e#8, 0x74#8, 0x65#8, 0x72#8, 0x72#8, 0x75#8, 0x70#8, 0x74#8, 0x65#8, 0x64#8, 0x20#8, 0x73#8, 0x79#8, 0x73#8, 0x74#8, 0x65#8, 0x6d#8, 0x20#8, 0x63#8, 0x61#8, 0x6c#8, 0x6c#8, 0x00#8, 0x49#8, 0x6e#8, 0x70#8, 0x75#8, 0x74#8, 0x2f#8, 0x6f#8, 0x75#8, 0x74#8, 0x70#8, 0x75#8, 0x74#8, 0x20#8, 0x65#8, 0x72#8, 0x72#8, 0x6f#8, 0x72#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x42#8, 0x61#8, 0x64#8, 0x20#8, 0x66#8, 0x69#8, 0x6c#8, 0x65#8, 0x20#8, 0x64#8, 0x65#8, 0x73#8, 0x63#8, 0x72#8, 0x69#8, 0x70#8, 0x74#8, 0x6f#8, 0x72#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x52#8, 0x65#8, 0x73#8, 0x6f#8, 0x75#8, 0x72#8, 0x63#8, 0x65#8, 0x20#8, 0x74#8, 0x65#8, 0x6d#8, 0x70#8, 0x6f#8, 0x72#8, 0x61#8, 0x72#8, 0x69#8, 0x6c#8, 0x79#8, 0x20#8, 0x75#8, 0x6e#8, 0x61#8, 0x76#8, 0x61#8, 0x69#8, 0x6c#8, 0x61#8, 0x62#8, 0x6c#8, 0x65#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x43#8, 0x61#8, 0x6e#8, 0x6e#8, 0x6f#8, 0x74#8, 0x20#8, 0x61#8, 0x6c#8, 0x6c#8, 0x6f#8, 0x63#8, 0x61#8, 0x74#8, 0x65#8, 0x20#8, 0x6d#8, 0x65#8, 0x6d#8, 0x6f#8, 0x72#8, 0x79#8, 0x00#8, 0x00#8, 0x50#8, 0x65#8, 0x72#8, 0x6d#8, 0x69#8, 0x73#8, 0x73#8, 0x69#8, 0x6f#8, 0x6e#8, 0x20#8, 0x64#8, 0x65#8, 0x6e#8, 0x69#8, 0x65#8, 0x64#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x4e#8, 0x6f#8, 0x74#8, 0x20#8, 0x61#8, 0x20#8, 0x64#8, 0x69#8, 0x72#8, 0x65#8, 0x63#8, 0x74#8, 0x6f#8, 0x72#8, 0x79#8, 0x00#8, 0x49#8, 0x73#8, 0x20#8, 0x61#8, 0x20#8, 0x64#8, 0x69#8, 0x72#8, 0x65#8, 0x63#8, 0x74#8, 0x6f#8, 0x72#8, 0x79#8, 0x00#8, 0x00#8, 0x49#8, 0x6e#8, 0x76#8, 0x61#8, 0x6c#8, 0x69#8, 0x64#8, 0x20#8, 0x61#8, 0x72#8, 0x67#8, 0x75#8, 0x6d#8, 0x65#8, 0x6e#8, 0x74#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x54#8, 0x6f#8, 0x6f#8, 0x20#8, 0x6d#8, 0x61#8, 0x6e#8, 0x79#8, 0x20#8, 0x6f#8, 0x70#8, 0x65#8, 0x6e#8, 0x20#8, 0x66#8, 0x69#8, 0x6c#8, 0x65#8, 0x73#8, 0x20#8, 0x69#8, 0x6e#8, 0x20#8, 0x73#8, 0x79#8, 0x73#8, 0x74#8, 0x65#8, 0x6d#8, 0x00#8, 0x00#8, 0x00#8, 0x54#8, 0x6f#8, 0x6f#8, 0x20#8, 0x6d#8, 0x61#8, 0x6e#8, 0x79#8, 0x20#8, 0x6f#8, 0x70#8, 0x65#8, 0x6e#8, 0x20#8, 0x66#8, 0x69#8, 0x6c#8, 0x65#8, 0x73#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x4e#8, 0x75#8, 0x6d#8, 0x65#8, 0x72#8, 0x69#8, 0x63#8, 0x61#8, 0x6c#8, 0x20#8, 0x72#8, 0x65#8, 0x73#8, 0x75#8, 0x6c#8, 0x74#8, 0x20#8, 0x6f#8, 0x75#8, 0x74#8, 0x20#8, 0x6f#8, 0x66#8, 0x20#8, 0x72#8, 0x61#8, 0x6e#8, 0x67#8, 0x65#8, 0x00#8, 0x00#8, 0x00#8, 0x46#8, 0x69#8, 0x6c#8, 0x65#8, 0x20#8, 0x6e#8, 0x61#8, 0x6d#8, 0x65#8, 0x20#8, 0x74#8, 0x6f#8, 0x6f#8, 0x20#8, 0x6c#8, 0x6f#8, 0x6e#8, 0x67#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x54#8, 0x6f#8, 0x6f#8, 0x20#8, 0x6d#8, 0x61#8, 0x6e#8, 0x79#8, 0x20#8, 0x6c#8, 0x65#8, 0x76#8, 0x65#8, 0x6c#8, 0x73#8, 0x20#8, 0x6f#8, 0x66#8, 0x20#8, 0x73#8, 0x79#8, 0x6d#8, 0x62#8, 0x6f#8, 0x6c#8, 0x69#8, 0x63#8, 0x20#8, 0x6c#8, 0x69#8, 0x6e#8, 0x6b#8, 0x73#8, 0x00#8, 0x00#8, 0x00#8]

/-- `.rodata` bytes `[9592, 9912)`: `CSWTCH.28`. -/
def perrSegB : List Byte := [0xb0#8, 0xc2#8, 0x00#8, 0x40#8, 0x48#8, 0xf4#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x68#8, 0xf4#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x80#8, 0xf4#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x98#8, 0xf4#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0xb0#8, 0xf4#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0xd8#8, 0xf4#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0xf0#8, 0xf4#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x08#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x18#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x28#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x40#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x60#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x78#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x98#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0xb0#8, 0xf5#8, 0x00#8, 0x40#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x10#8, 0x00#8, 0x00#8, 0x00#8]

theorem perrSegA_eq : (postText.drop 5040).take 432 = perrSegA := by decide +kernel
theorem perrSegB_eq : (postText.drop 9592).take 320 = perrSegB := by decide +kernel

theorem perrA_getD {i : Nat} (hi : i < 432) : postText.getD (5040 + i) 0 = perrSegA.getD i 0 := by
  rw [← perrSegA_eq]; simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hi]

theorem perrB_getD {i : Nat} (hi : i < 320) : postText.getD (9592 + i) 0 = perrSegB.getD i 0 := by
  rw [← perrSegB_eq]; simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hi]

/-- The doubleword at offset `i` of `perrSegB`. -/
def segD (i : Nat) : BitVec 64 :=
  (perrSegB.getD (i + 7) 0 ++ perrSegB.getD (i + 6) 0 ++ perrSegB.getD (i + 5) 0 ++ perrSegB.getD (i + 4) 0) ++
  (perrSegB.getD (i + 3) 0 ++ perrSegB.getD (i + 2) 0 ++ perrSegB.getD (i + 1) 0 ++ perrSegB.getD i 0)

theorem roD_B {i : Nat} (hi : i + 8 ≤ 320) : roD (9592 + i) = segD i := by
  unfold roD roW segD
  simp only [Nat.add_assoc, perrB_getD (show i < 320 by omega), perrB_getD (show i + 1 < 320 by omega),
    perrB_getD (show i + 2 < 320 by omega), perrB_getD (show i + 3 < 320 by omega),
    perrB_getD (show i + (4 + 1) < 320 by omega), perrB_getD (show i + (4 + 2) < 320 by omega),
    perrB_getD (show i + (4 + 3) < 320 by omega), perrB_getD (show i + 4 < 320 by omega)]

/-- The NUL-terminated string at offset `i` of `perrSegA`. -/
def strA (i : Nat) : List Byte := (perrSegA.drop i).takeWhile (· ≠ 0)

/-- A well-formed string at offset `i` of `perrSegA`. -/
def StrAOk (i : Nat) : Prop :=
  i + (strA i).length + 1 ≤ 432 ∧
    (∀ j < (strA i).length + 1, (strA i ++ [0])[j]? = some (perrSegA.getD (i + j) 0)) ∧ 0 ∉ strA i

instance (i : Nat) : Decidable (StrAOk i) := by unfold StrAOk; infer_instance

theorem StrAOk.cstring {μ : Mem} (hs : textSegment.loaded μ) {i : Nat} (h : StrAOk i) :
    μ.cstring (&_etext#64 + BitVec.ofNat 64 (5040 + i)) (strA i) ∧
      DataRange (&_etext#64 + BitVec.ofNat 64 (5040 + i)) ((strA i).length + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨rodata_cstring hs (5040 + i) _ (by omega) (fun j hj => ?_) h3, ?_⟩
  · rw [Nat.add_assoc, perrA_getD (by omega)]; exact h2 j hj
  · unfold DataRange; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

set_option maxRecDepth 100000 in
/-- `CSWTCH.28` (at `.rodata` offset 9596), indexed by `errno - 2`: `NULL` or a string. -/
theorem perr_tbl : ∀ e < 39, segD (4 + 8 * e) = 0 ∨
    (&rodata+0x13ac ≤ (segD (4 + 8 * e)).toNat ∧ StrAOk ((segD (4 + 8 * e)).toNat - &rodata+0x13ac) ∧
      (segD (4 + 8 * e)).toNat < &rodata+0x13ac + 432) := by
  decide +kernel

theorem perr_strs : StrAOk 4 ∧ StrAOk 12 ∧ StrAOk 28 := by decide +kernel

theorem perr_fmt : strA 12 = [85, 110, 107, 110, 111, 119, 110, 32, 101, 114, 114, 111, 114, 32, 37, 100, 10] ∧
    strA 4 = [58, 32] ∧ strA 28 = [10] := by decide +kernel

def perrorAddr : Addr := &perror#64

/-- What `perror` may write: its stack, `stderr`'s state and `fmt_e`'s statics. -/
def perrFoot (sp pe a : Addr) : Prop := InR (sp - 1376#64) 1376 a ∨ InR (pe + 12#64) 4108 a ∨ InR eStatic 1300 a

/-- The continuation of `perror(s)` with `stderr = pe`. -/
def PerrK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (pe : Addr) : Prop :=
  ∀ x' f' μ' os', FAg f f' → Clobbers x x' callerSaved → Frame μ μ' (perrFoot (x 2) pe) →
    KeepPerm μ μ' → textSegment.loaded μ' → PosOk μ' pe → os'.fs = os.fs → os'.fds = os.fds →
    Wp n ⟨x 1 &&& ~~~1#64, x', f', μ', os'⟩

/-- `perror`'s state after its prologue. -/
structure PInv (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (pe : Addr)
    (y g : Nat → BitVec 64) (ν : Mem) (os' : OS) : Prop where
  hy : Clobbers x y (callerSaved ++ [1, 2, 8, 9, 18, 19])
  y2 : y 2 = x 2 + 18446744073709551568#64
  fa : FAg f g
  ra : ν.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1)
  s0 : ν.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8)
  s1 : ν.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9)
  s2 : ν.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18)
  hF : Frame μ ν (perrFoot (x 2) pe)
  hK : KeepPerm μ ν
  ht : textSegment.loaded ν
  se : ν.load stderrAddr 8 = some pe
  pos : PosOk ν pe
  out : FileOut ν os' pe
  fs : os'.fs = os.fs
  fds : os'.fds = os.fds

set_option maxHeartbeats 1000000 in
theorem perr_ret (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (pe : Addr)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 1376 (x 2)) (k : PerrK n x f μ os pe)
    (y g : Nat → BitVec 64) (ν : Mem) (os' : OS) (I : PInv x f μ os pe y g ν os') (hy19 : y 19 = x 19) :
    Wp n ⟨&perror+0xd4#64, y, g, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD.keep I.hK
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (I.hy 0 (by decide)).trans hx0
  iterate 4 (wp_step; all_goals (try rw [I.y2]); all_goals try rw_pre hD')
  simp only [I.ra, I.s0, I.s1, I.s2, Option.getD_some]
  wp_step; wp_step
  refine k _ _ _ _ I.fa (clobbers_restore I.hy ?_ ?_) I.hF I.hK I.ht I.pos I.fs I.fds
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> reg_simp <;> try rfl
    · rw [I.y2]; bv_omega
    · exact hy19
  · clobbers

theorem perrFoot_text {sp pe a : Addr} (hsp : SpOk 1376 sp) (hf : FilePtr pe) (h : perrFoot sp pe a) :
    &__rx_end ≤ a.toNat := by
  unfold SpOk at hsp; unfold FilePtr at hf
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  unfold perrFoot InR eStatic at h; rcases h with h | h | h <;> bv_omega

set_option maxHeartbeats 1000000 in
theorem perr_flush (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (pe : Addr)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 1376 (x 2)) (hf : FilePtr pe)
    (k : PerrK n x f μ os pe)
    (y g : Nat → BitVec 64) (ν : Mem) (os' : OS) (I : PInv x f μ os pe y g ν os') (hy19 : y 19 = x 19)
    (hy10 : y 10 = pe) :
    Wp n ⟨&perror+0x98#64, y, g, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD.keep I.hK
  unfold dataLo dataLen at hD'
  have hy0 : y 0 = 0 := (I.hy 0 (by decide)).trans hx0
  iterate 4 (wp_step; all_goals (try rw [I.y2]); all_goals try rw_pre hD')
  simp only [I.ra, I.s0, I.s1, I.s2, Option.getD_some]
  wp_step; wp_step
  obtain ⟨pos, hp, hp4⟩ := I.pos
  refine flush_buf_spec n _ g ν os' (by reg_simp; exact hy0) (hD.keep I.hK) I.ht ?_ ?_
    ⟨pos, ?_, hp4, fun _ => ?_⟩ ?_
  · reg_simp; rw [I.y2]; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; rw [hy10]; exact hf
  · reg_simp; rw [hy10]; exact hp
  · reg_simp; rw [hy10]; exact I.out
  intro x' μ' os'' hc hF hK ht hpos hfs hfds
  reg_simp at hF hpos ⊢
  rw [hy10] at hF hpos
  refine k _ _ _ _ I.fa (fun j hj => ?_) (I.hF.trans (hF.mono fun a h => ?_)) (I.hK.trans hK) ht
    ⟨0, hpos, by decide⟩ (hfs.trans I.fs) (hfds.trans I.fds)
  · rw [hc j (by simpa [callerSaved] using hj)]
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at hj
    by_cases h1 : j = 1
    · subst h1; reg_simp
    by_cases h2 : j = 2
    · subst h2; reg_simp; rw [I.y2]; bv_omega
    by_cases h8 : j = 8
    · subst h8; reg_simp
    by_cases h9 : j = 9
    · subst h9; reg_simp
    by_cases h18 : j = 18
    · subst h18; reg_simp
    by_cases h19 : j = 19
    · subst h19; reg_simp; exact hy19
    simp only [updX, h1, h2, h8, h9, h18, if_false, false_and]
    exact I.hy j (by simp [callerSaved]; omega)
  · rw [I.y2] at h; unfold flushFoot at h; unfold perrFoot InR at *
    rcases h with h | h
    · left; bv_omega
    · right; left; bv_omega

/-- What may change while `perror`'s saved registers stay: below `sp - 32`, `stderr`'s
state, `fmt_e`'s statics. -/
def perrInner (sp pe a : Addr) : Prop := InR (sp - 1376#64) 1344 a ∨ InR (pe + 12#64) 4108 a ∨ InR eStatic 1300 a

theorem perrInner_text {sp pe a : Addr} (hsp : SpOk 1376 sp) (hf : FilePtr pe) (h : perrInner sp pe a) :
    &__rx_end ≤ a.toNat := by
  unfold SpOk at hsp; unfold FilePtr at hf
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp
  unfold perrInner InR eStatic at h; rcases h with h | h | h <;> bv_omega

theorem PInv.call {x f : Nat → BitVec 64} {μ : Mem} {os : OS} {pe : Addr} {y g : Nat → BitVec 64}
    {ν : Mem} {os' : OS} (I : PInv x f μ os pe y g ν os') (hsp : SpOk 1376 (x 2)) (hf : FilePtr pe)
    {y' g' : Nat → BitVec 64} {ν' : Mem} {os'' : OS} {S : Addr → Prop}
    (hc : Clobbers y y' (callerSaved ++ [1])) (hF : Frame ν ν' S) (hS : ∀ a, S a → perrInner (x 2) pe a)
    (hK : KeepPerm ν ν') (ht : textSegment.loaded ν') (hpos : PosOk ν' pe)
    (hfs : os''.fs = os'.fs) (hfds : os''.fds = os'.fds) (hg : FAg g g') :
    PInv x f μ os pe y' g' ν' os'' := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have fr : ∀ {a : Addr} {m : Nat} {v : BitVec (8 * m)}, ν.load a m = some v →
      (∀ i < m, ¬ perrInner (x 2) pe (a + BitVec.ofNat 64 i)) → ν'.load a m = some v :=
    fun h h' => hF.load h fun i hi hs => h' i hi (hS _ hs)
  refine ⟨I.hy.trans (hc.mono fun j hj => by simp [callerSaved] at hj ⊢; omega),
    (hc 2 (by decide)).trans I.y2, I.fa.trans hg, ?_, ?_, ?_, ?_,
    I.hF.trans (hF.mono fun a h => ?_), I.hK.trans hK, ht, ?_, hpos, ?_, hfs.trans I.fs, hfds.trans I.fds⟩
  · exact fr I.ra fun i hi h => by unfold perrInner InR eStatic at h; rcases h with h | h | h <;> bv_omega
  · exact fr I.s0 fun i hi h => by unfold perrInner InR eStatic at h; rcases h with h | h | h <;> bv_omega
  · exact fr I.s1 fun i hi h => by unfold perrInner InR eStatic at h; rcases h with h | h | h <;> bv_omega
  · exact fr I.s2 fun i hi h => by unfold perrInner InR eStatic at h; rcases h with h | h | h <;> bv_omega
  · have := hS a h; unfold perrInner perrFoot InR at *
    rcases this with h | h | h
    · left; bv_omega
    · right; left; exact h
    · right; right; exact h
  · exact fr I.se fun i hi h => by
      unfold perrInner InR eStatic stderrAddr at h; rcases h with h | h | h <;> bv_omega
  · exact I.out.frame hF (fun i hi h => by
      have := hS _ h; unfold perrInner InR eStatic at this; rcases this with h | h | h <;> bv_omega) hfds

/-- Updating a caller-saved register keeps the invariant. -/
theorem PInv.upd {x f : Nat → BitVec 64} {μ : Mem} {os : OS} {pe : Addr} {y g : Nat → BitVec 64}
    {ν : Mem} {os' : OS} (I : PInv x f μ os pe y g ν os') {j : Nat} {v : BitVec 64}
    (hj : j ∈ callerSaved ++ [1, 2, 8, 9, 18, 19]) (hj2 : j ≠ 2 := by decide) :
    PInv x f μ os pe (updX y j v) g ν os' :=
  { I with hy := I.hy.upd hj, y2 := by simp only [updX, Ne.symm hj2, false_and, if_false]; exact I.y2 }

/-- `PInv` for `updX … y …` from `PInv` for `y`. -/
macro "pinv " h:term : tactic => `(tactic| repeat' (first | exact $h | refine PInv.upd ?_ (by decide)))

theorem cstring_Bytes {μ : Mem} {a : Addr} {s : List Byte} (hs : μ.cstring a s)
    (hr : DataRange a (s.length + 1)) : Bytes μ a (s ++ [0]) := by
  refine ⟨by simpa using hr, by simpa using hs.1, fun i hi => ?_⟩
  obtain ⟨c, h1, h2⟩ := loadList_get hs.2.1 i (by simpa using hi)
  rw [load_byte_eq h1, List.getD_eq_getElem?_getD, h2]; rfl

/-- `"Unknown error %d\n"` emits at most 41 bytes. -/
theorem fmtA_unk (s : Sink) (μ : Mem) (sp : Addr) (args : List (BitVec 64)) (h : 1 ≤ args.length) :
    FmtA s μ sp (strA 12) args 41 := by
  rw [perr_fmt.1]
  iterate 14 refine FmtA.lit _ _ _ _ (by decide) ?_
  refine FmtA.dir [100, 10] args 26 1 ?_ ?_
  · have hd : parseDir [100, 10] = ⟨false, false, false, 0, none, 0, 100, [10]⟩ := rfl
    simp only [DirA, hd]
    refine ⟨?_, fun _ => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    all_goals first | (simp at h) | skip
    · simp [Dir.nargs, Dir.hasArg]; split <;> omega
    · simp [Dir.widthA, Dir.precVA, intMax]
    · simp
  · have hd : parseDir [100, 10] = ⟨false, false, false, 0, none, 0, 100, [10]⟩ := rfl
    rw [hd]
    exact FmtA.lit _ _ _ _ (by decide) (FmtA.nil _)

set_option maxHeartbeats 4000000 in
/-- `perror`'s `Unknown error %d` path at `&perror+0xb4`. -/
theorem perr_unk (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (pe : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (hsp : SpOk 1376 (x 2)) (hf : FilePtr pe)
    (k : PerrK n x f μ os pe)
    (y g : Nat → BitVec 64) (ν : Mem) (os' : OS) (I : PInv x f μ os pe y g ν os') (hy19 : y 19 = x 19)
    (hy8 : y 8 = pe) :
    Wp n ⟨&perror+0xb4#64, y, g, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hy0 : y 0 = 0 := (I.hy 0 (by decide)).trans hx0
  have hst := perr_strs.2.1.cstring (μ := ν) I.ht
  iterate 5 wp_step
  refine fprintf_spec n _ g ν os' (strA 12) 41 (by reg_simp; exact hy0) (hD.keep I.hK) I.ht ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fmtA_unk _ _ _ _ (by simp)) ?_
  · reg_simp; rw [I.y2]; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  · reg_simp; rw [hy8]; exact hf
  · reg_simp; rw [hy8]; exact I.pos
  · reg_simp; rw [hy8]; exact I.out
  · reg_simp; exact cstring_Bytes hst.1 hst.2
  · reg_simp; rw [hy8, I.y2]
    have hb := hst.2; unfold DataRange at hb
    have hlen : (strA 12).length = 17 := by rw [perr_fmt.1]; rfl
    refine ⟨hst.2, hst.1.1, ⟨?_, ?_, fun _ => ?_, fun h => by simp only [callSink, fileSink] at h; bv_omega⟩, ?_⟩ <;>
      simp only [AboveSp, Disj, callSink, fileSink, eStatic, hlen] <;> bv_omega
  · reg_simp; exact fun c hc h0 => hst.1.2.2 (h0 ▸ hc)
  intro x' f' μ' os'' hfa hc hF hK ht hpos hfs hfds
  (try reg_simp at hF); (try reg_simp at hpos); (try rw [hy8] at hF); (try rw [hy8] at hpos)
  have hc' : Clobbers y x' (callerSaved ++ [1]) := by
    refine Clobbers.trans ?_ (hc.mono fun j hj => by simp [callerSaved] at hj ⊢; omega)
    clob (fun _ _ => rfl)
  have I' : PInv x f μ os pe x' f' μ' os'' := I.call hsp hf hc' hF
    (fun a h => by
      rw [I.y2] at h; unfold fpFoot at h; unfold perrInner InR at *
      rcases h with h | h | h
      · left; bv_omega
      · right; left; exact h
      · right; right; exact h) hK ht hpos hfs hfds hfa
  have hx'19 : x' 19 = x 19 := (hc 19 (by decide)).trans (by reg_simp; exact hy19)
  have hx'3 : x' 3 = gpAddr := (I'.hy 3 (by decide)).trans hgp
  have hx'0 : x' 0 = 0 := (I'.hy 0 (by decide)).trans hx0
  have hD' := hD.keep I'.hK
  unfold dataLo dataLen at hD'
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wp_step
  rotate_left
  · rw [hx'3]; rw_pre hD'
  rw [hx'3, show gpAddr + 18446744073709549664#64 = stderrAddr from rfl, I'.se, Option.getD_some]
  wps hD'
  wp_step
  pc_cases
  · exact perr_flush n x f μ os pe hx0 hD hsp hf k _ _ _ _ (by pinv I') (by reg_simp; exact hx'19) (by reg_simp)
  · exact perr_ret n x f μ os pe hx0 hD hsp k _ _ _ _ (by pinv I') (by reg_simp; exact hx'19)

theorem cstring_write {μ : Mem} {a : Addr} {s : List Byte} (hs : μ.cstring a s)
    (hr : DataRange a (s.length + 1)) :
    DataRange a (BitVec.ofNat 64 s.length).toNat ∧ μ.readable a (BitVec.ofNat 64 s.length).toNat := by
  have hl := hr.lt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by unfold DataRange at *; omega, by simpa [Mem.readable] using can_sub hs.1 0 s.length (by omega)⟩

/-- `__stdio_write(stderr, …)` from inside `perror`. -/
theorem perr_wcall (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (pe : Addr)
    (hx0 : x 0 = 0) (hD : RW μ dataLo dataLen) (hsp : SpOk 1376 (x 2)) (hf : FilePtr pe)
    (y g : Nat → BitVec 64) (ν : Mem) (os' : OS) (I : PInv x f μ os pe y g ν os') (hy10 : y 10 = pe)
    (hp : DataRange (y 11) (y 12).toNat) (hrd : ν.readable (y 11) (y 12).toNat)
    (k : ∀ y' ν' os'', PInv x f μ os pe y' g ν' os'' → Clobbers y y' callerSaved →
      Frame ν ν' (writeFoot (x 2 + 18446744073709551568#64) pe) →
      Wp n ⟨y 1 &&& ~~~1#64, y', g, ν', os''⟩) :
    Wp n ⟨&__stdio_write#64, y, g, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hy0 : y 0 = 0 := (I.hy 0 (by decide)).trans hx0
  refine stdio_write_spec n y g ν os' hy0 (hD.keep I.hK) I.ht ?_ (hy10 ▸ hf) (hy10 ▸ I.pos)
    (hy10 ▸ I.out) hp hrd ?_
  · rw [I.y2]; unfold SpOk; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  intro y' ν' os'' hc hF hK ht hpos hfs hfds
  rw [hy10, I.y2] at hF; rw [hy10] at hpos
  refine k _ _ _ (I.call hsp hf (hc.mono fun j hj => by simp [callerSaved] at hj ⊢; omega) hF
    (fun a h => ?_) hK ht hpos hfs hfds (fun _ _ => rfl)) hc hF
  unfold writeFoot at h; unfold perrInner InR at *
  rcases h with h | h
  · left; bv_omega
  · right; left; exact h

theorem PInv.clob {x f : Nat → BitVec 64} {μ : Mem} {os : OS} {pe : Addr} {y g : Nat → BitVec 64}
    {ν : Mem} {os' : OS} (I : PInv x f μ os pe y g ν os') (hsp : SpOk 1376 (x 2)) (hf : FilePtr pe)
    {y' : Nat → BitVec 64} {rs : List Nat} (hc : Clobbers y y' rs)
    (hrs : ∀ j, j ∈ rs → j ∈ callerSaved ++ [1] := by intro j hj; simp [callerSaved] at hj ⊢; omega) :
    PInv x f μ os pe y' g ν os' :=
  I.call hsp hf (hc.mono hrs) (Frame.refl _ fun _ => False) (fun _ h => h.elim) (KeepPerm.refl _) I.ht I.pos
    rfl rfl (fun _ _ => rfl)

set_option maxHeartbeats 4000000 in
/-- `perror`'s tail at `&perror+0x74`: write `"\n"`, restore `s3`, maybe flush, return. -/
theorem perr_tail (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (pe : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (hsp : SpOk 1376 (x 2)) (hf : FilePtr pe)
    (k : PerrK n x f μ os pe)
    (y g : Nat → BitVec 64) (ν : Mem) (os' : OS) (I : PInv x f μ os pe y g ν os')
    (hs3 : ν.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19)) :
    Wp n ⟨&perror+0x74#64, y, g, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hy0 : y 0 = 0 := (I.hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (I.hy 3 (by decide)).trans hgp
  have hD' := hD.keep I.hK
  unfold dataLo dataLen at hD'
  wp_step
  rotate_left
  · rw [hy3]; rw_pre hD'
  rw [hy3, show gpAddr + 18446744073709549664#64 = stderrAddr from rfl, I.se, Option.getD_some]
  iterate 4 wp_step
  have hst := perr_strs.2.2.cstring (μ := ν) I.ht
  have hl : (strA 28).length = 1 := by rw [perr_fmt.2.2]; rfl
  have hw := cstring_write hst.1 hst.2
  rw [hl] at hw
  refine perr_wcall n x f μ os pe hx0 hD hsp hf _ _ _ _ (by pinv I) (by reg_simp) ?_ ?_ ?_
  · reg_simp; exact hw.1
  · reg_simp; exact hw.2
  intro y' ν' os'' I' hc hF
  have hy'3 : y' 3 = gpAddr := (I'.hy 3 (by decide)).trans hgp
  have hD1 := hD.keep I'.hK
  unfold dataLo dataLen at hD1
  have hs3' : ν'.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19) :=
    hF.load hs3 fun i hi h => by unfold writeFoot InR at h; rcases h with h | h <;> bv_omega
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  wp_step
  rotate_left
  · rw [hy'3]; rw_pre hD1
  rw [hy'3, show gpAddr + 18446744073709549664#64 = stderrAddr from rfl, I'.se, Option.getD_some]
  wp_step; all_goals (try rw [I'.y2]); all_goals try rw_pre hD1
  rw [hs3', Option.getD_some]
  wps hD1
  wp_step
  pc_cases
  · exact perr_ret n x f μ os pe hx0 hD hsp k _ _ _ _ (by pinv I') (by reg_simp)
  · exact perr_flush n x f μ os pe hx0 hD hsp hf k _ _ _ _ (by pinv I') (by reg_simp) (by reg_simp)

set_option maxHeartbeats 4000000 in
/-- `perror`'s message for `errno` at `&perror+0x28`. -/
theorem perr_msg (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (pe : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (hsp : SpOk 1376 (x 2)) (hf : FilePtr pe)
    (k : PerrK n x f μ os pe)
    (y g : Nat → BitVec 64) (ν : Mem) (os' : OS) (I : PInv x f μ os pe y g ν os') (hy19 : y 19 = x 19) :
    Wp n ⟨&perror+0x28#64, y, g, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hy0 : y 0 = 0 := (I.hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (I.hy 3 (by decide)).trans hgp
  have hD' := hD.keep I.hK
  unfold dataLo dataLen at hD'
  wp_step; wp_step; wp_step; wp_step
  rotate_left
  · rw [hy3]; rw_pre hD'
  rw [hy3, show gpAddr + 18446744073709549664#64 = stderrAddr from rfl, I.se, Option.getD_some]
  wp_step
  pc_cases
  · exact perr_unk n x f μ os pe hx0 hgp hD hsp hf k _ _ _ _ (by pinv I) (by reg_simp; exact hy19) (by reg_simp)
  iterate 5 wp_step
  generalize he32 : BitVec.extractLsb' 0 32 (y 18 + 18446744073709551614#64) = e at hpc ⊢
  have hle : e.toNat < 39 := by
    have : e ≤ 38#32 := by bv_decide
    bv_omega
  have ha : 1073808880#64 + BitVec.signExtend 64 e <<< 32#6 >>> 29#6 =
      &_etext#64 + BitVec.ofNat 64 (9596 + 8 * e.toNat) := by
    rw [show BitVec.signExtend 64 e <<< 32#6 >>> 29#6 = e.setWidth 64 * 8#64 by bv_decide]
    bv_omega
  -- `sd s3, 8(sp)`
  wp_step; all_goals (try rw [I.y2]); all_goals try rw_pre hD'
  mem_let ν1
  have hS1 : ∀ a, inRange (x 2 + 18446744073709551568#64 + 8#64) 8 a = true → perrInner (x 2) pe a := fun a h => by
    have h' := inRange_InR (by bv_omega) h; unfold InR at h'
    unfold perrInner InR; left; bv_omega
  have hF1s : Frame ν ν1 (InR (x 2 + 18446744073709551568#64 + 8#64) 8) := by
    simp only [ν1]; exact frame_store _ _ _ fun _ h => inRange_InR (by bv_omega) h
  have hF1 : Frame ν ν1 (perrInner (x 2) pe) := hF1s.mono fun _ h => by
    unfold InR at h; unfold perrInner InR; left; bv_omega
  have hK1 : KeepPerm ν ν1 := by simp only [ν1]; exact keepPerm_store _ _ _ _
  have ht1 : textSegment.loaded ν1 := Frame.text I.ht hF1 fun _ h => perrInner_text hsp hf h
  have I1 : PInv x f μ os pe y g ν1 os' := I.call hsp hf (fun _ _ => rfl) hF1 (fun _ h => h) hK1 ht1
    (let ⟨p, hp, hp4⟩ := I.pos; ⟨p, hF1s.load hp fun i hi h => by unfold InR at h; bv_omega, hp4⟩) rfl rfl (fun _ _ => rfl)
  have hs3 : ν1.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19) := by
    simp only [ν1]; rw [hy19]; mem_simp hD'
  have hD1 := hD.keep I1.hK
  unfold dataLo dataLen at hD1
  -- `ld s3, 0(a5)`: the table entry
  have hT := rodata_w8 (ν := ν1) ht1 (9596 + 8 * e.toNat) (by omega) (by omega) (a := 1073808880#64 + BitVec.signExtend 64 e <<< 32#6 >>> 29#6) ha
  wp_step
  rotate_left
  · exact ⟨hT.1, ⟨_, hT.2.1⟩, hT.2.2⟩
  rw [hT.2.1, Option.getD_some, show 9596 + 8 * e.toNat = 9592 + (4 + 8 * e.toNat) by omega,
    roD_B (by omega)]
  wp_step
  pc_cases
  · -- a `NULL` entry
    wp_step
    rotate_left
    · rw [I.y2]; rw_pre hD1
    rw [I.y2, hs3, Option.getD_some]
    exact perr_unk n x f μ os pe hx0 hgp hD hsp hf k _ _ _ _ (by pinv I1) (by reg_simp) (by reg_simp)
  -- a message from the table
  have hv := (perr_tbl e.toNat hle).resolve_left hpc
  generalize segD (4 + 8 * e.toNat) = v at hv hpc ⊢
  obtain ⟨hv1, hok, hv2⟩ := hv
  have hvs := hok.cstring (μ := ν1) ht1
  rw [show &_etext#64 + BitVec.ofNat 64 (5040 + (v.toNat - &rodata+0x13ac)) = v by bv_omega] at hvs
  wp_step; wp_step
  refine strlen_spec n _ g ν1 os' (by reg_simp; exact hy0) _ (by reg_simp; exact hvs.1)
    (by reg_simp; exact hvs.2) fun y1 hc1 hl1 => ?_
  have I2 : PInv x f μ os pe y1 g ν1 os' := (show PInv x f μ os pe _ g ν1 os' by pinv I1).clob hsp hf hc1
  have h18 : y1 8 = pe := (hc1 8 (by decide)).trans (by reg_simp)
  have h19 : y1 19 = v := (hc1 19 (by decide)).trans (by reg_simp)
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  iterate 4 wp_step
  have hw := cstring_write hvs.1 hvs.2
  refine perr_wcall n x f μ os pe hx0 hD hsp hf _ _ _ _ (by pinv I2) (by reg_simp; exact h18) ?_ ?_ ?_
  · reg_simp; rw [hl1, h19]; exact hw.1
  · reg_simp; rw [hl1, h19]; exact hw.2
  intro y' ν' os'' I' hc hF
  have hs3' : ν'.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19) :=
    hF.load hs3 fun i hi h => by unfold writeFoot InR at h; rcases h with h | h <;> bv_omega
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  exact perr_tail n x f μ os pe hx0 hgp hD hsp hf k _ _ _ _ I' hs3'


set_option maxHeartbeats 4000000 in
/-- `perror(s)`'s `"s: "` prefix at `&perror+0xec`. -/
theorem perr_pre (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (pe : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (hsp : SpOk 1376 (x 2)) (hf : FilePtr pe)
    (k : PerrK n x f μ os pe)
    (y g : Nat → BitVec 64) (ν : Mem) (os' : OS) (I : PInv x f μ os pe y g ν os') (hy19 : y 19 = x 19)
    (s : List Byte) (hy8 : y 8 = y 10) (hs : ν.cstring (y 10) s) (hr : DataRange (y 10) (s.length + 1))
    (ha : AboveSp (y 10) (s.length + 1) (x 2)) :
    Wp n ⟨&perror+0xec#64, y, g, ν, os'⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hy0 : y 0 = 0 := (I.hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (I.hy 3 (by decide)).trans hgp
  have hD' := hD.keep I.hK
  unfold dataLo dataLen at hD'
  have hrl := hr.lt
  -- `sd s3, 8(sp)`
  wp_step; all_goals (try rw [I.y2]); all_goals try rw_pre hD'
  mem_let ν1
  have hF1s : Frame ν ν1 (InR (x 2 + 18446744073709551568#64 + 8#64) 8) := by
    simp only [ν1]; exact frame_store _ _ _ fun _ h => inRange_InR (by bv_omega) h
  have hF1 : Frame ν ν1 (perrInner (x 2) pe) := hF1s.mono fun _ h => by
    unfold InR at h; unfold perrInner InR; left; bv_omega
  have hK1 : KeepPerm ν ν1 := by simp only [ν1]; exact keepPerm_store _ _ _ _
  have ht1 : textSegment.loaded ν1 := Frame.text I.ht hF1 fun _ h => perrInner_text hsp hf h
  have I1 : PInv x f μ os pe y g ν1 os' := I.call hsp hf (fun _ _ => rfl) hF1 (fun _ h => h) hK1 ht1
    (let ⟨p, hp, hp4⟩ := I.pos; ⟨p, hF1s.load hp fun i hi h => by unfold InR at h; bv_omega, hp4⟩) rfl rfl (fun _ _ => rfl)
  have hs3 : ν1.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19) := by
    simp only [ν1]; rw [hy19]; mem_simp hD'
  have hs1 : ν1.cstring (y 10) s := hF1s.cstring hs fun i hi h => by
    unfold InR at h; unfold AboveSp at ha; bv_omega
  -- `ld s3, stderr`; `jal strlen`
  wp_step
  rotate_left
  · rw [hy3]; rw_pre hD'
  rw [hy3, show gpAddr + 18446744073709549664#64 = stderrAddr from rfl, I1.se, Option.getD_some]
  wp_step
  refine strlen_spec n _ g ν1 os' (by reg_simp; exact hy0) s (by reg_simp; exact hs1)
    (by reg_simp; exact hr) fun y1 hc1 hl1 => ?_
  have I2 : PInv x f μ os pe y1 g ν1 os' := (show PInv x f μ os pe _ g ν1 os' by pinv I1).clob hsp hf hc1
  have h18 : y1 8 = y 10 := (hc1 8 (by decide)).trans (by reg_simp; exact hy8)
  have h19 : y1 19 = pe := (hc1 19 (by decide)).trans (by reg_simp)
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  iterate 4 wp_step
  have hw := cstring_write hs1 hr
  refine perr_wcall n x f μ os pe hx0 hD hsp hf _ _ _ _ (by pinv I2) (by reg_simp; exact h19) ?_ ?_ ?_
  · reg_simp; rw [hl1, h18]; exact hw.1
  · reg_simp; rw [hl1, h18]; exact hw.2
  intro y2 ν2 os2 I3 _ hF2
  have hs3' : ν2.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19) :=
    hF2.load hs3 fun i hi h => by unfold writeFoot InR at h; rcases h with h | h <;> bv_omega
  have hy3' : y2 3 = gpAddr := (I3.hy 3 (by decide)).trans hgp
  have hy0' : y2 0 = 0 := (I3.hy 0 (by decide)).trans hx0
  have hD2 := hD.keep I3.hK
  unfold dataLo dataLen at hD2
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  -- `write(stderr, ": ", 2)`
  wp_step
  rotate_left
  · rw [hy3']; rw_pre hD2
  rw [hy3', show gpAddr + 18446744073709549664#64 = stderrAddr from rfl, I3.se, Option.getD_some]
  iterate 4 wp_step
  have hst := perr_strs.1.cstring (μ := ν2) I3.ht
  have hl : (strA 4).length = 2 := by rw [perr_fmt.2.1]; rfl
  have hw2 := cstring_write hst.1 hst.2
  rw [hl] at hw2
  refine perr_wcall n x f μ os pe hx0 hD hsp hf _ _ _ _ (by pinv I3) (by reg_simp) ?_ ?_ ?_
  · reg_simp; exact hw2.1
  · reg_simp; exact hw2.2
  intro y3 ν3 os3 I4 _ hF3
  have hs3'' : ν3.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19) :=
    hF3.load hs3' fun i hi h => by unfold writeFoot InR at h; rcases h with h | h <;> bv_omega
  have hD3 := hD.keep I4.hK
  unfold dataLo dataLen at hD3
  reg_simp; simp only [BitVec.reduceAnd, BitVec.reduceNot]
  -- `ld s3, 8(sp)`; `j &perror+0x28`
  wp_step; all_goals (try rw [I4.y2]); all_goals try rw_pre hD3
  rw [hs3'', Option.getD_some]
  wp_step
  exact perr_msg n x f μ os pe hx0 hgp hD hsp hf k _ _ _ _ (by pinv I4) (by reg_simp)

set_option maxHeartbeats 4000000 in
/-- `perror(s)` writes `"s: <message>\n"` (or just `"<message>\n"`) to `stderr`. -/
theorem perror_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (pe : Addr)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ)
    (hsp : SpOk 1376 (x 2)) (hse : μ.load stderrAddr 8 = some pe) (hf : FilePtr pe)
    (hpos : PosOk μ pe) (hout : FileOut μ os pe)
    (hs : x 10 ≠ 0 → ∃ s, μ.cstring (x 10) s ∧ DataRange (x 10) (s.length + 1) ∧
      AboveSp (x 10) (s.length + 1) (x 2))
    (k : PerrK n x f μ os pe) :
    Wp n ⟨perrorAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hf' := hf; unfold FilePtr at hf'
  have hD' := hD
  unfold dataLo dataLen at hD'
  unfold perrorAddr
  wp_step; wps hD'; wps hD'; wps hD'; wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by
    simp only [μ1]
    exact (keepPerm_store _ _ _ _).trans <| (keepPerm_store _ _ _ _).trans <|
      (keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)
  have hF1s : Frame μ μ1 (InR (x 2 - 48) 48) := by stack_frame
  have hF1 : Frame μ μ1 (perrFoot (x 2) pe) := hF1s.mono fun _ h => by
    unfold InR at h; unfold perrFoot InR; left; bv_omega
  have ht1 : textSegment.loaded μ1 := Frame.text htext hF1 fun _ h => perrFoot_text hsp hf h
  have hD1 := hD.keep hK1
  have hD1' := hD1; unfold dataLo dataLen at hD1'
  have I0 : PInv x f μ os pe (updX x 2 (x 2 + 18446744073709551568#64)) f μ1 os := by
    refine ⟨fun j hj => ?_, by reg_simp, fun _ _ => rfl, ?_, ?_, ?_, ?_, hF1, hK1, ht1, ?_, ?_, ?_, rfl, rfl⟩
    · simp only [updX]; split
      · rename_i h; exact absurd (by simp [callerSaved]) (h.1 ▸ hj)
      · rfl
    · simp only [μ1]; mem_simp hD'
    · simp only [μ1]; mem_simp hD'
    · simp only [μ1]; mem_simp hD'
    · simp only [μ1]; mem_simp hD'
    · exact hF1s.load hse fun i hi h => by unfold InR stderrAddr at h; bv_omega
    · obtain ⟨p, hp, hp4⟩ := hpos
      exact ⟨p, hF1s.load hp fun i hi h => by unfold InR at h; bv_omega, hp4⟩
    · exact hout.frame hF1s (fun i hi h => by unfold InR at h; bv_omega) rfl
  -- `lw s2, errno`
  wp_step
  rotate_left
  · rw [hgp]; rw_pre hD1'
  wp_step
  pc_cases
  · exact perr_msg n x f μ os pe hx0 hgp hD hsp hf k _ _ _ _ (by pinv I0) (by reg_simp)
  obtain ⟨s, hs, hr, ha⟩ := hs (by simpa using hpc)
  have hrl := hr.lt
  have hs1 : μ1.cstring (x 10) s := hF1s.cstring hs fun i hi h => by
    unfold InR at h; unfold AboveSp at ha; bv_omega
  obtain ⟨c, hc, -⟩ := cstring_byte hs1 0 (by omega)
  simp only [BitVec.add_zero] at hc
  wp_step
  rotate_left
  · have := hr.byte (i := 0) (by omega); have := cstring_readable hs1 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at *
    exact ⟨‹_›, load_one_some hc, ‹_›⟩
  wp_step; wp_step
  pc_cases
  · exact perr_pre n x f μ os pe hx0 hgp hD hsp hf k _ _ _ _ (by pinv I0) (by reg_simp) s (by reg_simp)
      (by reg_simp; exact hs1) (by reg_simp; exact hr) (by reg_simp; exact ha)
  · exact perr_msg n x f μ os pe hx0 hgp hD hsp hf k _ _ _ _ (by pinv I0) (by reg_simp)

end JuicySteak.Image
