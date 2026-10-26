/-
`js_error` formats with `%s` directives, and strings in `.rodata`.
-/
import JuicySteak.Prog.Heap

namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-- The NUL-free string `s` is at `a` in `.rodata`. -/
def RoStr (a : Addr) (s : List Byte) : Prop :=
  ∃ j, a = 0x4000e074#64 + BitVec.ofNat 64 j ∧ j + s.length + 1 ≤ 18560 ∧
    (∀ i < s.length + 1, (s ++ [0])[i]? = some (postText.getD (j + i) 0)) ∧ 0 ∉ s

/-- The C string `cs` at `v`, readable by `js_error`'s formatter. -/
def ErrStr (μ : Mem) (sp v : Addr) (cs : List Byte) : Prop :=
  Bytes μ v (cs ++ [0]) ∧ (errSink sp).Rd μ v (cs.length + 1) sp ∧ 0 ∉ cs

theorem RoStr.err {a : Addr} {s : List Byte} (h : RoStr a s) {μ : Mem} (ht : textSegment.loaded μ)
    {sp : Addr} (hsp : SpOk 1360 sp) : ErrStr μ sp a s := by
  obtain ⟨j, rfl, hj, hd, h0⟩ := h
  have hst := rodata_cstring ht j s hj hd h0
  have hr : DataRange (0x4000e074#64 + BitVec.ofNat 64 j) (s.length + 1) := by
    unfold DataRange; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = 0x40030ec0 from rfl, show stackTop.toNat = 0x44030ec0 from rfl] at hsp'
  have hb := hr; unfold DataRange at hb
  have hlo : 0x4000e074 ≤ (0x4000e074#64 + BitVec.ofNat 64 j).toNat ∧
      (0x4000e074#64 + BitVec.ofNat 64 j).toNat + s.length + 1 ≤ 0x4000e074 + 18560 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨cstring_Bytes hst hr, ⟨hr, hst.1, ⟨?_, ?_, fun h => absurd rfl h, fun _ => ?_⟩, ?_⟩, h0⟩
  all_goals simp only [AboveSp, Disj, errSink, eStatic]
  all_goals bv_omega

theorem Sink.Rd.mono_n {s : Sink} {μ : Mem} {a sp : Addr} {n m : Nat} (h : s.Rd μ a n sp) (hm : m ≤ n) :
    s.Rd μ a m sp := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by unfold DataRange at *; omega, can_in h2 (Nat.le_refl _) (by omega), h3.mono_n hm, ?_⟩
  unfold Disj at *; omega

theorem FmtA.lits_app {s : Sink} {μ : Mem} {sp : Addr} {args : List (BitVec 64)} :
    ∀ (l : List Byte) {t : List Byte} {m : Nat}, 37 ∉ l → FmtA s μ sp t args m →
      FmtA s μ sp (l ++ t) args (l.length + m)
  | [], _, _, _, h => by simpa using h
  | c :: l, t, m, hl, h => by
    rw [List.cons_append, List.length_cons, show l.length + 1 + m = (l.length + m) + 1 by omega]
    exact .lit c _ args _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (FmtA.lits_app l (fun h' => hl (List.mem_cons_of_mem _ h')) h)

/-- A `%s` directive printing the C string `cs` at `v`. -/
theorem FmtA.str {s : Sink} {μ : Mem} {sp : Addr} (t : List Byte) (v : Addr) (args : List (BitVec 64))
    (cs : List Byte) {m : Nat} (hB : Bytes μ v (cs ++ [0])) (hR : s.Rd μ v (cs.length + 1) sp) (h0 : 0 ∉ cs)
    (hm : FmtA s μ sp t args m) : FmtA s μ sp (37 :: 115 :: t) (v :: args) (max cs.length 6 + m) := by
  have hd : parseDir (115 :: t) = ⟨false, false, false, 0, none, 0, 115, t⟩ := by
    cases t <;> rfl
  refine FmtA.dir (115 :: t) (v :: args) _ m ?_ ?_
  · simp only [DirA, hd]
    refine ⟨by simp [Dir.nargs, Dir.hasArg, Dir.isInt], fun h => by simp [Dir.isInt] at h,
      fun h => by simp at h, fun _ => ?_, fun h => by simp at h, fun h => by simp at h,
      fun h => by simp [Dir.hasArg] at h⟩
    have hv : (v :: args).getD (Dir.valSlot ⟨false, false, false, 0, none, 0, 115, t⟩) 0 = v := by
      simp [Dir.valSlot]
    rw [hv]
    by_cases hv0 : v = 0
    · exact ⟨6, fun h => absurd hv0 h, fun _ => by omega, by simp [Dir.widthA]; omega⟩
    refine ⟨cs.length, fun _ => ?_, fun h => absurd h hv0, by simp [Dir.widthA]; omega⟩
    have hp : (Dir.precVA ⟨false, false, false, 0, none, 0, 115, t⟩ (v :: args)).slt 0 = true := by
      simp [Dir.precVA]
    have hl : ∀ i < cs.length + 1, μ.load (v + BitVec.ofNat 64 i) 1 = some ((cs ++ [0]).getD i 0) :=
      fun i hi => hB.2.2 i (by simpa using hi)
    refine ⟨fun h => absurd hp h, hR.mono_n (by omega), fun i hi h => ?_, fun _ => ⟨by simpa using hR, ?_⟩⟩
    · rw [hl i (by omega)] at h
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, Option.some.injEq] at h
      apply h0; rw [← h]; simp [List.getElem?_eq_getElem hi]
    · simpa using hl cs.length (by omega)
  · rw [hd]; simpa [Dir.nargs, Dir.hasArg, Dir.isInt] using hm

end JuicySteak.Image
