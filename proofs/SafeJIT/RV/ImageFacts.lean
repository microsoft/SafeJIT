/-
Facts about the ELF image: fetching from `.text` yields the decoded words.
-/
import SafeJIT.RV.Image

namespace SafeJIT.Image
open SafeJIT.Proc

theorem length_flatMap_bytes (ws : List Nat) :
    (ws.flatMap fun w => (List.range 8).map fun i => BitVec.ofNat 8 (w >>> (8 * i))).length =
      8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; omega

theorem u64Bytes_length (ws : List Nat) (n : Nat) (h : n ≤ 8 * ws.length) :
    (u64Bytes ws n).length = n := by
  simp only [u64Bytes, List.length_take, length_flatMap_bytes]; omega

theorem text_length : text.length = textLen := by
  unfold text; rw [List.length_map, List.length_range]

private theorem map_range_getElem (k : Nat)
    (hk : k < ((List.range textLen).map textAt).length) :
    ((List.range textLen).map textAt)[k] = textAt k := by
  simp only [List.getElem_map, List.getElem_range]

theorem text_getElem (k : Nat) (hk : k < text.length) : text[k] = textAt k := by
  have := map_range_getElem k (by unfold text at hk; exact hk)
  unfold text; exact this

theorem preText_length : preText.length = preTextLen :=
  u64Bytes_length _ _ (by decide +kernel)

theorem wordBytes_length (w : BitVec 32) : (wordBytes w).length = 4 := rfl

theorem length_flatMap_wordBytes (l : List TWord) :
    (l.flatMap fun t => wordBytes t.encode).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [List.flatMap_cons, List.length_append, ih, wordBytes_length]; simp; omega

theorem getD_flatMap_wordBytes (l : List TWord) (k i : Nat) (hk : k < l.length) (hi : i < 4) :
    (l.flatMap fun t => wordBytes t.encode).getD (4 * k + i) 0 = (wordBytes l[k].encode).getD i 0 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons t l ih =>
    rw [List.flatMap_cons]
    cases k with
    | zero =>
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [wordBytes_length]; omega)]
      simp
    | succ k =>
      simp only [List.getD_eq_getElem?_getD] at ih ⊢
      rw [List.getElem?_append_right (by simp [wordBytes_length]; omega)]
      simp only [wordBytes_length, List.getElem_cons_succ]
      rw [show 4 * (k + 1) + i - 4 = 4 * k + i by omega]
      exact ih k (by simp at hk; omega)

/-- Every byte written since the last instruction-cache flush is still writable:
then no read-only byte is stale in the instruction cache. -/
def DirtyW (μ : Mem) : Prop := ∀ x, μ.dirty x = true → ∃ c, μ x = some c ∧ c.perm.w = true

/-- Four bytes with an executable protection, holding the encoding of `w`, load as `w`. -/
theorem load_word' (μ : Mem) (a : Addr) (w : BitVec 32) (p : Perm) (hx : p.x = true)
    (hwrap : a.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ i < 4, μ (a + BitVec.ofNat 64 i) = some ⟨p, (wordBytes w).getD i 0⟩) :
    μ.load a 4 = some w ∧ μ.executable a 4 := by
  have e2 : a + 1 + 1 = a + BitVec.ofNat 64 2 := by bv_omega
  have e3 : a + 1 + 1 + 1 = a + BitVec.ofNat 64 3 := by bv_omega
  have h0 : μ a = some ⟨p, (wordBytes w).getD 0 0⟩ := by simpa using h 0 (by omega)
  have h1 : μ (a + 1) = _ := h 1 (by omega)
  have h2 : μ (a + 1 + 1) = _ := e2 ▸ h 2 (by omega)
  have h3 : μ (a + 1 + 1 + 1) = _ := e3 ▸ h 3 (by omega)
  refine ⟨?_, hwrap, fun i hi => ⟨_, h i hi, hx⟩⟩
  simp only [Mem.load, h0, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    wordBytes, List.getD_cons_zero, List.getD_cons_succ]
  congr 1
  bv_decide

/-- Four bytes with an executable, read-only protection, holding the encoding of
`w`, load as `w` and can be fetched. -/
theorem load_word (μ : Mem) (a : Addr) (w : BitVec 32) (p : Perm) (hx : p.x = true)
    (hpw : p.w = false) (hdw : DirtyW μ) (hwrap : a.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ i < 4, μ (a + BitVec.ofNat 64 i) = some ⟨p, (wordBytes w).getD i 0⟩) :
    μ.load a 4 = some w ∧ μ.fetchable a 4 := by
  refine ⟨(load_word' μ a w p hx hwrap h).1, (load_word' μ a w p hx hwrap h).2, fun i hi => ?_⟩
  cases hd : μ.dirty (a + BitVec.ofNat 64 i)
  · rfl
  · obtain ⟨c, hc, hcw⟩ := hdw _ hd
    rw [h i hi] at hc; cases hc; simp_all

theorem textBase_toNat : textBase.toNat = &main := rfl
theorem vaddr0_toNat : (&__ehdr_start : Addr).toNat = &__ehdr_start := rfl


/-- The address of text word `k`. -/
def textAddr (k : Nat) : Addr := textBase + BitVec.ofNat 64 (4 * k)

/-- **Fetching from `.text`.** In a memory where the image is loaded, text word `k`
can be fetched and holds `(textAt k).encode`. -/
theorem text_fetch (μ : Mem) (hs : textSegment.loaded μ) (hdw : DirtyW μ) (k : Nat)
    (hk' : k < textLen) :
    μ.load (textAddr k) 4 = some (textAt k).encode ∧ μ.fetchable (textAddr k) 4 := by
  have hk : k < text.length := by rw [text_length]; exact hk'
  rw [← text_getElem k hk]
  rw [textLen_eq] at hk'
  apply load_word _ _ _ ⟨true, false, true⟩ rfl rfl hdw
  · simp only [textAddr, textBase_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · intro i hi
    have hp := preTextLen_eq
    have hb := hs (preTextLen + 4 * k + i) (by rw [textMemsz_eq]; omega)
    have ha : (&__ehdr_start : Addr) + BitVec.ofNat 64 (preTextLen + 4 * k + i) =
        textAddr k + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      simp only [textAddr, textBase_toNat, vaddr0_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hd : (preText ++ text.flatMap (fun t => wordBytes t.encode) ++ postText).getD
        (preTextLen + 4 * k + i) 0 = (wordBytes (text[k]'hk).encode).getD i 0 := by
      rw [List.append_assoc]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [preText_length]; omega),
        preText_length, show preTextLen + 4 * k + i - preTextLen = 4 * k + i by omega,
        List.getElem?_append_left (by rw [length_flatMap_wordBytes]; omega)]
      have := getD_flatMap_wordBytes text k i hk hi
      simp only [List.getD_eq_getElem?_getD] at this
      exact this
    rw [← ha, ← hd]
    exact hb

theorem textAddr_textPC (k : Nat) (hk : k < textLen) : TextPC (textAddr k) := by
  have hk' := hk
  rw [textLen_eq] at hk'
  refine ⟨?_, .inr ⟨?_, ?_⟩⟩ <;>
  simp only [textAddr, BitVec.toNat_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_umod,
    BitVec.toNat_add, BitVec.toNat_ofNat, textBase_toNat,
    show (0 : Addr).toNat = 0 from rfl, Nat.reduceMod, Nat.reducePow] <;> omega

/-- **The rule for a text instruction.** In a `Cfg` state at text word `k`, with the
text segment loaded and `textAt k = .insn i`, one cycle takes the step `i.Sem`. -/
theorem stepOK_text {Inv : PState → Prop} (σ : PState) (hc : Cfg σ.regs)
    (ht : textSegment.loaded σ.mem) (hdw : DirtyW σ.mem) (k : Nat) (hk : k < textLen)
    (hpc : σ.regs .PC = textAddr k) (i : Instr) (hi : textAt k = .insn i)
    (hpre : i.Pre σ.regs σ.mem)
    (hinv : ∀ σ', Cfg σ'.regs → σ'.os = σ.os → i.Sem σ.regs σ.mem σ'.regs σ'.mem → Inv σ') :
    StepOK Inv σ := by
  obtain ⟨hf, hx⟩ := text_fetch σ.mem ht hdw k hk
  rw [hi] at hf
  rw [← hpc] at hf hx
  exact stepOK_instr i σ hc (hpc ▸ textAddr_textPC k hk) hf hx hpre hinv

/-- Text word `k` is an `ecall`: the process is at a syscall. -/
theorem atEcall_text (σ : PState) (ht : textSegment.loaded σ.mem) (hdw : DirtyW σ.mem) (k : Nat) (hk : k < textLen)
    (hpc : σ.regs .PC = textAddr k) (hi : textAt k = .ecall) : atEcall σ := by
  obtain ⟨hf, hx⟩ := text_fetch σ.mem ht hdw k hk
  rw [hi] at hf
  exact ⟨hpc ▸ hx, hpc ▸ hf⟩

/-- **The goal of the project**: the `safejit` binary never gets stuck. -/
def BinarySafe : Prop := Safe entry segments

/-- `BinarySafe`, for the argument lists satisfying `P`. -/
def BinarySafeOn (P : List (List Byte) → Prop) : Prop := SafeOn P entry segments

end SafeJIT.Image
