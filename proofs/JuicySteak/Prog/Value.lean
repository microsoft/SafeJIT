/-
Value inspection: `type_name`, `rt_truthy`, `rt_get_length` (`src/runtime.c`).
-/
import JuicySteak.Prog.ErrFmt
import JuicySteak.Prog.Strtod

namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! ## Object headers -/

/-- The `type` word of an object of kind `k`. -/
def Kind.tag : Kind → BitVec 32
  | .str _ => 0
  | .arr => 1
  | .fn => 2
  | .nat => 3

/-- Owned bytes are read-write. -/
theorem HeapOk.rw {μ : Mem} {c e : Addr} {G : Ghost} (h : HeapOk μ c e G) {p a : Addr} {n : Nat}
    (ho : Owns G p a n) (hr : DataRange a n) : RW μ a n := by
  have hl := hr.lt
  refine ⟨hr, ⟨by omega, fun i hi => ?_⟩, ⟨by omega, fun i hi => ?_⟩⟩ <;>
  · obtain ⟨⟨cl, h1, h2, h3⟩, -⟩ := h.own _ _ (ho i hi)
    exact ⟨cl, h1, by assumption⟩

theorem RW.mono_n {μ : Mem} {a : Addr} {n m : Nat} (h : RW μ a n) (hm : m ≤ n) : RW μ a m :=
  ⟨by have := h.1; unfold DataRange at *; omega, can_in h.2.1 (Nat.le_refl _) (by omega),
    can_in h.2.2 (Nat.le_refl _) (by omega)⟩

/-- The first 8 bytes of an object are read-write; its `type` word is `k.tag`. -/
theorem HeapOk.hdr {μ : Mem} {c e : Addr} {G : Ghost} (h : HeapOk μ c e G) {p : Addr} {k : Kind}
    (hk : G.ty p = some k) :
    RW μ p 8 ∧ μ.load p 4 = some k.tag ∧ p.toNat % 16 = 0 := by
  have ho := h.obj p k hk
  cases k with
  | str cs => exact ⟨(h.rw ho.own ho.range).mono_n (by omega), ho.ty, ho.al⟩
  | arr => obtain ⟨_, _, _, o⟩ := ho; exact ⟨(h.rw o.own o.range).mono_n (by omega), o.ty, o.al⟩
  | fn => exact ⟨(h.rw ho.own ho.range).mono_n (by omega), ho.ty, ho.al⟩
  | nat => exact ⟨(h.rw ho.own ho.range).mono_n (by omega), ho.ty, ho.al⟩

theorem al16_4 {p : Addr} (h : p.toNat % 16 = 0) : p % BitVec.ofNat 64 4 = 0#64 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_umod]; omega

theorem RW.at4 {μ : Mem} {p : Addr} (h : RW μ p 8) (hal : p.toNat % 16 = 0) :
    DataAddr (p + 4#64) 4 ∧ μ.readable (p + 4#64) 4 := by
  have hlt := h.1.lt
  have e : (p + 4#64).toNat = p.toNat + 4 := by simp [BitVec.toNat_add]; omega
  have := RW.access (b := p + 4#64) (m := 4) h (by omega) (by omega) (by decide)
    (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_umod, e]; simp; omega)
  exact ⟨this.1, this.2.1⟩

/-! ## Value classification -/

theorem IsNum.hi {v : BitVec 64} (h : IsNum v) : ¬ 65529#64 < v >>> 48#6 := by
  unfold IsNum at h; rcases h with h | h <;> bv_decide

theorem IsSpecial.cases {v : BitVec 64} (h : IsSpecial v) :
    v = 0xFFFA000000000000#64 ∨ v = 0xFFFA000000000001#64 ∨ v = 0xFFFA000000000002#64 ∨
      v = 0xFFFA000000000003#64 := by
  obtain ⟨h1, h2⟩ := h
  have h2' : v &&& ptrMask ≤ 3#64 := by bv_omega
  unfold ptrMask at h2'
  bv_decide

theorem objTag_hi {v : BitVec 64} (h : v >>> 48 = 0xFFFC#64) :
    ¬ ¬ 65529#64 < v >>> 48#6 ∧ 1#64 < v + 3#64 <<< 49#6 ∧ v ≠ 18446744073709551613#64 <<< 49#6 + 2#64 ∧
      v ≠ 18446744073709551613#64 <<< 49#6 + 3#64 ∧ v <<< 16#6 >>> 16#6 = v &&& ptrMask := by
  unfold ptrMask; bv_decide

theorem objTag_truthy {v : BitVec 64} (h : v >>> 48 = 0xFFFC#64) :
    v ≠ 18446744073709551613#64 <<< 49#6 + 1#64 ∧ v ≠ 18446744073709551613#64 <<< 49#6 ∧
    1#64 < v + (3#64 <<< 49#6 + 18446744073709551614#64) ∧ v >>> 48#6 = 65532#64 ∧
    v <<< 16#6 >>> 16#6 = v &&& ptrMask := by
  unfold ptrMask
  bv_decide

/-! ## `type_name` -/

/-- The names `type_name` returns, in `.rodata`. -/
def TyName (a : Addr) : Prop := ∃ s, RoStr a s ∧ 37 ∉ s

def bstr (s : String) : List Byte := s.toList.map fun ch => BitVec.ofNat 8 ch.toNat

theorem tyName_at (j : Nat) (s : String) (h : (∀ i < (bstr s).length + 1,
      (bstr s ++ [0])[i]? = some (postText.getD (j + i) 0)) ∧ 0 ∉ bstr s ∧ 37 ∉ bstr s ∧
      j + (bstr s).length + 1 ≤ 18560) : TyName (&_etext#64 + BitVec.ofNat 64 j) :=
  ⟨bstr s, ⟨j, rfl, h.2.2.2, h.1, h.2.1⟩, h.2.2.1⟩

def typeNameAddr : Addr := &type_name#64

theorem type_name_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost)
    (hx0 : x 0 = 0) (hH : HeapOk μ c e G) (hv : ValOk G (x 10))
    (k : ∀ x', Clobbers x x' callerSaved → TyName (x' 10) → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ, os⟩) :
    Wp n ⟨typeNameAddr, x, f, μ, os⟩ := by
  simp only [BitVec.reduceNot] at k
  unfold typeNameAddr
  wp_step; wp_step; wp_step; wp_step
  rcases hv with hn | hs | ⟨kk, ho1, ho2⟩
  · rw [if_pos hn.hi]
    wp_step; wp_step; wp_step
    refine k _ (by unfold callerSaved; clobbers) ?_
    simp only [updX]; simp
    exact tyName_at 0xba4 "number" (by decide +kernel)
  · rcases hs.cases with h | h | h | h <;> rw [h] <;>
      (repeat (first | wp_step | rw [if_neg (by decide)] | rw [if_pos (by decide)]))
    all_goals
      refine k _ (by unfold callerSaved; clobbers) ?_
      simp only [updX]; simp
      first
        | exact tyName_at 0xbac "boolean" (by decide +kernel)
        | exact tyName_at 0x154 "null" (by decide +kernel)
        | exact tyName_at 0x15c "undefined" (by decide +kernel)
  · obtain ⟨hR, hl, hal⟩ := hH.hdr ho2
    obtain ⟨t1, t2, t3, t4, t5⟩ := objTag_hi ho1
    rw [if_neg t1]
    wp_step; wp_step; wp_step; wp_step; wp_step
    rw [if_neg (fun h => h t2)]
    have hR4 := hR.mono_n (m := 4) (by omega)
    repeat (first | (wp_step; all_goals (try rw [t5]); all_goals (try exact ⟨(RW.access hR4 (by omega) (by omega) (by decide) (al16_4 hal)).1, ⟨_, hl⟩, hR4.2.1⟩)) | rw [if_neg t3] | rw [if_neg t4])
    rw [hl]
    cases kk <;> simp only [Kind.tag, Option.getD_some] <;>
      (repeat (first | wp_step | rw [if_neg (by decide)] | rw [if_pos (by decide)]))
    all_goals
      refine k _ (by unfold callerSaved; clobbers) ?_
      simp only [updX]; simp
      first
        | exact tyName_at 0xbb4 "string" (by decide +kernel)
        | exact tyName_at 0xcec "array" (by decide +kernel)
        | exact tyName_at 0x1ac "function" (by decide +kernel)

/-! ## `rt_truthy` -/

def rtTruthyAddr : Addr := &rt_truthy#64

theorem rt_truthy_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost)
    (hx0 : x 0 = 0) (hH : HeapOk μ c e G) (hv : ValOk G (x 10))
    (k : ∀ x' f', Clobbers x x' callerSaved → FAgS f f' → (x' 10 = 0 ∨ x' 10 = 1) →
      Wp n ⟨x 1 &&& ~~~1#64, x', f', μ, os⟩) :
    Wp n ⟨rtTruthyAddr, x, f, μ, os⟩ := by
  simp only [BitVec.reduceNot] at k
  unfold rtTruthyAddr
  wp_step; wp_step; wp_step; wp_step; wp_step
  by_cases ht : x 10 >>> 48#6 = 65529#64
  · rw [if_pos ht]
    wp_step; wp_step; wp_step
    refine k _ _ (by unfold callerSaved; clobbers) (fun _ _ _ _ => rfl) ?_
    simp only [updX]; simp
    exact Classical.em _
  rw [if_neg ht]
  wp_step; wp_step; wp_step
  by_cases hd : ¬65528#64 < x 10 >>> 48#6
  · rw [if_pos hd]
    repeat' (first | wp_step | simp only [BitVec.reduceEq, ↓reduceIte] | split)
    all_goals
      refine k _ _ (by unfold callerSaved; clobbers) (fun r h1 h2 h3 => by simp [updF, h2, h3]) ?_
      simp only [updX]; try simp
  rw [if_neg hd]
  rcases hv with hn | hs | ⟨kk, ho1, ho2⟩
  · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
  · rcases hs.cases with h | h | h | h <;> rw [h] <;>
      (repeat' (first | wp_step | simp only [BitVec.reduceEq, ↓reduceIte, BitVec.reduceAdd,
        BitVec.reduceShiftLeft, BitVec.reduceULE, BitVec.reduceULT] |
        (split <;> try (exfalso; rename_i hc; revert hc; decide))))
    all_goals
      refine k _ _ (by unfold callerSaved; clobbers) (fun r h1 h2 h3 => rfl) ?_
      simp only [updX]; try simp
  · obtain ⟨hR, hl, hal⟩ := hH.hdr ho2
    obtain ⟨u1, u2, u3, u4, u5⟩ := objTag_truthy ho1
    have hR4 := hR.mono_n (m := 4) (by omega)
    have u3' : ¬¬ 1#64 < x 10 + (3#64 <<< 49#6 + 18446744073709551614#64) := fun h => h u3
    repeat (first | (wp_step; all_goals (try rw [u5]); all_goals (try exact ⟨(RW.access hR4 (by omega) (by omega) (by decide) (al16_4 hal)).1, ⟨_, hl⟩, hR4.2.1⟩)) | rw [if_neg u1] | rw [if_neg u2] | rw [if_neg u3'] | rw [if_pos u4])
    rw [hl]
    cases kk with
    | str cs =>
      have hs := hH.obj _ _ ho2
      simp only [Kind.tag, Option.getD_some]
      repeat (first | (wp_step; all_goals (try rw [u5]); all_goals (try exact ⟨(hR.at4 hal).1, ⟨_, hs.hlen⟩, (hR.at4 hal).2⟩)) | rw [if_neg (by decide)] | rw [if_pos (by decide)])
      refine k _ _ (by unfold callerSaved; clobbers) (fun r h1 h2 h3 => rfl) ?_
      simp only [updX]; simp
      exact Classical.em _
    | _ =>
      simp only [Kind.tag, Option.getD_some]
      repeat (first | wp_step | rw [if_neg (by decide)] | rw [if_pos (by decide)])
      refine k _ _ (by unfold callerSaved; clobbers) (fun r h1 h2 h3 => rfl) ?_
      simp only [updX]; simp

/-! ## `rt_get_length` -/

def rtGetLengthAddr : Addr := &rt_get_length#64

def lenErrPre : List Byte := bstr "TypeError: Cannot read properties of "
def lenErrPost : List Byte := bstr " (reading 'length')"

theorem lenErr_ro : RoStr (&_etext#64 + BitVec.ofNat 64 0xcf4) (lenErrPre ++ 37 :: 115 :: lenErrPost) :=
  ⟨0xcf4, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem lenErr_pre : 37 ∉ lenErrPre := by decide +kernel
theorem lenErr_post : ∀ c ∈ lenErrPost, c ≠ 37 := by decide +kernel

theorem objTag_len {v : BitVec 64} (h : v >>> 48 = 0xFFFC#64) :
    v >>> 48#6 = 65532#64 ∧ v <<< 16#6 >>> 16#6 = v &&& ptrMask := by
  unfold ptrMask; bv_decide

theorem lenNum_ok (G : Ghost) (w : BitVec 32) :
    ValOk G (BitVec.setWidth 64 w ||| 18444773748872577024#64) := .inl (.inr (by bv_decide))

theorem undef_ok (G : Ghost) : ValOk G 18445055223849287683#64 :=
  .inr (.inl ⟨by decide, by unfold ptrMask; decide⟩)

/-- The error tail of `rt_get_length` (`null`/`undefined` receiver): never returns. -/
theorem len_err (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hH : HeapOk μ c e G)
    (hsp : SpOk 1376 (x 2)) (hv : ValOk G (x 10)) :
    Wp n ⟨&rt_get_length+0x64#64, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  wp_step; wps hD'; wp_step
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (InR (x 2 - 16) 16) := by stack_frame
  have hW1 : World μ1 os c e := hW.stack (d := 16) (hsp.mono (by omega)) hF1 hK1
  have hH1 : HeapOk μ1 c e G := hH.frame hF1 (fun a ha => by
    right; unfold InR at ha; rw [show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
    (fun a h1 h2 => .inr ⟨h1, h2⟩)
  apply type_name_spec n _ f μ1 os c e G (by reg_simp; exact hx0) hH1 (by reg_simp; exact hv)
  intro x' hc hT
  obtain ⟨cs, hro, -⟩ := hT
  have hsp1 : SpOk 1360 (x 2 - 16#64) := by
    unfold SpOk at hsp ⊢; refine ⟨by bv_omega, by bv_omega, ?_⟩
    rw [show (x 2 - 16#64).toNat = (x 2).toNat - 16 by bv_omega]; omega
  obtain ⟨hB1, hR1, h01⟩ := hro.err hW1.text hsp1
  obtain ⟨hB, hR, h0⟩ := lenErr_ro.err hW1.text hsp1
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  pc_simp
  wp_step; wp_step; wp_step; wp_step
  have ea : (&_etext#64 + BitVec.ofNat 64 0xcf4) = 1073802600#64 := by decide
  rw [ea] at hB hR
  refine js_error_spec n _ f μ1 os c e (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW1
    (by reg_simp; rwa [show x 2 + 18446744073709551600#64 = x 2 - 16#64 by bv_omega]) _ (lenErrPre.length + (max cs.length 6 + lenErrPost.length))
    (by reg_simp; exact hB) (by reg_simp; rw [show x 2 + 18446744073709551600#64 = x 2 - 16#64 by bv_omega]; exact hR)
    (fun c hc h => h0 (h ▸ hc)) ?_
  reg_simp
  rw [show x 2 + 18446744073709551600#64 = x 2 - 16#64 by bv_omega]
  exact FmtA.lits_app _ lenErr_pre (FmtA.str _ _ _ cs hB1 hR1 h01 (FmtA.lits _ _ lenErr_post))

theorem num_len {v : BitVec 64} (h : IsNum v) :
    ¬ v >>> 48#6 = 65532#64 ∧ 1#64 < v + (3#64 <<< 49#6 + 18446744073709551614#64) := by
  unfold IsNum at h; rcases h with h | h <;> bv_decide

theorem rt_get_length_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hH : HeapOk μ c e G)
    (hsp : SpOk 1376 (x 2)) (hv : ValOk G (x 10))
    (k : ∀ x', Clobbers x x' callerSaved → ValOk G (x' 10) → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ, os⟩) :
    Wp n ⟨rtGetLengthAddr, x, f, μ, os⟩ := by
  simp only [BitVec.reduceNot] at k
  unfold rtGetLengthAddr
  wp_step; wp_step; wp_step; wp_step
  by_cases ho : x 10 >>> 48#6 = 65532#64
  · rcases hv with hn | hs | ⟨kk, ho1, ho2⟩
    · exact absurd ho (num_len hn).1
    · exfalso; have := hs.1; bv_decide
    rw [if_pos ho]
    obtain ⟨hR, hl, hal⟩ := hH.hdr ho2
    have u5 := (objTag_len ho1).2
    have hR4 := hR.mono_n (m := 4) (by omega)
    repeat (first | (wp_step; all_goals (try rw [u5]); all_goals (try exact ⟨(RW.access hR4 (by omega) (by omega) (by decide) (al16_4 hal)).1, ⟨_, hl⟩, hR4.2.1⟩)))
    rw [hl]
    cases kk with
    | str cs =>
      have hs := hH.obj _ _ ho2
      simp only [Kind.tag, Option.getD_some]
      repeat (first | (wp_step; all_goals (try rw [u5]); all_goals (try exact ⟨(hR.at4 hal).1, ⟨_, hs.hlen⟩, (hR.at4 hal).2⟩)) | rw [if_neg (by decide)] | rw [if_pos (by decide)])
      refine k _ (by unfold callerSaved; clobbers) ?_
      simp only [updX]; simp
      exact lenNum_ok G _
    | arr =>
      obtain ⟨len, cap, d, hs⟩ := hH.obj _ _ ho2
      simp only [Kind.tag, Option.getD_some]
      repeat (first | (wp_step; all_goals (try rw [u5]); all_goals (try exact ⟨(hR.at4 hal).1, ⟨_, hs.hlen⟩, (hR.at4 hal).2⟩)) | rw [if_neg (by decide)] | rw [if_pos (by decide)])
      refine k _ (by unfold callerSaved; clobbers) ?_
      simp only [updX]; simp
      exact lenNum_ok G _
    | _ =>
      simp only [Kind.tag, Option.getD_some]
      repeat (first | wp_step | rw [if_neg (by decide)] | rw [if_pos (by decide)])
      refine k _ (by unfold callerSaved; clobbers) ?_
      simp only [updX]; simp
      exact undef_ok G
  rw [if_neg ho]
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  by_cases hb : 1#64 < x 10 + (3#64 <<< 49#6 + 18446744073709551614#64)
  · rw [if_neg (fun h => h hb)]
    repeat wp_step
    refine k _ (by unfold callerSaved; clobbers) ?_
    simp only [updX]; simp
    exact undef_ok G
  rw [if_pos hb]
  exact len_err n _ f μ os c e G (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW hH
    (by reg_simp; exact hsp) (by reg_simp; exact hv)

end JuicySteak.Image
