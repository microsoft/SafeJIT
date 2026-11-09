import JuicySteak.Prog.FmtTbl
import JuicySteak.Prog.FmtConv
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! # `__fmt`: the dispatch

From `bf24` (flags, width and precision parsed) `__fmt` reads the length modifier and branches
on the conversion through one of three jump tables (no length, `h`/`hh`, `l`) in `.rodata`. -/

/-! ## Parser suffixes -/

theorem pflags_len : ∀ (t : List Byte) (l z : Bool), (pflags t l z).2.2.length ≤ t.length
  | [], _, _ => by simp [pflags]
  | c :: t, l, z => by
    unfold pflags
    split
    · have := pflags_len t true z; simp at *; omega
    · split
      · have := pflags_len t l true; simp at *; omega
      · simp

theorem pnum_len : ∀ (t : List Byte) (v : Nat), (pnum t v).2.length ≤ t.length
  | [], _ => by simp [pnum]
  | c :: t, v => by
    unfold pnum
    split
    · have := pnum_len t (if v < 214748354 then v * 10 + (c.toNat - 48) else v); simp at *; omega
    · simp

theorem pw_len (t : List Byte) : (pw t).2.2.length ≤ t.length := by
  have h := pflags_len t false false
  unfold pw
  split
  · rename_i c r e
    split
    · rw [e] at h; simp at h ⊢; omega
    · have := pnum_len (c :: r) 0; rw [e] at h
      show (pnum (c :: r) 0).2.length ≤ _
      simp only [List.length_cons] at *; omega
  · simp

theorem pprec_len (t : List Byte) : (pprec t).2.length ≤ t.length := by
  unfold pprec
  split
  · rename_i c t
    split
    · split
      · rename_i d r; split
        · simp only [List.length_cons]; omega
        · have := pnum_len (d :: r) 0; simp only [List.length_cons] at *; omega
      · simp
    · simp
  · simp

theorem PPre.lt {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {os0 : OS} {fs acc : List Byte} {m : Nat}
    {y : Nat → BitVec 64} {ν : Mem} {os : OS} {i : Nat} {out : List Byte} {q : Nat}
    (P : PPre x s μ os0 fs acc m y ν os i out q) : i < q := by
  have h1 := congrArg List.length P.rest
  have h2 := pprec_len (pw (fs.drop (i + 1))).2.2
  have h3 := pw_len (fs.drop (i + 1))
  simp only [List.length_drop] at h1 h3
  have := P.hi; have := P.hq
  rcases Nat.lt_or_ge i q with h | h
  · exact h
  · exfalso
    rcases Nat.eq_or_lt_of_le h with e | e
    · subst e; omega
    · omega

/-- The conversion is the byte after the length modifier. -/
theorem pd_at {fs : List Byte} {t : List Byte} {q jc : Nat} (hr : fs.drop q = (pprec (pw t).2.2).2)
    (hl : (plen (fs.drop q)).2 = fs.drop jc) (hjc : jc < fs.length) :
    (parseDir t).conv = fs.getD jc 0 ∧ (parseDir t).rest = fs.drop (jc + 1) := by
  rw [parseDir_eq, ← hr]; unfold Dir.mk'; rw [hl, drop_getD hjc]; exact ⟨rfl, rfl⟩

theorem pd_end {fs : List Byte} {t : List Byte} {q : Nat} (hr : fs.drop q = (pprec (pw t).2.2).2)
    (hl : (plen (fs.drop q)).2 = []) : (parseDir t).conv = 0 ∧ (parseDir t).rest = [] := by
  rw [parseDir_eq, ← hr]; unfold Dir.mk'; rw [hl]; exact ⟨rfl, rfl⟩

theorem pd_end' {fs : List Byte} {t : List Byte} {q j : Nat} (hr : fs.drop q = (pprec (pw t).2.2).2)
    (hl : (plen (fs.drop q)).2 = fs.drop j) (hj : fs.length ≤ j) :
    (parseDir t).conv = 0 ∧ (parseDir t).rest = [] :=
  pd_end hr (by rw [hl]; simp; omega)

/-- The length modifier at `q`. -/
theorem plen_step {fs : List Byte} {q : Nat} (hq : q < fs.length) :
    (plen (fs.drop q)).2 =
      if fs.getD q 0 = 104 then (if fs.getD (q + 1) 0 = 104 then fs.drop (q + 2) else fs.drop (q + 1))
      else if fs.getD q 0 = 108 then (if fs.getD (q + 1) 0 = 108 then fs.drop (q + 2) else fs.drop (q + 1))
      else if fs.getD q 0 = 122 then fs.drop (q + 1) else fs.drop q := by
  rw [drop_getD hq]
  rcases Nat.lt_or_ge (q + 1) fs.length with h1 | h1
  · rw [drop_getD h1, show q + 1 + 1 = q + 2 from rfl]
    simp only [plen]
    by_cases a : fs.getD q 0 = 104 <;> by_cases b : fs.getD (q + 1) 0 = 104 <;>
      by_cases a' : fs.getD q 0 = 108 <;> by_cases b' : fs.getD (q + 1) 0 = 108 <;>
      by_cases a'' : fs.getD q 0 = 122 <;> simp_all
  · have e : fs.drop (q + 1) = [] := by simp; omega
    rw [e, getD_end h1]
    simp only [plen]
    by_cases a : fs.getD q 0 = 104 <;> by_cases a' : fs.getD q 0 = 108 <;>
      by_cases a'' : fs.getD q 0 = 122 <;> simp_all

theorem getD_pos {fs : List Byte} {k : Nat} (h : fs.getD k 0 ≠ 0) : k < fs.length := by
  rcases Nat.lt_or_ge k fs.length with h' | h'
  · exact h'
  · exact absurd (getD_end h') h

theorem getD_zero {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {fs : List Byte} (C : PCtx x s μ fs) {k : Nat}
    (h : fs.getD k 0 = 0) : fs.length ≤ k := by
  rcases Nat.lt_or_ge k fs.length with h' | h'
  · exfalso; apply C.nz _ _ h
    simp [List.getD_eq_getElem?_getD, h']
  · exact h'

/-! ## The jump tables -/

/-- `zext.b (c - 69)`, as computed by `addiw; zext.b`. -/
theorem kE_gt {v : BitVec 64} {c : Byte} (hv : v = c.setWidth 64)
    (h : 51#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (v + 18446744073709551547#64)) &&& 255#64) :
    c ≠ 100 ∧ c ≠ 105 ∧ c ≠ 117 ∧ c ≠ 120 ∧ c ≠ 88 ∧ c ≠ 99 ∧ c ≠ 115 ∧ c ≠ 101 ∧ c ≠ 69 := by
  subst hv; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem kE_le {v : BitVec 64} {c : Byte} (hv : v = c.setWidth 64)
    (h : ¬ 51#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (v + 18446744073709551547#64)) &&& 255#64) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (v + 18446744073709551547#64)) &&& 255#64 =
      BitVec.ofNat 64 ((c.toNat + 187) % 256) ∧ (c.toNat + 187) % 256 < 52 ∧
      c = BitVec.ofNat 8 ((c.toNat + 187) % 256 + 69) := by
  subst hv
  have e : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (c.setWidth 64 + 18446744073709551547#64)) &&& 255#64 =
      (c + 187#8).setWidth 64 := by bv_decide
  have e2 : (c + 187#8).setWidth 64 = BitVec.ofNat 64 ((c.toNat + 187) % 256) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [e, e2] at h ⊢
  have hc := c.isLt
  rw [BitVec.lt_def] at h; simp at h
  refine ⟨rfl, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]; omega

theorem tbl_ld {ν : Mem} (hs : textSegment.loaded ν) {v : BitVec 64} {c : Byte} (hv : v = c.setWidth 64)
    {off : Nat} (hal : off % 4 = 0) (hoff : off + 208 ≤ 18560) {T : Byte → BitVec 32}
    (hT : ∀ k < 52, roW (off + 4 * k) = T (BitVec.ofNat 8 (k + 69))) {B : BitVec 64}
    (hB : B = &_etext#64 + BitVec.ofNat 64 off)
    (h : ¬ 51#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (v + 18446744073709551547#64)) &&& 255#64) :
    let a := (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (v + 18446744073709551547#64)) &&& 255#64) <<< 2#6 + B
    DataAddr a 4 ∧ ν.load a 4 = some (T c) ∧ ν.readable a 4 := by
  obtain ⟨h1, h2, h3⟩ := kE_le hv h
  intro a
  have ha : a = &_etext#64 + BitVec.ofNat 64 (off + 4 * ((c.toNat + 187) % 256)) := by
    simp only [a]; rw [h1, hB]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have := rodata_w4 hs (off + 4 * ((c.toNat + 187) % 256)) (by omega) (by omega) ha
  rwa [hT _ h2, ← h3] at this

theorem isInt_d {d : Dir} (h : d.conv = 100) : d.isInt = true := by simp [Dir.isInt, h]

theorem hasArg_no {d : Dir} {c : Byte} (hc : d.conv = c)
    (h : c ≠ 100 ∧ c ≠ 105 ∧ c ≠ 117 ∧ c ≠ 120 ∧ c ≠ 88 ∧ c ≠ 99 ∧ c ≠ 115 ∧ c ≠ 101 ∧ c ≠ 69) :
    d.hasArg = false := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only [Dir.hasArg, Dir.isInt, hc]; simp
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩

section
variable {x : Nat → BitVec 64} {s : Sink} {μ : Mem} {os0 : OS} {fs acc : List Byte} {m : Nat}
  {y : Nat → BitVec 64} {ν : Mem} {os : OS} {i : Nat} {out : List Byte}

/-- The handlers' continuation, for every `f'` agreeing with `f` off `fa0`. -/
def DK (n : Nat) (f x : Nat → BitVec 64) (s : Sink) (μ : Mem) (os0 : OS) (fs acc : List Byte) (m i : Nat) : Prop :=
  ∀ f', FAg f f' → HK n f' x s μ os0 fs acc m i

macro "hclob" H:term:max : tactic => `(tactic| exact ($H).clob (by clobbers) (by reg_eq ($H).y25) (by reg_simp))

set_option hygiene false in
/-- After `lw a4, table[c - 69]`: `jr a4` to the handler. -/
macro "jr_fin" T:ident hX:ident aX:term:max hI:ident aI:term:max : tactic => `(tactic| (
  have hz : LdRegs y y (x 11) j := ⟨fun _ _ => rfl, rfl, H.y25⟩
  by_cases e1 : c = 69 ∨ c = 101
  · replace h14 : y 14 = &__fmt+0x4f4#64 := by rw [h14]; rcases e1 with e | e <;> rw [e] <;> decide
    wp_step; try simp only [h14, BitVec.reduceAnd]
    exact pB_c28c n f C H (by rw [hc]; rcases e1 with e | e <;> simp [e]) _ hz (by rw [h13, hc]) (fun v => hN _ (FAg.upd f v))
  by_cases e2 : c = 99
  · replace h14 : y 14 = &__fmt+0x5f8#64 := by rw [h14, e2]; decide
    wp_step; try simp only [h14, BitVec.reduceAnd]
    exact pB_c390 n f C H (by rw [hc, e2]) _ hz (hN f fun _ _ => rfl)
  by_cases e3 : c = 115
  · replace h14 : y 14 = &__fmt+0x58c#64 := by rw [h14, e3]; decide
    wp_step; try simp only [h14, BitVec.reduceAnd]
    exact pB_c324 n f C H (by rw [hc, e3]) _ hz (hN f fun _ _ => rfl)
  by_cases e4 : c = 88 ∨ c = 117 ∨ c = 120
  · replace h14 : y 14 = $aX := by rw [h14]; rcases e4 with e | e | e <;> rw [e] <;> decide
    wp_step; try simp only [h14, BitVec.reduceAnd]
    exact $hX n f C H (by rcases e4 with e | e | e <;> simp [Dir.isInt, hc, e]) _ hz (hN f fun _ _ => rfl)
  by_cases e5 : c = 105
  · replace h14 : y 14 = $aI := by rw [h14, e5]; decide
    wp_step; try simp only [h14, BitVec.reduceAnd]
    exact $hI n f C H (by simp [Dir.isInt, hc, e5]) _ hz (hN f fun _ _ => rfl)
  · replace h14 : y 14 = &__fmt+0x2c8#64 := by
      rw [h14]; simp only [$T:ident, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5]; decide
    wp_step; try simp only [h14, BitVec.reduceAnd]
    simp only [not_or] at e1 e4
    exact pB_c060 n f C H (hasArg_no hc ⟨hd, e5, e4.2.1, e4.2.2, e4.1, e2, e3, e1.2, e1.1⟩)
      (by rw [hc]; exact h37) (hN f fun _ _ => rfl)))

set_option maxHeartbeats 8000000 in
theorem pD_bf80 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) {c : Byte} (hc : (parseDir (fs.drop (i + 1))).conv = c)
    (hd : c ≠ 100) (h37 : c ≠ 37) (h14 : y 14 = BitVec.signExtend 64 (tgt0 c))
    (h13 : y 13 = c.setWidth 64) (hN : DK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x1e8#64, y, f, ν, os⟩ := by
  jr_fin tgt0 pB_c144 &__fmt+0x3ac#64 pB_c3e8 &__fmt+0x650#64

set_option maxHeartbeats 8000000 in
theorem pD_c04c (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) {c : Byte} (hc : (parseDir (fs.drop (i + 1))).conv = c)
    (hd : c ≠ 100) (h37 : c ≠ 37) (h14 : y 14 = BitVec.signExtend 64 (tgtH c))
    (h13 : y 13 = c.setWidth 64) (hN : DK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x2b4#64, y, f, ν, os⟩ := by
  jr_fin tgtH pB_c26c &__fmt+0x4d4#64 pB_c2c0 &__fmt+0x528#64

set_option maxHeartbeats 8000000 in
theorem pD_c0f0 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) {c : Byte} (hc : (parseDir (fs.drop (i + 1))).conv = c)
    (hd : c ≠ 100) (h37 : c ≠ 37) (h14 : y 14 = BitVec.signExtend 64 (tgtL c))
    (h13 : y 13 = c.setWidth 64) (hN : DK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x358#64, y, f, ν, os⟩ := by
  jr_fin tgtL pB_c2b0 &__fmt+0x518#64 pB_c184 &__fmt+0x3ec#64

theorem PPre.ph {q : Nat} (P : PPre x s μ os0 fs acc m y ν os i out q) {z : Nat → BitVec 64}
    (hc : Clobbers y z pTmp) {j : Nat} (h25 : z 25 = x 11 + BitVec.ofNat 64 j) (h8 : z 8 = y 8) (hij : i < j)
    (hj : j ≤ fs.length) (hr : fs.drop j = (parseDir (fs.drop (i + 1))).rest) :
    PH x s μ os0 fs acc m z ν os i out j := by
  have e18 : z 18 = y 18 := hc 18 (by decide)
  exact ⟨by rw [e18]; exact P.A.clob hc, P.hi, P.h37, hij, hj, hr, h25, by rw [h8, e18]; exact P.y8⟩

/-- The handler for the conversion at `jc`, `s9 = fmt + jc + 1`. -/
theorem PPre.phc {q : Nat} (P : PPre x s μ os0 fs acc m y ν os i out q) {z : Nat → BitVec 64}
    (hc : Clobbers y z pTmp) {jc : Nat} (h25 : z 25 = x 11 + BitVec.ofNat 64 (jc + 1)) (h8 : z 8 = y 8)
    (hl : (plen (fs.drop q)).2 = fs.drop jc) (hjc : jc < fs.length) (hqj : q ≤ jc) :
    PH x s μ os0 fs acc m z ν os i out (jc + 1) ∧ (parseDir (fs.drop (i + 1))).conv = fs.getD jc 0 := by
  obtain ⟨e1, e2⟩ := pd_at P.rest hl hjc
  have := P.lt
  exact ⟨P.ph hc h25 h8 (by omega) hjc e2.symm, e1⟩

theorem PPre.go {q : Nat} (P : PPre x s μ os0 fs acc m y ν os i out q) {z : Nat → BitVec 64}
    (hc : Clobbers y z pTmp) {jc : Nat} (h25 : z 25 = x 11 + BitVec.ofNat 64 (jc + 1)) (h8 : z 8 = y 8)
    (hl : (plen (fs.drop q)).2 = fs.drop jc) (hjc : jc < fs.length) (hqj : q ≤ jc) {n : Nat} {pc : BitVec 64}
    {f : Nat → BitVec 64}
    (k : PH x s μ os0 fs acc m z ν os i out (jc + 1) → (parseDir (fs.drop (i + 1))).conv = fs.getD jc 0 →
      Wp n ⟨pc, z, f, ν, os⟩) : Wp n ⟨pc, z, f, ν, os⟩ :=
  k (P.phc hc h25 h8 hl hjc hqj).1 (P.phc hc h25 h8 hl hjc hqj).2

/-- The end of the format after a (possibly empty) length modifier. -/
theorem pD_end (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {q : Nat}
    (P : PPre x s μ os0 fs acc m y ν os i out q) {z : Nat → BitVec 64} (hc : Clobbers y z pTmp) {j : Nat}
    (h25 : z 25 = x 11 + BitVec.ofNat 64 j) (h8 : z 8 = y 8) (hl : (plen (fs.drop q)).2 = fs.drop j)
    (hj : fs.length ≤ j) (hj' : j ≤ fs.length) (hN : DK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x2c8#64, z, f, ν, os⟩ := by
  obtain ⟨e1, e2⟩ := pd_end' P.rest hl hj
  have := P.lt; have := P.hq
  refine pB_c060 n f C (P.ph hc h25 h8 (by omega) hj' (by rw [e2]; simp; omega)) ?_ (by rw [e1]; decide)
    (hN f fun _ _ => rfl)
  simp [Dir.hasArg, Dir.isInt, e1]

set_option maxHeartbeats 8000000 in
/-- `bf54`: `%` or the no-length table. -/
theorem pD_bf54 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) {c : Byte} (hc : (parseDir (fs.drop (i + 1))).conv = c)
    (h13 : y 13 = c.setWidth 64) (hd : c ≠ 100) (hN : DK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x1bc#64, y, f, ν, os⟩ := by
  have hy0 := H.A.L.y0
  have hs := H.A.L.text
  wp_step; wp_step
  pc_cases
  · have h37 : c = 37 := by rw [h13] at hpc; bv_decide
    refine pB_c23c (j := j) (out := out) n f C ?_ (hc.trans h37) (hN f fun _ _ => rfl)
    hclob H
  have h37 : c ≠ 37 := fun e => hpc (by rw [h13, e]; rfl)
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · refine pB_c060 (j := j) (out := out) n f C ?_ (hasArg_no hc (kE_gt h13 hpc)) (by rw [hc]; exact h37) (hN f fun _ _ => rfl)
    hclob H
  have T := tbl_ld hs h13 (by decide) (by decide) tbl0_eq (B := 1073808256#64) (by decide) hpc
  wp_step; wp_step; wp_step; wp_step; wp_step
  all_goals try exact ⟨T.1, ⟨_, T.2.1⟩, T.2.2⟩
  rw [T.2.1]; simp only [Option.getD_some]
  exact pD_bf80 n f C (H.clob (by clobbers) (by reg_eq H.y25) (by reg_simp)) hc hd h37 (by reg_simp) (by reg_simp; exact h13) hN

set_option maxHeartbeats 8000000 in
/-- `c020`: `%` or the `h` table. -/
theorem pD_c020 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) {c : Byte} (hc : (parseDir (fs.drop (i + 1))).conv = c)
    (h13 : y 13 = c.setWidth 64) (hd : c ≠ 100) (hN : DK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x288#64, y, f, ν, os⟩ := by
  have hy0 := H.A.L.y0
  have hs := H.A.L.text
  wp_step; wp_step
  pc_cases
  · have h37 : c = 37 := by rw [h13] at hpc; bv_decide
    refine pB_c23c (j := j) (out := out) n f C ?_ (hc.trans h37) (hN f fun _ _ => rfl)
    hclob H
  have h37 : c ≠ 37 := fun e => hpc (by rw [h13, e]; rfl)
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · refine pB_c060 (j := j) (out := out) n f C ?_ (hasArg_no hc (kE_gt h13 hpc)) (by rw [hc]; exact h37) (hN f fun _ _ => rfl)
    hclob H
  have T := tbl_ld hs h13 (by decide) (by decide) tblH_eq (B := 1073808464#64) (by decide) hpc
  wp_step; wp_step; wp_step; wp_step; wp_step
  all_goals try exact ⟨T.1, ⟨_, T.2.1⟩, T.2.2⟩
  rw [T.2.1]; simp only [Option.getD_some]
  exact pD_c04c n f C (H.clob (by clobbers) (by reg_eq H.y25) (by reg_simp)) hc hd h37 (by reg_simp) (by reg_simp; exact h13) hN

set_option maxHeartbeats 8000000 in
/-- `c0c4`: `%` or the `l` table. -/
theorem pD_c0c4 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {j : Nat}
    (H : PH x s μ os0 fs acc m y ν os i out j) {c : Byte} (hc : (parseDir (fs.drop (i + 1))).conv = c)
    (h13 : y 13 = c.setWidth 64) (hd : c ≠ 100) (hN : DK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x32c#64, y, f, ν, os⟩ := by
  have hy0 := H.A.L.y0
  have hs := H.A.L.text
  wp_step; wp_step
  pc_cases
  · have h37 : c = 37 := by rw [h13] at hpc; bv_decide
    refine pB_c23c (j := j) (out := out) n f C ?_ (hc.trans h37) (hN f fun _ _ => rfl)
    hclob H
  have h37 : c ≠ 37 := fun e => hpc (by rw [h13, e]; rfl)
  wp_step; wp_step; wp_step; wp_step
  pc_cases
  · refine pB_c060 (j := j) (out := out) n f C ?_ (hasArg_no hc (kE_gt h13 hpc)) (by rw [hc]; exact h37) (hN f fun _ _ => rfl)
    hclob H
  have T := tbl_ld hs h13 (by decide) (by decide) tblL_eq (B := 1073808672#64) (by decide) hpc
  wp_step; wp_step; wp_step; wp_step; wp_step
  all_goals try exact ⟨T.1, ⟨_, T.2.1⟩, T.2.2⟩
  rw [T.2.1]; simp only [Option.getD_some]
  exact pD_c0f0 n f C (H.clob (by clobbers) (by reg_eq H.y25) (by reg_simp)) hc hd h37 (by reg_simp) (by reg_simp; exact h13) hN

set_option maxHeartbeats 8000000 in
/-- `c1bc`: the `z` modifier. -/
theorem pD_c1bc (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {q : Nat}
    (P : PPre x s μ os0 fs acc m y ν os i out q) {z : Nat → BitVec 64} (hz : Clobbers y z pTmp)
    (z0 : z 0 = 0) (z25 : z 25 = x 11 + BitVec.ofNat 64 q) (z8 : z 8 = y 8) (hc0 : fs.getD q 0 = 122)
    (hN : DK n f x s μ os0 fs acc m i) : Wp n ⟨&__fmt+0x424#64, z, f, ν, os⟩ := by
  have hq0 : q < fs.length := getD_pos (by rw [hc0]; decide)
  have hl := plen_step hq0
  rw [hc0, if_neg (by decide), if_neg (by decide), if_pos rfl] at hl
  obtain ⟨hb1, hA1, hR1⟩ := PLoop.bytes C P.A.L (q + 1) (by omega)
  wp_step
  all_goals try (rw [z25, add_ofNat_add_one]; exact ⟨hA1, ⟨_, hb1⟩, hR1⟩)
  rw [z25, add_ofNat_add_one, hb1]; simp only [Option.getD_some]
  wp_step
  pc_cases
  · have hc1 : fs.getD (q + 1) 0 = 0 := by bv_decide
    wp_step
    exact pD_end n f C P (hz.trans (by clobbers)) (by reg_simp; rw [z25, add_ofNat_add_one]) (by reg_eq z8)
      hl (getD_zero C hc1) (by omega) hN
  · have hc1 : fs.getD (q + 1) 0 ≠ 0 := by bv_decide
    wp_step; wp_step; wp_step; wp_step
    refine P.go (jc := q + 1) (hz.trans (by clobbers)) (by reg_simp; rw [z25, ofNat_add_ofNat])
      (by reg_eq z8) hl (getD_pos hc1) (by omega) fun H hcv => ?_
    pc_cases
    · exact pD_bf54 n f C H hcv (by reg_simp) (by bv_decide) hN
    · have hd : fs.getD (q + 1) 0 = 100 := by bv_decide
      exact pB_c1d4 n f C H (isInt_d (hcv.trans hd)) _ ⟨fun _ _ => rfl, rfl, H.y25⟩ (hN f fun _ _ => rfl)
set_option maxHeartbeats 16000000 in
/-- `c004`: the `h`/`hh` modifiers. -/
theorem pD_c004 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {q : Nat}
    (P : PPre x s μ os0 fs acc m y ν os i out q) {z : Nat → BitVec 64} (hz : Clobbers y z pTmp)
    (z0 : z 0 = 0) (z25 : z 25 = x 11 + BitVec.ofNat 64 q) (z8 : z 8 = y 8) (z12 : z 12 = 104#64)
    (hc0 : fs.getD q 0 = 104) (hN : DK n f x s μ os0 fs acc m i) : Wp n ⟨&__fmt+0x26c#64, z, f, ν, os⟩ := by
  have hq0 : q < fs.length := getD_pos (by rw [hc0]; decide)
  have hl := plen_step hq0
  rw [hc0, if_pos rfl] at hl
  obtain ⟨hb1, hA1, hR1⟩ := PLoop.bytes C P.A.L (q + 1) (by omega)
  wp_step
  all_goals try (rw [z25, add_ofNat_add_one]; exact ⟨hA1, ⟨_, hb1⟩, hR1⟩)
  rw [z25, add_ofNat_add_one, hb1]; simp only [Option.getD_some]
  wp_step
  pc_cases
  · have hc1 : fs.getD (q + 1) 0 = 104 := by bv_decide
    have hq1 : q + 1 < fs.length := getD_pos (by rw [hc1]; decide)
    rw [hc1, if_pos rfl] at hl
    obtain ⟨hb2, hA2, hR2⟩ := PLoop.bytes C P.A.L (q + 2) (by omega)
    wp_step
    all_goals try (rw [z25, ofNat_add_ofNat]; exact ⟨hA2, ⟨_, hb2⟩, hR2⟩)
    rw [z25, ofNat_add_ofNat, hb2]; simp only [Option.getD_some]
    wp_step
    pc_cases
    · have hc2 : fs.getD (q + 2) 0 = 0 := by bv_decide
      wp_step; wp_step
      exact pD_end n f C P (hz.trans (by clobbers)) (by reg_simp; rw [z25, ofNat_add_ofNat]) (by reg_eq z8)
        hl (getD_zero C hc2) (by omega) hN
    · have hc2 : fs.getD (q + 2) 0 ≠ 0 := by bv_decide
      wp_step; wp_step; wp_step; wp_step
      refine P.go (jc := q + 2) (hz.trans (by clobbers)) (by reg_simp; rw [z25, ofNat_add_ofNat])
        (by reg_eq z8) hl (getD_pos hc2) (by omega) fun H hcv => ?_
      pc_cases
      · exact pD_c020 n f C H hcv (by reg_simp) (by bv_decide) hN
      · have hd : fs.getD (q + 2) 0 = 100 := by bv_decide
        exact pB_c1b0 n f C H (isInt_d (hcv.trans hd)) _ ⟨fun _ _ => rfl, rfl, H.y25⟩ (hN f fun _ _ => rfl)
  · have hc1 : fs.getD (q + 1) 0 ≠ 104 := by bv_decide
    rw [if_neg hc1] at hl
    wp_step
    pc_cases
    · have hc1 : fs.getD (q + 1) 0 = 0 := by bv_decide
      wp_step
      exact pD_end n f C P (hz.trans (by clobbers)) (by reg_simp; rw [z25, add_ofNat_add_one]) (by reg_eq z8)
        hl (getD_zero C hc1) (by omega) hN
    · have hc1 : fs.getD (q + 1) 0 ≠ 0 := by bv_decide
      wp_step; wp_step; wp_step; wp_step
      refine P.go (jc := q + 1) (hz.trans (by clobbers)) (by reg_simp; rw [z25, ofNat_add_ofNat])
        (by reg_eq z8) hl (getD_pos hc1) (by omega) fun H hcv => ?_
      pc_cases
      · have hd : fs.getD (q + 1) 0 = 100 := by bv_decide
        exact pB_c108 n f C H (isInt_d (hcv.trans hd)) _ ⟨fun _ _ => rfl, rfl, H.y25⟩ (hN f fun _ _ => rfl)
      · exact pD_c020 n f C H hcv (by reg_simp) (by bv_decide) hN

set_option maxHeartbeats 16000000 in
/-- `c050`: the `l`/`ll` modifiers. -/
theorem pD_c050 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {q : Nat}
    (P : PPre x s μ os0 fs acc m y ν os i out q) {z : Nat → BitVec 64} (hz : Clobbers y z pTmp)
    (z0 : z 0 = 0) (z25 : z 25 = x 11 + BitVec.ofNat 64 q) (z8 : z 8 = y 8) (z12 : z 12 = 108#64)
    (hc0 : fs.getD q 0 = 108) (hN : DK n f x s μ os0 fs acc m i) : Wp n ⟨&__fmt+0x2b8#64, z, f, ν, os⟩ := by
  have hq0 : q < fs.length := getD_pos (by rw [hc0]; decide)
  have hl := plen_step hq0
  rw [hc0, if_neg (by decide), if_pos rfl] at hl
  obtain ⟨hb1, hA1, hR1⟩ := PLoop.bytes C P.A.L (q + 1) (by omega)
  wp_step
  all_goals try (rw [z25, add_ofNat_add_one]; exact ⟨hA1, ⟨_, hb1⟩, hR1⟩)
  rw [z25, add_ofNat_add_one, hb1]; simp only [Option.getD_some]
  wp_step
  pc_cases
  · have hc1 : fs.getD (q + 1) 0 = 108 := by bv_decide
    have hq1 : q + 1 < fs.length := getD_pos (by rw [hc1]; decide)
    rw [hc1, if_pos rfl] at hl
    obtain ⟨hb2, hA2, hR2⟩ := PLoop.bytes C P.A.L (q + 2) (by omega)
    wp_step
    all_goals try (rw [z25, ofNat_add_ofNat]; exact ⟨hA2, ⟨_, hb2⟩, hR2⟩)
    rw [z25, ofNat_add_ofNat, hb2]; simp only [Option.getD_some]
    wp_step
    pc_cases
    · have hc2 : fs.getD (q + 2) 0 ≠ 0 := by bv_decide
      wp_step; wp_step; wp_step; wp_step
      refine P.go (jc := q + 2) (hz.trans (by clobbers)) (by reg_simp; rw [z25, ofNat_add_ofNat])
        (by reg_eq z8) hl (getD_pos hc2) (by omega) fun H hcv => ?_
      pc_cases
      · exact pD_bf54 n f C H hcv (by reg_simp) (by bv_decide) hN
      · have hd : fs.getD (q + 2) 0 = 100 := by bv_decide
        exact pB_c228 n f C H (isInt_d (hcv.trans hd)) _ ⟨fun _ _ => rfl, rfl, H.y25⟩ (hN f fun _ _ => rfl)
    · have hc2 : fs.getD (q + 2) 0 = 0 := by bv_decide
      wp_step; wp_step
      exact pD_end n f C P (hz.trans (by clobbers)) (by reg_simp; rw [z25, ofNat_add_ofNat]) (by reg_eq z8)
        hl (getD_zero C hc2) (by omega) hN
  · have hc1 : fs.getD (q + 1) 0 ≠ 108 := by bv_decide
    rw [if_neg hc1] at hl
    wp_step
    pc_cases
    · have hc1 : fs.getD (q + 1) 0 ≠ 0 := by bv_decide
      wp_step; wp_step; wp_step
      refine P.go (jc := q + 1) (hz.trans (by clobbers)) (by reg_simp; rw [z25, ofNat_add_ofNat])
        (by reg_eq z8) hl (getD_pos hc1) (by omega) fun H hcv => ?_
      pc_cases
      · have hd : fs.getD (q + 1) 0 = 100 := by bv_decide
        exact pB_c184 n f C H (isInt_d (hcv.trans hd)) _ ⟨fun _ _ => rfl, rfl, H.y25⟩ (hN f fun _ _ => rfl)
      · exact pD_c0c4 n f C H hcv (by reg_simp) (by bv_decide) hN
    · have hc1 : fs.getD (q + 1) 0 = 0 := by bv_decide
      wp_step
      exact pD_end n f C P (hz.trans (by clobbers)) (by reg_simp; rw [z25, add_ofNat_add_one]) (by reg_eq z8)
        hl (getD_zero C hc1) (by omega) hN

set_option maxHeartbeats 16000000 in
/-- `bf24`: the length modifier and the conversion. -/
theorem pD_bf24 (n : Nat) (f : Nat → BitVec 64) (C : PCtx x s μ fs) {q : Nat}
    (P : PPre x s μ os0 fs acc m y ν os i out q) (hN : DK n f x s μ os0 fs acc m i) :
    Wp n ⟨&__fmt+0x18c#64, y, f, ν, os⟩ := by
  have hy0 := P.A.L.y0
  have h13 := P.y13
  have h25 := P.y25
  have hq := P.hq
  wp_step; wp_step; wp_step
  pc_cases
  · have hc0 : fs.getD q 0 = 104 := by bv_decide
    exact pD_c004 n f C P (by clobbers) (by reg_eq hy0) (by reg_eq h25) (by reg_simp)
      (by reg_simp; rw [h13, hc0]; rfl) hc0 hN
  wp_step; wp_step
  pc_cases
  · have hc0 : fs.getD q 0 = 108 := by bv_decide
    exact pD_c050 n f C P (by clobbers) (by reg_eq hy0) (by reg_eq h25) (by reg_simp)
      (by reg_simp; rw [h13, hc0]; rfl) hc0 hN
  wp_step; wp_step
  pc_cases
  · have hc0 : fs.getD q 0 = 122 := by bv_decide
    exact pD_c1bc n f C P (by clobbers) (by reg_eq hy0) (by reg_eq h25) (by reg_simp) hc0 hN
  have n1 : fs.getD q 0 ≠ 104 := by bv_decide
  have n2 : fs.getD q 0 ≠ 108 := by bv_decide
  have n3 : fs.getD q 0 ≠ 122 := by bv_decide
  wp_step
  pc_cases
  · have hc0 : fs.getD q 0 = 0 := by bv_decide
    have hlen := getD_zero C hc0
    exact pD_end n f C P (by clobbers) (by reg_eq h25) (by reg_simp)
      (by rw [List.drop_eq_nil_of_le hlen]; rfl) hlen hq hN
  · have hc0 : fs.getD q 0 ≠ 0 := by bv_decide
    have hl := plen_step (getD_pos hc0)
    rw [if_neg n1, if_neg n2, if_neg n3] at hl
    wp_step; wp_step; wp_step; wp_step
    refine P.go (jc := q) (by clobbers) (by reg_simp; rw [h25, add_ofNat_add_one])
      (by reg_simp) hl (getD_pos hc0) (by omega) fun H hcv => ?_
    pc_cases
    · have hd : fs.getD q 0 = 100 := by bv_decide
      exact pB_c30c n f C H (isInt_d (hcv.trans hd)) _ ⟨fun _ _ => rfl, rfl, H.y25⟩ (hN f fun _ _ => rfl)
    · exact pD_bf54 n f C H hcv (by reg_simp; exact h13) (by bv_decide) hN

end

end JuicySteak.Image
