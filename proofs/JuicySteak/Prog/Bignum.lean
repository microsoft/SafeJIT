/-
The fixed-size big integers of `src/libc/bignum.c`, used by the `%e` formatter
and `strtod`.
-/
import JuicySteak.Prog.Stdio
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! ## Big integers (`src/libc/bignum.c`)

A `bn` is 128 little-endian 32-bit limbs `d` followed by the limb count `n` (at
offset 512). Memory safety only depends on `0 ≤ n ≤ 128`; the routines check for
overflow themselves. -/

/-- `a` points to a well-formed `bn`. -/
def BnOk (μ : Mem) (a : Addr) : Prop :=
  RW μ a 516 ∧ a.toNat % 4 = 0 ∧ ∃ k : BitVec 32, μ.load (a + 512#64) 4 = some k ∧ k.toNat ≤ 128

/-- The continuation of a `bn` routine that may clobber `rs` and change the `bn`. -/
def BnK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr) (rs : List Nat) : Prop :=
  ∀ x' μ', Clobbers x x' rs → Frame μ μ' (InR a 516) → KeepPerm μ μ' → BnOk μ' a →
    textSegment.loaded μ' → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩

theorem BnOk.rw {μ : Mem} {a : Addr} (h : BnOk μ a) {b : Addr} {m : Nat} (h1 : a.toNat ≤ b.toNat)
    (h2 : b.toNat + m ≤ a.toNat + 516) (hm : 0 < m ∧ m < 2 ^ 64) (hal : b % BitVec.ofNat 64 m = 0) :
    DataAddr b m ∧ μ.readable b m ∧ μ.writable b m := RW.access h.1 h1 h2 hm hal

/-- Changes confined to writable memory leave the (read-only) text segment intact. -/
theorem loaded_frame_w {μ ν : Mem} {b : Addr} {m : Nat} (ht : textSegment.loaded μ)
    (hF : Frame μ ν (InR b m)) (hw : μ.writable b m) : textSegment.loaded ν :=
  Segment.loaded_frame ht hF fun i hi hI => by
    have hv : textSegment.vaddr = &__ehdr_start#64 := rfl
    have hp : textSegment.perm.w = false := rfl
    rw [hv] at hI
    obtain ⟨c, hc, hcw⟩ := hw.2 (&__ehdr_start#64 + BitVec.ofNat 64 i - b).toNat (by unfold InR at hI; bv_omega)
    rw [show b + BitVec.ofNat 64 (&__ehdr_start#64 + BitVec.ofNat 64 i - b).toNat =
      textSegment.vaddr + BitVec.ofNat 64 i by rw [hv]; unfold InR at hI; bv_omega, ht i hi] at hc
    cases hc; rw [hp] at hcw; exact absurd hcw (by decide)

theorem bn_fin {μ ν : Mem} {a : Addr} (ha : RW μ a 516 ∧ a.toNat % 4 = 0) (ht : textSegment.loaded μ)
    (hF : Frame μ ν (InR a 516)) (hK : KeepPerm μ ν) {k : BitVec 32}
    (hn : ν.load (a + 512#64) 4 = some k) (hk : k.toNat ≤ 128) :
    BnOk ν a ∧ textSegment.loaded ν :=
  ⟨⟨ha.1.keep hK, ha.2, k, hn, hk⟩, loaded_frame_w ht hF ha.1.2.2⟩

set_option maxHeartbeats 4000000 in
theorem bn_set_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (htext : textSegment.loaded μ) (hD : RW μ dataLo dataLen)
    (ha : RW μ (x 10) 516 ∧ (x 10).toNat % 4 = 0) (k : BnK n x f μ os (x 10) callerSaved) :
    Wp n ⟨&__bn_set#64, x, f, μ, os⟩ := by
  have hD' := hD; unfold dataLo dataLen at hD'
  have hal := ha.2
  have hr := ha.1.1.lt
  have hRW := ha.1
  wp_step; wp_step
  wps hRW; wps hRW; wp_step; wp_step
  have hr := hRW.1.lt
  pc_cases
  all_goals first
    | (wps hRW; wp_step
       mem_let ν
       have hF : Frame μ ν (InR (x 10) 516) := by simp only [ν]; stack_frame
       have hK : KeepPerm μ ν := by simp only [ν]; keep_perm
       have := bn_fin ha htext hF hK (k := ?_) (by simp only [ν]; mem_simp hRW; try rfl) ?_
       · exact k _ _ (by clob (fun _ _ => rfl)) hF hK this.1 this.2
       · first | decide | (split <;> decide))
    | (wp_step; wps hRW; wp_step
       mem_let ν
       have hF : Frame μ ν (InR (x 10) 516) := by simp only [ν]; stack_frame
       have hK : KeepPerm μ ν := by simp only [ν]; keep_perm
       have := bn_fin ha htext hF hK (k := ?_) (by simp only [ν]; mem_simp hRW; try rfl) ?_
       · exact k _ _ (by clob (fun _ _ => rfl)) hF hK this.1 this.2
       · first | decide | (split <;> decide))

theorem RW.load_ok {μ : Mem} {a b : Addr} {L m : Nat} (h : RW μ a L)
    (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + m ≤ a.toNat + L) (hm : 0 < m ∧ m < 2 ^ 64)
    (hal : b % BitVec.ofNat 64 m = 0) :
    DataAddr b m ∧ (∃ v, μ.load b m = some v) ∧ μ.readable b m :=
  let h := RW.access h h1 h2 hm hal; ⟨h.1, load_isSome h.2.1, h.2.1⟩

theorem sext32_small {k : BitVec 32} (h : k.toNat ≤ 128) :
    BitVec.signExtend 64 k = BitVec.ofNat 64 k.toNat := by
  have : k ≤ 128#32 := by rw [BitVec.le_def]; simpa using h
  have e : BitVec.ofNat 64 k.toNat = k.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e]; bv_decide

theorem dec_small {j : Nat} (hj : j + 1 ≤ 128) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (j + 1) + 18446744073709551615#64)) =
      BitVec.ofNat 64 j := by
  have key : ∀ w : BitVec 64, 1#64 ≤ w → w ≤ 128#64 →
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (w + 18446744073709551615#64)) = w - 1#64 := by
    intro w; bv_decide
  rw [key _ (by rw [BitVec.le_def]; simp; omega) (by rw [BitVec.le_def]; simp; omega)]; bv_omega

/-- Return from a `bn` routine (at `jalr zero,0(ra)`), given the final memory. -/
theorem bn_ret {n : Nat} {x f y : Nat → BitVec 64} {μ ν : Mem} {os : OS} {a : Addr} (ha : BnOk μ a)
    (ht : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved) (hy : Clobbers x y callerSaved)
    {p : BitVec 64} (hp : p = x 1)
    (hF : Frame μ ν (InR a 516)) (hK : KeepPerm μ ν)
    (hn : ∃ kk : BitVec 32, ν.load (a + 512#64) 4 = some kk ∧ kk.toNat ≤ 128) :
    Wp n ⟨p &&& 18446744073709551614#64, y, f, ν, os⟩ := by
  obtain ⟨kk, h1, h2⟩ := hn
  have := bn_fin ⟨ha.1, ha.2.1⟩ ht hF hK h1 h2
  rw [hp]; exact k y ν hy hF hK this.1 this.2

set_option maxHeartbeats 4000000 in
theorem muladd_trim (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved) :
    ∀ j, 1 ≤ j → j ≤ 128 → ∀ y ν, Clobbers x y callerSaved → y 0 = 0 → y 10 = a →
      y 15 = a + BitVec.ofNat 64 (4 * (j - 1)) → y 16 = BitVec.ofNat 64 j →
      Frame μ ν (InR a 516) → KeepPerm μ ν →
      (∃ kk : BitVec 32, ν.load (a + 512#64) 4 = some kk ∧ kk.toNat ≤ 128) →
      Wp n ⟨&__bn_muladd+0x5c#64, y, f, ν, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hj y ν hy hy0 hy10 hy15 hy16 hF hK hn
    have hRW := ha.1.keep hK
    wp_step
    rotate_left
    · rw [hy15]; exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * (j + 1 - 1))) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step; wp_step; wp_step
    rw [hy16, dec_small hj]
    pc_cases
    · wps hRW; wp_step; wp_step
      mem_let ν'
      have hF' : Frame μ ν' (InR a 516) := hF.trans (by
        simp only [ν']; refine frame_store _ _ _ fun b h => ?_
        simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega)
      have hK' : KeepPerm μ ν' := hK.trans (keepPerm_store _ _ _ _)
      have hn' : ∃ kk : BitVec 32, ν'.load (a + 512#64) 4 = some kk ∧ kk.toNat ≤ 128 := by
        refine ⟨BitVec.extractLsb' 0 32 (BitVec.ofNat 64 j), ?_, ?_⟩
        · simp only [ν']; mem_simp hRW
        · simp; omega
      pc_cases
      · wp_step; wp_step
        exact bn_ret ha htext k (by clob hy) (hy 1 (by decide)) hF' hK' hn'
      · have hj0 : j ≠ 0 := fun h => hpc (by rw [h]; rfl)
        refine ih (by omega) (by omega) _ ν' (by clob hy) (by reg_eq hy0) (by reg_eq hy10) ?_
          (by reg_simp) hF' hK' hn'
        reg_simp; rw [hy15]; bv_omega
    · wp_step; wp_step
      exact bn_ret ha htext k (by clob hy) (hy 1 (by decide)) hF hK hn

theorem inc_small {j : Nat} (hj : j + 1 ≤ 128) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 j + 1#64)) = BitVec.ofNat 64 (j + 1) := by
  have key : ∀ w : BitVec 64, w ≤ 127#64 →
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (w + 1#64)) = w + 1#64 := by
    intro w; bv_decide
  rw [key _ (by rw [BitVec.le_def]; simp; omega)]; bv_omega

set_option maxHeartbeats 4000000 in
theorem muladd_ac3c (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved)
    (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ 128) (y : Nat → BitVec 64) (ν : Mem) (hy : Clobbers x y callerSaved)
    (hy0 : y 0 = 0) (hy10 : y 10 = a) (hy13 : y 13 = BitVec.ofNat 64 (4 * j))
    (hy16 : y 16 = BitVec.ofNat 64 j) (hF : Frame μ ν (InR a 516)) (hK : KeepPerm μ ν)
    (hn : ∃ kk : BitVec 32, ν.load (a + 512#64) 4 = some kk ∧ kk.toNat ≤ 128) :
    Wp n ⟨&__bn_muladd+0x44#64, y, f, ν, os⟩ := by
  wp_step; wp_step; wp_step
  refine muladd_trim n x f μ os a ha htext k j hj1 hj _ ν (by clob hy) (by reg_eq hy0) (by reg_eq hy10)
    ?_ (by reg_eq hy16) hF hK hn
  reg_simp; rw [hy10, hy13]; bv_omega

/-- The state at the head of `__bn_muladd`'s multiply loop, before limb `i` of `nn`. -/
structure MulInv (x : Nat → BitVec 64) (μ : Mem) (a : Addr) (nn i : Nat) (y : Nat → BitVec 64) (ν : Mem) :
    Prop where
  c : Clobbers x y callerSaved
  y0 : y 0 = 0
  y10 : y 10 = a
  y14 : y 14 = a + BitVec.ofNat 64 (4 * i)
  y17 : y 17 = a + BitVec.ofNat 64 (4 * nn)
  y13 : y 13 = BitVec.ofNat 64 (4 * nn)
  y16 : y 16 = BitVec.ofNat 64 nn
  F : Frame μ ν (InR a 516)
  K : KeepPerm μ ν
  n : ∃ kk : BitVec 32, ν.load (a + 512#64) 4 = some kk ∧ kk.toNat = nn

set_option maxHeartbeats 4000000 in
theorem muladd_iter (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved)
    (nn : Nat) (hn1 : 1 ≤ nn) (hn2 : nn ≤ 128) (i : Nat) (hi : i < nn) (y : Nat → BitVec 64) (ν : Mem)
    (L : MulInv x μ a nn i y ν)
    (ih : i + 1 < nn → ∀ y ν, MulInv x μ a nn (i + 1) y ν → Wp n ⟨&__bn_muladd+0x24#64, y, f, ν, os⟩) :
    Wp n ⟨&__bn_muladd+0x24#64, y, f, ν, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  obtain ⟨hy, hy0, hy10, hy14, hy17, hy13, hy16, hF, hK, hn⟩ := L
  have hRW := ha.1.keep hK
  wp_step
  rotate_left
  · rw [hy14]; exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega)
      (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
  wp_step; wp_step; wp_step
  wp_step
  rotate_left
  · try reg_simp
    rw [hy14]
    exact RW.access hRW (b := a + BitVec.ofNat 64 (4 * i) + 4#64 + 18446744073709551612#64) (m := 4)
      (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
  wp_step; wp_step
  mem_let ν'
  have hF' : Frame μ ν' (InR a 516) := hF.trans (by
    simp only [ν']; refine frame_store _ _ _ fun b h => ?_
    simp only [inRange, decide_eq_true_eq] at h; unfold InR; rw [hy14] at h; bv_omega)
  have hK' : KeepPerm μ ν' := hK.trans (keepPerm_store _ _ _ _)
  obtain ⟨kk, hkk, hkn⟩ := hn
  have hn' : ν'.load (a + 512#64) 4 = some kk := by
    simp only [ν']; rw [hy14]; mem_simp hRW; exact hkk
  have hn'' : ∃ kk : BitVec 32, ν'.load (a + 512#64) 4 = some kk ∧ kk.toNat ≤ 128 := ⟨kk, hn', by omega⟩
  pc_cases
  · have hi1 : i + 1 < nn :=
      Nat.lt_of_le_of_ne hi fun h => hpc (by rw [hy14, hy17, ← h]; bv_omega)
    exact ih hi1 _ ν' ⟨by clob hy, by reg_eq hy0, by reg_eq hy10, by reg_simp; rw [hy14]; bv_omega,
      by reg_eq hy17, by reg_eq hy13, by reg_eq hy16, hF', hK', kk, hn', hkn⟩
  · have hi1 : i + 1 = nn := by
      have h := hpc; rw [hy14, hy17] at h
      have := congrArg BitVec.toNat (Classical.not_not.mp h); simp at this; omega
    wp_step
    pc_cases
    · wp_step; wp_step
      pc_cases
      · wp_step; wp_step
        exact bn_ret ha htext k (by clob hy) (hy 1 (by decide)) hF' hK' hn''
      · have h128 : nn ≠ 128 := fun h => hpc (by rw [hy16, h])
        wp_step; wp_step
        rw [hy16, inc_small (by omega)] at *
        wps hRW
        wps hRW
        wp_step; wp_step
        mem_let ν''
        have hRW' := hRW
        have hF'' : Frame μ ν'' (InR a 516) := hF'.trans (by
          simp only [ν'']
          refine Frame.trans (frame_store _ _ _ fun b h => ?_) (frame_store _ _ _ fun b h => ?_) <;>
          · simp only [inRange, decide_eq_true_eq] at h; unfold InR; try reg_simp at h
            try rw [hy10] at h
            try rw [hy13] at h
            bv_omega)
        have hK'' : KeepPerm μ ν'' := hK'.trans ((keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _))
        have hn3 : ν''.load (a + 512#64) 4 = some (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (nn + 1))) := by
          simp only [ν'']; rw [hy10, hy13]; mem_simp hRW
        refine muladd_ac3c n x f μ os a ha htext k (nn + 1) (by omega) (by omega) _ ν'' (by clob hy)
          (by reg_eq hy0) (by reg_eq hy10) ?_ (by reg_simp) hF'' hK'' ⟨_, hn3, by simp; omega⟩
        reg_simp; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
        omega
    · exact muladd_ac3c n x f μ os a ha htext k nn hn1 hn2 _ ν' (by clob hy) (by reg_eq hy0)
        (by reg_eq hy10) (by reg_eq hy13) (by reg_eq hy16) hF' hK' hn''

theorem muladd_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved)
    (nn : Nat) (hn1 : 1 ≤ nn) (hn2 : nn ≤ 128) :
    ∀ r i, i + r + 1 = nn → ∀ y ν, MulInv x μ a nn i y ν → Wp n ⟨&__bn_muladd+0x24#64, y, f, ν, os⟩ := by
  intro r
  induction r with
  | zero =>
    intro i hi y ν L
    exact muladd_iter n x f μ os a ha htext k nn hn1 hn2 i (by omega) y ν L fun h => absurd h (by omega)
  | succ r ih =>
    intro i hi y ν L
    exact muladd_iter n x f μ os a ha htext k nn hn1 hn2 i (by omega) y ν L fun _ => ih (i + 1) (by omega)

set_option maxHeartbeats 4000000 in
/-- `__bn_muladd(a, m, add)`: `a = a*m + add`. -/
theorem bn_muladd_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (htext : textSegment.loaded μ) (ha : BnOk μ (x 10))
    (k : BnK n x f μ os (x 10) callerSaved) :
    Wp n ⟨&__bn_muladd#64, x, f, μ, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  have hRW := ha.1
  obtain ⟨kk, hkk, hkn⟩ := ha.2.2
  have hn' : ∃ kk : BitVec 32, μ.load (x 10 + 512#64) 4 = some kk ∧ kk.toNat ≤ 128 := ⟨kk, hkk, hkn⟩
  wp_step
  rotate_left
  · exact RW.load_ok hRW (b := x 10 + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩
      (by bvo)
  rw [hkk, Option.getD_some, sext32_small hkn]
  wp_step; wp_step; wp_step
  pc_cases
  · have h0 : kk = 0#32 := by
      have h := hpc; simp at h
      have hle : kk ≤ 128#32 := by rw [BitVec.le_def]; simpa using hkn
      bv_decide
    subst h0
    simp only [show (0#32).toNat = 0 from rfl] at *
    wp_step
    pc_cases
    · wp_step; wp_step
      exact bn_ret ha htext k (by clob (fun _ _ => rfl)) rfl (Frame.refl _ _) (KeepPerm.refl _) hn'
    · wp_step; wp_step; wp_step
      simp only [show (0#64 : BitVec 64) <<< (2#6 : BitVec 6) = 0#64 from rfl, BitVec.add_zero]
      wps hRW
      wps hRW
      mem_let ν
      have hF : Frame μ ν (InR (x 10) 516) := by simp only [ν]; stack_frame
      have hK : KeepPerm μ ν := (keepPerm_store _ _ _ _).trans (keepPerm_store _ _ _ _)
      have hn : ν.load (x 10 + 512#64) 4 = some 1#32 := by simp only [ν]; mem_simp hRW
      wp_step; wp_step
      pc_cases
      · wp_step; wp_step
        exact bn_ret ha htext k (by clob (fun _ _ => rfl)) rfl hF hK ⟨_, hn, by decide⟩
      · wp_step; wp_step; wp_step
        exact muladd_ac3c n x f μ os (x 10) ha htext k 1 (by omega) (by omega) _ ν
          (by clob (fun _ _ => rfl)) (by reg_eq hx0) (by reg_simp) (by reg_simp) (by reg_simp) hF hK
          ⟨_, hn, by decide⟩
  · have h0 : kk.toNat ≠ 0 := fun h => hpc (by rw [h]; decide)
    wp_step; wp_step; wp_step; wp_step; wp_step
    refine muladd_loop n x f μ os (x 10) ha htext k kk.toNat (by omega) hkn (kk.toNat - 1) 0 (by omega) _ μ
      ⟨by clob (fun _ _ => rfl), by reg_eq hx0, by reg_simp, ?_, ?_, ?_, by reg_simp, Frame.refl _ _,
        KeepPerm.refl _, kk, hkk, rfl⟩
    all_goals reg_simp; apply BitVec.eq_of_toNat_eq
    all_goals simp only [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.reduceMod, Nat.reducePow, BitVec.toNat_add]
    all_goals omega

/-! ## `__bn_mulpow` -/

/-- What `__bn_mulpow` may write: the number and its 48-byte frame. -/
def mpFoot (sp a b : Addr) : Prop := InR a 516 b ∨ InR (sp - 48#64) 48 b

/-- The continuation of `__bn_mulpow`. -/
def MpK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) : Prop :=
  ∀ x' μ', Clobbers x x' callerSaved → Frame μ μ' (mpFoot (x 2) (x 10)) → KeepPerm μ μ' →
    BnOk μ' (x 10) → textSegment.loaded μ' → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩

/-- `__bn_mulpow`'s state after its prologue. -/
structure MpInv (x : Nat → BitVec 64) (μ : Mem) (y : Nat → BitVec 64) (ν : Mem) : Prop where
  hy : Clobbers x y (callerSaved ++ [1, 2, 8, 9, 18, 19, 20])
  y2 : y 2 = x 2 + 18446744073709551568#64
  y19 : y 19 = x 10
  y20 : y 20 = x 11
  ra : ν.load (x 2 + 18446744073709551568#64 + 40#64) 8 = some (x 1)
  s0 : ν.load (x 2 + 18446744073709551568#64 + 32#64) 8 = some (x 8)
  s1 : ν.load (x 2 + 18446744073709551568#64 + 24#64) 8 = some (x 9)
  s2 : ν.load (x 2 + 18446744073709551568#64 + 16#64) 8 = some (x 18)
  s3 : ν.load (x 2 + 18446744073709551568#64 + 8#64) 8 = some (x 19)
  s4 : ν.load (x 2 + 18446744073709551568#64) 8 = some (x 20)
  F : Frame μ ν (mpFoot (x 2) (x 10))
  K : KeepPerm μ ν
  bn : BnOk ν (x 10)
  text : textSegment.loaded ν

theorem MpInv.upd {x : Nat → BitVec 64} {μ : Mem} {y z : Nat → BitVec 64} {ν : Mem}
    (I : MpInv x μ y ν) (hz : Clobbers y z (callerSaved ++ [1, 8, 9, 18])) : MpInv x μ z ν := by
  have e : ∀ j, j ∉ callerSaved ++ [1, 8, 9, 18] → z j = y j := hz
  refine { I with hy := fun j hj => (e j fun h => hj ?_).trans (I.hy j hj),
                  y2 := (e 2 (by decide)).trans I.y2, y19 := (e 19 (by decide)).trans I.y19,
                  y20 := (e 20 (by decide)).trans I.y20 }
  simp only [callerSaved, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  omega

set_option maxHeartbeats 4000000 in
/-- The epilogue returning `-1`. -/
theorem mulpow_fail (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hD : RW μ dataLo dataLen) (hsp : SpOk 48 (x 2)) (k : MpK n x f μ os) (m : Nat) (hm : m ≤ n)
    (y : Nat → BitVec 64) (ν : Mem) (I : MpInv x μ y ν) :
    Wp m ⟨&__bn_mulpow+0x58#64, y, f, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD.keep I.K
  unfold dataLo dataLen at hD'
  have hy2 := I.y2
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  rw [hy2]; simp only [I.ra, I.s0, I.s1, I.s2, I.s3, I.s4, Option.getD_some]
  wp_step; wp_step; wp_step
  refine (k _ _ ?_ I.F I.K I.bn I.text).mono hm
  refine clobbers_restore' (B := [1, 2, 8, 9, 18, 19, 20]) (by clob I.hy) ?_
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reg_simp <;>
    first | with_reducible rfl | (rw [I.y2]; bv_omega)

set_option maxHeartbeats 4000000 in
/-- The epilogue tail-calling `__bn_muladd(a, a1, 0)`. -/
theorem mulpow_tail (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hD : RW μ dataLo dataLen) (hsp : SpOk 48 (x 2)) (k : MpK n x f μ os) (m : Nat) (hm : m ≤ n)
    (y : Nat → BitVec 64) (ν : Mem) (I : MpInv x μ y ν) :
    Wp m ⟨&__bn_mulpow+0x94#64, y, f, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD.keep I.K
  unfold dataLo dataLen at hD'
  have hy2 := I.y2
  have hy0 : y 0 = 0 := (I.hy 0 (by decide)).trans hx0
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wp_step; wps hD'
  rw [hy2]; simp only [I.ra, I.s0, I.s1, I.s2, I.s3, I.s4, Option.getD_some]
  wp_step; wp_step; wp_step
  refine bn_muladd_spec m _ f ν os (by reg_eq hy0) I.text (by reg_simp; rw [I.y19]; exact I.bn) ?_
  intro x' μ' hc hF hK hB ht
  reg_simp at hF hB ⊢; rw [I.y19] at hF hB
  refine (k x' μ' (Clobbers.trans ?_ hc) (I.F.trans (hF.mono fun b h => .inl h)) (I.K.trans hK) hB ht).mono hm
  refine clobbers_restore' (B := [1, 2, 8, 9, 18, 19, 20]) (by clob I.hy) ?_
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reg_simp <;>
    first | with_reducible rfl | (rw [I.y2]; bv_omega)

set_option maxHeartbeats 4000000 in
/-- The loop computing `base^k` for the last `k < step` factors. -/
theorem mulpow_pow (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hD : RW μ dataLo dataLen) (hsp : SpOk 48 (x 2)) (k : MpK n x f μ os) (m : Nat) (hm : m ≤ n)
    (ν : Mem) (s : BitVec 64) (hs : s.toNat ≤ 12) :
    ∀ r i, i + r + 1 = s.toNat → ∀ y, MpInv x μ y ν → y 8 = s → y 15 = BitVec.ofNat 64 i →
      Wp m ⟨&__bn_mulpow+0x88#64, y, f, ν, os⟩ := by
  intro r
  induction r with
  | zero =>
    intro i hi y I hy8 hy15
    wp_step; wp_step; wp_step
    rw [hy15, inc_small (by omega)]
    pc_cases
    · exact absurd hpc (by rw [hy8]; intro h; apply h; bv_omega)
    · exact mulpow_tail n x f μ os hx0 hD hsp k m hm _ ν (I.upd (by clob (fun _ _ => rfl)))
  | succ r ih =>
    intro i hi y I hy8 hy15
    wp_step; wp_step; wp_step
    rw [hy15, inc_small (by omega)]
    pc_cases
    · exact ih (i + 1) (by omega) _ (I.upd (by clob (fun _ _ => rfl))) (by reg_eq hy8) (by reg_simp)
    · exact absurd hpc (by rw [hy8]; intro h; apply h; intro e; have := congrArg BitVec.toNat e; simp at this; omega)

/-- The invariant survives a call that changes only the number. -/
theorem MpInv.call {x : Nat → BitVec 64} {μ : Mem} {y z : Nat → BitVec 64} {ν ν' : Mem}
    (I : MpInv x μ y ν) (hsp : SpOk 48 (x 2))
    (hdisj : (x 10).toNat + 516 ≤ (x 2).toNat - 48 ∨ (x 2).toNat ≤ (x 10).toNat)
    (hz : Clobbers y z (callerSaved ++ [1])) (hF : Frame ν ν' (InR (x 10) 516)) (hK : KeepPerm ν ν')
    (hB : BnOk ν' (x 10)) (ht : textSegment.loaded ν') : MpInv x μ z ν' := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have I' := I.upd (z := z) (fun j hj => hz j fun h => hj (by
    simp only [callerSaved, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))
  have fr : ∀ {b : Addr} {v : BitVec 64}, b.toNat + 8 ≤ (x 2).toNat → (x 2).toNat - 48 ≤ b.toNat →
      ν.load b 8 = some v → ν'.load b 8 = some v := fun h1 h2 h => hF.load h fun i hi h' => by
    unfold InR at h'; bv_omega
  exact { I' with
    ra := fr (by bv_omega) (by bv_omega) I.ra, s0 := fr (by bv_omega) (by bv_omega) I.s0
    s1 := fr (by bv_omega) (by bv_omega) I.s1, s2 := fr (by bv_omega) (by bv_omega) I.s2
    s3 := fr (by bv_omega) (by bv_omega) I.s3, s4 := fr (by bv_omega) (by bv_omega) I.s4
    F := I.F.trans (hF.mono fun b h => .inl h), K := I.K.trans hK, bn := hB, text := ht }

set_option maxHeartbeats 8000000 in
theorem mulpow_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hD : RW μ dataLo dataLen) (hsp : SpOk 48 (x 2))
    (hdisj : (x 10).toNat + 516 ≤ (x 2).toNat - 48 ∨ (x 2).toNat ≤ (x 10).toNat)
    (k : MpK n x f μ os) :
    ∀ m, m ≤ n → ∀ y ν, MpInv x μ y ν → (y 9).toNat ≤ 13 → Wp m ⟨&__bn_mulpow+0x3c#64, y, f, ν, os⟩ := by
  intro m
  induction m with
  | zero => intro _ y ν _ _; exact Wp.zero _
  | succ m ih =>
  intro hm y ν I hy9
  have hy0 : y 0 = 0 := (I.hy 0 (by decide)).trans hx0
  wp_step
  pc_cases hlt
  · wp_step
    pc_cases
    · wp_step; wp_step
      exact mulpow_tail n x f μ os hx0 hD hsp k _ hm _ ν (I.upd (by clob (fun _ _ => rfl)))
    · wp_step; wp_step
      have h8 : (y 8).toNat ≤ 12 := by
        have : (y 8).toNat < (y 9).toNat := by simpa [BitVec.lt_def] using hlt
        omega
      have h80 : (y 8).toNat ≠ 0 := fun h => hpc (BitVec.eq_of_toNat_eq (by simpa using h))
      exact mulpow_pow n x f μ os hx0 hD hsp k _ hm ν (y 8) h8 ((y 8).toNat - 1) 0 (by omega) _
        (I.upd (by clob (fun _ _ => rfl))) (by reg_simp) (by reg_simp; rfl)
  · wp_step; wp_step; wp_step; wp_step
    refine bn_muladd_spec (m + 1) _ f ν os (by reg_eq hy0) I.text (by reg_simp; rw [I.y19]; exact I.bn) ?_
    intro x' μ' hc hF hK hB ht
    reg_simp at hF hB ⊢; rw [I.y19] at hF hB
    simp only [BitVec.reduceAnd, BitVec.reduceNot]
    have J := I.call hsp hdisj (z := x') (Clobbers.trans (by clob (fun _ _ => rfl)) (hc.mono (by
      intro j hj; simp only [List.mem_append]; exact .inl hj))) hF hK hB ht
    have hx9 : x' 9 = y 9 := hc 9 (by decide)
    wp_step_later
    wp_step
    pc_cases
    · exact ih (by omega) _ μ' (J.upd (by clob (fun _ _ => rfl))) (by reg_simp; rw [hx9]; exact hy9)
    · exact mulpow_fail n x f μ os hD hsp k m (by omega) _ μ' (J.upd (by clob (fun _ _ => rfl)))

set_option maxHeartbeats 8000000 in
/-- `__bn_mulpow(a, base, k)`: `a *= base^k`. -/
theorem bn_mulpow_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hD : RW μ dataLo dataLen) (htext : textSegment.loaded μ) (hsp : SpOk 48 (x 2))
    (hB : BnOk μ (x 10)) (hdisj : (x 10).toNat + 516 ≤ (x 2).toNat - 48 ∨ (x 2).toNat ≤ (x 10).toNat)
    (k : MpK n x f μ os) :
    Wp n ⟨&__bn_mulpow#64, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hD; unfold dataLo dataLen at hD'
  wp_step; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  mem_let ν
  have hK : KeepPerm μ ν := by simp only [ν]; keep_perm
  have hFs : Frame μ ν (InR (x 2 - 48#64) 48) := by simp only [ν]; stack_frame
  have hF : Frame μ ν (mpFoot (x 2) (x 10)) := hFs.mono fun b h => .inr h
  have hBn : BnOk ν (x 10) := by
    obtain ⟨kk, hkk, hkn⟩ := hB.2.2
    have hl := hB.1.1.lt
    exact ⟨hB.1.keep hK, hB.2.1, kk, hFs.load hkk fun i hi h => by unfold InR at h; bv_omega, hkn⟩
  have ht : textSegment.loaded ν := Frame.text htext hFs fun b h => by unfold InR at h; bv_omega
  have I : MpInv x μ (updX (updX (updX (updX (updX x 2 (x 2 + 18446744073709551568#64)) 15 5#64) 20 (x 11))
      19 (x 10)) 8 (x 12)) ν :=
    { hy := by clob (fun _ _ => rfl)
      y2 := by reg_simp
      y19 := by reg_simp
      y20 := by reg_simp
      ra := by simp only [ν]; mem_simp hD'
      s0 := by simp only [ν]; mem_simp hD'
      s1 := by simp only [ν]; mem_simp hD'
      s2 := by simp only [ν]; mem_simp hD'
      s3 := by simp only [ν]; mem_simp hD'
      s4 := by simp only [ν]; mem_simp hD'
      F := hF, K := hK, bn := hBn, text := ht }
  wp_step; wp_step; wp_step; wp_step; wp_step
  pc_cases
  · wp_step; wp_step; wp_step; wp_step
    rw [show (5#64 : BitVec 64) = x 11 from hpc.symm]
    refine mulpow_loop n x f μ os hx0 hD hsp hdisj k n (Nat.le_refl _) _ ν (I.upd ?_) ?_
    · clob (fun j hj => by
        have h15 : j ≠ 15 := by rintro rfl; exact hj (by decide)
        have h18 : j ≠ 18 := by rintro rfl; exact hj (by decide)
        have h9 : j ≠ 9 := by rintro rfl; exact hj (by decide)
        simp [updX, h15, h18, h9])
    · reg_simp; decide
  · wp_step; wp_step; wp_step
    refine mulpow_loop n x f μ os hx0 hD hsp hdisj k n (Nat.le_refl _) _ ν (I.upd ?_) ?_
    · clob (fun _ _ => rfl)
    · reg_simp; decide

/-! ## `__bn_shl` -/

/-- `__bn_shl` after the limb moves: limb shift `L`, new length `T`. -/
structure ShlEnd (x : Nat → BitVec 64) (μ : Mem) (a : Addr) (L T : Nat) (y : Nat → BitVec 64) (ν : Mem) :
    Prop where
  c : Clobbers x y callerSaved
  y0 : y 0 = 0
  y10 : y 10 = a
  y7 : y 7 = BitVec.ofNat 64 L
  y17 : y 17 = BitVec.ofNat 64 L
  y31 : y 31 = BitVec.ofNat 64 T
  hL : L ≤ 127
  hT : T ≤ 128
  F : Frame μ ν (InR a 516)
  K : KeepPerm μ ν

theorem ShlEnd.upd {x : Nat → BitVec 64} {μ : Mem} {a : Addr} {L T : Nat} {y z : Nat → BitVec 64} {ν : Mem}
    (I : ShlEnd x μ a L T y ν) (hz : Clobbers y z [5, 6, 11, 12, 13, 14, 15, 16, 28, 29, 30]) :
    ShlEnd x μ a L T z ν := by
  have e : ∀ j, j ∉ [5, 6, 11, 12, 13, 14, 15, 16, 28, 29, 30] → z j = y j := hz
  refine { I with
                 c := (fun j hj => (e j fun h => hj ?_).trans (I.c j hj)),
                 y0 := (e 0 (by decide)).trans I.y0, y10 := (e 10 (by decide)).trans I.y10,
                 y7 := (e 7 (by decide)).trans I.y7, y17 := (e 17 (by decide)).trans I.y17,
                 y31 := (e 31 (by decide)).trans I.y31 }
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  omega

set_option maxHeartbeats 4000000 in
theorem shl_fin (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved)
    (L T : Nat) (y : Nat → BitVec 64) (ν : Mem) (I : ShlEnd x μ a L T y ν) :
    Wp n ⟨&__bn_shl+0xa8#64, y, f, ν, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  have hRW := ha.1.keep I.K
  wp_step
  rotate_left
  · rw [I.y10]; exact RW.access hRW (b := a + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
  wp_step; wp_step
  mem_let ν'
  have hF' : Frame μ ν' (InR a 516) := I.F.trans (by
    simp only [ν']; refine frame_store _ _ _ fun b h => ?_
    simp only [inRange, decide_eq_true_eq] at h; unfold InR; rw [I.y10] at h; bv_omega)
  have hK' : KeepPerm μ ν' := I.K.trans (keepPerm_store _ _ _ _)
  rw [I.y0]
  refine bn_ret ha htext k (by clob I.c) (I.c 1 (by decide)) hF' hK'
    ⟨BitVec.extractLsb' 0 32 (BitVec.ofNat 64 T), ?_, ?_⟩
  · rw [I.y10, I.y31]; mem_simp hRW
  · have := I.hT; simp; omega

set_option maxHeartbeats 4000000 in
theorem shl_zero (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved) (L T : Nat) :
    ∀ r j, j + r + 1 = L → ∀ y ν, ShlEnd x μ a L T y ν → y 15 = a + BitVec.ofNat 64 (4 * j) →
      y 14 = a + BitVec.ofNat 64 (4 * L) → Wp n ⟨&__bn_shl+0x9c#64, y, f, ν, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  intro r
  induction r with
  | zero =>
    intro j hj y ν I hy15 hy14
    have hL := I.hL
    have hRW := ha.1.keep I.K
    wp_step
    rotate_left
    · rw [hy15]; exact RW.access hRW (b := a + BitVec.ofNat 64 (4 * j)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step; wp_step
    mem_let ν'
    have hF' : Frame μ ν' (InR a 516) := I.F.trans (by
      simp only [ν']; refine frame_store _ _ _ fun b h => ?_
      simp only [inRange, decide_eq_true_eq] at h; unfold InR; rw [hy15] at h; bv_omega)
    have hK' : KeepPerm μ ν' := I.K.trans (keepPerm_store _ _ _ _)
    pc_cases
    · exfalso; apply hpc; rw [hy15, hy14]; bv_omega
    · exact shl_fin n x f μ os a ha htext k L T _ ν' { I.upd (by clob (fun _ _ => rfl)) with F := hF', K := hK' }
  | succ r ih =>
    intro j hj y ν I hy15 hy14
    have hL := I.hL
    have hRW := ha.1.keep I.K
    wp_step
    rotate_left
    · rw [hy15]; exact RW.access hRW (b := a + BitVec.ofNat 64 (4 * j)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step; wp_step
    mem_let ν'
    have hF' : Frame μ ν' (InR a 516) := I.F.trans (by
      simp only [ν']; refine frame_store _ _ _ fun b h => ?_
      simp only [inRange, decide_eq_true_eq] at h; unfold InR; rw [hy15] at h; bv_omega)
    have hK' : KeepPerm μ ν' := I.K.trans (keepPerm_store _ _ _ _)
    pc_cases
    · exact ih (j + 1) (by omega) _ ν' { I.upd (by clob (fun _ _ => rfl)) with F := hF', K := hK' }
        (by reg_simp; rw [hy15]; bv_omega) (by reg_simp; exact hy14)
    · exfalso; apply hpc; rw [hy15, hy14]; bv_omega

set_option maxHeartbeats 4000000 in
theorem shl_ae1c (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved)
    (L T : Nat) (y : Nat → BitVec 64) (ν : Mem) (I : ShlEnd x μ a L T y ν) :
    Wp n ⟨&__bn_shl+0x88#64, y, f, ν, os⟩ := by
  have hL := I.hL
  have hr := ha.1.1.lt
  wp_step
  pc_cases
  · exact shl_fin n x f μ os a ha htext k L T _ ν (I.upd (by clob (fun _ _ => rfl)))
  · have hL0 : L ≠ 0 := fun h => hpc (by rw [I.y7, h, I.y0]; rfl)
    wp_step; wp_step; wp_step; wp_step
    refine shl_zero n x f μ os a ha htext k L T (L - 1) 0 (by omega) _ ν (I.upd (by clob (fun _ _ => rfl)))
      (by reg_simp; rw [I.y10]; simp) ?_
    reg_simp; rw [I.y17, I.y10]
    have e : BitVec.ofNat 64 (4 * L) = BitVec.ofNat 64 L * 4#64 := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    have hw : BitVec.ofNat 64 L ≤ 127#64 := by rw [BitVec.le_def]; simp; omega
    rw [e]; generalize BitVec.ofNat 64 L = w at hw ⊢
    bv_decide

/-- The head of `__bn_shl`'s limb loop, about to move limb `i` to `i + L`. -/
structure ShlInv (x : Nat → BitVec 64) (μ : Mem) (a : Addr) (L T i : Nat) (y : Nat → BitVec 64) (ν : Mem) :
    Prop where
  E : ShlEnd x μ a L T y ν
  y13 : y 13 = a + BitVec.ofNat 64 (4 * i)
  y14 : y 14 = BitVec.ofNat 64 i + 18446744073709551615#64
  y28 : y 28 = 18446744073709551615#64
  y29 : y 29 = y 30 + BitVec.ofNat 64 (4 * L)
  hi : i + L ≤ 127

theorem sextw_small {i : Nat} (h : i ≤ 127) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 i + 18446744073709551615#64)) =
      BitVec.ofNat 64 i + 18446744073709551615#64 := by
  have hw : BitVec.ofNat 64 i ≤ 127#64 := by rw [BitVec.le_def]; simp; omega
  generalize BitVec.ofNat 64 i = w at hw ⊢
  bv_decide

theorem decw_small {i : Nat} (h : i + 1 ≤ 127) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.ofNat 64 (i + 1) + 18446744073709551615#64 + 18446744073709551615#64)) =
      BitVec.ofNat 64 i + 18446744073709551615#64 := by
  have e : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp
  have hw : BitVec.ofNat 64 i ≤ 127#64 := by rw [BitVec.le_def]; simp; omega
  rw [e]; generalize BitVec.ofNat 64 i = w at hw ⊢
  bv_decide

set_option maxHeartbeats 4000000 in
theorem shl_adf8 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved)
    (L T i : Nat) (y : Nat → BitVec 64) (ν : Mem) (I : ShlInv x μ a L T i y ν)
    (hy6 : y 6 = BitVec.ofNat 64 i + 18446744073709551615#64)
    (ih : ∀ j, i = j + 1 → ∀ y ν, ShlInv x μ a L T j y ν → Wp n ⟨&__bn_shl+0x58#64, y, f, ν, os⟩) :
    Wp n ⟨&__bn_shl+0x64#64, y, f, ν, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  have hi := I.hi
  have hRW := ha.1.keep I.E.K
  wp_step
  rotate_left
  · rw [I.y13]; exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
  wp_step; wp_step; wp_step; wp_step
  wp_step
  rotate_left
  · try reg_simp
    rw [show y 13 - y 30 + y 29 = a + BitVec.ofNat 64 (4 * (i + L)) by rw [I.y13, I.y29]; bv_omega]
    exact RW.access hRW (b := a + BitVec.ofNat 64 (4 * (i + L))) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
  wp_step; wp_step; wp_step
  mem_let ν'
  have hF' : Frame μ ν' (InR a 516) := I.E.F.trans (by
    simp only [ν']; refine frame_store _ _ _ fun b h => ?_
    simp only [inRange, decide_eq_true_eq] at h; unfold InR; rw [I.y13, I.y29] at h; bv_omega)
  have hK' : KeepPerm μ ν' := I.E.K.trans (keepPerm_store _ _ _ _)
  pc_cases
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by
      have : i ≠ 0 := fun h => hpc (by rw [hy6, I.y28, h]; rfl)
      omega⟩
    refine ih j rfl _ ν' ⟨{ I.E.upd (by clob (fun _ _ => rfl)) with F := hF', K := hK' }, ?_, ?_, ?_, ?_, by omega⟩
    · reg_simp; rw [I.y13]; bv_omega
    · reg_simp; rw [I.y14]; exact decw_small (by omega)
    · reg_simp; exact I.y28
    · reg_simp; exact I.y29
  · exact shl_ae1c n x f μ os a ha htext k L T _ ν' { I.E.upd (by clob (fun _ _ => rfl)) with F := hF', K := hK' }

set_option maxHeartbeats 4000000 in
theorem shl_iter (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved)
    (L T i : Nat) (y : Nat → BitVec 64) (ν : Mem) (I : ShlInv x μ a L T i y ν)
    (ih : ∀ j, i = j + 1 → ∀ y ν, ShlInv x μ a L T j y ν → Wp n ⟨&__bn_shl+0x58#64, y, f, ν, os⟩) :
    Wp n ⟨&__bn_shl+0x58#64, y, f, ν, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  have hi := I.hi
  have hRW := ha.1.keep I.E.K
  wp_step
  pc_cases
  · wp_step
    pc_cases
    · have hi0 : i = 0 := by
        have h := hpc; rw [I.y14, I.y28] at h
        bv_omega
      subst hi0
      wp_step
      rotate_left
      · rw [I.E.y10]; exact RW.load_ok hRW (b := a) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      wp_step; wp_step; wp_step
      have e2 : y 10 + y 7 <<< 2#6 = a + BitVec.ofNat 64 (4 * L) := by
        rw [I.E.y10, I.E.y7]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
        omega
      wp_step
      rotate_left
      · try reg_simp
        rw [e2]
        exact RW.access hRW (b := a + BitVec.ofNat 64 (4 * L)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      wp_step
      mem_let ν'
      have hF' : Frame μ ν' (InR a 516) := I.E.F.trans (by
        simp only [ν']; refine frame_store _ _ _ fun b h => ?_
        simp only [inRange, decide_eq_true_eq] at h; unfold InR; rw [e2] at h; bv_omega)
      have hK' : KeepPerm μ ν' := I.E.K.trans (keepPerm_store _ _ _ _)
      exact shl_ae1c n x f μ os a ha htext k L T _ ν' { I.E.upd (by clob (fun _ _ => rfl)) with F := hF', K := hK' }
    · have hi0 : i ≠ 0 := fun h => hpc (by rw [I.y14, I.y28, h]; decide)
      wp_step
      rotate_left
      · rw [show y 13 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * (i - 1)) by rw [I.y13]; bv_omega]
        exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * (i - 1))) (m := 4) (by bv_omega)
          (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      wp_step; wp_step; wp_step
      refine shl_adf8 n x f μ os a ha htext k L T i _ ν
        ⟨I.E.upd (by clob (fun _ _ => rfl)), by reg_simp; exact I.y13, by reg_simp; exact I.y14,
         by reg_simp; exact I.y28, by reg_simp; exact I.y29, hi⟩ ?_ ih
      reg_simp; rw [I.y14]; try simp only [BitVec.add_zero]
      exact sextw_small (by omega)
  · wp_step; wp_step
    refine shl_adf8 n x f μ os a ha htext k L T i _ ν
      ⟨I.E.upd (by clob (fun _ _ => rfl)), by reg_simp; exact I.y13, by reg_simp; exact I.y14,
       by reg_simp; exact I.y28, by reg_simp; exact I.y29, hi⟩ ?_ ih
    reg_simp; rw [I.y14]; try simp only [BitVec.add_zero]
    exact sextw_small (by omega)

theorem shl_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved) (L T : Nat) :
    ∀ i y ν, ShlInv x μ a L T i y ν → Wp n ⟨&__bn_shl+0x58#64, y, f, ν, os⟩ := by
  intro i
  induction i with
  | zero => exact fun y ν I => shl_iter n x f μ os a ha htext k L T 0 y ν I fun _ h => absurd h (by omega)
  | succ i ih =>
    exact fun y ν I => shl_iter n x f μ os a ha htext k L T (i + 1) y ν I fun j h => by
      cases (show i = j by omega); exact ih

set_option maxHeartbeats 4000000 in
theorem shl_adc8 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved)
    (L T i : Nat) (y : Nat → BitVec 64) (ν : Mem) (E : ShlEnd x μ a L T y ν)
    (hy14 : y 14 = BitVec.ofNat 64 i) (hi : i + L ≤ 127) :
    Wp n ⟨&__bn_shl+0x34#64, y, f, ν, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  wp_step
  pc_cases
  · exact shl_ae1c n x f μ os a ha htext k L T _ ν (E.upd (by clob (fun _ _ => rfl)))
  · wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    refine shl_loop n x f μ os a ha htext k L T i _ ν ⟨E.upd (by clob (fun _ _ => rfl)), ?_, ?_, ?_, ?_, hi⟩
    · reg_simp; rw [E.y10, hy14]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
      omega
    · reg_simp; rw [hy14]; exact sextw_small (by omega)
    · reg_simp; rw [E.y0]; rfl
    · reg_simp; rw [E.y17, hy14]
      have e : BitVec.ofNat 64 (4 * L) = BitVec.ofNat 64 L * 4#64 := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      have h1 : BitVec.ofNat 64 L ≤ 127#64 := by rw [BitVec.le_def]; simp; omega
      have h2 : BitVec.ofNat 64 i ≤ 127#64 := by rw [BitVec.le_def]; simp; omega
      rw [e]; generalize BitVec.ofNat 64 L = w1 at h1 ⊢; generalize BitVec.ofNat 64 i = w2 at h2 ⊢
      bv_decide

theorem srliw_small {w : BitVec 64} (h : w.toNat < 4096) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 w >>> 5#5) = BitVec.ofNat 64 (w.toNat / 32) := by
  have hw : w < 4096#64 := by rw [BitVec.lt_def]; simpa using h
  have e : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 w >>> 5#5) = w >>> 5 := by bv_decide
  rw [e]; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega

theorem addw_small {p q : Nat} (hp : p ≤ 128) (hq : q ≤ 128) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 p) + BitVec.extractLsb' 0 32 (BitVec.ofNat 64 q)) =
      BitVec.ofNat 64 (p + q) := by
  have e : BitVec.ofNat 64 (p + q) = BitVec.ofNat 64 p + BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq; simp
  have h1 : BitVec.ofNat 64 p ≤ 128#64 := by rw [BitVec.le_def]; simp; omega
  have h2 : BitVec.ofNat 64 q ≤ 128#64 := by rw [BitVec.le_def]; simp; omega
  rw [e]; generalize BitVec.ofNat 64 p = w1 at h1 ⊢; generalize BitVec.ofNat 64 q = w2 at h2 ⊢
  bv_decide

theorem addiw_m1 {i : Nat} (h1 : 1 ≤ i) (h : i ≤ 1000) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 i + 18446744073709551615#64)) =
      BitVec.ofNat 64 (i - 1) := by
  have e : BitVec.ofNat 64 i = BitVec.ofNat 64 (i - 1) + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hw : BitVec.ofNat 64 (i - 1) ≤ 1000#64 := by rw [BitVec.le_def]; simp; omega
  rw [e]; generalize BitVec.ofNat 64 (i - 1) = w at hw ⊢
  bv_decide

theorem sext_small {i : Nat} (h : i ≤ 1000) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 i)) = BitVec.ofNat 64 i := by
  have hw : BitVec.ofNat 64 i ≤ 1000#64 := by rw [BitVec.le_def]; simp; omega
  generalize BitVec.ofNat 64 i = w at hw ⊢
  bv_decide

theorem not_slt_small {j c : Nat} (hc : c < 2 ^ 63) (h : j ≤ 1000)
    (hn : ¬(BitVec.ofNat 64 c).slt (BitVec.ofNat 64 j) = true) : j ≤ c := by
  simp only [BitVec.slt, decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not, Int.not_lt,
    BitVec.toInt_ofNat] at hn
  rw [BitVec.toInt_eq_toNat_of_msb, BitVec.toInt_eq_toNat_of_msb] at hn
  · simp at hn; omega
  · simp [BitVec.msb_eq_decide]; omega
  · simp [BitVec.msb_eq_decide]; omega

set_option maxHeartbeats 8000000 in
theorem shl_adb4 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (htext : textSegment.loaded μ) (ha : BnOk μ (x 10))
    (k : BnK n x f μ os (x 10) callerSaved) (kk : BitVec 32)
    (hkk : μ.load (x 10 + 512#64) 4 = some kk) (hkn : kk.toNat ≤ 128) (h0 : kk.toNat ≠ 0)
    (y : Nat → BitVec 64) (hy : Clobbers x y callerSaved) (hy0 : y 0 = 0) (hy10 : y 10 = x 10)
    (hy11 : y 11 = x 11) (hy15 : y 15 = BitVec.ofNat 64 kk.toNat)
    (hy17 : y 17 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 11) >>> 5#5))
    (hy7 : y 7 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 11) >>> 5#5))
    (hy31 : y 31 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 kk.toNat) +
      BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 11) >>> 5#5))))
    (hy6 : y 6 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 kk.toNat) +
        BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 11) >>> 5#5))) +
        18446744073709551615#64))) :
    Wp n ⟨&__bn_shl+0x20#64, y, f, μ, os⟩ := by
  have hn' : ∃ kk : BitVec 32, μ.load (x 10 + 512#64) 4 = some kk ∧ kk.toNat ≤ 128 := ⟨kk, hkk, hkn⟩
  wp_step; wp_step
  pc_cases
  · wp_step; wp_step
    exact bn_ret ha htext k (by clob hy) (hy 1 (by decide)) (Frame.refl _ _) (KeepPerm.refl _) hn'
  · have hw : (x 11).toNat < 4096 := by
      have h := hpc; rw [hy11] at h; simp [BitVec.le_def] at h; omega
    have hL : (x 11).toNat / 32 ≤ 127 := by omega
    rw [srliw_small hw, addw_small hkn (by omega)] at hy6 hy31
    rw [addiw_m1 (by omega) (by omega)] at hy6
    rw [srliw_small hw] at hy7 hy17
    wp_step; wp_step
    rw [hy6] at *
    pc_cases
    · wp_step; wp_step
      exact bn_ret ha htext k (by clob hy) (hy 1 (by decide)) (Frame.refl _ _) (KeepPerm.refl _) hn'
    · have hT := not_slt_small (by decide) (by omega) hpc
      wp_step
      rw [hy15, addiw_m1 (i := kk.toNat) (by omega) (by omega)]
      exact shl_adc8 n x f μ os (x 10) ha htext k ((x 11).toNat / 32) (kk.toNat + (x 11).toNat / 32)
        (kk.toNat - 1) _ μ ⟨by clob hy, by reg_eq hy0, by reg_eq hy10, by reg_eq hy7, by reg_eq hy17,
          by reg_eq hy31, hL, by omega, Frame.refl _ _, KeepPerm.refl _⟩ (by reg_simp) (by omega)

set_option maxHeartbeats 8000000 in
/-- `__bn_shl(a, k)`: `a <<= k`. -/
theorem bn_shl_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (htext : textSegment.loaded μ) (ha : BnOk μ (x 10))
    (k : BnK n x f μ os (x 10) callerSaved) :
    Wp n ⟨&__bn_shl#64, x, f, μ, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  have hRW := ha.1
  obtain ⟨kk, hkk, hkn⟩ := ha.2.2
  have hn' : ∃ kk : BitVec 32, μ.load (x 10 + 512#64) 4 = some kk ∧ kk.toNat ≤ 128 := ⟨kk, hkk, hkn⟩
  wp_step
  rotate_left
  · exact RW.load_ok hRW (b := x 10 + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩
      (by bvo)
  rw [hkk, Option.getD_some, sext32_small hkn]
  wp_step
  pc_cases
  · wp_step; wp_step
    exact bn_ret ha htext k (by clob (fun _ _ => rfl)) rfl (Frame.refl _ _) (KeepPerm.refl _) hn'
  · have h0 : kk.toNat ≠ 0 := fun h => hpc (by rw [h]; rfl)
    wp_step; wp_step; wp_step; wp_step; wp_step
    wp_step
    pc_cases
    · wp_step
      rw [addiw_m1 (i := kk.toNat) (by omega) (by omega)]
      wp_step; wp_step
      wp_step
      rotate_left
      · rw [show x 10 + BitVec.ofNat 64 (kk.toNat - 1) <<< 2#6 = x 10 + BitVec.ofNat 64 (4 * (kk.toNat - 1)) by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
            Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
          omega]
        exact RW.load_ok hRW (b := x 10 + BitVec.ofNat 64 (4 * (kk.toNat - 1))) (m := 4) (by bv_omega)
          (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      wp_step; wp_step; wp_step; wp_step
      pc_cases
      · exact shl_adb4 n x f μ os htext ha k kk hkk hkn h0 _ (by clob (fun _ _ => rfl)) (by reg_eq hx0)
          (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp)
      · wp_step; wp_step
        pc_cases
        · wp_step; wp_step
          exact bn_ret ha htext k (by clob (fun _ _ => rfl)) rfl (Frame.refl _ _) (KeepPerm.refl _) hn'
        · have hw : (x 11).toNat < 4096 := by
            have h := hpc; simp [BitVec.lt_def] at h; omega
          have hL : (x 11).toNat / 32 ≤ 127 := by omega
          rw [srliw_small hw, addw_small hkn (by omega)]
          rw [addiw_m1 (i := kk.toNat + (x 11).toNat / 32) (by omega) (by omega)]
          wp_step; wp_step
          pc_cases
          · wp_step; wp_step
            exact bn_ret ha htext k (by clob (fun _ _ => rfl)) rfl (Frame.refl _ _) (KeepPerm.refl _) hn'
          · have hT := not_slt_small (by decide) (by omega) hpc
            wp_step; wp_step; wp_step
            rw [sext_small (by omega)]
            have e2 : x 10 + BitVec.ofNat 64 (kk.toNat + (x 11).toNat / 32) <<< 2#6 =
                x 10 + BitVec.ofNat 64 (4 * (kk.toNat + (x 11).toNat / 32)) := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
                Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
              omega
            rw [e2]
            wp_step
            rotate_left
            · exact RW.access hRW (b := x 10 + BitVec.ofNat 64 (4 * (kk.toNat + (x 11).toNat / 32))) (m := 4)
                (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
            wp_step; wp_step
            rw [inc_small (j := kk.toNat + (x 11).toNat / 32) (by omega)]
            mem_let ν
            have hF : Frame μ ν (InR (x 10) 516) := by simp only [ν]; stack_frame
            have hK : KeepPerm μ ν := keepPerm_store _ _ _ _
            exact shl_adc8 n x f μ os (x 10) ha htext k ((x 11).toNat / 32) (kk.toNat + (x 11).toNat / 32 + 1)
              (kk.toNat - 1) _ ν ⟨by clob (fun _ _ => rfl), by reg_eq hx0, by reg_simp, by reg_simp, by reg_simp,
                by reg_simp, hL, by omega, hF, hK⟩ (by reg_simp) (by omega)
    · exact shl_adb4 n x f μ os htext ha k kk hkk hkn h0 _ (by clob (fun _ _ => rfl)) (by reg_eq hx0)
        (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp) (by reg_simp)

/-! ## `__bn_divsmall` -/

/-- The common state of the `bn` routines' loops: `a` is being modified in place. -/
structure BnSt (x : Nat → BitVec 64) (μ : Mem) (a : Addr) (y : Nat → BitVec 64) (ν : Mem) : Prop where
  c : Clobbers x y callerSaved
  y0 : y 0 = 0
  y10 : y 10 = a
  F : Frame μ ν (InR a 516)
  K : KeepPerm μ ν
  n : ∃ kk : BitVec 32, ν.load (a + 512#64) 4 = some kk ∧ kk.toNat ≤ 128

theorem BnSt.upd {x : Nat → BitVec 64} {μ : Mem} {a : Addr} {y z : Nat → BitVec 64} {ν : Mem}
    (I : BnSt x μ a y ν) (hz : Clobbers y z [5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]) :
    BnSt x μ a z ν := by
  have e : ∀ j, j ∉ [5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31] → z j = y j := hz
  refine { I with
           c := (fun j hj => (e j fun h => hj ?_).trans (I.c j hj)),
           y0 := (e 0 (by decide)).trans I.y0, y10 := (e 10 (by decide)).trans I.y10 }
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  omega

/-- A store of `w` bytes at `b`, inside the limbs of `a`, keeps `BnSt`. -/
theorem BnSt.store {x : Nat → BitVec 64} {μ : Mem} {a : Addr} {y : Nat → BitVec 64} {ν : Mem}
    (ha : BnOk μ a) (I : BnSt x μ a y ν) {b : Addr} {v : BitVec 32}
    (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + 4 ≤ a.toNat + 512) :
    BnSt x μ a y (ν.store b 4 v) := by
  have hr := ha.1.1.lt
  have hRW := ha.1.keep I.K
  obtain ⟨kk, hkk, hkn⟩ := I.n
  refine { I with F := I.F.trans (frame_store _ _ _ fun c h => ?_), K := I.K.trans (keepPerm_store _ _ _ _),
                  n := ⟨kk, ?_, hkn⟩ }
  · simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
  · have hl := hRW.1.lt
    rw [load_store_disjoint _ (by bv_omega) (by omega) (.inr (by bv_omega))]; exact hkk

/-- Return from a `bn` routine in state `BnSt`. -/
theorem BnSt.ret {n : Nat} {x f y z : Nat → BitVec 64} {μ ν : Mem} {os : OS} {a : Addr} (ha : BnOk μ a)
    (ht : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved) (I : BnSt x μ a y ν)
    (hz : Clobbers y z callerSaved) {p : BitVec 64} (hp : p = y 1) :
    Wp n ⟨p &&& 18446744073709551614#64, z, f, ν, os⟩ :=
  bn_ret ha ht k (I.c.trans hz) (hp.trans (I.c 1 (by decide))) I.F I.K I.n

/-- Store a new length `j ≤ 128` into `a->n`. -/
theorem BnSt.setn {x : Nat → BitVec 64} {μ : Mem} {a : Addr} {y : Nat → BitVec 64} {ν : Mem}
    (ha : BnOk μ a) (I : BnSt x μ a y ν) {v : BitVec 32} (hv : v.toNat ≤ 128) :
    BnSt x μ a y (ν.store (a + 512#64) 4 v) := by
  have hr := ha.1.1.lt
  have hRW := ha.1.keep I.K
  have hal := ha.2.1
  refine { I with F := I.F.trans (frame_store _ _ _ fun c h => ?_), K := I.K.trans (keepPerm_store _ _ _ _),
                  n := ⟨v, ?_, hv⟩ }
  · simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega
  · mem_simp hRW

set_option maxHeartbeats 4000000 in
theorem divsmall_trim (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved) :
    ∀ j y ν, j ≤ 127 → BnSt x μ a y ν → y 14 = a + BitVec.ofNat 64 (4 * j) → y 16 = BitVec.ofNat 64 j →
      Wp n ⟨&__bn_divsmall+0x6c#64, y, f, ν, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  intro j
  induction j with
  | zero =>
    intro y ν hj I hy14 hy16
    have hRW := ha.1.keep I.K
    wp_step
    rotate_left
    · rw [hy14]; exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * 0)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step; wp_step; wp_step
    pc_cases
    · wp_step
      rotate_left
      · rw [I.y10]; exact RW.access hRW (b := a + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      wp_step
      rw [I.y10]
      have I' := I.setn ha (v := 0#32) (by decide)
      rw [I.y0]
      pc_cases
      · wp_step; wp_step
        exact I'.ret ha htext k (by clob (fun _ _ => rfl)) rfl
      · exact absurd rfl hpc
    · wp_step; wp_step
      exact I.ret ha htext k (by clob (fun _ _ => rfl)) rfl
  | succ j ih =>
    intro y ν hj I hy14 hy16
    have hRW := ha.1.keep I.K
    wp_step
    rotate_left
    · rw [hy14]; exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * (j + 1))) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step; wp_step; wp_step
    rw [hy16, sext_small (by omega)]
    pc_cases
    · wp_step
      rotate_left
      · rw [I.y10]; exact RW.access hRW (b := a + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      wp_step
      rw [I.y10, hy16]
      have I' := I.setn ha (v := BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (j + 1))) (by simp; omega)
      pc_cases
      · exfalso; rw [I.y0] at hpc; bv_omega
      · wp_step
        rw [addiw_m1 (by omega) (by omega)]
        exact ih _ _ (by omega) (I'.upd (by clob (fun _ _ => rfl))) (by reg_simp; rw [hy14]; bv_omega)
          (by reg_simp; simp)
    · wp_step; wp_step
      exact I.ret ha htext k (by clob (fun _ _ => rfl)) rfl

set_option maxHeartbeats 4000000 in
theorem divsmall_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved)
    (nn : Nat) (hn1 : 1 ≤ nn) (hn : nn ≤ 128) :
    ∀ j y ν, 1 ≤ j → j ≤ nn → BnSt x μ a y ν → y 14 = a + BitVec.ofNat 64 (4 * j) → y 17 = a →
      y 13 = BitVec.ofNat 64 (4 * nn) → y 16 = BitVec.ofNat 64 (nn - 1) →
      Wp n ⟨&__bn_divsmall+0x34#64, y, f, ν, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  intro j
  induction j with
  | zero => intro _ _ h; omega
  | succ j ih =>
    intro y ν _ hj I hy14 hy17 hy13 hy16
    have hRW := ha.1.keep I.K
    wp_step
    rotate_left
    · rw [show y 14 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * j) by rw [hy14]; bv_omega]
      exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * j)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step; wp_step; wp_step; wp_step
    wp_step
    rotate_left
    · try reg_simp
      rw [show y 14 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * j) by rw [hy14]; bv_omega]
      exact RW.access hRW (b := a + BitVec.ofNat 64 (4 * j)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step; wp_step
    rw [show y 14 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * j) by rw [hy14]; bv_omega]
    have I' := I.store ha (b := a + BitVec.ofNat 64 (4 * j)) (v := BitVec.extractLsb' 0 32
      (if y 11 = 0 then -1
        else (y 15 <<< 32#6 ||| BitVec.setWidth 64 ((ν.load (a + BitVec.ofNat 64 (4 * j)) 4).getD 0)) / y 11))
      (by bv_omega) (by bv_omega)
    rw [hy17]
    pc_cases
    · have hj0 : j ≠ 0 := fun h => hpc (by rw [h]; simp)
      exact ih _ _ (by omega) (by omega) (I'.upd (by clob (fun _ _ => rfl))) (by reg_simp) (by reg_eq hy17)
        (by reg_eq hy13) (by reg_eq hy16)
    · wp_step; wp_step; wp_step
      exact divsmall_trim n x f μ os a ha htext k (nn - 1) _ _ (by omega) (I'.upd (by clob (fun _ _ => rfl)))
        (by reg_simp; rw [hy13, I.y10]; bv_omega) (by reg_eq hy16)

set_option maxHeartbeats 4000000 in
/-- `__bn_divsmall(a, m)`: `a /= m`, returning the remainder. -/
theorem bn_divsmall_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (htext : textSegment.loaded μ) (ha : BnOk μ (x 10))
    (k : BnK n x f μ os (x 10) callerSaved) :
    Wp n ⟨&__bn_divsmall#64, x, f, μ, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  have hRW := ha.1
  obtain ⟨kk, hkk, hkn⟩ := ha.2.2
  have I : BnSt x μ (x 10) x μ := ⟨fun _ _ => rfl, hx0, rfl, Frame.refl _ _, KeepPerm.refl _, kk, hkk, hkn⟩
  wp_step
  rotate_left
  · exact RW.load_ok hRW (b := x 10 + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩
      (by bvo)
  rw [hkk, Option.getD_some, sext32_small hkn]
  wp_step
  pc_cases
  · wp_step; wp_step
    exact I.ret ha htext k (by clob (fun _ _ => rfl)) rfl
  · have h0 : kk.toNat ≠ 0 := fun h => hpc (by
      rw [h]; decide)
    wp_step
    rw [addiw_m1 (by omega) (by omega)]
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    have e4 : BitVec.ofNat 64 kk.toNat <<< 2#6 = BitVec.ofNat 64 (4 * kk.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.reduceMod, Nat.reducePow]
      omega
    refine divsmall_loop n x f μ os (x 10) ha htext k kk.toNat (by omega) hkn kk.toNat _ μ (by omega) (Nat.le_refl _)
      (I.upd (by clob (fun _ _ => rfl))) (by reg_simp; rw [e4]) ?_ (by reg_simp; rw [e4]) (by reg_simp)
    reg_simp; rw [e4]
    have e30 : BitVec.ofNat 64 (kk.toNat - 1) <<< 32#6 >>> 30#6 = BitVec.ofNat 64 (4 * (kk.toNat - 1)) := by
      have hw : BitVec.ofNat 64 (kk.toNat - 1) ≤ 127#64 := by rw [BitVec.le_def]; simp; omega
      have e : BitVec.ofNat 64 (4 * (kk.toNat - 1)) = BitVec.ofNat 64 (kk.toNat - 1) * 4#64 := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]; generalize BitVec.ofNat 64 (kk.toNat - 1) = w at hw ⊢
      bv_decide
    rw [e30]; bv_omega

/-! ## `__bn_cmp` -/

/-- The continuation of a read-only `bn` routine. -/
def RoK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) : Prop :=
  ∀ x', Clobbers x x' callerSaved → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ, os⟩

theorem RoK.ret {n : Nat} {x f y z : Nat → BitVec 64} {μ : Mem} {os : OS} (k : RoK n x f μ os)
    (hy : Clobbers x y callerSaved) (hz : Clobbers y z callerSaved) :
    Wp n ⟨y 1 &&& 18446744073709551614#64, z, f, μ, os⟩ := by
  rw [hy 1 (by decide)]; exact k z (hy.trans hz)

set_option maxHeartbeats 4000000 in
theorem cmp_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (ha : BnOk μ (x 10)) (hb : BnOk μ (x 11)) (k : RoK n x f μ os) (na : Nat) (hna : na ≤ 128) :
    ∀ i y, i < na → Clobbers x y callerSaved → y 0 = 0 → y 10 = x 10 → y 11 = x 11 →
      y 15 = BitVec.ofNat 64 (4 * i) → y 12 = 18446744073709551612#64 →
      Wp n ⟨&__bn_cmp+0x44#64, y, f, μ, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  have hbl := hb.2.1
  have hbr := hb.1.1.lt
  intro i
  induction i with
  | zero =>
    intro y hi hy hy0 hy10 hy11 hy15 hy12
    wp_step
    wp_step
    wp_step
    rotate_left
    · rw [hy10, hy15]; exact RW.load_ok ha.1 (b := x 10 + BitVec.ofNat 64 (4 * 0)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step
    rotate_left
    · rw [hy11, hy15]; exact RW.load_ok hb.1 (b := x 11 + BitVec.ofNat 64 (4 * 0)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step; wp_step
    pc_cases
    · wp_step
      pc_cases
      · wp_step; wp_step
        exact k.ret hy (by clob (fun _ _ => rfl))
      · exfalso; apply hpc; rw [hy15]; decide
    · wp_step; wp_step
      pc_cases
      · wp_step
        exact k.ret hy (by clob (fun _ _ => rfl))
      · wp_step; wp_step
        exact k.ret hy (by clob (fun _ _ => rfl))
  | succ i ih =>
    intro y hi hy hy0 hy10 hy11 hy15 hy12
    wp_step
    wp_step
    wp_step
    rotate_left
    · rw [hy10, hy15]; exact RW.load_ok ha.1 (b := x 10 + BitVec.ofNat 64 (4 * (i + 1))) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step
    rotate_left
    · rw [hy11, hy15]; exact RW.load_ok hb.1 (b := x 11 + BitVec.ofNat 64 (4 * (i + 1))) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step; wp_step
    pc_cases
    · wp_step
      pc_cases
      · exfalso; rw [hy15] at hpc; bv_omega
      · exact ih _ (by omega) (by clob hy) (by reg_eq hy0) (by reg_eq hy10) (by reg_eq hy11)
          (by reg_simp; rw [hy15]; bv_omega) (by reg_eq hy12)
    · wp_step; wp_step
      pc_cases
      · wp_step
        exact k.ret hy (by clob (fun _ _ => rfl))
      · wp_step; wp_step
        exact k.ret hy (by clob (fun _ _ => rfl))

set_option maxHeartbeats 4000000 in
/-- `__bn_cmp(a, b)`. -/
theorem bn_cmp_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (ha : BnOk μ (x 10)) (hb : BnOk μ (x 11)) (k : RoK n x f μ os) :
    Wp n ⟨&__bn_cmp#64, x, f, μ, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  have hbl := hb.2.1
  have hbr := hb.1.1.lt
  obtain ⟨ka, hka, hkan⟩ := ha.2.2
  obtain ⟨kb, hkb, hkbn⟩ := hb.2.2
  wp_step
  rotate_left
  · exact RW.load_ok ha.1 (b := x 10 + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
  wp_step
  rotate_left
  · exact RW.load_ok hb.1 (b := x 11 + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
  rw [hka, hkb, Option.getD_some, Option.getD_some, sext32_small hkan, sext32_small hkbn]
  wp_step
  pc_cases
  · wp_step
    pc_cases
    · wp_step; wp_step
      exact k.ret (fun _ _ => rfl) (by clob (fun _ _ => rfl))
    · have h0 : ka.toNat ≠ 0 := fun h => hpc (by rw [h]; decide)
      wp_step
      rw [addiw_m1 (by omega) (by omega)]
      wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
      have hw : BitVec.ofNat 64 (ka.toNat - 1) ≤ 127#64 := by rw [BitVec.le_def]; simp; omega
      have e1 : BitVec.ofNat 64 ka.toNat = BitVec.ofNat 64 (ka.toNat - 1) + 1#64 := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      have e2 : BitVec.ofNat 64 (4 * (ka.toNat - 1)) = BitVec.ofNat 64 (ka.toNat - 1) * 4#64 := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      refine cmp_loop n x f μ os ha hb k ka.toNat hkan (ka.toNat - 1) _ (by omega) (by clob (fun _ _ => rfl))
        (by reg_eq hx0) (by reg_simp) (by reg_simp) ?_ ?_
      · reg_simp; rw [e1, e2]; generalize BitVec.ofNat 64 (ka.toNat - 1) = w at hw ⊢; bv_decide
      · reg_simp; rw [e1]; generalize BitVec.ofNat 64 (ka.toNat - 1) = w at hw ⊢; bv_decide
  · wp_step; wp_step
    pc_cases
    · wp_step; wp_step
      exact k.ret (fun _ _ => rfl) (by clob (fun _ _ => rfl))
    · wp_step
      exact k.ret (fun _ _ => rfl) (by clob (fun _ _ => rfl))

/-! ## `__bn_bitlen` -/

set_option maxHeartbeats 4000000 in
theorem bitlen_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (k : RoK n x f μ os) :
    ∀ m j y, j + m = 31 → Clobbers x y callerSaved → y 0 = 0 →
      y 15 = BitVec.ofNat 64 j → y 11 = 32#64 →
      Wp n ⟨&__bn_bitlen+0x28#64, y, f, μ, os⟩ := by
  intro m
  induction m with
  | zero =>
    intro j y hj hy hy0 hy15 hy11
    wp_step
    rw [hy15, inc_small (by omega)]
    wp_step; wp_step
    pc_cases
    · wp_step; wp_step; wp_step
      exact k.ret hy (by clob (fun _ _ => rfl))
    · exfalso; apply hpc; obtain rfl : j = 31 := by omega
      rfl
  | succ m ih =>
    intro j y hj hy hy0 hy15 hy11
    wp_step
    rw [hy15, inc_small (by omega)]
    wp_step; wp_step
    pc_cases
    · wp_step; wp_step; wp_step
      exact k.ret hy (by clob (fun _ _ => rfl))
    · wp_step
      pc_cases
      · exact ih (j + 1) _ (by omega) (by clob hy) (by reg_eq hy0) (by reg_simp) (by reg_eq hy11)
      · wp_step; wp_step; wp_step
        exact k.ret hy (by clob (fun _ _ => rfl))

set_option maxHeartbeats 4000000 in
/-- `__bn_bitlen(a)`. -/
theorem bn_bitlen_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (ha : BnOk μ (x 10)) (k : RoK n x f μ os) :
    Wp n ⟨&__bn_bitlen#64, x, f, μ, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  obtain ⟨ka, hka, hkan⟩ := ha.2.2
  wp_step
  rotate_left
  · exact RW.load_ok ha.1 (b := x 10 + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
  rw [hka, Option.getD_some, sext32_small hkan]
  wp_step
  pc_cases
  · wp_step; wp_step
    exact k.ret (fun _ _ => rfl) (by clob (fun _ _ => rfl))
  · have h0 : ka.toNat ≠ 0 := fun h => hpc (by rw [h]; decide)
    wp_step
    rw [addiw_m1 (by omega) (by omega)]
    wp_step; wp_step; wp_step
    have e : x 10 + BitVec.ofNat 64 (ka.toNat - 1) <<< 2#6 = x 10 + BitVec.ofNat 64 (4 * (ka.toNat - 1)) := by
      have hw : BitVec.ofNat 64 (ka.toNat - 1) ≤ 127#64 := by rw [BitVec.le_def]; simp; omega
      have e2 : BitVec.ofNat 64 (4 * (ka.toNat - 1)) = BitVec.ofNat 64 (ka.toNat - 1) * 4#64 := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e2]; generalize BitVec.ofNat 64 (ka.toNat - 1) = w at hw ⊢; bv_decide
    wp_step
    rotate_left
    · rw [e]
      exact RW.load_ok ha.1 (b := x 10 + BitVec.ofNat 64 (4 * (ka.toNat - 1))) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step; wp_step
    pc_cases
    · wp_step; wp_step; wp_step
      exact k.ret (fun _ _ => rfl) (by clob (fun _ _ => rfl))
    · wp_step
      exact bitlen_loop n x f μ os k 31 0 _ rfl (by clob (fun _ _ => rfl)) (by reg_eq hx0) (by reg_simp; rfl) (by reg_simp; rfl)

/-! ## `__bn_shr1` -/

theorem slt_small {i j : Nat} (hi : i ≤ 1000) (hj : j ≤ 1000) :
    (BitVec.ofNat 64 i).slt (BitVec.ofNat 64 j) = decide (i < j) := by
  have hwi : BitVec.ofNat 64 i ≤ 1000#64 := by rw [BitVec.le_def]; simp; omega
  have hwj : BitVec.ofNat 64 j ≤ 1000#64 := by rw [BitVec.le_def]; simp; omega
  have e : (BitVec.ofNat 64 i).slt (BitVec.ofNat 64 j) = (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 j) := by
    generalize BitVec.ofNat 64 i = u at hwi ⊢; generalize BitVec.ofNat 64 j = w at hwj ⊢; bv_decide
  rw [e]; simp only [BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Continue after a limb store, forgetting the stored value. -/
theorem BnSt.wp_store {n : Nat} {x f y z : Nat → BitVec 64} {μ ν : Mem} {os : OS} {a b : Addr}
    {v : BitVec 32} {pc : BitVec 64} (ha : BnOk μ a) (I : BnSt x μ a y ν)
    (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + 4 ≤ a.toNat + 512)
    (H : ∀ ν', BnSt x μ a y ν' → Wp n ⟨pc, z, f, ν', os⟩) : Wp n ⟨pc, z, f, ν.store b 4 v, os⟩ :=
  H _ (I.store ha h1 h2)

set_option maxHeartbeats 4000000 in
theorem shr1_fin (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved)
    (nn : Nat) (hn1 : 1 ≤ nn) (hn : nn ≤ 128) :
    ∀ y ν, BnSt x μ a y ν → y 14 = BitVec.ofNat 64 nn → y 11 = BitVec.ofNat 64 nn →
      y 15 = a + BitVec.ofNat 64 (4 * (nn - 1)) →
      Wp n ⟨&__bn_shr1+0x40#64, y, f, ν, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  intro y ν I hy14 hy11 hy15
  have hRW := ha.1.keep I.K
  wp_step; wp_step
  wp_step
  rotate_left
  · rw [show y 15 + 4#64 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * (nn - 1)) by rw [hy15]; bv_omega]
    exact RW.access hRW (b := a + BitVec.ofNat 64 (4 * (nn - 1))) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
  rw [show y 15 + 4#64 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * (nn - 1)) by rw [hy15]; bv_omega]
  refine I.wp_store ha (by bv_omega) (by bv_omega) fun ν I => ?_
  have hRW := ha.1.keep I.K
  wp_step
  pc_cases
  · exfalso; apply hpc; rw [hy14, hy11]
  wp_step
  rw [hy14, addiw_m1 (by omega) (by omega)]
  wp_step; wp_step; wp_step
  have e : a + BitVec.ofNat 64 (nn - 1) <<< 2#6 = a + BitVec.ofNat 64 (4 * (nn - 1)) := by
    have hw : BitVec.ofNat 64 (nn - 1) ≤ 127#64 := by rw [BitVec.le_def]; simp; omega
    have e2 : BitVec.ofNat 64 (4 * (nn - 1)) = BitVec.ofNat 64 (nn - 1) * 4#64 := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [e2]; generalize BitVec.ofNat 64 (nn - 1) = w at hw ⊢; bv_decide
  wp_step
  rotate_left
  · rw [I.y10, e]
    exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * (nn - 1))) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
  wp_step
  pc_cases
  · wp_step
    exact I.ret ha htext k (by clob (fun _ _ => rfl)) rfl
  · wp_step
    rotate_left
    · rw [I.y10]; exact RW.access hRW (b := a + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    rw [I.y10]
    have I' := I.setn ha (v := BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (nn - 1))) (by simp; omega)
    wp_step
    exact I'.ret ha htext k (by clob (fun _ _ => rfl)) rfl

set_option maxHeartbeats 4000000 in
theorem shr1_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved)
    (nn : Nat) (hn : nn ≤ 128) :
    ∀ m i y ν, i + m + 1 = nn → 1 ≤ i → BnSt x μ a y ν → y 14 = BitVec.ofNat 64 i →
      y 11 = BitVec.ofNat 64 nn → y 15 = a + BitVec.ofNat 64 (4 * (i - 1)) →
      Wp n ⟨&__bn_shr1+0x1c#64, y, f, ν, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  intro m
  induction m with
  | zero =>
    intro i y ν hi hi1 I hy14 hy11 hy15
    have hRW := ha.1.keep I.K
    wp_step
    rotate_left
    · rw [show y 15 + 4#64 = a + BitVec.ofNat 64 (4 * i) by rw [hy15]; bv_omega]
      exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step; wp_step; wp_step; wp_step
    wp_step
    rotate_left
    · rw [show y 15 + 4#64 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * (i - 1)) by rw [hy15]; bv_omega]
      exact RW.access hRW (b := a + BitVec.ofNat 64 (4 * (i - 1))) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    rw [show y 15 + 4#64 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * (i - 1)) by rw [hy15]; bv_omega]
    refine I.wp_store ha (by bv_omega) (by bv_omega) fun ν I => ?_
    have hRW := ha.1.keep I.K
    wp_step
    rw [hy14, inc_small (by omega)]
    wp_step
    rotate_left
    · rw [show y 15 + 4#64 = a + BitVec.ofNat 64 (4 * i) by rw [hy15]; bv_omega]
      exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step
    rw [hy11, slt_small (by omega) (by omega)]
    pc_cases
    · exfalso; simp at hpc; omega
    · exact shr1_fin n x f μ os a ha htext k nn (by omega) hn _ _ (I.upd (by clob (fun _ _ => rfl)))
        (by reg_simp; rw [show i + 1 = nn by omega]) (by reg_eq hy11)
        (by reg_simp; rw [hy15, show nn - 1 = i by omega]; bv_omega)
  | succ m ih =>
    intro i y ν hi hi1 I hy14 hy11 hy15
    have hRW := ha.1.keep I.K
    wp_step
    rotate_left
    · rw [show y 15 + 4#64 = a + BitVec.ofNat 64 (4 * i) by rw [hy15]; bv_omega]
      exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step; wp_step; wp_step; wp_step
    wp_step
    rotate_left
    · rw [show y 15 + 4#64 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * (i - 1)) by rw [hy15]; bv_omega]
      exact RW.access hRW (b := a + BitVec.ofNat 64 (4 * (i - 1))) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    rw [show y 15 + 4#64 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * (i - 1)) by rw [hy15]; bv_omega]
    refine I.wp_store ha (by bv_omega) (by bv_omega) fun ν I => ?_
    have hRW := ha.1.keep I.K
    wp_step
    rw [hy14, inc_small (by omega)]
    wp_step
    rotate_left
    · rw [show y 15 + 4#64 = a + BitVec.ofNat 64 (4 * i) by rw [hy15]; bv_omega]
      exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step
    rw [hy11, slt_small (by omega) (by omega)]
    pc_cases
    · exact ih (i + 1) _ _ (by omega) (by omega) (I.upd (by clob (fun _ _ => rfl))) (by reg_simp)
        (by reg_eq hy11) (by reg_simp; rw [hy15]; bv_omega)
    · exfalso; simp at hpc; omega

set_option maxHeartbeats 4000000 in
/-- `__bn_shr1(a)`: `a >>= 1`. -/
theorem bn_shr1_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (htext : textSegment.loaded μ) (ha : BnOk μ (x 10))
    (k : BnK n x f μ os (x 10) callerSaved) :
    Wp n ⟨&__bn_shr1#64, x, f, μ, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  have hRW := ha.1
  obtain ⟨kk, hkk, hkn⟩ := ha.2.2
  have I : BnSt x μ (x 10) x μ := ⟨fun _ _ => rfl, hx0, rfl, Frame.refl _ _, KeepPerm.refl _, kk, hkk, hkn⟩
  wp_step
  rotate_left
  · exact RW.load_ok hRW (b := x 10 + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩
      (by bvo)
  rw [hkk, Option.getD_some, sext32_small hkn]
  wp_step; wp_step; wp_step
  pc_cases
  · wp_step
    exact I.ret ha htext k (by clob (fun _ _ => rfl)) rfl
  · have h0 : kk.toNat ≠ 0 := fun h => hpc (by rw [h]; decide)
    wp_step
    wp_step
    rotate_left
    · exact RW.load_ok hRW (b := x 10) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, slt_small (by omega) (by omega)]
    pc_cases
    · simp at hpc
      exact shr1_fin n x f μ os (x 10) ha htext k kk.toNat (by omega) hkn _ _ (I.upd (by clob (fun _ _ => rfl)))
        (by reg_simp; rw [show kk.toNat = 1 by omega]) (by reg_simp)
        (by reg_simp; rw [show kk.toNat - 1 = 0 by omega]; simp)
    · simp at hpc
      exact shr1_loop n x f μ os (x 10) ha htext k kk.toNat hkn (kk.toNat - 2) 1 _ _ (by omega) (Nat.le_refl _)
        (I.upd (by clob (fun _ _ => rfl))) (by reg_simp) (by reg_simp) (by reg_simp; simp)

/-! ## `__bn_sub` -/

set_option maxHeartbeats 4000000 in
theorem sub_trim (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved) :
    ∀ j y ν, j ≤ 127 → BnSt x μ a y ν → y 15 = a + BitVec.ofNat 64 (4 * j) → y 14 = BitVec.ofNat 64 (j + 1) →
      Wp n ⟨&__bn_sub+0x68#64, y, f, ν, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  intro j
  induction j with
  | zero =>
    intro y ν hj I hy15 hy14
    have hRW := ha.1.keep I.K
    wp_step
    rotate_left
    · rw [hy15]; exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * 0)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step
    rw [hy14, dec_small (by omega)]
    wp_step; wp_step
    pc_cases
    · wp_step
      rotate_left
      · rw [I.y10]; exact RW.access hRW (b := a + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      rw [I.y10]
      have I' := I.setn ha (v := BitVec.extractLsb' 0 32 (BitVec.ofNat 64 0)) (by simp)
      wp_step; wp_step
      rw [I.y0]
      pc_cases
      · wp_step
        exact I'.ret ha htext k (by clob (fun _ _ => rfl)) rfl
      · exact absurd rfl hpc
    · wp_step
      exact I.ret ha htext k (by clob (fun _ _ => rfl)) rfl
  | succ j ih =>
    intro y ν hj I hy15 hy14
    have hRW := ha.1.keep I.K
    wp_step
    rotate_left
    · rw [hy15]; exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * (j + 1))) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    wp_step
    rw [hy14, dec_small (by omega)]
    wp_step; wp_step
    pc_cases
    · wp_step
      rotate_left
      · rw [I.y10]; exact RW.access hRW (b := a + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      rw [I.y10]
      have I' := I.setn ha (v := BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (j + 1))) (by simp; omega)
      wp_step; wp_step
      rw [I.y0]
      pc_cases
      · exfalso; bv_omega
      · exact ih _ _ (by omega) (I'.upd (by clob (fun _ _ => rfl))) (by reg_simp; rw [hy15]; bv_omega)
          (by reg_simp)
    · wp_step
      exact I.ret ha htext k (by clob (fun _ _ => rfl)) rfl

set_option maxHeartbeats 8000000 in
theorem sub_loop (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a b : Addr)
    (ha : BnOk μ a) (hb : BnOk μ b) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved)
    (na nb : Nat) (hna : na ≤ 128) (hnb : nb ≤ 128)
    (e4 : BitVec.ofNat 64 na <<< 2#6 + 18446744073709551612#64 = BitVec.ofNat 64 (4 * (na - 1))) :
    ∀ m i y ν, i + m + 1 = na → BnSt x μ a y ν → y 12 = BitVec.ofNat 64 i →
      y 16 = a + BitVec.ofNat 64 (4 * i) → y 11 = b + BitVec.ofNat 64 (4 * i) →
      y 14 = BitVec.ofNat 64 na → y 6 = BitVec.ofNat 64 nb →
      Wp n ⟨&__bn_sub+0x18#64, y, f, ν, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  have hbl := hb.2.1
  have hbr := hb.1.1.lt
  intro m
  induction m with
  | zero =>
    intro i y ν hi I hy12 hy16 hy11 hy14 hy6
    have hRW := ha.1.keep I.K
    have hRWb := hb.1.keep I.K
    wp_step; wp_step
    rw [hy12, hy6, slt_small (by omega) (by omega)]
    pc_cases
    · wp_step
      rotate_left
      · rw [hy16]; exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      wp_step
      wp_step
      rw [hy12, inc_small (by omega)]
      wp_step; wp_step; wp_step
      wp_step
      rotate_left
      · rw [show y 16 + 4#64 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * i) by rw [hy16]; bv_omega]
        exact RW.access hRW (b := a + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      rw [show y 16 + 4#64 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * i) by rw [hy16]; bv_omega]
      refine I.wp_store ha (by bv_omega) (by bv_omega) fun ν I => ?_
      wp_step; wp_step; wp_step
      rw [hy14]
      pc_cases
      · exfalso; apply hpc; rw [show i + 1 = na by omega]
      · wp_step; wp_step; wp_step; wp_step
        exact sub_trim n x f μ os a ha htext k (na - 1) _ _ (by omega) (I.upd (by clob (fun _ _ => rfl)))
          (by reg_simp; rw [I.y10, hy14, e4]) (by reg_simp; rw [hy14]; congr 1; omega)
    · simp at hpc
      wp_step
      rotate_left
      · rw [hy11]; exact RW.load_ok hRWb (b := b + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      wp_step
      rotate_left
      · rw [hy16]; exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      wp_step
      wp_step
      rw [hy12, inc_small (by omega)]
      wp_step; wp_step; wp_step
      wp_step
      rotate_left
      · rw [show y 16 + 4#64 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * i) by rw [hy16]; bv_omega]
        exact RW.access hRW (b := a + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      rw [show y 16 + 4#64 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * i) by rw [hy16]; bv_omega]
      refine I.wp_store ha (by bv_omega) (by bv_omega) fun ν I => ?_
      wp_step; wp_step; wp_step
      rw [hy14]
      pc_cases
      · exfalso; apply hpc; rw [show i + 1 = na by omega]
      · wp_step; wp_step; wp_step; wp_step
        exact sub_trim n x f μ os a ha htext k (na - 1) _ _ (by omega) (I.upd (by clob (fun _ _ => rfl)))
          (by reg_simp; rw [I.y10, hy14, e4]) (by reg_simp; rw [hy14]; congr 1; omega)
  | succ m ih =>
    intro i y ν hi I hy12 hy16 hy11 hy14 hy6
    have hRW := ha.1.keep I.K
    have hRWb := hb.1.keep I.K
    wp_step; wp_step
    rw [hy12, hy6, slt_small (by omega) (by omega)]
    pc_cases
    · wp_step
      rotate_left
      · rw [hy16]; exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      wp_step
      wp_step
      rw [hy12, inc_small (by omega)]
      wp_step; wp_step; wp_step
      wp_step
      rotate_left
      · rw [show y 16 + 4#64 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * i) by rw [hy16]; bv_omega]
        exact RW.access hRW (b := a + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      rw [show y 16 + 4#64 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * i) by rw [hy16]; bv_omega]
      refine I.wp_store ha (by bv_omega) (by bv_omega) fun ν I => ?_
      wp_step; wp_step; wp_step
      rw [hy14]
      pc_cases
      · exact ih (i + 1) _ _ (by omega) (I.upd (by clob (fun _ _ => rfl))) (by reg_simp)
          (by reg_simp; rw [hy16]; bv_omega) (by reg_simp; rw [hy11]; bv_omega) (by reg_eq hy14) (by reg_eq hy6)
      · exfalso; apply hpc; bv_omega
    · simp at hpc
      wp_step
      rotate_left
      · rw [hy11]; exact RW.load_ok hRWb (b := b + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      wp_step
      rotate_left
      · rw [hy16]; exact RW.load_ok hRW (b := a + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      wp_step
      wp_step
      rw [hy12, inc_small (by omega)]
      wp_step; wp_step; wp_step
      wp_step
      rotate_left
      · rw [show y 16 + 4#64 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * i) by rw [hy16]; bv_omega]
        exact RW.access hRW (b := a + BitVec.ofNat 64 (4 * i)) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
      rw [show y 16 + 4#64 + 18446744073709551612#64 = a + BitVec.ofNat 64 (4 * i) by rw [hy16]; bv_omega]
      refine I.wp_store ha (by bv_omega) (by bv_omega) fun ν I => ?_
      wp_step; wp_step; wp_step
      rw [hy14]
      pc_cases
      · exact ih (i + 1) _ _ (by omega) (I.upd (by clob (fun _ _ => rfl))) (by reg_simp)
          (by reg_simp; rw [hy16]; bv_omega) (by reg_simp; rw [hy11]; bv_omega) (by reg_eq hy14) (by reg_eq hy6)
      · exfalso; apply hpc; bv_omega

set_option maxHeartbeats 4000000 in
/-- `__bn_sub(a, b)`: `a -= b` (`a` and `b` may alias). -/
theorem bn_sub_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (htext : textSegment.loaded μ) (ha : BnOk μ (x 10)) (hb : BnOk μ (x 11))
    (k : BnK n x f μ os (x 10) callerSaved) :
    Wp n ⟨&__bn_sub#64, x, f, μ, os⟩ := by
  have hal := ha.2.1
  have hr := ha.1.1.lt
  have hbl := hb.2.1
  have hbr := hb.1.1.lt
  obtain ⟨kk, hkk, hkn⟩ := ha.2.2
  obtain ⟨kb, hkb, hkbn⟩ := hb.2.2
  have I : BnSt x μ (x 10) x μ := ⟨fun _ _ => rfl, hx0, rfl, Frame.refl _ _, KeepPerm.refl _, kk, hkk, hkn⟩
  wp_step
  rotate_left
  · exact RW.load_ok ha.1 (b := x 10 + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
  rw [hkk, Option.getD_some, sext32_small hkn]
  wp_step
  pc_cases
  · wp_step
    exact I.ret ha htext k (by clob (fun _ _ => rfl)) rfl
  · have h0 : kk.toNat ≠ 0 := fun h => hpc (by rw [h]; decide)
    wp_step
    rotate_left
    · exact RW.load_ok hb.1 (b := x 11 + 512#64) (m := 4) (by bv_omega) (by bv_omega) ⟨by omega, by omega⟩ (by bvo)
    rw [hkb, Option.getD_some, sext32_small hkbn]
    wp_step; wp_step; wp_step
    have e4 : BitVec.ofNat 64 kk.toNat <<< 2#6 + 18446744073709551612#64 = BitVec.ofNat 64 (4 * (kk.toNat - 1)) := by
      have hw : BitVec.ofNat 64 (kk.toNat - 1) ≤ 127#64 := by rw [BitVec.le_def]; simp; omega
      have e1 : BitVec.ofNat 64 kk.toNat = BitVec.ofNat 64 (kk.toNat - 1) + 1#64 := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      have e2 : BitVec.ofNat 64 (4 * (kk.toNat - 1)) = BitVec.ofNat 64 (kk.toNat - 1) * 4#64 := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e1, e2]; generalize BitVec.ofNat 64 (kk.toNat - 1) = w at hw ⊢; bv_decide
    exact sub_loop n x f μ os (x 10) (x 11) ha hb htext k kk.toNat kb.toNat hkn hkbn e4 (kk.toNat - 1) 0 _ _
      (by omega) (I.upd (by clob (fun _ _ => rfl))) (by reg_simp; rfl) (by reg_simp; simp) (by reg_simp; simp)
      (by reg_simp) (by reg_simp)

end JuicySteak.Image
