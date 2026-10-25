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
    have hv : textSegment.vaddr = 0x40000000#64 := rfl
    have hp : textSegment.perm.w = false := rfl
    rw [hv] at hI
    obtain ⟨c, hc, hcw⟩ := hw.2 (0x40000000#64 + BitVec.ofNat 64 i - b).toNat (by unfold InR at hI; bv_omega)
    rw [show b + BitVec.ofNat 64 (0x40000000#64 + BitVec.ofNat 64 i - b).toNat =
      textSegment.vaddr + BitVec.ofNat 64 i by rw [hv]; unfold InR at hI; bv_omega, ht i hi] at hc
    cases hc; rw [hp] at hcw; exact absurd hcw (by decide)

theorem bn_fin {μ ν : Mem} {a : Addr} (ha : BnOk μ a) (ht : textSegment.loaded μ)
    (hF : Frame μ ν (InR a 516)) (hK : KeepPerm μ ν) {k : BitVec 32}
    (hn : ν.load (a + 512#64) 4 = some k) (hk : k.toNat ≤ 128) :
    BnOk ν a ∧ textSegment.loaded ν :=
  ⟨⟨ha.1.keep hK, ha.2.1, k, hn, hk⟩, loaded_frame_w ht hF ha.1.2.2⟩

set_option maxHeartbeats 4000000 in
theorem bn_set_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hx0 : x 0 = 0) (htext : textSegment.loaded μ) (hD : RW μ dataLo dataLen) (ha : BnOk μ (x 10))
    (k : BnK n x f μ os (x 10) callerSaved) :
    Wp n ⟨0x4000abd4#64, x, f, μ, os⟩ := by
  have hD' := hD; unfold dataLo dataLen at hD'
  have hal := ha.2.1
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
  have := bn_fin ha ht hF hK h1 h2
  rw [hp]; exact k y ν hy hF hK this.1 this.2

set_option maxHeartbeats 4000000 in
theorem muladd_trim (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (ha : BnOk μ a) (htext : textSegment.loaded μ) (k : BnK n x f μ os a callerSaved) :
    ∀ j, 1 ≤ j → j ≤ 128 → ∀ y ν, Clobbers x y callerSaved → y 0 = 0 → y 10 = a →
      y 15 = a + BitVec.ofNat 64 (4 * (j - 1)) → y 16 = BitVec.ofNat 64 j →
      Frame μ ν (InR a 516) → KeepPerm μ ν →
      (∃ kk : BitVec 32, ν.load (a + 512#64) 4 = some kk ∧ kk.toNat ≤ 128) →
      Wp n ⟨0x4000ac54#64, y, f, ν, os⟩ := by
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
    Wp n ⟨0x4000ac3c#64, y, f, ν, os⟩ := by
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
    (ih : i + 1 < nn → ∀ y ν, MulInv x μ a nn (i + 1) y ν → Wp n ⟨0x4000ac1c#64, y, f, ν, os⟩) :
    Wp n ⟨0x4000ac1c#64, y, f, ν, os⟩ := by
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
    ∀ r i, i + r + 1 = nn → ∀ y ν, MulInv x μ a nn i y ν → Wp n ⟨0x4000ac1c#64, y, f, ν, os⟩ := by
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
    Wp n ⟨0x4000abf8#64, x, f, μ, os⟩ := by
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

end JuicySteak.Image
