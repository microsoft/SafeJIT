/-
Engine arrays: `array_new` (`src/runtime.c`).
-/
import JuicySteak.Prog.Heap

namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-- `fill8 μ d v i`: `μ` with the words `d[0..i)` set to `v`. -/
def fill8 (μ : Mem) (d : Addr) (v : BitVec 64) : Nat → Mem
  | 0 => μ
  | i + 1 => (fill8 μ d v i).store (d + BitVec.ofNat 64 (8 * i)) 8 v

theorem fill8_keep (μ : Mem) (d : Addr) (v : BitVec 64) : ∀ i, KeepPerm μ (fill8 μ d v i)
  | 0 => KeepPerm.refl _
  | i + 1 => (fill8_keep μ d v i).trans (keepPerm_store _ _ _ _)

theorem fill8_same (μ : Mem) (d : Addr) (v : BitVec 64) : ∀ i, SamePerm μ (fill8 μ d v i)
  | 0 => SamePerm.refl _
  | i + 1 => (fill8_same μ d v i).trans (samePerm_store _ _ _ _)

theorem fill8_frame (μ : Mem) (d : Addr) (v : BitVec 64) {i : Nat} (hd : d.toNat + 8 * i < 2 ^ 64) :
    Frame μ (fill8 μ d v i) (InR d (8 * i)) := by
  induction i with
  | zero => exact Frame.refl _ _
  | succ i ih =>
    refine (ih (by omega)).mono (fun a h => by unfold InR at *; omega) |>.trans (frame_store _ _ _ ?_)
    intro a h; simp only [inRange, decide_eq_true_eq] at h; unfold InR; bv_omega

theorem fill8_load (μ : Mem) (d : Addr) (v : BitVec 64) {len : Nat} (hd : RW μ d (8 * len)) :
    ∀ i, i ≤ len → ∀ j < i, (fill8 μ d v i).load (d + BitVec.ofNat 64 (8 * j)) 8 = some v
  | 0, _, j, hj => absurd hj (by omega)
  | i + 1, hi, j, hj => by
    have hl := hd.1.lt
    show ((fill8 μ d v i).store _ 8 v).load _ 8 = _
    by_cases e : j = i
    · subst e
      exact load_store_eq _ rfl (((hd.samePerm (fill8_same μ d v j)).sub (by bv_omega) (by bv_omega)).2.1)
    · rw [load_store_disjoint _ (by bv_omega) (by bv_omega) (by bv_omega)]
      exact fill8_load μ d v hd i (by omega) j (by omega)

/-- The fill loop of `array_new`: `do { *a5 = a4; a5 += 8; } while (a5 != a3)`. -/
theorem fill_loop (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (d : Addr) (v : BitVec 64)
    (len : Nat) (hd : RW μ d (8 * len)) (hal : d.toNat % 8 = 0) : ∀ m i (x : Nat → BitVec 64), len - i = m → i < len → x 0 = 0 →
    x 15 = d + BitVec.ofNat 64 (8 * i) → x 13 = d + BitVec.ofNat 64 (8 * len) → x 14 = v →
    Wp n ⟨&array_new+0x74#64, updX x 15 (d + BitVec.ofNat 64 (8 * len)), f, fill8 μ d v len, os⟩ →
    Wp n ⟨&array_new+0x68#64, x, f, fill8 μ d v i, os⟩
  | 0, i, x, hm, hi, _, _, _, _, _ => absurd hm (by omega)
  | m + 1, i, x, hm, hi, hx0, h15, h13, h14, k => by
    have hl := hd.1.lt
    have hR := hd.samePerm (fill8_same μ d v i)
    wp_step
    rotate_left
    · rw [h15]; rw_pre hR
    wp_step; wp_step
    rw [h15, h14, h13]
    have hst : (fill8 μ d v i).store (d + BitVec.ofNat 64 (8 * i)) 8 v = fill8 μ d v (i + 1) := rfl
    rw [hst]
    by_cases hl1 : i + 1 = len
    · rw [if_neg (by subst hl1; bv_omega)]
      subst hl1
      simpa [updX_updX_same, show d + BitVec.ofNat 64 (8 * i) + 8#64 = d + BitVec.ofNat 64 (8 * (i + 1)) by
        bv_omega] using k
    · rw [if_pos (by bv_omega)]
      have := fill_loop n f μ os d v len hd hal m (i + 1)
        (updX x 15 (d + BitVec.ofNat 64 (8 * (i + 1))))
        (by omega) (by omega) (by simpa using hx0) (by simp) (by simpa using h13) (by simpa using h14)
        (by simpa [updX_updX_same] using k)
      simpa [show d + BitVec.ofNat 64 (8 * i) + 8#64 = d + BitVec.ofNat 64 (8 * (i + 1)) by
        bv_omega] using this


/-! ## Two allocations -/

theorem Frame.absorb {μ μ' : Mem} {T R : Addr → Prop} (h : Frame μ μ' fun a => T a ∨ R a)
    (hR : ∀ a, R a → μ a = none ∨ T a) : Frame μ μ' T := by
  intro a cl ha hT
  refine h a cl ha fun h' => ?_
  rcases h' with h' | h'
  · exact hT h'
  · rcases hR a h' with h1 | h1
    · rw [ha] at h1; cases h1
    · exact hT h1

/-- Bytes outside the image and stack that are fresh or free after a first allocation
were fresh or free before it. -/
theorem APost.back {μ μ2 μ3 : Mem} {sp : Addr} {d : Nat} {c e c1 e1 p : Addr} {n1 : Nat}
    (hsp : SpOk d sp) (hA1 : APost μ μ2 sp d c e c1 e1 n1 p)
    (hF : Frame μ μ3 fun a => AFoot sp d c e a ∨ InR (p - 16) (n1 + 16) a) {a : Addr}
    (ha : a.toNat < &__ehdr_start ∨ stackTop.toNat ≤ a.toNat)
    (h : μ3 a = none ∨ (c1.toNat ≤ a.toNat ∧ a.toNat < e1.toNat)) :
    μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat) := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at ha
  rcases h with h | h
  · cases hμ : μ a with
    | none => exact .inl rfl
    | some cl =>
      by_cases hS : AFoot sp d c e a ∨ InR (p - 16) (n1 + 16) a
      · rcases hS with (hS | hS | hS) | hS
        · unfold InR at hS; bv_omega
        · unfold InR endAddr at hS; bv_omega
        · exact .inr hS
        · rcases hA1.block.fresh' hS with h1 | h1
          · rw [hμ] at h1; cases h1
          · exact .inr h1
      · rw [hF a cl hμ hS] at h; cases h
  · have := hA1.shrink (a.toNat - c1.toNat) (by omega)
    rwa [show c1 + BitVec.ofNat 64 (a.toNat - c1.toNat) = a by bv_omega] at this

theorem APost.free_back {μ μ2 : Mem} {sp : Addr} {d : Nat} {c e c1 e1 p : Addr} {n1 : Nat}
    (hA1 : APost μ μ2 sp d c e c1 e1 n1 p) {a : Addr} (h : c1.toNat ≤ a.toNat ∧ a.toNat < e1.toNat) :
    μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat) := by
  have := hA1.shrink (a.toNat - c1.toNat) (by omega)
  rwa [show c1 + BitVec.ofNat 64 (a.toNat - c1.toNat) = a by bv_omega] at this

/-- The heap after `array_new`: header block `p` (24 bytes) from a first allocation,
data block `q` (`8 * cap` bytes) from a second; both owned by the new array `p`. -/
theorem arr_finish {μ μ2 μ3 μ4 μ5 : Mem} {sp : Addr} {c e c1 e1 c2 e2 p q : Addr} {G : Ghost}
    {len cap : Nat} (hH : HeapOk μ c e G) (hsp : SpOk 80 sp)
    (hA1 : APost μ μ2 sp 80 c e c1 e1 24 p)
    (hF23 : Frame μ2 μ3 fun a => InR (sp - 32) 32 a ∨ InR p 24 a) (hK23 : KeepPerm μ2 μ3)
    (hA2 : APost μ3 μ4 sp 80 c1 e1 c2 e2 (8 * cap) q)
    (hF45 : Frame μ4 μ5 fun a => InR (sp - 32) 32 a ∨ InR p 24 a ∨ InR q (8 * cap) a)
    (hK45 : KeepPerm μ4 μ5) (hI : AllocInv μ4 c2 e2)
    (l0 : μ5.load p 4 = some (1 : BitVec 32)) (l4 : μ5.load (p + 4#64) 4 = some (BitVec.ofNat 32 len))
    (l8 : μ5.load (p + 8#64) 4 = some (BitVec.ofNat 32 cap)) (l16 : μ5.load (p + 16#64) 8 = some q)
    (hel : ∀ i < len, ∃ v, μ5.load (q + BitVec.ofNat 64 (8 * i)) 8 = some v ∧ IsSpecial v)
    (hle : len ≤ cap) (hc0 : 0 < cap) (hc : cap < 2 ^ 28) :
    ∃ G', HeapOk μ5 c2 e2 G' ∧ G.le G' ∧ G'.ty p = some .arr ∧ ArrAt μ5 G' p len cap q ∧
      Frame μ μ5 (AFoot sp 80 c e) ∧
      (∀ i < e2.toNat - c2.toNat, μ (c2 + BitVec.ofNat 64 i) = none ∨
        (c.toNat ≤ (c2 + BitVec.ofNat 64 i).toNat ∧ (c2 + BitVec.ofNat 64 i).toNat < e.toNat)) ∧
      (∀ a, InR q (8 * cap) a → μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat)) := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hB1 := hA1.block; have hB2 := hA2.block
  have h1o := hB1.out; have h1a := hB1.apart; have h1l := hB1.lo; have h1r := hB1.range.lt
  have h2o := hB2.out; have h2l := hB2.lo; have h2r := hB2.range.lt
  have hIo := hI.out; have hIl := hI.le
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at h1o h2o hIo
  -- the ghost heap
  obtain ⟨hH2, hle1, hown1⟩ := hH.alloc hsp hA1 p
  have hty1 : (G.claim (p - 16#64) (24 + 16) p).ty p = none := hH.ty_fresh (hB1.fresh' (by unfold InR; bv_omega))
  have hH3 := hH2.write hF23 hK23 (fun a ha => by
    rcases ha with ha | ha
    · unfold InR at ha; exact .inr (hH2.unowned (by bv_omega) (by rw [show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega))
    · left
      have := hown1 (a.toNat - (p - 16#64).toNat) (by unfold InR at ha; bv_omega)
      rwa [show p - 16#64 + BitVec.ofNat 64 (a.toNat - (p - 16#64).toNat) = a by unfold InR at ha; bv_omega] at this) hty1
  obtain ⟨hH4, hle2, hown2⟩ := hH3.alloc hsp hA2 p
  -- the data block is disjoint from the header block
  have hpq : ∀ a, InR p 24 a → ¬ InR (q - 16) (8 * cap + 16) a := by
    intro a ha hq
    have hm : ∃ cl, μ3 a = some cl := by
      have := hB1.zero (a.toNat - p.toNat) (by unfold InR at ha; omega)
      rw [show p + BitVec.ofNat 64 (a.toNat - p.toNat) = a by unfold InR at ha; bv_omega] at this
      obtain ⟨cl, h, -⟩ := hK23 _ _ this; exact ⟨cl, h⟩
    obtain ⟨cl, hcl⟩ := hm
    rcases hB2.fresh' hq with h | h
    · rw [hcl] at h; cases h
    · unfold InR at ha; rcases h1a with h1 | h1 | h1
      · subst h1; omega
      · bv_omega
      · bv_omega
  have hH5 := hH4.write hF45 hK45 (fun a ha => by
    rcases ha with ha | ha | ha
    · unfold InR at ha; exact .inr (hH4.unowned (by bv_omega) (by rw [show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega))
    · left
      have := hown1 (a.toNat - (p - 16#64).toNat) (by unfold InR at ha; bv_omega)
      rw [show p - 16#64 + BitVec.ofNat 64 (a.toNat - (p - 16#64).toNat) = a by unfold InR at ha; bv_omega] at this
      exact hle2.own _ _ this
    · left
      have := hown2 (a.toNat - (q - 16#64).toNat) (by unfold InR at ha; bv_omega)
      rwa [show q - 16#64 + BitVec.ofNat 64 (a.toNat - (q - 16#64).toNat) = a by unfold InR at ha; bv_omega] at this) hty1
  have hArr : ArrAt μ5 ((G.claim (p - 16#64) (24 + 16) p).claim (q - 16#64) (8 * cap + 16) p) p len cap q := by
    refine ⟨hB1.al, ?_, fun i hi => ?_, l0, l4, l8, l16, hle, hc0, hc, hB2.al, h2l, ?_, hown2, hpq, ?_, ?_⟩
    · have := hB1.range; unfold DataRange at this ⊢; rcases this with h | h
      · left; bv_omega
      · right; bv_omega
    · have := hown1 (16 + i) (by omega)
      rw [show p - 16#64 + BitVec.ofNat 64 (16 + i) = p + BitVec.ofNat 64 i by bv_omega] at this
      exact hle2.own _ _ this
    · exact hB2.range
    · refine hF45.load hB2.hdr fun i hi h => ?_
      · rcases h with h | h | h
        · unfold InR at h; bv_omega
        · exact hpq _ h (by unfold InR; bv_omega)
        · unfold InR at h; bv_omega
    · intro i hi
      obtain ⟨v, hv, hs⟩ := hel i hi
      exact ⟨v, hv, .inr (.inl hs)⟩
  have hty2 : ((G.claim (p - 16#64) (24 + 16) p).claim (q - 16#64) (8 * cap + 16) p).ty p = none := hty1
  have hF13 : Frame μ μ3 fun a => AFoot sp 80 c e a ∨ InR (p - 16) (24 + 16) a :=
    (hA1.frame.mono fun a h => .inl h).trans (hF23.mono fun a h => by
      rcases h with h | h
      · left; left; unfold InR at *; bv_omega
      · right; unfold InR at *; bv_omega)
  refine ⟨_, hH5.mono_ty hty2 (k := .arr) ⟨len, cap, q, hArr⟩, (hle1.trans hle2).trans (Ghost.le_setTy _ hty2),
    Ghost.setTy_self _ _ _, hArr.mono (Ghost.le_setTy _ hty2), ?_, ?_, fun a h => ?_⟩
  · have hF15 : Frame μ μ5 fun a => AFoot sp 80 c e a ∨ (InR (p - 16) (24 + 16) a ∨ AFoot sp 80 c1 e1 a ∨
        InR (q - 16) (8 * cap + 16) a) :=
      (hF13.mono fun a h => h.imp_right .inl).trans ((hA2.frame.mono fun a h => .inr (.inr (.inl h))).trans
        (hF45.mono fun a h => by
          rcases h with h | h | h
          · left; left; unfold InR at *; bv_omega
          · right; left; unfold InR at *; bv_omega
          · right; right; right; unfold InR at *; bv_omega))
    refine Frame.absorb hF15 fun a h => ?_
    rcases h with h | h | h
    · exact (hB1.fresh' h).imp_right fun h => .inr (.inr h)
    · rcases h with h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact (hA1.free_back h).imp_right fun h => .inr (.inr h)
    · exact (APost.back hsp hA1 hF13 (by unfold InR at h; rw [show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
        (hB2.fresh' h)).imp_right fun h => .inr (.inr h)
  · intro i hi
    have hl := hI.range.lt
    exact APost.back hsp hA1 hF13 (by rw [show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
      (hA2.shrink i hi)
  · have hlo := hB2.lo
    exact APost.back hsp hA1 hF13 (by unfold InR at h; rw [show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
      (hB2.fresh' (by unfold InR at h ⊢; bv_omega))

/-- A block from an earlier allocation stays engine-safe across a later `malloc`. -/
theorem Block.safe_after {μ μ2 μ3 μ4 : Mem} {c e c1 e1 c2 e2 p sp q : Addr} {n m : Nat}
    (hB : Block μ μ2 c e c1 e1 p n) (hK : KeepPerm μ2 μ3) (hM : MallocPost μ3 μ4 sp c1 e1 c2 e2 m q)
    {a : Addr} (ha : InR p n a) : EngineSafe c2 e2 a := by
  have hlo := hB.lo; have hr := hB.range.lt; have hap := hB.apart
  have hs := hB.engineSafe (a := a) (by unfold InR at *; bv_omega)
  unfold EngineSafe at hs ⊢
  rcases hs with h | h | h | h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  refine .inr (.inr (.inr (.inr ⟨h1, fun hc => ?_⟩)))
  have := hM.shrink (a.toNat - c2.toNat) (by omega)
  rw [show c2 + BitVec.ofNat 64 (a.toNat - c2.toNat) = a by bv_omega] at this
  rcases this with h | h
  · have hz := hB.zero (a.toNat - p.toNat) (by unfold InR at ha; omega)
    rw [show p + BitVec.ofNat 64 (a.toNat - p.toNat) = a by unfold InR at ha; bv_omega] at hz
    obtain ⟨cl, hcl, -⟩ := hK _ _ hz
    rw [hcl] at h; cases h
  · exact h2 h

theorem shl32_shr29 (x : BitVec 64) (h : x.toNat ≤ 100000000) :
    x <<< 32#6 >>> 29#6 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  simp
  omega

def arrayNewAddr : Addr := &array_new#64

/-- `undefined` -/
theorem undef_special : IsSpecial 0xFFFA000000000003#64 := by
  unfold IsSpecial ptrMask; decide

set_option maxHeartbeats 4000000 in
/-- `array_new(len)`: a new array of `len` `undefined`s (`len ≤ 10^8`, as checked by its callers). -/
theorem array_new_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hH : HeapOk μ c e G)
    (hsp : SpOk 160 (x 2)) (hlen : (x 10).toNat ≤ 100000000)
    (k : ∀ x' μ' c' e' G', Clobbers x x' callerSaved → World μ' os c' e' → HeapOk μ' c' e' G' →
      G.le G' → G'.ty (x' 10) = some .arr → (∃ cap d, ArrAt μ' G' (x' 10) (x 10).toNat cap d ∧
        ∀ a, InR d (8 * cap) a → μ a = none ∨ (c.toNat ≤ a.toNat ∧ a.toNat < e.toNat)) →
      Frame μ μ' (AFoot (x 2) 80 c e) →
      (∀ i < e'.toNat - c'.toNat, μ (c' + BitVec.ofNat 64 i) = none ∨
        (c.toNat ≤ (c' + BitVec.ofNat 64 i).toNat ∧ (c' + BitVec.ofNat 64 i).toNat < e.toNat)) →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨arrayNewAddr, x, f, μ, os⟩ := by
  simp only [BitVec.reduceNot] at k
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  unfold arrayNewAddr
  wp_step; wps hD'; wp_step; wp_step; wps hD'; wp_step
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (InR (x 2 - 32) 32) := by stack_frame
  have hW1 : World μ1 os c e := hW.stack (d := 32) (hsp.mono (by omega)) hF1 hK1
  apply malloc_spec n _ f μ1 os (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW1.data hW1.text
    (by unfold MallocSp; reg_simp; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) c e hW1.alloc
  intro x' μ2 c1 e1 hc hM
  reg_simp at hM
  have hsp2 : MallocSp (x 2 - 32) := by
    unfold MallocSp; rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  have hM' : MallocPost μ1 μ2 (x 2 - 32) c e c1 e1 24 (x' 10) := by
    rwa [show x 2 + 18446744073709551584#64 = x 2 - 32 by bv_omega] at hM
  have hW2 := hW1.malloc hsp2 hM'
  have hD2 := hW2.data; unfold dataLo dataLen at hD2
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  pc_simp
  wp_step
  by_cases hq : x' 10 = 0
  · rw [if_pos hq]
    wps hD2; wps hD2; wp_step
    mem_let μ2'
    have hW2' : World μ2' os c1 e1 :=
      hW2.stack (d := 32) (hsp.mono (by omega)) (by stack_frame) (by keep_perm)
    exact oom_exit n _ _ f μ2' os c1 e1 (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW2'
      (by unfold SpOk; reg_simp; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) (.inr (.inr (.inr (.inl rfl))))
  rw [if_neg hq]
  have hB := hM'.block.resolve_left hq
  have hBR := hB.rw
  have hBr := hB.range; have hBlo := hB.lo; have hBal := hB.al; have hBo := hB.out
  unfold DataRange at hBr
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hBo
  wps hD2; wp_step; wps hBR; wps hBR; wp_step; wp_step
  have hout1 := hW1.alloc.out; have hle1 := hW1.alloc.le
  have hout2 := hW2.alloc.out; have hle2 := hW2.alloc.le; have hap := hB.apart
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout1 hout2
  by_cases hz : x 10 = 0
  · rw [if_pos hz]
    wp_step; wp_step; wps hBR; wp_step
    mem_let μ3
    have hK23 : KeepPerm μ2 μ3 := by keep_perm
    have hF23 : Frame μ2 μ3 fun a => InR (x 2 - 24) 16 a ∨ InR (x' 10) 24 a := by
      repeat (first | exact Frame.refl _ _ | refine Frame.trans ?_ (frame_store _ _ _ ?_))
      all_goals (intro a h; simp only [inRange, decide_eq_true_eq] at h; unfold InR; first | (left; bv_omega) | (right; bv_omega))
    have hW3 : World μ3 os c1 e1 := hW2.frame hF23 hK23 (fun a ha => by
      rcases ha with ha | ha
      · unfold EngineSafe InR at *; right; right; right; left
        rw [show stackLo = &__libc_stack#64 from rfl]; bv_omega
      · exact hB.engineSafe (by unfold InR at *; bv_omega)) rfl
    apply malloc_spec n _ f μ3 os (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW3.data hW3.text
      (by unfold MallocSp; reg_simp; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) c1 e1 hW3.alloc
    intro x'' μ4 c2 e2 hc2 hM2
    reg_simp at hM2
    have hM2' : MallocPost μ3 μ4 (x 2 - 32) c1 e1 c2 e2 (8 * 4) (x'' 10) := by
      rwa [show x 2 + 18446744073709551584#64 = x 2 - 32 by bv_omega] at hM2
    have hW4 := hW3.malloc hsp2 hM2'
    have hD4 := hW4.data; unfold dataLo dataLen at hD4
    rw [clobbers_eq hc2 (by decide)]; simp only [callerSaved, List.foldl]
    pc_simp
    wp_step
    pc_cases hq2
    rotate_left
    · wps hD4
      mem_let μ4'
      have hW4' : World μ4' os c2 e2 :=
        hW4.stack (d := 32) (hsp.mono (by omega)) (by stack_frame) (by keep_perm)
      exact oom_exit n _ _ f μ4' os c2 e2 (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW4'
        (by unfold SpOk; reg_simp; rw [show stackLo.toNat = &__libc_stack from rfl,
          show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) (.inr (.inr (.inr (.inl rfl))))
    have hq2' : x'' 10 ≠ 0 := hq2
    have hB2 := hM2'.block.resolve_left hq2'
    have hBR3 := hBR.keep hK23
    have hx4 : ∀ i < 24 + 16, ¬ mallocFoot (x 2 - 32) c1 e1 (x' 10 - 16 + BitVec.ofNat 64 i) := by
      intro i hi h; unfold mallocFoot InR endAddr at h; rcases hap with h1 | h1 | h1 <;> bv_omega
    have hBR4 : RW μ4 (x' 10 - 16) (24 + 16) :=
      ⟨hBR3.1, hM2'.frame.can hBR3.2.1 hx4, hM2'.frame.can hBR3.2.2 hx4⟩
    have hF14 : Frame μ1 μ4 fun a => mallocFoot (x 2 - 32) c e a ∨ InR (x 2 - 24) 16 a ∨
        InR (x' 10) 24 a ∨ mallocFoot (x 2 - 32) c1 e1 a :=
      (hM'.frame.mono fun _ h => .inl h).trans ((hF23.mono fun _ h =>
        h.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h)))).trans
        (hM2'.frame.mono fun _ h => .inr (.inr (.inr h))))
    have l24 : μ4.load (x 2 + 18446744073709551584#64 + 24#64) 8 = some (x 1) :=
      hF14.load (by simp only [μ1]; mem_simp hD') fun i hi h => by
        unfold mallocFoot InR endAddr at h; bv_omega
    have l0 : μ4.load (x 2 + 18446744073709551584#64) 8 = some (x 18) :=
      hF14.load (by simp only [μ1]; mem_simp hD') fun i hi h => by
        unfold mallocFoot InR endAddr at h; bv_omega
    have l8 : μ4.load (x 2 + 18446744073709551584#64 + 8#64) 8 = some (x 9) :=
      hM2'.frame.load (by simp only [μ3]; mem_simp hD2, hBR) fun i hi h => by
        unfold mallocFoot InR endAddr at h; bv_omega
    wps hD4; wps hBR4
    mem_let μ5
    have hF45 : Frame μ4 μ5 (InR (x' 10) 24) := by
      refine frame_store _ _ _ fun a h => ?_
      simp only [inRange, decide_eq_true_eq] at h; unfold InR; (try reg_simp at h); bv_omega
    have hK45 : KeepPerm μ4 μ5 := by keep_perm
    have hs5 : ∀ (o : Nat) (v : BitVec 64), o + 8 ≤ 32 →
        μ4.load (x 2 + 18446744073709551584#64 + BitVec.ofNat 64 o) 8 = some v →
        μ5.load (x 2 + 18446744073709551584#64 + BitVec.ofNat 64 o) 8 = some v := fun o v ho h =>
      hF45.load h fun i hi h' => by unfold InR at h'; bv_omega
    have l0' := hs5 0 _ (by omega) (by simpa using l0)
    have l8' := hs5 8 _ (by omega) l8
    try simp only [BitVec.add_zero] at l0'
    wps hD4; wp_step; wps hD4; wp_step; wp_step
    rw [l24, l0', l8']; simp only [Option.getD_some]
    have hF45' : Frame μ4 μ5 (InR (x' 10 + 16) 8) := by
      refine frame_store _ _ _ fun a h => ?_
      simp only [inRange, decide_eq_true_eq] at h; unfold InR; (try reg_simp at h); bv_omega
    have hp5 : ∀ (o : Nat) (v : BitVec 32), o + 4 ≤ 16 → μ3.load (x' 10 + BitVec.ofNat 64 o) 4 = some v →
        μ5.load (x' 10 + BitVec.ofNat 64 o) 4 = some v := fun o v ho h =>
      hF45'.load (hM2'.frame.load h fun i hi h' => by
        unfold mallocFoot InR endAddr at h'; rcases hap with h1 | h1 | h1 <;> bv_omega)
        fun i hi h' => by unfold InR at h'; bv_omega
    have l0p := hp5 0 1 (by omega) (by simp only [μ3]; mem_simp hD2, hBR; rfl)
    have l4p := hp5 4 (BitVec.ofNat 32 (x 10).toNat) (by omega) (by
      simp only [μ3]; mem_simp hD2, hBR; simp [hz])
    have l8p := hp5 8 (BitVec.ofNat 32 4) (by omega) (by simp only [μ3]; mem_simp hD2, hBR)
    have l16p : μ5.load (x' 10 + 16#64) 8 = some (x'' 10) := by
      simp only [μ5]; mem_simp hBR4
    simp only [BitVec.add_zero] at l0p
    have hA1 : APost μ μ2 (x 2) 80 c e c1 e1 24 (x' 10) :=
      APost.of_malloc (hsp.mono (by omega)) (by omega) (by bv_omega)
        (hF1.mono fun a h => by unfold InR at *; bv_omega)
        (fun a h => store_none (store_none h)) hW.alloc hM' hq
    have hA2 : APost μ3 μ4 (x 2) 80 c1 e1 c2 e2 (8 * 4) (x'' 10) :=
      APost.of_malloc (hsp.mono (by omega)) (by omega) (by bv_omega) (Frame.refl _ _) (fun a h => h)
        hW3.alloc hM2' hq2'
    have hz' : (x 10).toNat = 0 := by rw [hz]; rfl
    obtain ⟨G', hH5, hle, hty, hArr, hFr, hsh, hfr⟩ := arr_finish (len := (x 10).toNat) (cap := 4) hH
      (hsp.mono (by omega)) hA1
      (hF23.mono fun a h => by
        rcases h with h | h
        · left; unfold InR at *; bv_omega
        · right; exact h) hK23 hA2
      (hF45.mono fun a h => .inr (.inl h)) hK45 hW4.alloc l0p l4p l8p l16p
      (fun i hi => absurd hi (by omega)) (by omega) (by omega) (by omega)
    have hW5 : World μ5 os c2 e2 := hW4.frame hF45 hK45 (fun a ha => hB.safe_after hK23 hM2' ha) rfl
    refine k _ μ5 c2 e2 G' ?_ hW5 hH5 hle (by reg_simp; exact hty) ⟨4, x'' 10, by reg_simp; exact hArr, hfr⟩
      hFr hsh
    intro j hj
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    by_cases a2 : j = 2
    · subst a2; reg_simp; bv_omega
    by_cases a9 : j = 9
    · subst a9; reg_simp
    by_cases a18 : j = 18
    · subst a18; reg_simp
    by_cases a1 : j = 1
    · subst a1; reg_simp
    rw [clobbers_eq hc (by decide)] at *
    simp [updX, a1, a2, a9, a18, hj]
  · rw [if_neg hz]
    wp_step; wps hD2; wp_step; wp_step; wps hBR; wp_step
    mem_let μ3
    have hK23 : KeepPerm μ2 μ3 := by keep_perm
    have hF23 : Frame μ2 μ3 fun a => InR (x 2 - 24) 16 a ∨ InR (x' 10) 24 a := by
      repeat (first | exact Frame.refl _ _ | refine Frame.trans ?_ (frame_store _ _ _ ?_))
      all_goals (intro a h; simp only [inRange, decide_eq_true_eq] at h; unfold InR; first | (left; bv_omega) | (right; bv_omega))
    have hW3 : World μ3 os c1 e1 := hW2.frame hF23 hK23 (fun a ha => by
      rcases ha with ha | ha
      · unfold EngineSafe InR at *; right; right; right; left
        rw [show stackLo = &__libc_stack#64 from rfl]; bv_omega
      · exact hB.engineSafe (by unfold InR at *; bv_omega)) rfl
    apply malloc_spec n _ f μ3 os (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW3.data hW3.text
      (by unfold MallocSp; reg_simp; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) c1 e1 hW3.alloc
    intro x'' μ4 c2 e2 hc2 hM2
    reg_simp at hM2
    have hsz : (x 10 <<< 32#6 >>> 29#6).toNat = 8 * (x 10).toNat := by
      rw [shl32_shr29 _ hlen]; simp; omega
    have hM2' : MallocPost μ3 μ4 (x 2 - 32) c1 e1 c2 e2 (8 * (x 10).toNat) (x'' 10) := by
      rwa [show x 2 + 18446744073709551584#64 = x 2 - 32 by bv_omega, hsz] at hM2
    have hW4 := hW3.malloc hsp2 hM2'
    have hD4 := hW4.data; unfold dataLo dataLen at hD4
    rw [clobbers_eq hc2 (by decide)]; simp only [callerSaved, List.foldl]
    pc_simp
    wp_step
    pc_cases hq2
    · exact oom_exit n _ _ f μ4 os c2 e2 (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW4
        (by unfold SpOk; reg_simp; rw [show stackLo.toNat = &__libc_stack from rfl,
          show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) (.inr (.inr (.inr (.inl rfl))))
    have hq2' : x'' 10 ≠ 0 := by simpa using hq2
    have hB2 := hM2'.block.resolve_left hq2'
    have hBR3 := hBR.keep hK23
    have hx4 : ∀ i < 24 + 16, ¬ mallocFoot (x 2 - 32) c1 e1 (x' 10 - 16 + BitVec.ofNat 64 i) := by
      intro i hi h; unfold mallocFoot InR endAddr at h; rcases hap with h1 | h1 | h1 <;> bv_omega
    have hBR4 : RW μ4 (x' 10 - 16) (24 + 16) :=
      ⟨hBR3.1, hM2'.frame.can hBR3.2.1 hx4, hM2'.frame.can hBR3.2.2 hx4⟩
    have hlen0 : 0 < (x 10).toNat := by
      have : (x 10).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    have hB2r := hB2.range.lt; have hB2lo := hB2.lo; have hB2o := hB2.out; have hB2al := hB2.al
    have hB2ap := hB2.apart
    rw [show stackTop.toNat = &__libc_stack_top from rfl] at hB2o
    wp_step; wp_step; wp_step; wps hBR4; wp_step; wp_step
    mem_let μ5
    have hF45s : Frame μ4 μ5 (InR (x' 10 + 16) 8) := by
      refine frame_store _ _ _ fun a h => ?_
      simp only [inRange, decide_eq_true_eq] at h; unfold InR; (try reg_simp at h); bv_omega
    have hK45s : KeepPerm μ4 μ5 := by keep_perm
    have hdRW : RW μ5 (x'' 10) (8 * (x 10).toNat) :=
      (hB2.rw.sub (by bv_omega) (by bv_omega)).keep hK45s
    refine fill_loop n f μ5 os (x'' 10) 0xFFFA000000000003#64 (x 10).toNat hdRW (by omega)
      (x 10).toNat 0 _ (by omega) hlen0 (by reg_simp; exact hx0) (by reg_simp; simp)
      (by reg_simp; rw [shl32_shr29 _ hlen]) (by reg_simp; decide) ?_
    generalize hμ6 : fill8 μ5 (x'' 10) 0xFFFA000000000003#64 (x 10).toNat = μ6
    have hF56 : Frame μ5 μ6 (InR (x'' 10) (8 * (x 10).toNat)) := hμ6 ▸ fill8_frame _ _ _ (by bv_omega)
    have hK56 : KeepPerm μ5 μ6 := hμ6 ▸ fill8_keep _ _ _ _
    have hel : ∀ i < (x 10).toNat, ∃ v, μ6.load (x'' 10 + BitVec.ofNat 64 (8 * i)) 8 = some v ∧ IsSpecial v :=
      fun i hi => ⟨_, hμ6 ▸ fill8_load μ5 _ _ hdRW _ (Nat.le_refl _) i hi, undef_special⟩
    have hpq : ∀ a, InR (x' 10) 24 a → ¬ InR (x'' 10 - 16) (8 * (x 10).toNat + 16) a := by
      intro a ha hq
      have hm : ∃ cl, μ3 a = some cl := by
        have := hB.zero (a.toNat - (x' 10).toNat) (by unfold InR at ha; omega)
        rw [show x' 10 + BitVec.ofNat 64 (a.toNat - (x' 10).toNat) = a by unfold InR at ha; bv_omega] at this
        obtain ⟨cl, h, -⟩ := hK23 _ _ this; exact ⟨cl, h⟩
      obtain ⟨cl, hcl⟩ := hm
      rcases hB2.fresh' hq with h | h
      · rw [hcl] at h; cases h
      · unfold InR at ha; rcases hap with h1 | h1 | h1
        · subst h1; omega
        · bv_omega
        · bv_omega
    have hK46 : KeepPerm μ4 μ6 := hK45s.trans hK56
    have hF46 : Frame μ4 μ6 fun a => InR (x' 10 + 16) 8 a ∨ InR (x'' 10) (8 * (x 10).toNat) a :=
      (hF45s.mono fun _ h => .inl h).trans (hF56.mono fun _ h => .inr h)
    have hW6 : World μ6 os c2 e2 := hW4.frame hF46 hK46 (fun a ha => by
      rcases ha with ha | ha
      · exact hB.safe_after hK23 hM2' (by unfold InR at *; bv_omega)
      · exact hB2.engineSafe (by unfold InR at *; bv_omega)) rfl
    have hD6 := hW6.data; unfold dataLo dataLen at hD6
    have hF14 : Frame μ1 μ4 fun a => mallocFoot (x 2 - 32) c e a ∨ InR (x 2 - 24) 16 a ∨
        InR (x' 10) 24 a ∨ mallocFoot (x 2 - 32) c1 e1 a :=
      (hM'.frame.mono fun _ h => .inl h).trans ((hF23.mono fun _ h =>
        h.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h)))).trans
        (hM2'.frame.mono fun _ h => .inr (.inr (.inr h))))
    have hs6 : ∀ (o : Nat) (v : BitVec 64), o + 8 ≤ 32 →
        μ4.load (x 2 + 18446744073709551584#64 + BitVec.ofNat 64 o) 8 = some v →
        μ6.load (x 2 + 18446744073709551584#64 + BitVec.ofNat 64 o) 8 = some v := fun o v ho h =>
      hF46.load h fun i hi h' => by rcases h' with h' | h' <;> (unfold InR at h'; bv_omega)
    have l24 := hs6 24 (x 1) (by omega) (hF14.load (by simp only [μ1]; mem_simp hD') fun i hi h => by
        unfold mallocFoot InR endAddr at h; bv_omega)
    have l0 := hs6 0 (x 18) (by omega) (by
      simpa using (hF14.load (by simp only [μ1]; mem_simp hD') fun i hi h => by
        unfold mallocFoot InR endAddr at h; bv_omega : μ4.load (x 2 + 18446744073709551584#64) 8 = some (x 18)))
    have l8 := hs6 8 (x 9) (by omega) (hM2'.frame.load (by simp only [μ3]; mem_simp hD2, hBR) fun i hi h => by
        unfold mallocFoot InR endAddr at h; bv_omega)
    have l16 := hs6 16 (x 8) (by omega) (hM2'.frame.load (by simp only [μ3]; mem_simp hD2, hBR) fun i hi h => by
        unfold mallocFoot InR endAddr at h; bv_omega)
    try simp only [BitVec.add_zero] at l0
    wps hD6; wps hD6; wps hD6; wp_step; wps hD6; wp_step; wp_step
    rw [l24, l0, l8, l16]; simp only [Option.getD_some]
    have hp6 : ∀ (o : Nat) (v : BitVec 32), o + 4 ≤ 16 → μ3.load (x' 10 + BitVec.ofNat 64 o) 4 = some v →
        μ6.load (x' 10 + BitVec.ofNat 64 o) 4 = some v := fun o v ho h =>
      hF46.load (hM2'.frame.load h fun i hi h' => by
        unfold mallocFoot InR endAddr at h'; rcases hap with h1 | h1 | h1 <;> bv_omega)
        fun i hi h' => by
          rcases h' with h' | h'
          · unfold InR at h'; bv_omega
          · exact hpq (x' 10 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) (by unfold InR; bv_omega) (by unfold InR at h' ⊢; bv_omega)
    have l0p := hp6 0 1 (by omega) (by simp only [μ3]; mem_simp hD2, hBR; rfl)
    have l4p := hp6 4 (BitVec.ofNat 32 (x 10).toNat) (by omega) (by
      simp only [μ3]; mem_simp hD2, hBR
      try exact congrArg some (by apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]))
    have l8p := hp6 8 (BitVec.ofNat 32 (x 10).toNat) (by omega) (by
      simp only [μ3]; mem_simp hD2, hBR
      try exact congrArg some (by apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]))
    have l16p : μ6.load (x' 10 + 16#64) 8 = some (x'' 10) :=
      hF56.load (by simp only [μ5]; mem_simp hBR4) fun i hi h =>
        hpq (x' 10 + 16#64 + BitVec.ofNat 64 i) (by unfold InR; bv_omega) (by unfold InR at h ⊢; bv_omega)
    try simp only [BitVec.add_zero] at l0p
    have hA1 : APost μ μ2 (x 2) 80 c e c1 e1 24 (x' 10) :=
      APost.of_malloc (hsp.mono (by omega)) (by omega) (by bv_omega)
        (hF1.mono fun a h => by unfold InR at *; bv_omega)
        (fun a h => store_none (store_none h)) hW.alloc hM' hq
    have hA2 : APost μ3 μ4 (x 2) 80 c1 e1 c2 e2 (8 * (x 10).toNat) (x'' 10) :=
      APost.of_malloc (hsp.mono (by omega)) (by omega) (by bv_omega) (Frame.refl _ _) (fun a h => h)
        hW3.alloc hM2' hq2'
    obtain ⟨G', hH6, hle, hty, hArr, hFr, hsh, hfr⟩ := arr_finish (len := (x 10).toNat) (cap := (x 10).toNat) hH
      (hsp.mono (by omega)) hA1
      (hF23.mono fun a h => by
        rcases h with h | h
        · left; unfold InR at *; bv_omega
        · right; exact h) hK23 hA2
      (hF46.mono fun a h => by
        rcases h with h | h
        · right; left; unfold InR at *; bv_omega
        · right; right; exact h) hK46 hW4.alloc l0p l4p l8p l16p hel (Nat.le_refl _) hlen0 (by omega)
    refine k _ μ6 c2 e2 G' ?_ hW6 hH6 hle (by reg_simp; exact hty) ⟨_, x'' 10, by reg_simp; exact hArr, hfr⟩
      hFr hsh
    intro j hj
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    by_cases a2 : j = 2
    · subst a2; reg_simp; bv_omega
    by_cases a9 : j = 9
    · subst a9; reg_simp
    by_cases a18 : j = 18
    · subst a18; reg_simp
    by_cases a8 : j = 8
    · subst a8; reg_simp
    by_cases a1 : j = 1
    · subst a1; reg_simp
    rw [clobbers_eq hc (by decide)] at *
    simp [updX, a1, a2, a8, a9, a18, hj]

end JuicySteak.Image
