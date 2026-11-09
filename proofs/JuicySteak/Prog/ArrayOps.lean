/-
Array operations: `rt_new_array` (`src/runtime.c`).
-/
import JuicySteak.Prog.Value
import JuicySteak.Prog.Array

namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-- `N` valid values at `a`. -/
def ValsAt (μ : Mem) (G : Ghost) (a : Addr) (N : Nat) : Prop :=
  ∀ i < N, ∃ v, μ.load (a + BitVec.ofNat 64 (8 * i)) 8 = some v ∧ ValOk G v

theorem loadList_length {μ : Mem} : ∀ {n : Nat} {a : Addr} {l : List Byte},
    μ.loadList a n = some l → l.length = n
  | 0, _, l, h => by simp [loadList] at h; subst h; rfl
  | n + 1, a, l, h => by
    simp only [loadList, Option.bind_eq_bind] at h
    cases hc : μ a with
    | none => simp [hc] at h
    | some c =>
      cases hr : μ.loadList (a + 1#64) n with
      | none => simp [hc, hr] at h
      | some r => simp [hc, hr] at h; subst h; simp [loadList_length hr]

/-- After copying the bytes at `s` to `d`, a load from `d + j` reads what a load from
`s + j` read. -/
theorem load_storeList_copy {μ : Mem} {d s : Addr} {bs : List Byte} {N : Nat}
    (hs : μ.loadList s N = some bs) (hd : μ.readable d N) (hN : N < 2 ^ 64) {j m : Nat}
    (hj : j + m ≤ N) {v : BitVec (8 * m)} (hv : μ.load (s + BitVec.ofNat 64 j) m = some v) :
    (μ.storeList d bs).load (d + BitVec.ofNat 64 j) m = some v := by
  refine load_of_bytes v fun i hi => ?_
  obtain ⟨c, hc, hcv⟩ := load_byte_val hv i hi
  obtain ⟨c', hc', hbv⟩ := loadList_get hs (j + i) (by omega)
  rw [ofNat_add_ofNat] at hc
  rw [hc] at hc'; cases hc'
  have hlt : j + i < bs.length := by rw [loadList_length hs]; omega
  obtain ⟨cd, hcd, -⟩ := hd.2 (j + i) (by omega)
  refine ⟨{ cd with val := bs.getD (j + i) 0 }, ?_, ?_⟩
  · rw [ofNat_add_ofNat, storeList_apply_in μ d bs hlt (by rw [loadList_length hs]; omega), hcd]; rfl
  · simp only [List.getD_eq_getElem?_getD, hbv, Option.getD_some]; exact hcv

def rtNewArrayAddr : Addr := &rt_new_array#64

set_option maxHeartbeats 4000000 in
/-- `rt_new_array(elems, n)`: a new array holding a copy of the `n` values at `elems`. -/
theorem rt_new_array_spec (n N : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hH : HeapOk μ c e G)
    (hsp : SpOk 192 (x 2)) (hN : N ≤ 100000000) (hn : x 11 = BitVec.ofNat 64 N)
    (hsr : DataRange (x 10) (8 * N)) (hsr' : μ.readable (x 10) (8 * N))
    (hsrc : ∀ i < 8 * N, ¬ AFoot (x 2) 112 c e (x 10 + BitVec.ofNat 64 i))
    (hv : ValsAt μ G (x 10) N)
    (k : ∀ x' μ' c' e' G', Clobbers x x' callerSaved → World μ' os c' e' → HeapOk μ' c' e' G' →
      G.le G' → IsObjK G' (x' 10) .arr → Frame μ μ' (AFoot (x 2) 112 c e) →
      (∀ i < e'.toNat - c'.toNat, μ (c' + BitVec.ofNat 64 i) = none ∨
        (c.toNat ≤ (c' + BitVec.ofNat 64 i).toNat ∧ (c' + BitVec.ofNat 64 i).toNat < e.toNat)) →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨rtNewArrayAddr, x, f, μ, os⟩ := by
  simp only [BitVec.reduceNot] at k
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  unfold rtNewArrayAddr
  wp_step; wps hD'; wp_step; wp_step; wps hD'; wps hD'; wps hD'; wp_step; wp_step
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (InR (x 2 - 32) 32) := by stack_frame
  have hW1 : World μ1 os c e := hW.stack (d := 32) (hsp.mono (by omega)) hF1 hK1
  have hH1 : HeapOk μ1 c e G := hH.frame hF1 (fun a ha => by
    right; unfold InR at ha; rw [show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
    (fun a h1 h2 => .inr ⟨h1, h2⟩)
  apply array_new_spec n _ f μ1 os c e G (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW1 hH1
    (by unfold SpOk; reg_simp; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) (by reg_simp; rw [hn]; simp; omega)
  intro x' μ2 c' e' G' hc hW2 hH2 hle hty ⟨cap, d, hArr, hfr⟩ hF12 hsh
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  pc_simp
  have hPR : RW μ2 (x' 10) 24 := hH2.rw hArr.own hArr.range
  have hal := hArr.al; have hpr := hArr.range.lt
  wp_step
  wp_step
  all_goals try exact ⟨(RW.access hPR (by bv_omega) (by bv_omega) (by decide) (by bvo)).1, ⟨_, hArr.hd⟩,
    (RW.access hPR (by bv_omega) (by bv_omega) (by decide) (by bvo)).2.1⟩
  rw [hArr.hd]; simp only [Option.getD_some]
  have hxN : (x 11).toNat = N := by rw [hn]; simp; omega
  reg_simp at hArr hF12 hc
  rw [hxN] at hArr
  have hdlo := hArr.dlo; have hdr := hArr.drange.lt; have hle' := hArr.le; have hcl := hArr.cap_lt
  have hdR : DataRange d (8 * N) := by
    have := hArr.drange; unfold DataRange at this ⊢; rcases this with h | h
    · left; bv_omega
    · right; bv_omega
  have hdown : Owns G' (x' 10) d (8 * N) := fun i hi => by
    have := hArr.down (16 + i) (by omega)
    rwa [show d - 16#64 + BitVec.ofNat 64 (16 + i) = d + BitVec.ofNat 64 i by bv_omega] at this
  have hdRW : RW μ2 d (8 * N) := hH2.rw hdown hdR
  have hF02 : Frame μ μ2 (AFoot (x 2) 112 c e) :=
    (hF1.mono fun a h => .inl (by unfold InR at *; bv_omega)).trans (hF12.mono fun a h => by
      unfold AFoot InR at *; rcases h with h | h | h
      · left; bv_omega
      · right; left; exact h
      · right; right; exact h)
  obtain ⟨bs, hbl, hbs⟩ := loadList_of_readable hsr'
  wp_step; wp_step; wp_step
  refine memcpy_spec n _ f μ2 os (by reg_simp; exact hx0) bs
    (by reg_simp; rw [hbl, hn]; apply Eq.symm; simp; omega)
    (by reg_simp; rw [hbl]; exact hF02.loadList hbs hsrc) (by reg_simp; rw [hbl]; exact hsr)
    (by reg_simp; rw [hbl]; exact hF02.can hsr' hsrc) (by reg_simp; rw [hbl]; exact hdRW) ?_ ?_
  · reg_simp; rw [hbl]
    refine disjoint_of_ne hdR hsr fun i hi j hj heq => ?_
    obtain ⟨cl, hcl, -⟩ := hsr'.2 j hj
    have hin : InR d (8 * cap) (x 10 + BitVec.ofNat 64 j) := by
      rw [← heq]; unfold InR; bv_omega
    rcases hfr _ hin with h1 | h1
    · obtain ⟨cl', h1', -⟩ := hK1 _ _ hcl; rw [h1'] at h1; cases h1
    · exact hsrc j hj (.inr (.inr h1))
  intro x'' hc2
  rw [clobbers_eq hc2 (by decide)]; simp only [List.foldl]
  pc_simp
  have hs2 : μ2.loadList (x 10) (8 * N) = some bs := hF02.loadList hbs hsrc
  generalize hμ3 : μ2.storeList d bs = μ3
  have hF23 : Frame μ2 μ3 (InR d (8 * N)) := by
    rw [← hμ3]; exact frame_storeList _ _ fun a h => by rw [hbl] at h; unfold InR; bv_omega
  have hK23 : KeepPerm μ2 μ3 := by rw [← hμ3]; exact keepPerm_storeList _ _ _
  have hownd : ∀ a, InR d (8 * N) a → G'.own a = some (x' 10) := fun a ha => by
    have := hdown (a.toNat - d.toNat) (by unfold InR at ha; omega)
    rwa [show d + BitVec.ofNat 64 (a.toNat - d.toNat) = a by unfold InR at ha; bv_omega] at this
  have hW3 : World μ3 os c' e' := hW2.frame hF23 hK23 (fun a ha => by
    obtain ⟨-, -, hce, hout, -⟩ := hH2.own _ _ (hownd a ha)
    exact .inr (.inr (.inr (.inr ⟨hout, hce⟩)))) rfl
  have hD3 := hW3.data; unfold dataLo dataLen at hD3
  have hF13 : Frame μ1 μ3 (fun a => AFoot (x 2 - 32) 80 c e a ∨ InR d (8 * N) a) :=
    (hF12.mono fun a h => .inl (by rwa [show x 2 - 32 = x 2 + 18446744073709551584#64 by bv_omega])).trans
      (hF23.mono fun a h => .inr h)
  have hout := hW1.alloc.out; have hle1 := hW1.alloc.le
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout
  have stk : ∀ (o : Nat) (v : BitVec 64), o + 8 ≤ 32 → μ1.load (x 2 + 18446744073709551584#64 + BitVec.ofNat 64 o) 8 = some v →
      μ3.load (x 2 + 18446744073709551584#64 + BitVec.ofNat 64 o) 8 = some v := fun o v ho h =>
    hF13.load h fun i hi h' => by
      rcases h' with h' | h'
      · unfold AFoot InR endAddr at h'; bv_omega
      · have := (hH2.own _ _ (hownd _ h')).2.2.2.1
        rw [show stackTop.toNat = &__libc_stack_top from rfl] at this; bv_omega
  have l24 := stk 24 (x 1) (by omega) (by simp only [μ1]; mem_simp hD')
  have l16 := stk 16 (x 8) (by omega) (by simp only [μ1]; mem_simp hD')
  have l8 := stk 8 (x 9) (by omega) (by simp only [μ1]; mem_simp hD')
  have l0 := stk 0 (x 18) (by omega) (by simp only [μ1]; mem_simp hD')
  simp only [BitVec.add_zero] at l24 l16 l8 l0
  reg_simp; simp only [hμ3]
  wp_step; wp_step; wps hD3; wp_step; wps hD3; wps hD3; wps hD3; wp_step; wp_step
  rw [l24, l16, l8, l0]; simp only [Option.getD_some]
  -- the heap: the copied elements are valid
  have hArr3 : ArrAt μ3 G' (x' 10) N cap d := by
    have hsep := hArr.sep
    refine { hArr with ty := ?_, hlen := ?_, hcap := ?_, hd := ?_, dhdr := ?_, elems := ?_ }
    · exact hF23.load hArr.ty fun i hi h => hsep (x' 10 + BitVec.ofNat 64 i) (by unfold InR; bv_omega) (by unfold InR at *; bv_omega)
    · exact hF23.load hArr.hlen fun i hi h => hsep (x' 10 + 4#64 + BitVec.ofNat 64 i) (by unfold InR; bv_omega) (by unfold InR at *; bv_omega)
    · exact hF23.load hArr.hcap fun i hi h => hsep (x' 10 + 8#64 + BitVec.ofNat 64 i) (by unfold InR; bv_omega) (by unfold InR at *; bv_omega)
    · exact hF23.load hArr.hd fun i hi h => hsep (x' 10 + 16#64 + BitVec.ofNat 64 i) (by unfold InR; bv_omega) (by unfold InR at *; bv_omega)
    · exact hF23.load hArr.dhdr fun i hi h => by unfold InR at h; bv_omega
    · intro i hi
      obtain ⟨v, hv1, hok⟩ := hv i hi
      have hv2 : μ2.load (x 10 + BitVec.ofNat 64 (8 * i)) 8 = some v :=
        hF02.load hv1 fun j hj => by rw [ofNat_add_ofNat]; exact hsrc _ (by omega)
      refine ⟨v, ?_, hok.mono hle⟩
      rw [← hμ3]
      exact load_storeList_copy hs2 hdRW.2.1 (by omega) (by omega) hv2
  have hH3 : HeapOk μ3 c' e' G' := hH2.update hF23 hK23 hownd hty ⟨N, cap, d, hArr3⟩
  have hF03 : Frame μ μ3 (AFoot (x 2) 112 c e) :=
    Frame.absorb ((hF02.mono fun a h => .inl h).trans (hF23.mono fun a h => .inr h)) fun a h =>
      (hfr a (by unfold InR at *; omega)).imp (none_of_keep hK1) fun h => .inr (.inr h)
  refine k _ μ3 c' e' G' ?_ hW3 hH3 hle ?_ hF03
    (fun i hi => (hsh i hi).imp_left (none_of_keep hK1))
  · intro j hj
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    by_cases a2 : j = 2
    · subst a2; reg_simp; bv_omega
    by_cases a8 : j = 8
    · subst a8; reg_simp
    by_cases a9 : j = 9
    · subst a9; reg_simp
    by_cases a18 : j = 18
    · subst a18; reg_simp
    by_cases a1 : j = 1
    · subst a1; reg_simp
    simp [updX, a1, a2, a8, a9, a18, hj]
  · reg_simp
    rw [show (18446744073709551615#64 <<< 50#6 : BitVec 64) = objTag by decide]
    exact IsObjK.tag hH3 hty

end JuicySteak.Image
