/-
Engine string constructors: `str_new` and `str_value` (`src/runtime.c`).
-/
import JuicySteak.Prog.Heap

namespace JuicySteak.Image
open JuicySteak.Proc Mem

def strNewAddr : Addr := &str_new#64

/-- "RangeError: Invalid string length" -/
def strLenMsg : List Byte := "RangeError: Invalid string length".toList.map fun ch => BitVec.ofNat 8 ch.toNat

theorem strLenMsg_ok : (∀ i < strLenMsg.length + 1, (strLenMsg ++ [0])[i]? = some (postText.getD (2820 + i) 0)) ∧
    0 ∉ strLenMsg ∧ 37 ∉ strLenMsg ∧ 2820 + strLenMsg.length + 1 ≤ 18560 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- `str_new(s, len)`: a new string object holding the `len` bytes at `s`. -/
theorem str_new_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hH : HeapOk μ c e G)
    (hsp : SpOk 1392 (x 2))
    (bs : List Byte) (hlen : bs.length = (x 11).toNat)
    (hs : μ.loadList (x 10) bs.length = some bs) (hsr : DataRange (x 10) bs.length)
    (hsr' : μ.readable (x 10) bs.length)
    (hsrc : ∀ i < bs.length, ¬ AFoot (x 2) 80 c e (x 10 + BitVec.ofNat 64 i))
    (k : ∀ x' μ' c' e' G', Clobbers x x' callerSaved → World μ' os c' e' → HeapOk μ' c' e' G' →
      G.le G' → G'.ty (x' 10) = some (.str bs) → Frame μ μ' (AFoot (x 2) 80 c e) →
      (∀ i < e'.toNat - c'.toNat, μ (c' + BitVec.ofNat 64 i) = none ∨
        (c.toNat ≤ (c' + BitVec.ofNat 64 i).toNat ∧ (c' + BitVec.ofNat 64 i).toNat < e.toNat)) →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨strNewAddr, x, f, μ, os⟩ := by
  simp only [BitVec.reduceNot] at k
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  unfold strNewAddr
  wp_step; wp_step; wps hD'; wps hD'; wps hD'; wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (InR (x 2 - 32) 32) := by stack_frame
  have hW1 : World μ1 os c e := hW.stack (d := 32) (hsp.mono (by omega)) hF1 hK1
  wp_step; wp_step
  by_cases hbig : 1073741799#64 < x 11
  · rw [if_pos hbig]
    wp_step; wp_step; wp_step
    obtain ⟨hd, h0, hp, hj⟩ := strLenMsg_ok
    refine js_error_lit n _ f μ1 os c e (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW1
      (by unfold SpOk; reg_simp; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) 2820 strLenMsg hj hd h0 hp (by reg_simp; rfl)
  rw [if_neg hbig]
  have hn : (x 11).toNat ≤ maxStrLen := by unfold maxStrLen; bv_omega
  wp_step; wp_step; wp_step; wp_step
  apply malloc_spec n _ f μ1 os (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW1.data hW1.text
    (by unfold MallocSp; reg_simp; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) c e hW1.alloc
  intro x' μ2 c' e' hc hM
  have hsz : (updX (updX (updX (updX (updX (updX (updX x 2 (x 2 + 18446744073709551584#64)) 15 1073741824#64)
    15 1073741799#64) 18 (x 10)) 10 (x 11 + 9#64)) 9 (x 11)) 1 1073775224#64 10).toNat = bs.length + 9 := by
    reg_simp; unfold maxStrLen at hn; bv_omega
  rw [hsz] at hM
  have hsp2 : MallocSp (x 2 - 32) := by
    unfold MallocSp; rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  have hM' : MallocPost μ1 μ2 (x 2 - 32) c e c' e' (bs.length + 9) (x' 10) := by
    reg_simp at hM; rwa [show x 2 + 18446744073709551584#64 = x 2 - 32 by bv_omega] at hM
  have hW2 := hW1.malloc hsp2 hM'
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  pc_simp
  wp_step; wp_step
  by_cases hq : x' 10 = 0
  · rw [if_pos hq]
    exact oom_exit n _ _ f μ2 os c' e' (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW2
      (by unfold SpOk; reg_simp; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) (.inr (.inl rfl))
  rw [if_neg hq]
  have hB := hM'.block.resolve_left hq
  have hBR := hB.rw
  have hBr := hB.range; have hBlo := hB.lo; have hBal := hB.al
  unfold DataRange at hBr
  wps hBR; wp_step; wps hBR; wp_step; wp_step; wp_step; wps hBR
  wp_step
  mem_let μ3
  have hK23 : KeepPerm μ2 μ3 := by keep_perm
  have hF23 : Frame μ2 μ3 (InR (x' 10 - 16) (bs.length + 9 + 16)) := by stack_frame
  have hA : APost μ μ2 (x 2) 80 c e c' e' (bs.length + 9) (x' 10) :=
    APost.of_malloc (hsp.mono (by omega)) (by omega) (by bv_omega)
      (hF1.mono fun a h => by unfold InR at *; bv_omega)
      (fun a h => store_none (store_none (store_none (store_none h)))) hW.alloc hM' hq
  have hF03 : Frame μ μ3 (AFoot (x 2) 80 c e) := hA.frame_block hF23
  have hd3 : RW μ3 (x' 10 + 8#64) bs.length := (hBR.keep hK23).sub (by bv_omega) (by bv_omega)
  refine memcpy_spec n _ f μ3 os (by reg_simp; exact hx0) bs (by reg_simp; exact hlen)
    (by reg_simp; exact hF03.loadList hs hsrc) (by reg_simp; exact hsr)
    (by reg_simp; exact hF03.can hsr' hsrc) (by reg_simp; exact hd3) ?_ ?_
  · reg_simp
    refine disjoint_of_ne hd3.1 hsr fun i hi j hj heq => ?_
    obtain ⟨cl, hcl, -⟩ := hsr'.2 j hj
    have hin : InR (x' 10 - 16) (bs.length + 9 + 16) (x 10 + BitVec.ofNat 64 j) := by
      rw [← heq]; unfold InR; bv_omega
    rcases hA.block.fresh' hin with h1 | h1
    · rw [hcl] at h1; cases h1
    · exact hsrc j hj (.inr (.inr h1))
  intro x'' hc2
  rw [clobbers_eq hc2 (by decide)]; simp only [List.foldl]
  pc_simp
  generalize hμ4 : μ3.storeList _ bs = μ4
  have hF34 : Frame μ3 μ4 (InR (x' 10 - 16) (bs.length + 9 + 16)) := by
    rw [← hμ4]; exact frame_storeList _ _ fun a h => by reg_simp at h; unfold InR; bv_omega
  have hK34 : KeepPerm μ3 μ4 := by rw [← hμ4]; exact keepPerm_storeList _ _ _
  have hF24 := hF23.trans hF34
  have hK24 := hK23.trans hK34
  have hW4 : World μ4 os c' e' := hW2.frame hF24 hK24 (fun a ha => hB.engineSafe ha) rfl
  have hD4 := hW4.data; unfold dataLo dataLen at hD4
  have hF14 : Frame μ1 μ4 (fun a => mallocFoot (x 2 - 32) c e a ∨ InR (x' 10 - 16) (bs.length + 9 + 16) a) :=
    (hM'.frame.mono fun _ h => .inl h).trans (hF24.mono fun _ h => .inr h)
  have hout := hW1.alloc.out; have hle := hW1.alloc.le; have hBo := hB.out
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout hBo
  have stk : ∀ (o : Nat) (v : BitVec 64), o + 8 ≤ 32 → μ1.load (x 2 + 18446744073709551584#64 + BitVec.ofNat 64 o) 8 = some v →
      μ4.load (x 2 + 18446744073709551584#64 + BitVec.ofNat 64 o) 8 = some v := fun o v ho h =>
    hF14.load h fun i hi h' => by unfold mallocFoot InR endAddr at h'; bv_omega
  have l24 := stk 24 (x 1) (by omega) (by simp only [μ1]; mem_simp hD')
  have l16 := stk 16 (x 8) (by omega) (by simp only [μ1]; mem_simp hD')
  have l8 := stk 8 (x 9) (by omega) (by simp only [μ1]; mem_simp hD')
  have l0 := stk 0 (x 18) (by omega) (by simp only [μ1]; mem_simp hD')
  simp only [BitVec.add_zero] at l24 l16 l8 l0
  wps hD4; wp_step; wps hD4; wps hD4; wps hD4; wp_step; wp_step
  rw [l24, l16, l8, l0]; simp only [Option.getD_some]
  reg_simp at hμ4
  -- the heap: claim the block, write it, record the string
  have hp : x' 10 - 16#64 + 16#64 = x' 10 := by bv_omega
  obtain ⟨hH2, hle1, hown⟩ := hH.alloc (hsp.mono (by omega)) hA (x' 10)
  have hty : (G.claim (x' 10 - 16#64) (bs.length + 9 + 16) (x' 10)).ty (x' 10) = none :=
    hH.ty_fresh (hA.block.fresh' (by unfold InR; bv_omega))
  have hH4 := hH2.write hF24 hK24 (fun a ha => .inl (by
    have := hown (a.toNat - (x' 10 - 16#64).toNat) (by unfold InR at ha; bv_omega)
    rwa [show x' 10 - 16#64 + BitVec.ofNat 64 (a.toNat - (x' 10 - 16#64).toNat) = a by
      unfold InR at ha; bv_omega] at this)) hty
  have hF34' : Frame μ3 μ4 (InR (x' 10 + 8#64) bs.length) := by
    rw [← hμ4]; exact frame_storeList _ _ fun a h => by unfold InR; bv_omega
  have hrange : DataRange (x' 10) (bs.length + 9) := by
    unfold DataRange; rcases hBr with h | h
    · left; bv_omega
    · right; bv_omega
  have hStr : StrAt μ4 (G.claim (x' 10 - 16#64) (bs.length + 9 + 16) (x' 10)) (x' 10) bs := by
    refine ⟨hBal, by rw [hlen]; exact hn, hrange,
      fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · have := hown (16 + i) (by omega)
      rwa [show x' 10 - 16#64 + BitVec.ofNat 64 (16 + i) = x' 10 + BitVec.ofNat 64 i by bv_omega] at this
    · exact hF34'.load (by simp only [μ3]; mem_simp hBR; rfl) fun i hi h => by unfold InR at h; bv_omega
    · exact hF34'.load (by simp only [μ3]; mem_simp hBR; exact congrArg some (by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]; omega))
        fun i hi h => by unfold InR at h; bv_omega
    · rw [← hμ4]; exact loadList_storeList hd3.2.1 (by omega)
    · exact hF34'.load (by simp only [μ3]; mem_simp hBR; rfl) fun i hi h => by unfold InR at h; bv_omega
  have hH5 := hH4.mono_ty (k := .str bs) hty hStr
  refine k _ μ4 c' e' _ ?_ hW4 hH5 (hle1.trans (Ghost.le_setTy _ hty)) ?_ (hA.frame_block hF24) hA.shrink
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
  · reg_simp; exact Ghost.setTy_self _ _ _


def strValueAddr : Addr := &str_value#64

set_option maxHeartbeats 4000000 in
/-- `str_value(s, len)`: a new string, as a tagged value. -/
theorem str_value_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hW : World μ os c e) (hH : HeapOk μ c e G)
    (hsp : SpOk 1392 (x 2))
    (bs : List Byte) (hlen : bs.length = (x 11).toNat)
    (hs : μ.loadList (x 10) bs.length = some bs) (hsr : DataRange (x 10) bs.length)
    (hsr' : μ.readable (x 10) bs.length)
    (hsrc : ∀ i < bs.length, ¬ AFoot (x 2) 80 c e (x 10 + BitVec.ofNat 64 i))
    (k : ∀ x' μ' c' e' G', Clobbers x x' callerSaved → World μ' os c' e' → HeapOk μ' c' e' G' →
      G.le G' → IsObjK G' (x' 10) (.str bs) → Frame μ μ' (AFoot (x 2) 80 c e) →
      (∀ i < e'.toNat - c'.toNat, μ (c' + BitVec.ofNat 64 i) = none ∨
        (c.toNat ≤ (c' + BitVec.ofNat 64 i).toNat ∧ (c' + BitVec.ofNat 64 i).toNat < e.toNat)) →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨strValueAddr, x, f, μ, os⟩ := by
  simp only [BitVec.reduceNot] at k
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  unfold strValueAddr
  wp_step; wp_step; wps hD'; wps hD'; wps hD'; wps hD'
  mem_let μ1
  have hK1 : KeepPerm μ μ1 := by keep_perm
  have hF1 : Frame μ μ1 (InR (x 2 - 32) 32) := by stack_frame
  have hW1 : World μ1 os c e := hW.stack (d := 32) (hsp.mono (by omega)) hF1 hK1
  wp_step; wp_step
  by_cases hbig : 1073741799#64 < x 11
  · rw [if_pos hbig]
    wp_step; wp_step; wp_step
    obtain ⟨hd, h0, hp, hj⟩ := strLenMsg_ok
    refine js_error_lit n _ f μ1 os c e (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW1
      (by unfold SpOk; reg_simp; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) 2820 strLenMsg hj hd h0 hp (by reg_simp; rfl)
  rw [if_neg hbig]
  have hn : (x 11).toNat ≤ maxStrLen := by unfold maxStrLen; bv_omega
  wp_step; wp_step; wp_step; wp_step
  apply malloc_spec n _ f μ1 os (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW1.data hW1.text
    (by unfold MallocSp; reg_simp; rw [show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) c e hW1.alloc
  intro x' μ2 c' e' hc hM
  have hsz : (updX (updX (updX (updX (updX (updX (updX x 2 (x 2 + 18446744073709551584#64)) 15 1073741824#64)
    15 1073741799#64) 18 (x 10)) 10 (x 11 + 9#64)) 9 (x 11)) 1 1073775696#64 10).toNat = bs.length + 9 := by
    reg_simp; unfold maxStrLen at hn; bv_omega
  rw [hsz] at hM
  have hsp2 : MallocSp (x 2 - 32) := by
    unfold MallocSp; rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega
  have hM' : MallocPost μ1 μ2 (x 2 - 32) c e c' e' (bs.length + 9) (x' 10) := by
    reg_simp at hM; rwa [show x 2 + 18446744073709551584#64 = x 2 - 32 by bv_omega] at hM
  have hW2 := hW1.malloc hsp2 hM'
  rw [clobbers_eq hc (by decide)]; simp only [callerSaved, List.foldl]
  pc_simp
  wp_step; wp_step
  by_cases hq : x' 10 = 0
  · rw [if_pos hq]
    exact oom_exit n _ _ f μ2 os c' e' (by reg_simp; exact hx0) (by reg_simp; exact hgp) hW2
      (by unfold SpOk; reg_simp; rw [show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) (.inr (.inr (.inl rfl)))
  rw [if_neg hq]
  have hB := hM'.block.resolve_left hq
  have hBR := hB.rw
  have hBr := hB.range; have hBlo := hB.lo; have hBal := hB.al
  unfold DataRange at hBr
  wps hBR; wp_step; wps hBR; wp_step; wp_step; wp_step; wps hBR
  wp_step
  mem_let μ3
  have hK23 : KeepPerm μ2 μ3 := by keep_perm
  have hF23 : Frame μ2 μ3 (InR (x' 10 - 16) (bs.length + 9 + 16)) := by stack_frame
  have hA : APost μ μ2 (x 2) 80 c e c' e' (bs.length + 9) (x' 10) :=
    APost.of_malloc (hsp.mono (by omega)) (by omega) (by bv_omega)
      (hF1.mono fun a h => by unfold InR at *; bv_omega)
      (fun a h => store_none (store_none (store_none (store_none h)))) hW.alloc hM' hq
  have hF03 : Frame μ μ3 (AFoot (x 2) 80 c e) := hA.frame_block hF23
  have hd3 : RW μ3 (x' 10 + 8#64) bs.length := (hBR.keep hK23).sub (by bv_omega) (by bv_omega)
  refine memcpy_spec n _ f μ3 os (by reg_simp; exact hx0) bs (by reg_simp; exact hlen)
    (by reg_simp; exact hF03.loadList hs hsrc) (by reg_simp; exact hsr)
    (by reg_simp; exact hF03.can hsr' hsrc) (by reg_simp; exact hd3) ?_ ?_
  · reg_simp
    refine disjoint_of_ne hd3.1 hsr fun i hi j hj heq => ?_
    obtain ⟨cl, hcl, -⟩ := hsr'.2 j hj
    have hin : InR (x' 10 - 16) (bs.length + 9 + 16) (x 10 + BitVec.ofNat 64 j) := by
      rw [← heq]; unfold InR; bv_omega
    rcases hA.block.fresh' hin with h1 | h1
    · rw [hcl] at h1; cases h1
    · exact hsrc j hj (.inr (.inr h1))
  intro x'' hc2
  rw [clobbers_eq hc2 (by decide)]; simp only [List.foldl]
  pc_simp
  generalize hμ4 : μ3.storeList _ bs = μ4
  have hF34 : Frame μ3 μ4 (InR (x' 10 - 16) (bs.length + 9 + 16)) := by
    rw [← hμ4]; exact frame_storeList _ _ fun a h => by reg_simp at h; unfold InR; bv_omega
  have hK34 : KeepPerm μ3 μ4 := by rw [← hμ4]; exact keepPerm_storeList _ _ _
  have hF24 := hF23.trans hF34
  have hK24 := hK23.trans hK34
  have hW4 : World μ4 os c' e' := hW2.frame hF24 hK24 (fun a ha => hB.engineSafe ha) rfl
  have hD4 := hW4.data; unfold dataLo dataLen at hD4
  have hF14 : Frame μ1 μ4 (fun a => mallocFoot (x 2 - 32) c e a ∨ InR (x' 10 - 16) (bs.length + 9 + 16) a) :=
    (hM'.frame.mono fun _ h => .inl h).trans (hF24.mono fun _ h => .inr h)
  have hout := hW1.alloc.out; have hle := hW1.alloc.le; have hBo := hB.out
  rw [show stackTop.toNat = &__libc_stack_top from rfl] at hout hBo
  have stk : ∀ (o : Nat) (v : BitVec 64), o + 8 ≤ 32 → μ1.load (x 2 + 18446744073709551584#64 + BitVec.ofNat 64 o) 8 = some v →
      μ4.load (x 2 + 18446744073709551584#64 + BitVec.ofNat 64 o) 8 = some v := fun o v ho h =>
    hF14.load h fun i hi h' => by unfold mallocFoot InR endAddr at h'; bv_omega
  have l24 := stk 24 (x 1) (by omega) (by simp only [μ1]; mem_simp hD')
  have l16 := stk 16 (x 8) (by omega) (by simp only [μ1]; mem_simp hD')
  have l8 := stk 8 (x 9) (by omega) (by simp only [μ1]; mem_simp hD')
  have l0 := stk 0 (x 18) (by omega) (by simp only [μ1]; mem_simp hD')
  simp only [BitVec.add_zero] at l24 l16 l8 l0
  wp_step; wp_step; wps hD4; wp_step; wps hD4; wps hD4; wps hD4; wp_step; wp_step
  rw [l24, l16, l8, l0]; simp only [Option.getD_some]
  reg_simp at hμ4
  -- the heap: claim the block, write it, record the string
  have hp : x' 10 - 16#64 + 16#64 = x' 10 := by bv_omega
  obtain ⟨hH2, hle1, hown⟩ := hH.alloc (hsp.mono (by omega)) hA (x' 10)
  have hty : (G.claim (x' 10 - 16#64) (bs.length + 9 + 16) (x' 10)).ty (x' 10) = none :=
    hH.ty_fresh (hA.block.fresh' (by unfold InR; bv_omega))
  have hH4 := hH2.write hF24 hK24 (fun a ha => .inl (by
    have := hown (a.toNat - (x' 10 - 16#64).toNat) (by unfold InR at ha; bv_omega)
    rwa [show x' 10 - 16#64 + BitVec.ofNat 64 (a.toNat - (x' 10 - 16#64).toNat) = a by
      unfold InR at ha; bv_omega] at this)) hty
  have hF34' : Frame μ3 μ4 (InR (x' 10 + 8#64) bs.length) := by
    rw [← hμ4]; exact frame_storeList _ _ fun a h => by unfold InR; bv_omega
  have hrange : DataRange (x' 10) (bs.length + 9) := by
    unfold DataRange; rcases hBr with h | h
    · left; bv_omega
    · right; bv_omega
  have hStr : StrAt μ4 (G.claim (x' 10 - 16#64) (bs.length + 9 + 16) (x' 10)) (x' 10) bs := by
    refine ⟨hBal, by rw [hlen]; exact hn, hrange,
      fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · have := hown (16 + i) (by omega)
      rwa [show x' 10 - 16#64 + BitVec.ofNat 64 (16 + i) = x' 10 + BitVec.ofNat 64 i by bv_omega] at this
    · exact hF34'.load (by simp only [μ3]; mem_simp hBR; rfl) fun i hi h => by unfold InR at h; bv_omega
    · exact hF34'.load (by simp only [μ3]; mem_simp hBR; exact congrArg some (by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]; omega))
        fun i hi h => by unfold InR at h; bv_omega
    · rw [← hμ4]; exact loadList_storeList hd3.2.1 (by omega)
    · exact hF34'.load (by simp only [μ3]; mem_simp hBR; rfl) fun i hi h => by unfold InR at h; bv_omega
  have hH5 := hH4.mono_ty (k := .str bs) hty hStr
  refine k _ μ4 c' e' _ ?_ hW4 hH5 (hle1.trans (Ghost.le_setTy _ hty)) ?_ (hA.frame_block hF24) hA.shrink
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
    exact IsObjK.tag hH5 (Ghost.setTy_self _ _ _)

end JuicySteak.Image
