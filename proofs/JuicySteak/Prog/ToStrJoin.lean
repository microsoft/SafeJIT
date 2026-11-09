/-
`to_string` of an array: the cycle check through `joining`, and the full specification.
-/
import JuicySteak.Prog.ToStrArr
import JuicySteak.Prog.ToStrTop

namespace JuicySteak.Image
open JuicySteak.Proc Mem

variable {x f : Nat → BitVec 64} {μ : Mem} {os : OS} {c e : Addr} {G : Ghost} {D : Nat}
  {sv : List (Nat × Nat)} {y g : Nat → BitVec 64} {ν : Mem} {os1 : OS} {c1 e1 : Addr} {G1 : Ghost}

set_option maxHeartbeats 4000000 in
/-- `&to_string+0xbc`: the array is already being joined (a cycle): return `""`. -/
theorem aj_584 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1392 ≤ D)
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr) (G1 : Ghost)
    (I : AjSt x f μ os c e G D sv980 y g ν os1 c1 e1 G1) (v : BitVec 32)
    (hJ0 : μ.load njA 4 = some v) (hJ : ν.load njA 4 = some v) (k : TsK n x f μ os c e G D) :
    Wp n ⟨&to_string+0xbc#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := I.W.data
  unfold dataLo dataLen at hD'
  have hy2 := I.y2
  have hra := I.load (j := 1) (o := 248) (by decide)
  have hs0 := I.load (j := 8) (o := 240) (by decide)
  have hs1 := I.load (j := 9) (o := 232) (by decide)
  have hs2 := I.load (j := 18) (o := 224) (by decide)
  have hs10 := I.load (j := 26) (o := 160) (by decide)
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  rw [hra, hs0, hs1, hs2, hs10]; simp only [Option.getD_some]
  wp_step; wp_step; wp_step; wp_step; wp_step
  apply str_new_spec n _ g ν os1 c1 e1 G1 (by reg_simp; rw [I.reg]; exact hx0)
    (by reg_simp; rw [I.reg]; exact hgp) I.W I.H
    (by unfold SpOk; reg_simp; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
      show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega) [] (by reg_simp; rw [I.reg, hx0]; rfl) rfl
    (by reg_simp; unfold DataRange; decide) ⟨by reg_simp; decide, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  intro x' μ' c' e' G' hc hW' hH' hle' hty' hF' hsh'
  reg_simp at hF'
  rw [hy2] at hF'
  have K := k x' g μ' os1 c' e' G' [] ?_ I.hg hW' hH' (I.le.trans hle') hty' ?_ ?_ I.fs I.fds
  · simp only [BitVec.reduceNot] at K ⊢; reg_simp; exact K
  · intro j hj
    rw [hc j hj]
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    by_cases a2 : j = 2
    · subst a2; reg_simp; rw [hy2]; bv_omega
    by_cases a8 : j = 8
    · subst a8; reg_simp
    by_cases a9 : j = 9
    · subst a9; reg_simp
    by_cases a18 : j = 18
    · subst a18; reg_simp
    by_cases a26 : j = 26
    · subst a26; reg_simp
    by_cases a1 : j = 1
    · subst a1; reg_simp
    simp [updX, a1, a2, a8, a9, a18, a26, hj]
    exact I.hy j (by simp [callerSaved, sv980, svBase]; omega)
  · intro a cl hcl hT
    refine hF' a cl (I.frame_tfoot hJ0 hJ a cl hcl hT) fun hA => hT ?_
    rcases hA with h | h | h
    · left; left; unfold InR at *; bv_omega
    · left; right; left; exact h
    · rcases I.back hsp (.inr h) with h' | h'
      · rw [hcl] at h'; cases h'
      · left; right; right; exact h'
  · intro i hi
    exact I.back hsp (hsh' i hi)

/-- `&to_string+0x6cc`: `njoining` is at its limit: throw a stack-overflow `RangeError`. -/
theorem aj_b94 (n : Nat) (y g : Nat → BitVec 64) (ν : Mem) (os : OS) (c e : Addr)
    (hx0 : y 0 = 0) (hgp : y 3 = gpAddr) (hW : World ν os c e) (hsp : SpOk 1360 (y 2))
    (hup : (y 2).toNat + 256 ≤ &__libc_stack_top) :
    Wp n ⟨&to_string+0x6cc#64, y, g, ν, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  wp_step; wp_step
  wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
  mem_let ν1
  have hK1 : KeepPerm ν ν1 := by keep_perm
  have hF1 : Frame ν ν1 (InR (y 2) 256) := by stack_frame
  wp_step
  obtain ⟨hd, h0, hp, hj⟩ := stackMsg_ok
  exact js_error_lit n _ g ν1 os c e (by reg_simp; exact hx0) (by reg_simp; exact hgp)
    (hW.frame hF1 hK1 (fun a ha => by
      unfold EngineSafe; right; right; right; left; unfold InR at *
      rw [show stackLo = &__libc_stack#64 from rfl]; bv_omega) rfl) (by reg_simp; exact hsp)
    1780 stackMsg hj hd h0 hp (by reg_simp; rfl)

set_option maxHeartbeats 4000000 in
/-- `&to_string+0x6c4`: the array is not in `joining`: fail at depth 1000, else start the join. -/
theorem aj_b8c (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2))
    (nj : Nat) (hnj : nj ≤ 1000) (hD : 1616 + 256 * (1000 - nj) ≤ D)
    (k : TsK n x f μ os c e G D) (REC : nj < 1000 → TsSpec n (nj + 1))
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr) (G1 : Ghost)
    (I : AjSt x f μ os c e G D sv980 y g ν os1 c1 e1 G1)
    (hJ0 : μ.load njA 4 = some (BitVec.ofNat 32 nj)) (hJ : ν.load njA 4 = some (BitVec.ofNat 32 nj))
    (hty : G.ty (y 8) = some .arr)
    (h18 : y 18 = BitVec.ofNat 64 nj) (h12 : y 12 = &joining#64) (h11 : y 11 = BitVec.ofNat 64 (8 * nj)) :
    Wp n ⟨&to_string+0x6c4#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hy2 := I.y2
  have hy0 : y 0 = 0 := by rw [I.reg]; exact hx0
  wp_step; wp_step
  pc_cases h3
  · have hlt : nj < 1000 := by
      revert h3; (try reg_simp); rw [h18]; intro h3
      bv_omega
    exact aj_980 n x f μ os c e G D hx0 hgp hsp nj hlt hD k (REC hlt) _ g ν os1 c1 e1 G1
      (I.upd (j := 15) (by decide)) hJ0 hJ
      (by reg_simp; exact hty) (by reg_simp; exact h18) (by reg_simp; exact h12) (by reg_simp; exact h11)
  · exact aj_b94 n _ g ν os1 c1 e1 (by reg_simp; rw [I.reg]; exact hx0) (by reg_simp; rw [I.reg]; exact hgp) I.W
      (by unfold SpOk; reg_simp; rw [hy2, show stackLo.toNat = &__libc_stack from rfl,
        show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
      (by reg_simp; rw [hy2]; bv_omega)

set_option maxHeartbeats 4000000 in
/-- `&to_string+0xb4`: the scan of `joining[j..nj)` for the array `s0`. -/
theorem aj_scan (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2))
    (nj : Nat) (hnj : nj ≤ 1000) (hD : 1616 + 256 * (1000 - nj) ≤ D)
    (k : TsK n x f μ os c e G D) (REC : nj < 1000 → TsSpec n (nj + 1))
    (g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (c1 e1 : Addr) (G1 : Ghost)
    (hJ0 : μ.load njA 4 = some (BitVec.ofNat 32 nj)) (hJ : ν.load njA 4 = some (BitVec.ofNat 32 nj)) :
    ∀ t j (y : Nat → BitVec 64), j + t + 1 = nj → AjSt x f μ os c e G D sv980 y g ν os1 c1 e1 G1 →
      G.ty (y 8) = some .arr → y 18 = BitVec.ofNat 64 nj → y 12 = &joining#64 →
      y 11 = BitVec.ofNat 64 (8 * nj) → y 13 = &joining#64 + BitVec.ofNat 64 (8 * nj) →
      y 15 = &joining#64 + BitVec.ofNat 64 (8 * j) → Wp n ⟨&to_string+0xb4#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  intro t
  induction t with
  | zero =>
    intro j y hj I hty h18 h12 h11 h13 h15
    have hD' := I.W.data
    unfold dataLo dataLen at hD'
    wps hD'
    wp_step
    pc_cases h1
    · wp_step; wp_step
      pc_cases h2
      · exact aj_b8c n x f μ os c e G D hx0 hgp hsp nj hnj hD k REC _ g ν os1 c1 e1 G1
          ((I.upd (j := 14) (by decide)).upd (j := 15) (by decide)) hJ0 hJ
          (by reg_simp; exact hty) (by reg_simp; exact h18) (by reg_simp; exact h12) (by reg_simp; exact h11)
      · exfalso; revert h2; (try reg_simp); rw [h15, h13]; intro h2; apply h2; bv_omega
    · exact aj_584 n x f μ os c e G D hx0 hgp hsp (by omega) _ g ν os1 c1 e1 G1
        (I.upd (j := 14) (by decide)) _ hJ0 hJ k
  | succ t ih =>
    intro j y hj I hty h18 h12 h11 h13 h15
    have hD' := I.W.data
    unfold dataLo dataLen at hD'
    wps hD'
    wp_step
    pc_cases h1
    · wp_step; wp_step
      pc_cases h2
      · exfalso; revert h2; (try reg_simp); rw [h15, h13]; intro h2; bv_omega
      · exact ih (j + 1) _ (by omega) ((I.upd (j := 14) (by decide)).upd (j := 15) (by decide))
          (by reg_simp; exact hty) (by reg_simp; exact h18) (by reg_simp; exact h12) (by reg_simp; exact h11)
          (by reg_simp; exact h13) (by reg_simp; rw [h15]; bv_omega)
    · exact aj_584 n x f μ os c e G D hx0 hgp hsp (by omega) _ g ν os1 c1 e1 G1
        (I.upd (j := 14) (by decide)) _ hJ0 hJ k

theorem slt_zero_ofNat {nj : Nat} (h : nj ≤ 1000) : (0#64).slt (BitVec.ofNat 64 nj) = decide (0 < nj) := by
  simp [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat]
  omega

theorem shl3_ofNat (nj : Nat) : BitVec.ofNat 64 nj <<< 3#6 = BitVec.ofNat 64 (8 * nj) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem sext_ofNat_small {nj : Nat} (h : nj ≤ 1000) :
    BitVec.signExtend 64 (BitVec.ofNat 32 nj) = BitVec.ofNat 64 nj := by
  have hm : (BitVec.ofNat 32 nj).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxHeartbeats 4000000 in
/-- `&to_string+0x88`: `to_string` of an array: check `joining` for a cycle, then join. -/
theorem aj_550 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2))
    (nj : Nat) (hnj : nj ≤ 1000) (hD : 1616 + 256 * (1000 - nj) ≤ D)
    (k : TsK n x f μ os c e G D) (REC : nj < 1000 → TsSpec n (nj + 1))
    (hW : World μ os c e) (hH : HeapOk μ c e G) (hJ0 : μ.load njA 4 = some (BitVec.ofNat 32 nj))
    (y g : Nat → BitVec 64) (ν : Mem) (os1 : OS) (It : TsSt x f μ os c e G D y g ν os1)
    (hty : G.ty (y 8) = some .arr) :
    Wp n ⟨&to_string+0x88#64, y, g, ν, os1⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hce := hW.alloc.out; rw [show stackTop.toNat = &__libc_stack_top from rfl] at hce
  have hJ : ν.load njA 4 = some (BitVec.ofNat 32 nj) := It.F.load hJ0 fun i hi h => by
    rcases h with (h | h | h) | h | h <;> (try unfold InR at *) <;> (try unfold endAddr at *) <;>
      (try unfold njA at *) <;> bv_omega
  have I0 := AjSt.of_ts It hW hH hsp
  have hD' := I0.W.data
  unfold dataLo dataLen at hD'
  have hy3 : y 3 = gpAddr := by rw [I0.reg]; exact hgp
  have hy0 : y 0 = 0 := by rw [I0.reg]; exact hx0
  have hy2 := I0.y2
  have I1 : AjSt x f μ os c e G D sv980 y g (ν.store (y 2 + BitVec.ofNat 64 160) 8 (y 26)) os1 c e G :=
    I0.save hsp (by omega) 26 160
  have hJ1 : (ν.store (y 2 + BitVec.ofNat 64 160) 8 (y 26)).load njA 4 = some (BitVec.ofNat 32 nj) := by
    rw [load_store_disjoint _ (by first | bv_omega | (unfold njA; bv_omega)) (by first | bv_omega | (unfold njA; bv_omega))
      (by first | bv_omega | (unfold njA; bv_omega))]
    exact hJ
  wps hD'
  wps hD'
  rw [hy3, show gpAddr + 18446744073709549732#64 = njA from rfl, hJ1]
  simp only [Option.getD_some, sext_ofNat_small hnj]
  wp_step
  pc_cases h1
  · have h0 : nj = 0 := by
      revert h1; simp [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat]; omega
    subst h0
    wp_step; wp_step; wp_step
    exact aj_980 n x f μ os c e G D hx0 hgp hsp 0 (by omega) hD k (REC (by omega)) _ g _ os1 c e G
      ((((I1.upd (j := 18) (by decide)).upd (j := 12) (by decide)).upd (j := 12) (by decide)).upd (j := 11)
        (by decide)) hJ0 hJ1
      (by reg_simp; exact hty) (by reg_simp; try rfl) (by reg_simp; try rfl) (by reg_simp; try rfl)
  · have h0 : 0 < nj := by
      revert h1; simp [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat]; omega
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    exact aj_scan n x f μ os c e G D hx0 hgp hsp nj hnj hD k REC g _ os1 c e G hJ0 hJ1 (nj - 1) 0 _ (by omega)
      ((((((I1.upd (j := 18) (by decide)).upd (j := 15) (by decide)).upd (j := 12) (by decide)).upd (j := 11)
        (by decide)).upd (j := 15) (by decide)).upd (j := 13) (by decide))
      (by reg_simp; exact hty) (by reg_simp; try rfl) (by reg_simp; try rfl) (by reg_simp; exact shl3_ofNat nj)
      (by reg_simp; rw [shl3_ofNat]) (by reg_simp; try bv_omega)

theorem ts_join (n nj : Nat) (hnj : nj ≤ 1000) (REC : nj < 1000 → TsSpec n (nj + 1)) : TsSpec n nj := by
  intro x f μ os c e G D hx0 hgp hsp hD hW hH hv hJ0 _ k
  exact ts_entry n x f μ os c e G D hx0 hgp hsp (by omega) hW hH hv
    (fun y g ν os1 It _ hty _ _ => aj_550 n x f μ os c e G D hx0 hgp hsp nj hnj hD k REC hW hH hJ0 y g ν os1 It hty) k

theorem ts_join_from (n : Nat) : ∀ m nj, nj + m = 1000 → TsSpec n nj := by
  intro m
  induction m with
  | zero => intro nj h; exact ts_join n nj (by omega) fun h' => absurd h' (by omega)
  | succ m ih => intro nj h; exact ts_join n nj (by omega) fun _ => ih (nj + 1) (by omega)

/-- **`to_string`**, for any value and any join depth `njoining = nj ≤ 1000`, returns a string
object (or exits through `js_error`/out-of-memory), writing only its stack, the allocator, and
its globals. -/
theorem to_string_spec (n nj : Nat) : TsSpec n nj := by
  by_cases h : nj ≤ 1000
  · exact ts_join_from n (1000 - nj) nj (by omega)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnj _; exact absurd hnj h

end JuicySteak.Image
