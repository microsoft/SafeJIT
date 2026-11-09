/-
`to_string` (`src/runtime.c`): the dispatcher and the array join.
-/
import JuicySteak.Prog.ToStrNum

namespace JuicySteak.Image
open JuicySteak.Proc Mem

theorem TsK.anti {n : Nat} {x f : Nat → BitVec 64} {μ : Mem} {os : OS} {c e : Addr} {G G1 : Ghost}
    {D : Nat} (k : TsK n x f μ os c e G D) (h : G.le G1) : TsK n x f μ os c e G1 D :=
  fun x' f' μ' os' c' e' G' cs hc hf hW hH hle => k x' f' μ' os' c' e' G' cs hc hf hW hH (h.trans hle)

set_option maxHeartbeats 4000000 in
theorem ts_entry (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (c e : Addr) (G : Ghost) (D : Nat)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : SpOk D (x 2)) (hD : 1584 ≤ D)
    (hW : World μ os c e) (hH : HeapOk μ c e G) (hv : ValOk G (x 10))
    (harr : ∀ y g ν os1, TsSt x f μ os c e G D y g ν os1 → y 8 = x 10 &&& ptrMask →
      G.ty (y 8) = some .arr → y 0 = 0 → y 3 = gpAddr → Wp n ⟨&to_string+0x88#64, y, g, ν, os1⟩)
    (k : TsK n x f μ os c e G D) :
    Wp n ⟨toStringAddr, x, f, μ, os⟩ := by
  have hsp' := hsp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := hW.data
  unfold dataLo dataLen at hD'
  unfold toStringAddr
  wp_step; wp_step; wps hD'; wps hD'; wps hD'; wps hD'
  mem_let ν1
  have hK1 : KeepPerm μ ν1 := by keep_perm
  have hF1 : Frame μ ν1 (InR (x 2 - 256#64) 256) := by stack_frame
  have e256 : x 2 - 256#64 = x 2 + 18446744073709551360#64 := by bv_omega
  have I : TsSt x f μ os c e G D (updX (updX x 2 (x 2 + 18446744073709551360#64)) 15 65536#64) f ν1 os := {
    hy := fun j hj => by
      have h2 : j ≠ 2 := fun h => hj (by subst h; decide)
      have h15 : j ≠ 15 := fun h => hj (by subst h; decide)
      simp [updX, h2, h15]
    y2 := by reg_simp; exact e256.symm
    hg := fun _ _ => rfl
    ra := by rw [e256]; simp only [ν1]; mem_simp hD'
    s0 := by rw [e256]; simp only [ν1]; mem_simp hD'
    s1 := by rw [e256]; simp only [ν1]; mem_simp hD'
    s2 := by rw [e256]; simp only [ν1]; mem_simp hD'
    W := hW.stack (d := 256) (hsp.mono (by omega)) hF1 hK1
    H := hH.frame hF1 (fun a ha => by
      right; unfold InR at ha; rw [show stackTop.toNat = &__libc_stack_top from rfl]; bv_omega)
      (fun a h1 h2 => .inr ⟨h1, h2⟩)
    F := hF1.mono fun a h => .inl (.inl (by unfold InR at *; bv_omega))
    fs := rfl
    fds := rfl }
  wp_step; wp_step; wp_step
  pc_cases h1
  · exact ts_int n x f μ os c e G D hx0 hgp hsp hD _ f ν1 os (by tsst I) k
  wp_step; wp_step; wp_step
  pc_cases h2
  · wp_step; wp_step; wp_step; wp_step
    pc_cases h3
    · wp_step; wp_step
      pc_cases h4
      · exact ts_nan n x f μ os c e G D hx0 hgp hsp (by omega) _ f ν1 os (by tsst I) k
      wp_step
      pc_cases h5
      · exact ts_ninf n x f μ os c e G D hx0 hgp hsp (by omega) _ f ν1 os (by tsst I) k
      · exact ts_inf n x f μ os c e G D hx0 hgp hsp (by omega) _ f ν1 os (by tsst I) k
    wp_step; wp_step
    pc_cases h4
    · exact ts_zero n x f μ os c e G D hx0 hgp hsp (by omega) _ f ν1 os (by tsst I) k
    refine tn_5c4 n x f μ os c e G D hx0 hgp hsp hD _ f ν1 os (by tsst I) ?_ k
    reg_simp at h3 ⊢; bv_decide
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  pc_cases h3
  · exact ts_true n x f μ os c e G D hx0 hgp hsp (by omega) _ f ν1 os (by tsst I) k
  wp_step
  pc_cases h4
  · exact ts_false n x f μ os c e G D hx0 hgp hsp (by omega) _ f ν1 os (by tsst I) k
  wp_step; wp_step; wp_step; wp_step
  pc_cases h5
  · exact ts_null n x f μ os c e G D hx0 hgp hsp (by omega) _ f ν1 os (by tsst I) k
  wp_step; wp_step; wp_step; wp_step
  pc_cases h6
  · exact ts_undef n x f μ os c e G D hx0 hgp hsp (by omega) _ f ν1 os (by tsst I) k
  try reg_simp at h1 h2 h3 h4 h5 h6
  obtain ⟨kk, ho1, ho2⟩ : ∃ kk, IsObjK G (x 10) kk := by
    rcases hv with hv | hv | hv
    · exfalso; unfold IsNum at hv; rcases hv with hv | hv <;> bv_decide
    · exfalso; rcases hv.cases with hv | hv | hv | hv <;> bv_decide
    · exact hv
  obtain ⟨hR, hl, hal⟩ := I.H.hdr ho2
  have u5 := (objTag_hi ho1).2.2.2.2
  have hR4 := hR.mono_n (m := 4) (by omega)
  wp_step; wp_step; wp_step
  all_goals (try rw [u5])
  rotate_left
  · exact ⟨(RW.access hR4 (by omega) (by omega) (by decide) (al16_4 hal)).1, ⟨_, hl⟩, hR4.2.1⟩
  rw [hl]
  cases kk with
  | str cs =>
    simp only [Kind.tag, Option.getD_some]
    wp_step; wp_step; (first | rw [if_pos (by decide)] | rw [if_neg (by decide)] | simp only [if_true, if_false, ite_true, ite_false]); wp_step; (first | rw [if_pos (by decide)] | rw [if_neg (by decide)] | simp only [if_true, if_false, ite_true, ite_false]); wp_step; (first | rw [if_pos (by decide)] | rw [if_neg (by decide)] | simp only [if_true, if_false, ite_true, ite_false])
    exact ts_str n x f μ os c e G D hsp (by omega) _ f ν1 os (by tsst I) cs (by reg_simp; exact ho2) k
  | arr =>
    simp only [Kind.tag, Option.getD_some]
    wp_step; wp_step; (first | rw [if_pos (by decide)] | rw [if_neg (by decide)] | simp only [if_true, if_false, ite_true, ite_false]); wp_step; (first | rw [if_pos (by decide)] | rw [if_neg (by decide)] | simp only [if_true, if_false, ite_true, ite_false]); wp_step; (first | rw [if_pos (by decide)] | rw [if_neg (by decide)] | simp only [if_true, if_false, ite_true, ite_false])
    exact harr _ f ν1 os (by tsst I) (by reg_simp) (by reg_simp; exact ho2) (by reg_simp; exact hx0) (by reg_simp; exact hgp)
  | fn =>
    simp only [Kind.tag, Option.getD_some]
    wp_step; wp_step; (first | rw [if_pos (by decide)] | rw [if_neg (by decide)] | simp only [if_true, if_false, ite_true, ite_false])
    exact ts_fn n x f μ os c e G D hx0 hgp hsp hD _ f ν1 os (by tsst I) (by reg_simp; exact ho2) k
  | nat =>
    simp only [Kind.tag, Option.getD_some]
    wp_step; wp_step; (first | rw [if_pos (by decide)] | rw [if_neg (by decide)] | simp only [if_true, if_false, ite_true, ite_false]); wp_step; (first | rw [if_pos (by decide)] | rw [if_neg (by decide)] | simp only [if_true, if_false, ite_true, ite_false]); wp_step; wp_step; wp_step; (first | rw [if_pos (by decide)] | rw [if_neg (by decide)] | simp only [if_true, if_false, ite_true, ite_false])
    exact ts_nat n x f μ os c e G D hx0 hgp hsp hD _ f ν1 os (by tsst I) (by reg_simp; exact ho2) k

end JuicySteak.Image
