import JuicySteak.Prog.FmtDisp
namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-! # `__fmt`: the directive step

`bdf4` branches to `be68` on `%`; the parser (`pA_be68`) reaches `bf24`, whence the dispatch
(`pD_bf24`) runs the conversion and returns to the loop head. -/

theorem pDirStep (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc fs : List Byte)
    (m : Nat) (C : PCtx x s μ fs) : PDirStep n x f μ os s acc fs m := by
  intro f₁ hf i y ν os' out L hi h37 h15 hN
  have hy21 := L.y21
  wp_step
  split
  rotate_left
  · rename_i h; exact absurd trivial h
  refine pA_be68 n f₁ C L hi h37 fun y' ν' q' P => pD_bf24 n f₁ C P ?_
  intro f' hf' j y'' ν'' os'' out'' hj L'
  exact hN j y'' ν'' os'' out'' f' (hf.trans hf') hj L'

/-- `bdf4` with nothing consumed: the first chunk, then the loop. -/
theorem p_bdf4 (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc fs : List Byte)
    (m : Nat) (C : PCtx x s μ fs) (k : FmtKE n x f μ os s acc m (EOb μ fs (x 12))) (y : Nat → BitVec 64) (ν : Mem)
    (L : PLoop x s μ os fs acc m y ν os 0 []) (h15 : y 15 = (fs.getD 0 0).setWidth 64)
    (hnz : fs.getD 0 0 ≠ 0) : Wp n ⟨&__fmt+0x5c#64, y, f, ν, os⟩ := by
  have hi : 0 < fs.length := by
    rcases Nat.eq_zero_or_pos fs.length with h | h
    · exact absurd (getD_end (by omega)) hnz
    · exact h
  have hN : ∀ j (y' : Nat → BitVec 64) ν' os'' out' f₂, FAg f f₂ → 0 < j →
      PLoop x s μ os fs acc m y' ν' os'' j out' → Wp n ⟨&__fmt+0x94#64, y', f₂, ν', os''⟩ :=
    fun j y' ν' os'' out' f₂ hf2 _ L' =>
      p_loop n x f μ os s acc fs m k C (pDirStep n x f μ os s acc fs m C) _ j y' ν' os'' out' f₂ hf2 rfl L'
  by_cases h37 : fs.getD 0 0 = 37
  · exact pDirStep n x f μ os s acc fs m C f (fun _ _ => rfl) 0 y ν os [] L hi h37 (by rw [h15, h37]; rfl) hN
  · exact p_lit n x f μ os s acc fs m C 0 y ν os [] L hi h15 h37
      fun j y' ν' os'' out' => hN j y' ν' os'' out' f (fun _ _ => rfl)

set_option maxHeartbeats 16000000 in
/-- `__fmt(o, fmt, ap)`: the formatter; a lowercase `%e` of a finite double emits an `e`. -/
theorem fmt_spec' (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc fs : List Byte)
    (m : Nat) (C : PCtx x s μ fs) (htext : textSegment.loaded μ) (hso : SinkOk μ os s acc)
    (hV : FmtV s μ (x 2) fs (x 12) m) (hroom : s.Room acc m) (k : FmtKE n x f μ os s acc m (EOb μ fs (x 12))) :
    Wp n ⟨&__fmt#64, x, f, μ, os⟩ := by
  have hsp' := C.sp; unfold SpOk at hsp'
  rw [show stackLo.toNat = &__libc_stack from rfl, show stackTop.toNat = &__libc_stack_top from rfl] at hsp'
  have hD' := C.D; unfold dataLo dataLen at hD'
  have hx0 := C.x0
  obtain ⟨hb, hA, hR⟩ := C.byte hso.1 (Frame.refl _ _) (KeepPerm.refl _) (j := 0) (Nat.zero_le _)
  rw [getD_append_zero] at hb
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hb hA hR
  wp_step
  all_goals try exact ⟨hA, ⟨_, hb⟩, hR⟩
  rw [hb]; simp only [Option.getD_some]
  wp_step
  pc_cases
  · have h0 : fs.getD 0 0 = 0 := by bv_decide
    have hl := getD_zero C h0
    have hfs : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
    wp_step
    refine k _ f μ os [] (fun _ _ => rfl) (by clob (fun _ _ => rfl)) (Frame.refl _ _) (KeepPerm.refl _) htext
      (by simpa using hso) (by simp) rfl rfl (fun h => by rw [hfs] at h; exact absurd h EOb.not_nil)
  · wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
    wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'; wps hD'
    mem_let ν0
    have hF0 : Frame μ ν0 (InR (x 2 - 128#64) 128) := by simp only [ν0]; stack_frame
    have hK0 : KeepPerm μ ν0 := by simp only [ν0]; keep_perm
    have ht0 : textSegment.loaded ν0 := Frame.text htext hF0 fun a h => by unfold InR at h; bv_omega
    have hOl := hso.1.1.1.lt
    have hf : s.fp ≠ 0 → FilePtr s.fp := fun h0 => (hso.1.2.2.1 h0).1
    have hstk : s.Away (x 2 - 128#64) 128 (x 2 - 128#64) := Sink.away_stack C.ok hf (by bv_omega) (by bv_omega)
    have hso0 : SinkOk ν0 os s acc := hso.frame' hF0 hK0 fun a ha =>
      (hstk.keep (by bv_omega) hOl hf ha).imp_right And.left
    refine p_bdf4 n x f μ os s acc fs m C k _ ν0
      { cl := by clob (fun _ _ => rfl)
        y0 := by reg_eq hx0
        y2 := by reg_simp
        y9 := by reg_simp; exact C.o
        y19 := by reg_simp
        y20 := by reg_simp
        y21 := by reg_simp
        y22 := by reg_simp
        y23 := by reg_simp; simp
        y24 := by reg_simp
        hi := Nat.zero_le _
        F := hF0.mono fun a h => .inl (by unfold InR at *; bv_omega)
        K := hK0
        text := ht0
        sv := fun p hp => by
          simp only [fSaves, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [ν0] <;> mem_simp hD'
        so := by simpa using hso0
        V := ⟨m, by reg_simp; simpa using hV, by simp⟩
        room := hroom
        eo := .inr (by reg_simp; simpa using Classical.em (EOb μ fs (x 12)))
        fs := rfl
        fds := rfl } (by reg_simp; rfl) (by intro h; exact hpc (by rw [show (0#8 : BitVec 8) = 0 from rfl, h]; rfl))

/-- `__fmt(o, fmt, ap)`: the formatter. -/
theorem fmt_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (s : Sink) (acc fs : List Byte)
    (m : Nat) (C : PCtx x s μ fs) (htext : textSegment.loaded μ) (hso : SinkOk μ os s acc)
    (hV : FmtV s μ (x 2) fs (x 12) m) (hroom : s.Room acc m) (k : FmtK n x f μ os s acc m) :
    Wp n ⟨&__fmt#64, x, f, μ, os⟩ :=
  fmt_spec' n x f μ os s acc fs m C htext hso hV hroom (k.e _)

end JuicySteak.Image
