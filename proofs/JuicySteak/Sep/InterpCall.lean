/-
The interpreter's call instructions: `RETURN` and `CALL`.
-/
import JuicySteak.Sep.InterpBin

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

theorem slots_c {a b : Addr} {k : Nat} {w : BitVec (8 * 8)} (h : b = a + 8) :
    ptsN a (.own 1) rwPerm 8 w ∗ slots b k ⊢ slots a (k + 1) := by
  iintro ⟨H, Hs⟩
  iapply slots_succ.2
  isplitl [H]; · iexists w; iexact H
  iapply slots_mv h $$ Hs

theorem slots_c0 {a : Addr} {w : BitVec (8 * 8)} : ptsN a (.own 1) rwPerm 8 w ⊢ slots a 1 := by
  simp only [slots]; iintro H; isplitl [H]; · iexists w; iexact H
  iempintro

/-- `vm_call`'s 20-word frame, put back together. -/
theorem vcFr_close (x : Nat → BitVec 64) {p a : Addr} (hx : 160 ≤ (x 2).toNat) :
    slots (x 2 - 160) 2 ∗ ptsN (x 2 - 144) (.own 1) rwPerm 8 p ∗ ptsN (x 2 - 136) (.own 1) rwPerm 8 a ∗
      word8 (x 2 - 128) ∗ slots (x 2 - 120) 2 ∗ vcSaved (x 2 - 160) x ⊢ slots (x 2 - 160) 20 := by
  unfold vcSaved
  iintro ⟨H1, H2, H3, ⟨%w4, H4⟩, H5, S56, S64, S72, S80, S88, S96, S104, S112, S120, S128, S136, S144, S152⟩
  iapply (slots_split (b := x 2 - 144) 2 18 (by bv_omega)).2
  isplitl [H1]; · iexact H1
  iapply slots_c (b := x 2 - 136) (by bv_omega); isplitl [H2]; · iexact H2
  iapply slots_c (b := x 2 - 128) (by bv_omega); isplitl [H3]; · iexact H3
  iapply slots_c (b := x 2 - 120) (by bv_omega); isplitl [H4]; · iexact H4
  iapply (slots_split (b := x 2 - 104) 2 13 (by bv_omega)).2
  isplitl [H5]; · iexact H5
  iapply slots_c (b := x 2 - 160 + 64) (by bv_omega); isplitl [S56]; · iapply ptsN_mv (by bv_omega) $$ S56
  iapply slots_c (b := x 2 - 160 + 72) (by bv_omega); isplitl [S64]; · iexact S64
  iapply slots_c (b := x 2 - 160 + 80) (by bv_omega); isplitl [S72]; · iexact S72
  iapply slots_c (b := x 2 - 160 + 88) (by bv_omega); isplitl [S80]; · iexact S80
  iapply slots_c (b := x 2 - 160 + 96) (by bv_omega); isplitl [S88]; · iexact S88
  iapply slots_c (b := x 2 - 160 + 104) (by bv_omega); isplitl [S96]; · iexact S96
  iapply slots_c (b := x 2 - 160 + 112) (by bv_omega); isplitl [S104]; · iexact S104
  iapply slots_c (b := x 2 - 160 + 120) (by bv_omega); isplitl [S112]; · iexact S112
  iapply slots_c (b := x 2 - 160 + 128) (by bv_omega); isplitl [S120]; · iexact S120
  iapply slots_c (b := x 2 - 160 + 136) (by bv_omega); isplitl [S128]; · iexact S128
  iapply slots_c (b := x 2 - 160 + 144) (by bv_omega); isplitl [S136]; · iexact S136
  iapply slots_c (b := x 2 - 160 + 152) (by bv_omega); isplitl [S144]; · iexact S144
  iapply slots_c0 $$ S152

/-- The native stack handed back by `vm_call`. -/
theorem vcStack_close (x : Nat → BitVec 64) {nj d : Nat} (hx : 8 * vcW nj d ≤ (x 2).toNat) :
    slots (x 2 - 160) 20 ∗ slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) ⊢
      slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d) := by
  have hF : vcF = 20 := rfl
  have : 20 ≤ vcW nj d := by unfold vcW vcF; omega
  iintro ⟨H1, H2⟩
  iapply slots_mvk rfl (show vcW nj d - vcF + 20 = vcW nj d by omega) $$ [H1 H2]
  iapply (slots_split (b := x 2 - 160) (vcW nj d - vcF) 20 (by rw [hF]; bv_omega)).2
  iframe

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

set_option maxHeartbeats 16000000 in
/-- `RETURN` (`40004d28`): return the top of the operand stack from `vm_call`. -/
theorem op_return {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = Op.RETURN) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr)
    (hxa : x 11 = a) :
    ⊢ rcx pm Φ E ob p fi -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨0x40004d28#64, y, g⟩) {{ Φ }} := by
  iintro #HR Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hw := wf_at hfx.wf hd
  have hpop := hw.2.2.1
  simp only [FnCode.effect, hop, Op.CONST, Op.POP, Op.DUP, Op.DUP2, Op.GET_LOCAL, Op.SET_LOCAL,
    Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.CALL,
    Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM] at hpop
  simp at hpop
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  have hsl := hxf.sl
  have hal := hfx.al
  have hsp := hxf.sp
  ihave ⟨#HC, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨st, v, rfl⟩ := pop1 hpop
  simp only [List.length_append, List.length_cons, List.length_nil] at h21 hm
  rw [← List.append_assoc]
  ihave ⟨Hv, Ht, #Hvv⟩ := vstk_pop (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (by simp) $$ Hv
  unfold rsFr vcSaved
  icases Hfr with ⟨H1, H2, H3, H4, H5, ⟨S56, S64, S72, S80, S88, S96, S104, S112, S120, S128, S136,
    S144, S152⟩, H7, ⟨HW, HG, HJ, HD⟩, HK⟩
  ihave HD := (show cdIs (d + 1) ⊢ ptsN cdA (.own 1) rwPerm 4 (BitVec.ofNat 32 (d + 1)) from .rfl) $$ HD
  sl_step Hc with Ht
  try any_goals bv_omega
  sl_step Hc with HD
  sl_step Hc with S144
  try any_goals bv_omega
  sl_step Hc with S112
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc with S80
  try any_goals bv_omega
  sl_step Hc with S72
  try any_goals bv_omega
  sl_step Hc with S64
  try any_goals bv_omega
  sl_step Hc with S56
  try any_goals bv_omega
  sl_step Hc with HD
  sl_step Hc
  sl_step Hc with S152
  try any_goals bv_omega
  sl_step Hc with S136
  try any_goals bv_omega
  sl_step Hc with S128
  try any_goals bv_omega
  sl_step Hc with S120
  try any_goals bv_omega
  sl_step Hc with S104
  try any_goals bv_omega
  sl_step Hc with S96
  try any_goals bv_omega
  sl_step Hc with S88
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hc : Clobbers x w callerSaved := by
    intro j hj
    by_cases hl : j ∈ loopRegs
    · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 8 ∨ j = 9 ∨ (18 ≤ j ∧ j ≤ 27) := by
        simp only [loopRegs, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hl hj
        omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | ⟨hj1, hj2⟩
      · rw [← hw, hx0]; simp [h0]
      · rw [← hw]; simp
      · rw [← hw]; simp [h2, BitVec.sub_add_cancel]
      · rw [← hw, hx3]; simp [h3]
      · rw [← hw]; simp
      · rw [← hw]; simp
      · have : j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨
          j = 27 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [← hw]; simp)
    · have : j = 4 ∨ 32 ≤ j :=
        if h : j < 32 ∧ j ≠ 4 then absurd (mem_lr h.1 h.2) hl else by omega
      rw [← h4 j hl, ← hw]
      simp (disch := omega) only [updX_ne]
  have hv : w 10 = v := by rw [← hw]; simp
  have hdd : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 (d + 1)) + 18446744073709551615#64))) =
      BitVec.ofNat 32 d := by
    have e : BitVec.ofNat 32 (d + 1) = BitVec.ofNat 32 d + 1 := by
      rw [BitVec.ofNat_add]; rfl
    rw [e]; generalize BitVec.ofNat 32 d = b; bv_decide
  rw [hdd]
  have h20 : 20 ≤ vcW nj d := by unfold vcW vcF; omega
  ihave Hs := vcFr_close x (by omega) $$ [H1 H2 H3 H4 H5 S56 S64 S72 S80 S88 S96 S104 S112 S120 S128
    S136 S144 S152]
  · unfold vcSaved; iframe
  ihave Hs := vcStack_close x hsl $$ [Hs H7]
  · iframe
  ihave Hv := vstk_slots _ _ $$ Hv
  ihave Hsl := slots_mvk (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (by
    simp only [List.length_append, List.length_singleton, Nat.add_assoc]) rfl $$ Hsl
  ihave Hv := slots_mvk (b := a) (k' := ls.length + st.length) rfl (by simp only [List.length_append]) $$ Hv
  ihave Hsl := slots_give1 (b := a + BitVec.ofNat 64 (8 * (ls.length + st.length))) (c := a + BitVec.ofNat 64 (8 * (ls.length + st.length + 1))) (by
    rw [show 8 * (ls.length + st.length + 1) = 8 * (ls.length + st.length) + 8 by omega,
      BitVec.ofNat_add, BitVec.add_assoc]; rfl) $$ [Ht Hsl]
  · iframe
  ihave Hsl := (slots_split (a := a) (ls.length + st.length) (n + 1) rfl).2 $$ [Hv Hsl]
  · iframe
  iapply HK $$ %w %g %⟨hc, hg⟩ [] [Hsl] [Hs] [HW HG HJ HD]
  · rw [hv]; iexact Hvv
  · rw [hxa, ← hm]; iapply slots_mvk rfl (by omega) $$ Hsl
  · iexact Hs
  · ihave HD := (show ptsN cdA (.own 1) rwPerm 4 (BitVec.ofNat 32 d) ⊢ cdIs d from .rfl) $$ HD
    isplitl [HW]; · iexact HW
    isplitl [HG]; · iexact HG
    isplitl [HJ]; · iexact HJ
    iexact HD

end run
end JuicySteak.Sep
