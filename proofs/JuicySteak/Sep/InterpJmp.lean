/-
The interpreter's `JMP`, with on-stack replacement into JIT code at loop back-edges.
-/
import JuicySteak.Sep.InterpCall
import JuicySteak.Sep.InterpUn

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

omit G HG in
theorem jmp_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 33) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 3 ∧ fc.depthAt (fc.u16 (pc + 1)) = (k : Int) ∧ pc + 3 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, -, -, -, -, -, -, -, h10, -, -⟩ := hw
  simp only [hop] at h2 h10 ⊢; simp at h2 h10 ⊢; omega

omit HG in
/-- The pure facts of `vmRo`. -/
theorem vmRo_pure {E : Addr} {ob : List Byte} : vmRo E ob ⊢ ⌜ob.length = 16 ∧ ob.getD 12 0 = 0⌝ := by
  unfold vmRo; iintro ⟨%h, -⟩; ipureintro; exact ⟨h.1, h.2.1⟩

omit HG in
/-- A byte of `opt`. -/
theorem vmRo_b {E : Addr} {ob : List Byte} (k : Nat) (hk : k < 16) :
    vmRo E ob ⊢ (optA + BitVec.ofNat 64 k) ↦ₘ{.discard} ⟨rwPerm, ob.getD k 0⟩ := by
  unfold vmRo; iintro ⟨%h, -, Hb, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ k _ (by omega) $$ Hb
  iexact Hb

omit HG in
/-- `opt.trace_jit` is off. -/
theorem vmRo_tj {E : Addr} {ob : List Byte} :
    vmRo E ob ⊢ (optA + 12#64) ↦ₘ{.discard} ⟨rwPerm, 0⟩ := by
  unfold vmRo; iintro ⟨%h, -, Hb, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ 12 _ (by omega) $$ Hb
  iapply (show ∀ b : Byte, b = 0 → ((optA + 12#64) ↦ₘ{.discard} ⟨rwPerm, b⟩ ⊢
    (optA + 12#64) ↦ₘ{.discard} ⟨rwPerm, 0⟩) from fun b hb => hb ▸ .rfl) _ h.2.1 $$ Hb

omit HG in
/-- `opt.dump_jit` is off. -/
theorem vmRo_dj {E : Addr} {ob : List Byte} :
    vmRo E ob ⊢ (optA + 13#64) ↦ₘ{.discard} ⟨rwPerm, 0⟩ := by
  unfold vmRo; iintro ⟨%h, -, Hb, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ 13 _ (by omega) $$ Hb
  iapply (show ∀ b : Byte, b = 0 → ((optA + 13#64) ↦ₘ{.discard} ⟨rwPerm, b⟩ ⊢
    (optA + 13#64) ↦ₘ{.discard} ⟨rwPerm, 0⟩) from fun b hb => hb ▸ .rfl) _ h.2.2.2.2 $$ Hb

omit HG in
/-- A 4-byte field of `opt`. -/
theorem vmRo_w4 {E : Addr} {ob : List Byte} (k : Nat) (hk : k + 4 ≤ 16) :
    vmRo E ob ⊢ ∃ w, ptsN (optA + BitVec.ofNat 64 k) .discard rwPerm 4 w := by
  unfold vmRo; iintro ⟨%h, -, Hb, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_mid _ k 4 _ (by omega) $$ Hb
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 4) (bs := (ob.drop k).take 4) (by simp; omega)
  iexists w; rw [ptsN_eq_bytes, hw]; iexact Hb

/-- `fn->nlocals`. -/
theorem fn_nl {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.nlocals) := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, H, -⟩, -⟩
  iexact H

omit G HG in
theorem bytesOf_84 (w : BitVec (8 * 8)) :
    bytesOf 8 w = bytesOf 4 (w.extractLsb' 0 32) ++ bytesOf 4 (w.extractLsb' 32 32) := by
  simp only [bytesOf, List.cons_append, List.nil_append, List.cons.injEq]
  revert w; simp only [Nat.reduceMul]; intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> bv_decide

omit HG in
/-- An 8-byte cell as its two 4-byte halves. -/
theorem ptsN_84 {a : Addr} {w : BitVec (8 * 8)} :
    ptsN a (.own 1) rwPerm 8 w ⊢ ptsN a (.own 1) rwPerm 4 (w.extractLsb' 0 32) ∗
      ptsN (a + 4) (.own 1) rwPerm 4 (w.extractLsb' 32 32) := by
  iintro H
  rw [ptsN_eq_bytes, bytesOf_84]
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ a).1 $$ H
  rw [ptsN_eq_bytes, ptsN_eq_bytes]
  iframe H1
  iapply bytesQ_mv (by simp only [bytesOf_length]; rfl) $$ H2

/-- The loop's frame resources besides `rtWorld` and the `struct Frame` at `sp + 16`. -/
def rsFrX (x f : Nat → BitVec 64) (nj d m : Nat) (Φ : Byte → IP) : IP := iprop(
  slots (x 2 - 160) 2 ∗ slots (x 2 - 112) 1 ∗ vcSaved (x 2 - 160) x ∗
  slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) ∗ globalsInv ∗ joinSt nj ∗
  cdIs (d + 1) ∗ vcKR x f nj d m Φ)

theorem rsFr_x {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {p a : Addr} :
    rsFr x f nj d m Φ p a ⊣⊢ rtWorld ∗ rsFrX x f nj d m Φ ∗ ptsN (x 2 - 144) (.own 1) rwPerm 8 p ∗
      ptsN (x 2 - 136) (.own 1) rwPerm 8 a ∗ word8 (x 2 - 128) ∗ word8 (x 2 - 120) := by
  unfold rsFr rsFrX
  constructor
  · iintro ⟨H1, H2, H3, H4, H5, H6, H7, ⟨HW, HG, HJ, HD⟩, HK⟩
    ihave ⟨H5, H5'⟩ := slots_succ.1 $$ H5
    ihave H5' := slots_mv (b := x 2 - 112) (by bv_omega) $$ H5'
    iframe
  · iintro ⟨HW, ⟨H1, H5', H6, H7, HG, HJ, HD, HK⟩, H2, H3, H4, H5⟩
    iframe H1 H2 H3 H4 H6 H7 HK
    isplitl [H5 H5']
    · iapply slots_succ.2; iframe H5; iapply slots_mv (by bv_omega) $$ H5'
    isplitl [HW]; · iexact HW
    isplitl [HG]; · iexact HG
    iframe

/-- `fn->jit`, cut out of the world. -/
theorem rtWorld_jit {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ ∃ j, ptsN (p + 104#64) (.own 1) rwPerm 8 j ∗ jitOk p fi j ∗
      (∀ j', ptsN (p + 104#64) (.own 1) rwPerm 8 j' -∗ jitOk p fi j' -∗ rtWorld) := by
  iintro #Ho HW
  ihave ⟨Hb, Hcl⟩ := rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hc, Hl, Hd, Hj, Hjo, Hn, #Hcs⟩
  iexists j; iframe Hj Hjo
  iintro %j' Hj Hjo
  iapply Hcl
  iexists fb, calls, loops, deopts, j', nj
  iframe; isplitr; · ipureintro; exact hfb
  iexact Hcs

theorem jitOk_code {p : Addr} {fi : FnInfo} {j : Addr} (hj : j ≠ 0) : jitOk p fi j ⊢ jitCode p fi j := by
  unfold jitOk; iintro (%h | H)
  · exact absurd h hj
  · iexact H

theorem jitOk_of_code {p : Addr} {fi : FnInfo} {j : Addr} : jitCode p fi j ⊢ jitOk p fi j := by
  unfold jitOk; iintro H; iright; iexact H

theorem jitOk_zero {p : Addr} {fi : FnInfo} : ⊢ jitOk p fi 0 := by
  unfold jitOk; ileft; ipureintro; rfl

section deopt
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {E : Addr} {ob : List Byte} {p : Addr}
  {fi : FnInfo} {fr : Addr}

set_option maxHeartbeats 8000000 in
/-- `handle_deopt(f)` (`40004484`): count the deoptimization of `f->fn`, drop its JIT code
and reset its tiering counters, or disable the JIT for it once `opt.max_deopts` is reached. -/
theorem handle_deopt_spec (hx0 : x 0 = 0) (h10 : x 10 = fr) (hsp : (x 2).toNat % 16 = 0)
    (hsp2 : 32 ≤ (x 2).toNat) (hfr : fr.toNat % 8 = 0) :
    ⊢ textCode -∗ □ vmRo E ob -∗ □ objAt p (.fn fi) -∗ ptsN fr (.own 1) rwPerm 8 p -∗
      slots (x 2 - 32) 4 -∗ rtWorld -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ptsN fr (.own 1) rwPerm 8 p -∗ slots (x 2 - 32) 4 -∗
        rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&handle_deopt#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HRo #Ho Hf Hs HW K
  ihave #O12 := vmRo_tj $$ HRo
  ihave ⟨%o8, #O8⟩ := vmRo_w4 8 (by decide) $$ HRo
  ihave %hpa := objAt_al $$ Ho
  ihave ⟨Hb, Hcl⟩ := rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hca, Hlo, Hde, Hj, -, Hn, #Hcs⟩
  simp only [slots]
  icases Hs with ⟨⟨%s0, S0⟩, ⟨%s1, S1⟩, ⟨%s2, S2⟩, ⟨%s3, S3⟩, -⟩
  ihave H88 := (word8_split (p + 88#64)).2 $$ [Hca Hlo]
  · isplitl [Hca]; · iexists calls; iexact Hca
    iexists loops; iapply ptsN_mv (by bv_omega) $$ Hlo
  icases H88 with ⟨%cl, H88⟩
  sl_step Hc
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with O12
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  simp (config := {decide := true}) only [↓reduceIte]
  sl_step Hc with O8
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · sl_step Hc
    try any_goals bv_omega
    sl_step Hc
    try any_goals bv_omega
    sl_step Hc
    try any_goals bv_omega
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have hw' : Clobbers x w callerSaved := by
      have h : Clobbers x w (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hw; eclobu (fun _ _ => rfl)
      refine clob_fix (clob_fix (clob_fix (clob_fix h ?_) ?_) ?_) ?_ <;> subst hw <;> sl_simp <;>
        try bv_omega
    ihave H88 := (word8_split (p + 88#64)).1 $$ [H88]
    · iexists _; iexact H88
    icases H88 with ⟨⟨%ca, Hca⟩, ⟨%lo, Hlo⟩⟩
    iapply K $$ %w %hw' Hf [S0 S1 S2 S3] [Hcl Hfb Hca Hlo Hde Hj Hn]
    · isplitl [S0]; · iexists _; iexact S0
      isplitl [S1]; · iexists _; iexact S1
      isplitl [S2]; · iexists _; iexact S2
      isplitl [S3]; · iexists _; iexact S3
      iempintro
    · iapply Hcl
      iexists fb, ca, lo, _, 0, _
      iframe Hfb Hca Hde Hj Hn
      isplitr; · ipureintro; exact hfb
      isplitl [Hlo]; · iapply ptsN_mv (by bv_omega) $$ Hlo
      isplitr; · iapply jitOk_zero
      iexact Hcs
  · sl_step Hc with O12
    sl_step Hc
    sl_step Hc
    sl_step Hc
    simp (config := {decide := true}) only [↓reduceIte]
    sl_step Hc
    try any_goals bv_omega
    sl_step Hc
    try any_goals bv_omega
    sl_step Hc
    try any_goals bv_omega
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have hw' : Clobbers x w callerSaved := by
      have h : Clobbers x w (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hw; eclobu (fun _ _ => rfl)
      refine clob_fix (clob_fix (clob_fix (clob_fix h ?_) ?_) ?_) ?_ <;> subst hw <;> sl_simp <;>
        try bv_omega
    ihave H88 := (word8_split (p + 88#64)).1 $$ [H88]
    · iexists _; iexact H88
    icases H88 with ⟨⟨%ca, Hca⟩, ⟨%lo, Hlo⟩⟩
    iapply K $$ %w %hw' Hf [S0 S1 S2 S3] [Hcl Hfb Hca Hlo Hde Hj Hn]
    · isplitl [S0]; · iexists _; iexact S0
      isplitl [S1]; · iexists _; iexact S1
      isplitl [S2]; · iexists _; iexact S2
      isplitl [S3]; · iexists _; iexact S3
      iempintro
    · iapply Hcl
      iexists fb, ca, lo, _, 0, _
      iframe Hfb Hca Hde Hj Hn
      isplitr; · ipureintro; exact hfb
      isplitl [Hlo]; · iapply ptsN_mv (by bv_omega) $$ Hlo
      isplitr; · iapply jitOk_zero
      iexact Hcs

end deopt

section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

omit G HG in
/-- The loop registers at a new `pc` and stack depth. -/
theorem RS.re {y z : Nat → BitVec 64} {pc sl pc' sl' : Nat} (h : RS x y fi p a pc sl)
    (hc : Clobbers y z (21 :: 22 :: 1 :: callerSaved)) (h21 : z 21 = a + BitVec.ofNat 64 (8 * sl'))
    (h22 : z 22 = BitVec.ofNat 64 pc') : RS x z fi p a pc' sl' := by
  obtain ⟨h0, h3, h4, h2, h9, h19, h20, -, -, h23, h24, h25, h26, h27⟩ := h
  have hl : ∀ j, j ∈ 21 :: 22 :: 1 :: callerSaved → j ∈ loopRegs := by
    intro j hj
    simp only [List.mem_cons] at hj
    rcases hj with rfl | rfl | hj
    · exact mem_lr (by decide) (by decide)
    · exact mem_lr (by decide) (by decide)
    · exact lr_of_cs (by simpa using hj)
  refine ⟨?_, ?_, h4.trans (hc.mono hl), ?_, ?_, ?_, ?_, h21, h22, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hc _ (by decide)]; assumption)

set_option maxHeartbeats 8000000 in
/-- `40004d88`: continue the loop at the jump target `a3`. -/
theorem jmp_go {y g : Nat → BitVec 64} {pc t : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hrs : RS x y fi p a pc (ls.length + st.length)) (hg : FKeep f g)
    (h13 : y 13 = BitVec.ofNat 64 t) (hd : fi.fc.depthAt t = st.length) (hls : ls.length = fi.fc.nlocals)
    (hsm : st.length ≤ fi.fc.maxStack) (hm : ls.length + st.length + n = m) :
    ⊢ textCode -∗ ▷ runLoop x f nj d m Φ p fi a -∗ vstk a (ls ++ st) -∗
      slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗ rsFr x f nj d m Φ p a -∗
      WP (AExpr.run ⟨&vm_call_body+0x734#64, y, g⟩) {{ Φ }} := by
  iintro #Hc IH Hv Hsl Hfr
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  ihave IH := runLoop_here $$ IH
  unfold runLoopAt
  iapply IH $$ %w %g %t %ls %st %n [] [Hv Hsl Hfr]
  · ipureintro
    refine ⟨hrs.re (by subst hw; eclobu (fun _ _ => rfl)) (by subst hw; sl_simp; exact hrs.h21)
      (by subst hw; sl_simp; exact h13), hg⟩
  unfold rsRes; iframe Hv Hsl Hfr; ipureintro
  exact ⟨hls, hd, hsm, hm⟩

omit G HG in
theorem sext32_small {u : Nat} (h : u < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 u) = BitVec.ofNat 64 u := by
  have : BitVec.ofNat 32 u < 2147483648#32 := by
    rw [BitVec.lt_def]; simp; omega
  have key : ∀ v : BitVec 32, v < 2147483648#32 → BitVec.signExtend 64 v = BitVec.setWidth 64 v := by
    intro v; bv_decide
  rw [key _ this]; apply BitVec.eq_of_toNat_eq; simp; omega

omit G HG in
theorem dsl_add (a : BitVec 64) {u v : Nat} (hu : u < 2 ^ 16) (hv : v < 2 ^ 16) :
    a + (BitVec.ofNat 64 u + BitVec.ofNat 64 v) <<< 3#6 = a + BitVec.ofNat 64 (8 * (u + v)) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  try rw [Nat.mod_eq_of_lt (a := u) (by omega), Nat.mod_eq_of_lt (a := v) (by omega)]
  congr 1; omega

set_option maxHeartbeats 16000000 in
/-- `40004ecc`: after a deoptimization, record it and resume the loop at the frame's `pc`. -/
theorem osr_deopt {z g : Nat → BitVec 64} {pc sl pc' : Nat} {ls' st' : List (BitVec 64)} {n' : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hrs : RS x z fi p a pc sl) (hg : FKeep f g)
    (hpc : pc' < fi.fc.len) (hm : ls'.length + st'.length + n' = m) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ frameAt (x 2 - 144) p fi a pc' ls' st' n' -∗
      rtWorld -∗ rsFrX x f nj d m Φ -∗ WP (AExpr.run ⟨&vm_call_body+0x878#64, z, g⟩) {{ Φ }} := by
  iintro #HR IH Hfa HW Hx
  ihave ⟨#HC, -, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hnl := fn_nl $$ Ho
  ihave %hpa := objAt_al $$ Ho
  have hsl := hxf.sl
  have hsp := hxf.sp
  have hF : vcF = 20 := rfl
  have h24 : 24 ≤ vcW nj d := by unfold vcW vcR jcW; omega
  obtain ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24', h25, h26, h27⟩ := id hrs
  have hwf := hfx.wf
  unfold frameAt
  icases Hfa with ⟨%hfa, F0, F8, F16, F20, F24, Hv, Hsl⟩
  unfold rsFrX
  icases Hx with ⟨H1, H5, H6, H7, HG, HJ, HD, HK⟩
  have hb : x 2 - 160 - BitVec.ofNat 64 (8 * 4) = x 2 - BitVec.ofNat 64 (8 * vcW nj d) +
      BitVec.ofNat 64 (8 * (vcW nj d - vcF - 4)) := by rw [hF]; bv_omega
  ihave ⟨H7, H8⟩ := (slots_split_top 4 (by omega) hb).1 $$ H7
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply handle_deopt_spec (x := w) (by subst hw; sl_simp; try exact h0) rfl (by subst hw; sl_simp; rw [h2]; bv_omega)
    (by subst hw; sl_simp; rw [h2]; bv_omega) (by subst hw; sl_simp; rw [h2]; bv_omega) $$ Hc HRo Ho [F0] [H8] HW
  · subst hw; sl_simp; rw [h2]; iapply ptsN_mv (by bv_omega) $$ F0
  · subst hw; sl_simp; rw [h2]; iapply slots_mv (by bv_omega) $$ H8
  iintro %x1 %hc1 F0 H8 HW
  sl_ret hw
  have hx1 : Clobbers z x1 (1 :: 10 :: callerSaved) := by
    intro j hj; rw [hc1 j (fun h => hj (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))]
    subst hw; simp only [List.mem_cons, not_or] at hj; sl_simp; simp (disch := omega) only [updX_ne]
  have e2 : x1 2 = x 2 - 160 := (hx1 2 (by decide)).trans h2
  sl_step Hc
  try any_goals bv_omega
  have e23 : x1 23 = p := (hx1 23 (by decide)).trans h23
  sl_step Hc with Hnl
  try any_goals rw [e23]
  try any_goals bv_omega
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  obtain ⟨hls', hd', hsm'⟩ := hfa
  have hst : st'.length < 2 ^ 16 := by have := hwf.2.2.2.1; omega
  have hnl : fi.fc.nlocals < 2 ^ 16 := by have := hwf.2.2.1; omega
  have hpc' : pc' < 2 ^ 16 := by have := hwf.2.1; omega
  rw [sext32_small (by omega), sext32_small (by omega), sext32_small (by omega)] at hv
  rw [dsl_add _ hnl hst] at hv
  ihave IH := runLoop_here $$ IH
  unfold runLoopAt
  iapply IH $$ %v %g %pc' %ls' %st' %n' [] [Hv Hsl HW H1 H5 H6 H7 H8 HG HJ HD HK F0 F8 F16 F20 F24]
  · ipureintro
    refine ⟨hrs.re (by subst hv; eclobu (hx1.mono (fun j hj => by
        simp only [List.mem_cons] at hj ⊢; rcases hj with h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (by subst h; decide)))
        · exact Or.inr (Or.inr (Or.inr h)))))
      (by subst hv; sl_simp; rw [(hx1 9 (by decide)).trans h9, hls']) (by subst hv; sl_simp), hg⟩
  unfold rsRes
  isplitr
  · ipureintro; exact ⟨hls', hd', hsm', hm⟩
  iframe Hv Hsl
  iapply rsFr_x.2
  iframe HW
  isplitl [H1 H5 H6 H7 H8 HG HJ HD HK]
  · unfold rsFrX; iframe H1 H5 H6 HG HJ HD HK
    iapply (slots_split_top 4 (by omega) hb).2; iframe H7
    iapply slots_mv (by rw [← hw]; sl_simp; rw [h2]; bv_omega) $$ H8
  isplitl [F0]; · iapply ptsN_mv (by rw [← hw]; sl_simp; rw [h2]; bv_omega) $$ F0
  isplitl [F8]; · iapply ptsN_mv (by bv_omega) $$ F8
  isplitl [F16 F20]
  · iapply (word8_split _).2
    isplitl [F16]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F16
    iexists _; iapply ptsN_mv (by bv_omega) $$ F20
  ihave ⟨H, -⟩ := anyBytes_succ8 0 $$ F24
  icases H with ⟨%r, H⟩
  iexists r; iapply ptsN_mv (by bv_omega) $$ H

omit G HG in
theorem osr_word {t L S : Nat} (ht : t < 2 ^ 16) (hL : L < 2 ^ 16) (hS : S < 2 ^ 16) :
    let W := BitVec.ofNat 64 t <<< 48#6 >>> 48#6 |||
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 ((BitVec.ofNat 64 (8 * (L + S))).sshiftRight 3) -
        BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 L))) <<< 32#6
    W.extractLsb' 0 32 = BitVec.ofNat 32 t ∧ W.extractLsb' 32 32 = BitVec.ofNat 32 S := by
  intro W
  have e1 : (BitVec.ofNat 64 (8 * (L + S))).sshiftRight 3 = BitVec.ofNat 64 (L + S) := by
    have k : ∀ v : BitVec 64, v < 0x80000#64 → (v <<< 3#6).sshiftRight 3 = v := by intro v; bv_decide
    have e : BitVec.ofNat 64 (8 * (L + S)) = BitVec.ofNat 64 (L + S) <<< 3#6 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    rw [e, k]; rw [BitVec.lt_def]; simp; omega
  have e2 : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (L + S)) -
      BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 L)) = BitVec.ofNat 32 S := by
    rw [sext32_small (by omega)]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have k : ∀ (u : BitVec 64) (s : BitVec 32), u < 65536#64 →
      (u <<< 48#6 >>> 48#6 ||| BitVec.signExtend 64 s <<< 32#6).extractLsb' 0 32 = u.extractLsb' 0 32 ∧
      (u <<< 48#6 >>> 48#6 ||| BitVec.signExtend 64 s <<< 32#6).extractLsb' 32 32 = s := by
    intro u s; bv_decide
  have hu : BitVec.ofNat 64 t < 65536#64 := by rw [BitVec.lt_def]; simp; omega
  obtain ⟨k1, k2⟩ := k _ (BitVec.ofNat 32 S) hu
  simp only [W, e1, e2]
  refine ⟨k1.trans ?_, k2⟩
  apply BitVec.eq_of_toNat_eq; simp

omit HG in
theorem ptsN_84' {a : Addr} {w : BitVec (8 * 8)} {u v : BitVec 32} (h1 : w.extractLsb' 0 32 = u)
    (h2 : w.extractLsb' 32 32 = v) :
    ptsN a (.own 1) rwPerm 8 w ⊢ ptsN a (.own 1) rwPerm 4 u ∗ ptsN (a + 4) (.own 1) rwPerm 4 v :=
  h1 ▸ h2 ▸ ptsN_84

omit G HG in
theorem osr_addr (X : BitVec 64) {k K : Nat} (h : 8 * K = 8 * k + 160) (hX : 8 * K ≤ X.toNat) :
    X - BitVec.ofNat 64 (8 * K) = X - 160 - BitVec.ofNat 64 (8 * k) := by bv_omega

omit G HG in
theorem osr_stk (hd : d < 20000) : vcW nj d - vcF = jeW + vcW nj (d + 1) := by
  unfold vcW vcL vcF jeW; omega

set_option maxHeartbeats 16000000 in
/-- `40004c18`: enter the JIT code `j` of the function at the loop header `t` (on-stack
replacement), and either return its result or resume interpreting after a deoptimization. -/
theorem osr_enter {y g : Nat → BitVec 64} {pc t : Nat} {ls st : List (BitVec 64)} {n : Nat} {j : Addr}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hrs : RS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (h13 : y 13 = BitVec.ofNat 64 t) (h8 : y 8 = BitVec.ofNat 64 t)
    (htg : fi.tgts.getD t 0 ≠ 0) (hd : fi.fc.depthAt t = st.length) (hls : ls.length = fi.fc.nlocals)
    (hsm : st.length ≤ fi.fc.maxStack) (hm : ls.length + st.length + n = m) (hx0 : x 0 = 0)
    (hx3 : x 3 = gpAddr) (hxa : x 11 = a) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ vstk a (ls ++ st) -∗
      slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗ rsFrX x f nj d m Φ -∗
      ptsN (x 2 - 144) (.own 1) rwPerm 8 p -∗ ptsN (x 2 - 136) (.own 1) rwPerm 8 a -∗
      word8 (x 2 - 128) -∗ word8 (x 2 - 120) -∗ ptsN (p + 104#64) (.own 1) rwPerm 8 j -∗
      □ jitCode p fi j -∗ □ jitEntry p fi j t -∗
      (∀ j', ptsN (p + 104#64) (.own 1) rwPerm 8 j' -∗ jitOk p fi j' -∗ rtWorld) -∗
      WP (AExpr.run ⟨&vm_call_body+0x5c4#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hv Hsl Hx F0 F8 F16 F24 Hj #Hjc #Hje Hcl
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -, #HJH, #HV⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hnl := fn_nl $$ Ho
  ihave #O12 := vmRo_tj $$ HRo
  ihave %hpa := objAt_al $$ Ho
  have hsl := hxf.sl
  have hsp := hxf.sp
  have hdd := hxf.d
  have hal := hfx.al
  have htop := hfx.top
  have hE := hfx.E38
  have hwf := hfx.wf
  have ht := depth_pc hd
  obtain ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24', h25, h26, h27⟩ := id hrs
  icases F16 with ⟨%w0, F16⟩
  sl_step Hc with Hnl
  try any_goals bv_omega
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc with O12
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  simp (config := {decide := true}) only [↓reduceIte]
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs w hw
  have hst : st.length < 2 ^ 16 := by have := hwf.2.2.2.1; omega
  have hnl : fi.fc.nlocals < 2 ^ 16 := by have := hwf.2.2.1; omega
  have ht16 : t < 2 ^ 16 := by have := hwf.2.1; omega
  obtain ⟨k1, k2⟩ := osr_word ht16 hnl hst
  have hy : y 21 - y 9 = BitVec.ofNat 64 (8 * (fi.fc.nlocals + st.length)) := by
    rw [h21, h9, hls, BitVec.add_comm]; exact BitVec.add_sub_cancel _ _
  rw [← hy, ← h8] at k1 k2
  ihave ⟨F16, F20⟩ := ptsN_84' k1 k2 $$ F16
  have hw0 : w 0 = 0 := by rw [← hw]; sl_simp; try exact h0
  have hw3 : w 3 = gpAddr := by rw [← hw]; sl_simp; try exact h3
  have hw2 : w 2 = x 2 - 160 := by rw [← hw]; sl_simp; try exact h2
  have hw10 : w 10 = j := by rw [← hw]; sl_simp
  have hw11 : w 11 = x 2 - 144 := by rw [← hw]; sl_simp; rw [h2]; bv_omega
  have hw12 : w 12 = BitVec.ofNat 64 t := by rw [← hw]; sl_simp; try exact h13
  have hwL : Clobbers y w (1 :: callerSaved) := by rw [← hw]; eclobu (fun _ _ => rfl)
  have hS := osr_stk (nj := nj) hdd
  have hF : vcF = 20 := rfl
  have h24 : 24 ≤ vcW nj d := by unfold vcW vcR jcW; omega
  have hW1 : 8 * (jeW + vcW nj (d + 1)) + 160 ≤ (x 2).toNat := by omega
  obtain ⟨hs1, hs2⟩ := call_sp (k := jeW + vcW nj (d + 1)) hsp hW1
  unfold rsFrX
  icases Hx with ⟨H1, H5, H6, H7, HG, HJ, HD, HK⟩
  unfold vcKR
  icases HK with ⟨%B, %rs, %hB, HL, HK⟩
  unfold JH
  icases HJH with ⟨-, -, #HE⟩
  iapply HE $$ %HG %w %g %nj %d %Φ %pm %E %ob %p %fi %a %t %ls %st %n %B %rs [] HC HΦ HRo HV Ho [] []
    [F0 F8 F16 F20 F24 Hv Hsl] HL [H7] [Hj Hcl HG HJ HD]
  · ipureintro
    refine ⟨hw0, hw3, ?_, ?_, hxf.nj, hdd, hw12, hal, by rw [hw11]; bv_omega, by omega,
      by have := hfx.fits; omega, hB.1, by rw [hB.2.1, hxa], by have := hB.2.2; have := hfx.top; have h := hB.2.1; rw [hxa] at h; omega⟩
    · rw [hw2]; exact hs1
    · rw [hw2]; exact hs2
  · rw [hw10]; iexact Hjc
  · iright; isplitl; · rw [hw10]; iexact Hje
    ipureintro; exact htg
  · unfold frameAt; rw [hw11]
    isplitr; · ipureintro; exact ⟨hls, hd, hsm⟩
    iframe F0
    isplitl [F8]; · iapply ptsN_mv (by bv_omega) $$ F8
    isplitl [F16]; · iapply ptsN_mv (by bv_omega) $$ F16
    isplitl [F20]; · iapply ptsN_mv (by bv_omega) $$ F20
    isplitl [F24]
    · icases F24 with ⟨%r, F24⟩
      iapply slots_any 1; simp only [slots]; isplitl [F24]; · iexists r; iapply ptsN_mv (by bv_omega) $$ F24
      iempintro
    iframe
  · iapply slots_mvk (by rw [hw2]; exact osr_addr _ (by omega) hsl) hS $$ H7
  · ihave HW := Hcl $$ Hj [] 
    · iapply jitOk_of_code; iexact Hjc
    isplitl [HW]; · iexact HW
    isplitl [HG]; · iexact HG
    iframe
  iintro %HG1 %x' %f' %hc #T HL H7 Hw R
  ihave HK := vcKR_mk (HG := HG) (HG1 := HG1) hB $$ T HL HK
  ihave #HR1 := rcx_epoch (HG := HG) (HG1 := HG1) $$ T HR
  ihave IH := runLoop_epochL (HG := HG) (HG1 := HG1) $$ T IH
  sl_ret hw
  obtain ⟨hc, hg'⟩ := hc
  have hyx : Clobbers y x' (1 :: callerSaved) := hwL.trans (hc.mono fun _ h => List.mem_cons_of_mem _ h)
  have hfg : FKeep f f' := hg.trans hg'
  have hx'0 : x' 0 = 0 := (hyx 0 (by decide)).trans h0
  icases Hw with ⟨HW, HG, HJ, HD⟩
  icases R with (⟨%h10, F0, F8, F16, ⟨%r, F24, #Hr⟩, Hs⟩ | ⟨%h10, %pc', %ls', %st', %n', %hh, Hfa⟩)
  · sl_step Hc
    simp (config := {decide := true}) only [h10, ↓reduceIte, not_true]
    have hx'2 : x' 2 = x 2 - 160 := (hc 2 (by decide)).trans hw2
    sl_step Hc
    try any_goals (rw [hx'2, hw11]; bv_omega)
    sl_step Hc
    sl_regs v hv
    have hvL : Clobbers x v loopRegs := by
      rw [← hv]; lclob (h4.trans (hyx.mono fun _ => lr_of_cs))
    iapply vc_ret (y := v) hxf (by rw [← hv]; sl_simp; try exact hx'0) (by rw [← hv]; sl_simp; exact (hyx 3 (by decide)).trans h3)
      hvL (by rw [← hv]; sl_simp; exact hx'2) hx0 hx3 hfg $$ Hc [] [Hs] [-]
    · rw [← hv]; sl_simp; iexact Hr
    · iapply slots_mvk hxa.symm hm $$ Hs
    iapply rsFr_x.2
    iframe HW
    isplitl [H1 H5 H6 H7 HG HJ HD HK]
    · unfold rsFrX; iframe H1 H5 H6 HG HJ HD HK
      iapply slots_mvk (by rw [hw2]; exact (osr_addr _ (by omega) hsl).symm) hS.symm $$ H7
    isplitl [F0]; · iapply ptsN_mv (by rw [hw11]) $$ F0
    isplitl [F8]; · iapply ptsN_mv (by rw [hw11]; bv_omega) $$ F8
    isplitl [F16]
    · ihave ⟨H, -⟩ := anyBytes_succ8 0 $$ F16
      icases H with ⟨%u, H⟩
      iexists u; iapply ptsN_mv (by rw [hw11]; bv_omega) $$ H
    iexists r; iapply ptsN_mv (by rw [hw11]; bv_omega) $$ F24
  · sl_step Hc
    simp (config := {decide := true}) only [h10, ↓reduceIte, not_false_eq_true]
    iapply osr_deopt (z := x') (pc' := pc') (ls' := ls') (st' := st') (n' := n') hfx hxf (hrs.clob hyx) hfg hh.1 (by omega) $$ HR1 IH [Hfa] HW
      [H1 H5 H6 H7 HG HJ HD HK]
    · rw [← hw11]; iexact Hfa
    unfold rsFrX; iframe H1 H5 H6 HG HJ HD HK
    iapply slots_mvk (by rw [hw2]; exact (osr_addr _ (by omega) hsl).symm) hS.symm $$ H7

set_option maxHeartbeats 16000000 in
/-- `40004c04`: ask the JIT code `j` for an entry at the loop header `t`, and enter it if
there is one. -/
theorem osr_try {y g : Nat → BitVec 64} {pc t : Nat} {ls st : List (BitVec 64)} {n : Nat} {j : Addr}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hrs : RS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (h13 : y 13 = BitVec.ofNat 64 t) (h8 : y 8 = BitVec.ofNat 64 t) (h10 : y 10 = j)
    (htg : fi.tgts.getD t 0 ≠ 0) (hd : fi.fc.depthAt t = st.length) (hls : ls.length = fi.fc.nlocals)
    (hsm : st.length ≤ fi.fc.maxStack) (hm : ls.length + st.length + n = m) (hx0 : x 0 = 0)
    (hx3 : x 3 = gpAddr) (hxa : x 11 = a) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ vstk a (ls ++ st) -∗
      slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗ rsFrX x f nj d m Φ -∗
      ptsN (x 2 - 144) (.own 1) rwPerm 8 p -∗ ptsN (x 2 - 136) (.own 1) rwPerm 8 a -∗
      word8 (x 2 - 128) -∗ word8 (x 2 - 120) -∗ ptsN (p + 104#64) (.own 1) rwPerm 8 j -∗
      □ jitCode p fi j -∗
      (∀ j', ptsN (p + 104#64) (.own 1) rwPerm 8 j' -∗ jitOk p fi j' -∗ rtWorld) -∗
      WP (AExpr.run ⟨&vm_call_body+0x5b0#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hv Hsl Hx F0 F8 F16 F24 Hj #Hjc Hcl
  ihave ⟨#HC, -, -, -, -, #HJH, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  have hsl := hxf.sl
  have hsp := hxf.sp
  have h24 : 24 ≤ vcW nj d := by unfold vcW vcR jcW; omega
  have ht := depth_pc hd
  obtain ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24', h25, h26, h27⟩ := id hrs
  unfold rsFrX
  icases Hx with ⟨H1, H5, H6, H7, HG, HJ, HD, HK⟩
  ihave ⟨⟨%s0, S0⟩, S1⟩ := slots_succ.1 $$ H1
  sl_step Hc
  sl_step Hc
  try any_goals (rw [h2]; bv_omega)
  sl_step Hc
  sl_regs w hw
  have hw0 : w 0 = 0 := by rw [← hw]; sl_simp; try exact h0
  have hwL : Clobbers y w (1 :: callerSaved) := by rw [← hw]; eclobu (fun _ _ => rfl)
  unfold JH
  icases HJH with ⟨-, #HH, -⟩
  iapply HH $$ %w %g %Φ %p %fi %t [] []
  · ipureintro; refine ⟨hw0, ?_, ht⟩; rw [← hw]; sl_simp; exact h13
  · rw [← hw]; sl_simp; rw [h10]; iexact Hjc
  iintro %x' %hc R
  sl_ret hw
  have hyx : Clobbers y x' (1 :: callerSaved) := hwL.trans (hc.mono fun _ h => List.mem_cons_of_mem _ h)
  have hx'2 : x' 2 = x 2 - 160 := (hyx 2 (by decide)).trans h2
  sl_step Hc
  try any_goals (rw [hx'2]; bv_omega)
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by rw [← hz]; sl_simp; exact (hyx 0 (by decide)).trans h0
  have hyz : Clobbers y z (1 :: callerSaved) := by
    rw [← hz]; refine clob_upd ?_ (by decide); exact hyx
  have hz13 : z 13 = BitVec.ofNat 64 t := by rw [← hz]; sl_simp; rw [← h13]
  have hz8 : z 8 = BitVec.ofNat 64 t := by rw [← hz]; sl_simp; exact (hyx 8 (by decide)).trans h8
  ihave H1 := slots_succ.2 $$ [S0 S1]
  · iframe S1; iexists _; iexact S0
  have hz10 : z 10 = x' 10 := by rw [← hz]; sl_simp
  have hrz : RS x z fi p a pc (ls.length + st.length) := hrs.clob hyz
  icases R with (%he | #Hje)
  · have hx'0 : x' 0 = 0 := (hyx 0 (by decide)).trans h0
    simp (config := {decide := true}) only [he, hx'0, ↓reduceIte]
    iapply jmp_go hrz hg hz13 hd hls hsm hm $$ Hc IH Hv Hsl
    iapply rsFr_x.2
    isplitl [Hj Hcl]; · iapply Hcl $$ Hj; iapply jitOk_of_code; iexact Hjc
    isplitl [H1 H5 H6 H7 HG HJ HD HK]; · unfold rsFrX; iframe
    iframe
  · sl_cases hb
    · iapply jmp_go hrz hg hz13 hd hls hsm hm $$ Hc IH Hv Hsl
      iapply rsFr_x.2
      isplitl [Hj Hcl]; · iapply Hcl $$ Hj; iapply jitOk_of_code; iexact Hjc
      isplitl [H1 H5 H6 H7 HG HJ HD HK]; · unfold rsFrX; iframe
      iframe
    · iapply osr_enter hfx hxf hrz hg hz13 hz8 htg hd hls hsm hm hx0 hx3 hxa $$ HR IH Hv Hsl
        [H1 H5 H6 H7 HG HJ HD HK] F0 F8 F16 F24 Hj Hjc [] Hcl
      · unfold rsFrX; iframe
      · rw [← hw] at *; sl_simp; rw [h10]; iexact Hje

omit G HG in
theorem jc_addr (X : BitVec 64) {W : Nat} (hW : 20 + jcW ≤ W) (hX : 8 * W ≤ X.toNat) :
    X - 160 - BitVec.ofNat 64 (8 * jcW) =
      X - BitVec.ofNat 64 (8 * W) + BitVec.ofNat 64 (8 * (W - vcF - jcW)) := by
  have : vcF = 20 := rfl
  unfold jcW at *; rw [this]; bv_omega

set_option maxHeartbeats 16000000 in
/-- `40004d54`: count a loop iteration of a function without JIT code, and compile it once
the count reaches `opt.jit_threshold`; enter the new code or mark the function as not
compilable. -/
theorem jmp_compile {y g : Nat → BitVec 64} {pc t : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hrs : RS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (h13 : y 13 = BitVec.ofNat 64 t) (h8 : y 8 = BitVec.ofNat 64 t)
    (htg : fi.tgts.getD t 0 ≠ 0) (hd : fi.fc.depthAt t = st.length) (hls : ls.length = fi.fc.nlocals)
    (hsm : st.length ≤ fi.fc.maxStack) (hm : ls.length + st.length + n = m) (hx0 : x 0 = 0)
    (hx3 : x 3 = gpAddr) (hxa : x 11 = a) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ vstk a (ls ++ st) -∗
      slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗ rsFr x f nj d m Φ p a -∗
      WP (AExpr.run ⟨&vm_call_body+0x700#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hv Hsl Hfr
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -, #HJH, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpa := objAt_al $$ Ho
  ihave ⟨%o4, #O4⟩ := vmRo_w4 4 (by decide) $$ HRo
  have hsl := hxf.sl
  have hsp := hxf.sp
  have h24 : 20 + jcW ≤ vcW nj d := by unfold vcW vcR jcW; omega
  obtain ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24', h25, h26, h27⟩ := id hrs
  ihave ⟨HW, Hx, F0, F8, F16, F24⟩ := rsFr_x.1 $$ Hfr
  ihave ⟨Hb, Hcl⟩ := rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hj, Hjo, Hn, #Hcs⟩
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc with O4
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc
  ihave HW := Hcl $$ [Hfb Hca Hlo Hde Hj Hjo Hn]
  · iexists fb, calls, _, deopts, j, nb; iframe; isplitr; · ipureintro; exact hfb
    iexact Hcs
  sl_cases hb
  · sl_regs z hz
    iapply jmp_go (hrs.clob (by rw [← hz]; eclobu (fun _ _ => rfl))) hg
      (by rw [← hz]; sl_simp; exact h13) hd hls hsm hm $$ Hc IH Hv Hsl
    iapply rsFr_x.2; iframe
  unfold rsFrX
  icases Hx with ⟨H1, H5, H6, H7, HG, HJ, HD, HK⟩
  ihave ⟨⟨%s0, S0⟩, S1⟩ := slots_succ.1 $$ H1
  ihave ⟨H7, Hs⟩ := (slots_split_top jcW (by unfold vcF at *; omega) (jc_addr _ h24 hsl)).1 $$ H7
  sl_step Hc
  sl_step Hc
  try any_goals (rw [h2]; bv_omega)
  sl_step Hc
  sl_regs w hw
  have hw0 : w 0 = 0 := by rw [← hw]; sl_simp; try exact h0
  have hw2 : w 2 = x 2 - 160 := by rw [← hw]; sl_simp; try exact h2
  have hwL : Clobbers y w (1 :: callerSaved) := by rw [← hw]; eclobu (fun _ _ => rfl)
  obtain ⟨hs1, hs2⟩ := call_sp (k := jcW) hsp (by unfold jcW at *; omega)
  unfold JH
  icases HJH with ⟨#HJC, -, -⟩
  iapply HJC $$ %HG %w %g %nj %Φ %pm %E %ob %p %fi [] HC HΦ HRo Ho [Hs] HW HG HJ
  · ipureintro
    refine ⟨hw0, ?_, by rw [hw2]; exact hs1, by rw [hw2]; exact hs2, ?_, hxf.nj⟩
    · rw [← hw]; sl_simp; exact h3
    · rw [← hw]; sl_simp; exact h23
  · iapply slots_mv (by rw [hw2]) $$ Hs
  iintro %x' %f' %hc Hjo Hs HW HG HJ
  sl_ret hw
  obtain ⟨hc, hg'⟩ := hc
  have hyx : Clobbers y x' (1 :: callerSaved) := hwL.trans (hc.mono fun _ h => List.mem_cons_of_mem _ h)
  have hfg : FKeep f f' := hg.trans hg'
  have hx'2 : x' 2 = x 2 - 160 := (hyx 2 (by decide)).trans h2
  have hx'23 : x' 23 = p := (hyx 23 (by decide)).trans h23
  ihave ⟨%j0, Hj, -, Hcl⟩ := rtWorld_jit $$ Ho HW
  sl_step Hc
  try any_goals (rw [hx'23])
  try any_goals bv_omega
  sl_step Hc
  try any_goals (rw [hx'2]; bv_omega)
  sl_step Hc
  sl_regs z hz
  have hyz : Clobbers y z (1 :: callerSaved) := by
    rw [← hz]; refine clob_upd ?_ (by decide); exact hyx
  have hz13 : z 13 = BitVec.ofNat 64 t := by rw [← hz]; sl_simp; rw [← h13]
  have hz8 : z 8 = BitVec.ofNat 64 t := by rw [← hz]; sl_simp; exact (hyx 8 (by decide)).trans h8
  have hz10 : z 10 = x' 10 := by rw [← hz]; sl_simp
  have hrz : RS x z fi p a pc (ls.length + st.length) := hrs.clob hyz
  ihave H1 := slots_succ.2 $$ [S0 S1]
  · iframe S1; iexists _; iexact S0
  ihave H7 := (slots_split_top jcW (by unfold vcF at *; omega) (jc_addr _ h24 hsl)).2 $$ [H7 Hs]
  · iframe H7; iapply slots_mv (by rw [hw2]) $$ Hs
  have hx'0 : x' 0 = 0 := (hyx 0 (by decide)).trans h0
  sl_cases hb
  · rw [hx'0] at hb
    ihave #Hjc := jitOk_code hb $$ Hjo
    iapply osr_try (j := x' 10) hfx hxf hrz hfg hz13 hz8 hz10 htg hd hls hsm hm hx0 hx3 hxa $$ HR IH Hv Hsl
      [H1 H5 H6 H7 HG HJ HD HK] F0 F8 F16 F24 Hj Hjc Hcl
    unfold rsFrX; iframe
  · rw [hx'0] at hb
    ihave HW := Hcl $$ Hj Hjo
    ihave ⟨Hb, Hcl⟩ := rtWorld_fn $$ Ho HW
    unfold fnBody
    icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hj, Hjo, Hn, #Hcs⟩
    have hz23 : z 23 = p := (hyz 23 (by decide)).trans h23
    sl_step Hc
    sl_step Hc
    try any_goals (rw [hz23])
    try any_goals bv_omega
    sl_regs v hv
    ihave HW := Hcl $$ [Hfb Hca Hlo Hde Hj Hjo Hn]
    · iexists fb, calls, loops, deopts, j, _; iframe; isplitr; · ipureintro; exact hfb
      iexact Hcs
    iapply jmp_go (hrz.clob (by rw [← hv]; eclobu (fun _ _ => rfl))) hfg
      (by rw [← hv]; sl_simp; exact hz13) hd hls hsm hm $$ Hc IH Hv Hsl
    iapply rsFr_x.2; iframe HW F0 F8 F16 F24
    unfold rsFrX; iframe

set_option maxHeartbeats 16000000 in
/-- `JMP` (`40004bd4`): jump to the target; at a loop back-edge, tier up into JIT code when
`opt.jit` is set. -/
theorem op_jmp {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : fi.fc.byte pc = Op.JMP) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr)
    (hxa : x 11 = a) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0x580#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  obtain ⟨-, hdt, hlen⟩ := jmp_wf hop (wf_at hfx.wf hd)
  have htg := hfx.tg pc (by omega) (.inl hop)
  obtain ⟨⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩, h13, h8⟩ := hds
  have hrs : RS x y fi p a pc (ls.length + st.length) :=
    ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
  ihave #Hb2 := code_cell (i := pc + 2) (by omega) $$ Ho
  sl_step Hc with Hb2
  try any_goals (have := hfx.al; bv_omega)
  sl_step Hc with Hb1
  try any_goals (have := hfx.al; bv_omega)
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs w hw
  have ht : BitVec.setWidth 64 (fi.fc.code.getD (pc + 2) 0) <<< 8#6 |||
      BitVec.setWidth 64 (fi.fc.code.getD (pc + 1) 0) = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    rw [u16_v]; rfl
  have hw13 : w 13 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by rw [← hw]; sl_simp; exact ht
  have hw8 : w 8 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by rw [← hw]; sl_simp; exact ht
  have hrw : RS x w fi p a pc (ls.length + st.length) := by rs_close hw
  sl_cases hb
  · iapply jmp_go hrw hg hw13 hdt hls hsm hm $$ Hc IH Hv Hsl Hfr
  ihave #O0 := vmRo_b 0 (by decide) $$ HRo
  sl_step Hc with O0
  try any_goals (rw [hrw.h19]; bv_omega)
  sl_step Hc
  sl_regs w1 hw1
  have hr1 : RS x w1 fi p a pc (ls.length + st.length) :=
    hrw.clob (by rw [← hw1]; eclobu (fun _ _ => rfl))
  have h1_13 : w1 13 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by rw [← hw1]; sl_simp; exact hw13
  have h1_8 : w1 8 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by rw [← hw1]; sl_simp; exact hw8
  have h1_0 : w 0 = 0 := hrw.h0
  sl_cases hb
  · iapply jmp_go hr1 hg h1_13 hdt hls hsm hm $$ Hc IH Hv Hsl Hfr
  ihave ⟨HW, Hx, F0, F8, F16, F24⟩ := rsFr_x.1 $$ Hfr
  ihave ⟨Hb, Hcl⟩ := rtWorld_fn $$ Ho HW
  ihave %hpa := objAt_al $$ Ho
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hj, Hjo, Hn, #Hcs⟩
  sl_step Hc with Hn
  try any_goals (rw [hr1.h23]; try bv_omega)
  sl_step Hc
  sl_regs w2 hw2
  have hr2 : RS x w2 fi p a pc (ls.length + st.length) :=
    hr1.clob (by rw [← hw2]; eclobu (fun _ _ => rfl))
  have h2_13 : w2 13 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by rw [← hw2]; sl_simp; exact h1_13
  have h2_8 : w2 8 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by rw [← hw2]; sl_simp; exact h1_8
  sl_cases hb
  · ihave HW := Hcl $$ [Hfb Hca Hlo Hde Hj Hjo Hn]
    · iexists fb, calls, loops, deopts, j, nb; iframe; isplitr; · ipureintro; exact hfb
      iexact Hcs
    iapply jmp_go hr2 hg h2_13 hdt hls hsm hm $$ Hc IH Hv Hsl
    iapply rsFr_x.2; iframe
  sl_step Hc with Hj
  try any_goals (rw [hr2.h23]; try bv_omega)
  sl_step Hc
  sl_regs w3 hw3
  have hr3 : RS x w3 fi p a pc (ls.length + st.length) :=
    hr2.clob (by rw [← hw3]; eclobu (fun _ _ => rfl))
  have h3_13 : w3 13 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by rw [← hw3]; sl_simp; exact h2_13
  have h3_8 : w3 8 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by rw [← hw3]; sl_simp; exact h2_8
  have h3_10 : w3 10 = j := by rw [← hw3]; sl_simp
  have h2_0 : w2 0 = 0 := hr2.h0
  sl_cases hb
  · ihave HW := Hcl $$ [Hfb Hca Hlo Hde Hj Hjo Hn]
    · iexists fb, calls, loops, deopts, j, nb; iframe; isplitr; · ipureintro; exact hfb
      iexact Hcs
    iapply jmp_compile hfx hxf hr3 hg h3_13 h3_8 htg hdt hls hsm hm hx0 hx3 hxa $$ HR IH Hv Hsl
    iapply rsFr_x.2; iframe
  rw [h2_0] at hb
  ihave #Hjc := jitOk_code hb $$ Hjo
  iapply osr_try hfx hxf hr3 hg h3_13 h3_8 h3_10 htg hdt hls hsm hm hx0 hx3 hxa $$ HR IH Hv Hsl Hx F0 F8 F16 F24 Hj Hjc
  iintro %j' Hj Hjo
  iapply Hcl
  iexists fb, calls, loops, deopts, j', nb; iframe; isplitr; · ipureintro; exact hfb
  iexact Hcs
