/-
The interpreter's `JMP`, with on-stack replacement into JIT code at loop back-edges.
-/
import JuicySteak.Sep.InterpCall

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
  unfold vmRo; iintro ⟨%h, -, Hb⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ k _ (by omega) $$ Hb
  iexact Hb

omit HG in
/-- `opt.trace_jit` is off. -/
theorem vmRo_tj {E : Addr} {ob : List Byte} :
    vmRo E ob ⊢ (optA + 12#64) ↦ₘ{.discard} ⟨rwPerm, 0⟩ := by
  unfold vmRo; iintro ⟨%h, -, Hb⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ 12 _ (by omega) $$ Hb
  iapply (show ∀ b : Byte, b = 0 → ((optA + 12#64) ↦ₘ{.discard} ⟨rwPerm, b⟩ ⊢
    (optA + 12#64) ↦ₘ{.discard} ⟨rwPerm, 0⟩) from fun b hb => hb ▸ .rfl) _ h.2.1 $$ Hb

omit HG in
/-- A 4-byte field of `opt`. -/
theorem vmRo_w4 {E : Addr} {ob : List Byte} (k : Nat) (hk : k + 4 ≤ 16) :
    vmRo E ob ⊢ ∃ w, ptsN (optA + BitVec.ofNat 64 k) .discard rwPerm 4 w := by
  unfold vmRo; iintro ⟨%h, -, Hb⟩
  ihave ⟨Hb, -⟩ := bytesQ_mid _ k 4 _ (by omega) $$ Hb
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 4) (bs := (ob.drop k).take 4) (by simp; omega)
  iexists w; rw [ptsN_eq_bytes, hw]; iexact Hb

/-- `fn->nlocals`. -/
theorem fn_nl {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.nlocals) := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, -, -, H, -⟩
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
  cdIs (d + 1) ∗ vcK x f nj d m Φ)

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

omit G HG in
theorem jitOk_code {p : Addr} {fi : FnInfo} {j : Addr} (hj : j ≠ 0) : jitOk p fi j ⊢ jitCode p fi j := by
  unfold jitOk; iintro (%h | H)
  · exact absurd h hj
  · iexact H

omit G HG in
theorem jitOk_of_code {p : Addr} {fi : FnInfo} {j : Addr} : jitCode p fi j ⊢ jitOk p fi j := by
  unfold jitOk; iintro H; iright; iexact H

omit G HG in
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
      WP (AExpr.run ⟨0x40004484#64, x, f⟩) {{ Φ }} := by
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
  sl_step Hc with S2
  try any_goals bv_omega
  sl_step Hc with Hf
  sl_step Hc with S1
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc with Hde
  sl_step Hc
  sl_step Hc with O12
  sl_step Hc with S3
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc with Hde
  sl_step Hc
  simp (config := {decide := true}) only [↓reduceIte]
  sl_step Hc with O8
  sl_step Hc with Hj
  sl_step Hc with H88
  sl_step Hc
  sl_cases hb
  · sl_step Hc with S3
    try any_goals bv_omega
    sl_step Hc with S2
    try any_goals bv_omega
    sl_step Hc with S1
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
    sl_step Hc with Hn
    sl_step Hc
    simp (config := {decide := true}) only [↓reduceIte]
    sl_step Hc with S3
    try any_goals bv_omega
    sl_step Hc with S2
    try any_goals bv_omega
    sl_step Hc with S1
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
      WP (AExpr.run ⟨0x40004d88#64, y, g⟩) {{ Φ }} := by
  iintro #Hc IH Hv Hsl Hfr
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  unfold runLoop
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
      rtWorld -∗ rsFrX x f nj d m Φ -∗ WP (AExpr.run ⟨0x40004ecc#64, z, g⟩) {{ Φ }} := by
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
  sl_step Hc with F20
  try any_goals bv_omega
  have e23 : x1 23 = p := (hx1 23 (by decide)).trans h23
  sl_step Hc with Hnl
  try any_goals rw [e23]
  try any_goals bv_omega
  sl_step Hc with F16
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
  unfold runLoop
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
