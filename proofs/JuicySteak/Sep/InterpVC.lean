/-
`vm_call(callee, args, argc)` (`40004654`): calling natives, tiering up into JIT code, and
entering the interpreter loop.
-/
import JuicySteak.Sep.InterpLoop

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-- The fields of a function object read by `vm_call`. -/
theorem fn_cells {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ptsN p .discard rwPerm 4 2#32 ∗
      ptsN (p + 16#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.nparams) ∗
      ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.nlocals) ∗
      ptsN (p + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.maxStack) ∗
      ptsN (p + 32#64) .discard rwPerm 8 fi.codeP ∗ ptsN (p + 80#64) .discard rwPerm 8 fi.fbP := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, H0, -, -, H16, H20, H24, H32, -, -, -, -, -, H80, -⟩
  simp only [Kind.code]
  iframe

omit G HG in
theorem vc_shl3 (a : Addr) {k : Nat} (hk : k < 2 ^ 60) :
    a + BitVec.ofNat 64 k <<< 3#6 = a + BitVec.ofNat 64 (8 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

section vc
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

set_option maxHeartbeats 16000000 in
/-- `40004810`: set up the loop registers and run the interpreter loop from `pc`. -/
theorem vc_go {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr) (hxa : x 11 = a)
    (h0 : y 0 = 0) (h3 : y 3 = gpAddr) (h4 : Clobbers x y loopRegs) (h2 : y 2 = x 2 - 160)
    (h9 : y 9 = a) (h19 : y 19 = optA) (h21 : y 21 = BitVec.ofNat 64 (ls.length + st.length))
    (h22 : y 22 = BitVec.ofNat 64 pc) (h23 : y 23 = p) (hg : FKeep f g) :
    ⊢ rcx pm Φ E ob p fi -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call+0x1bc#64, y, g⟩) {{ Φ }} := by
  iintro #HR Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hs⟩
  ihave Hs := rsRes_intro hs $$ Hs
  ihave ⟨#HC, -, -, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpa := objAt_al $$ Ho
  ihave ⟨-, -, -, -, #F32, #F80⟩ := fn_cells $$ Ho
  ihave HL := run_loop (f := f) hfx hxf hx0 hx3 hxa $$ HR
  have hk : ls.length + st.length < 2 ^ 60 := by
    have := hfx.top; have := hfx.E38; have := hs.2.2.2; omega
  sl_step Hc with F32
  try any_goals (rw [h23]; bv_omega)
  sl_step Hc with F80
  try any_goals (rw [h23]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  unfold runLoop
  iapply HL $$ %w %g %pc %ls %st %n [] Hs
  ipureintro
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hg⟩ <;> rw [← hw] <;> sl_simp
  all_goals try assumption
  · lclob h4
  · rw [h9, h21]; exact vc_shl3 _ hk

set_option maxHeartbeats 16000000 in
/-- `400047f8`: resume the interpreter loop at the state described by the frame at `sp + 16`. -/
theorem vc_resume {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr) (hxa : x 11 = a)
    (h0 : y 0 = 0) (h3 : y 3 = gpAddr) (h4 : Clobbers x y loopRegs) (h2 : y 2 = x 2 - 160)
    (h19 : y 19 = optA) (hg : FKeep f g) (hpc : pc < fi.fc.len)
    (hm : ls.length + st.length + n = m) :
    ⊢ rcx pm Φ E ob p fi -∗ frameAt (x 2 - 144) p fi a pc ls st n -∗ rtWorld -∗
      rsFrX x f nj d m Φ -∗ WP (AExpr.run ⟨&vm_call+0x1a4#64, y, g⟩) {{ Φ }} := by
  iintro #HR Hfa HW Hx
  ihave ⟨#HC, -, -, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hnl := fn_nl $$ Ho
  ihave %hpa := objAt_al $$ Ho
  have hsl := hxf.sl
  have hsp := hxf.sp
  have h24 : 24 ≤ vcW nj d := by unfold vcW vcR jcW; omega
  have hwf := hfx.wf
  unfold frameAt
  icases Hfa with ⟨%hfa, F0, F8, F16, F20, F24, Hv, Hsl⟩
  sl_step Hc with F0
  try any_goals (rw [h2]; bv_omega)
  sl_step Hc with F20
  try any_goals (rw [h2]; bv_omega)
  sl_step Hc with F8
  try any_goals (rw [h2]; bv_omega)
  sl_step Hc with Hnl
  try any_goals bv_omega
  sl_step Hc with F16
  try any_goals (rw [h2]; bv_omega)
  sl_step Hc
  sl_regs v hv
  obtain ⟨hls', hd', hsm'⟩ := hfa
  have hst : st.length < 2 ^ 16 := by have := hwf.2.2.2.1; omega
  have hnl : fi.fc.nlocals < 2 ^ 16 := by have := hwf.2.2.1; omega
  have hpc' : pc < 2 ^ 16 := by have := hwf.2.1; omega
  rw [sext32_small (by omega), sext32_small (by omega), sext32_small (by omega)] at hv
  iapply vc_go (y := v) (pc := pc) (ls := ls) (st := st) (n := n) hfx hxf hx0 hx3 hxa
    (by rw [← hv]; sl_simp; try exact h0) (by rw [← hv]; sl_simp; try exact h3)
    (by rw [← hv]; lclob h4) (by rw [← hv]; sl_simp; try exact h2) (by rw [← hv]; sl_simp)
    (by rw [← hv]; sl_simp; try exact h19)
    (by rw [← hv]; sl_simp; rw [← BitVec.ofNat_add, hls']) (by rw [← hv]; sl_simp)
    (by rw [← hv]; sl_simp) hg $$ HR
  unfold rsRes
  isplitr
  · ipureintro; exact ⟨hls', hd', hsm', hm⟩
  iframe Hv Hsl
  iapply rsFr_x.2
  iframe HW Hx F0
  isplitl [F8]; · iapply ptsN_mv (by bv_omega) $$ F8
  isplitl [F16 F20]
  · iapply (word8_split _).2
    isplitl [F16]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F16
    iexists _; iapply ptsN_mv (by bv_omega) $$ F20
  ihave ⟨H, -⟩ := anyBytes_succ8 0 $$ F24
  icases H with ⟨%r, H⟩
  iexists r; iapply ptsN_mv (by bv_omega) $$ H

/-! ### After the prologue: the frame set up, before entering the JIT or the loop -/

/-- The spill slots `vm_call`'s prologue fills: `ra`, `s1`, `s2`, `s3`, `s5`, `s6`, `s7`. -/
def vcSv (s : Addr) (x : Nat → BitVec 64) : IP := iprop(
  ptsN (s + 88) (.own 1) rwPerm 8 (x 23) ∗ ptsN (s + 96) (.own 1) rwPerm 8 (x 22) ∗
  ptsN (s + 104) (.own 1) rwPerm 8 (x 21) ∗ ptsN (s + 120) (.own 1) rwPerm 8 (x 19) ∗
  ptsN (s + 128) (.own 1) rwPerm 8 (x 18) ∗ ptsN (s + 136) (.own 1) rwPerm 8 (x 9) ∗
  ptsN (s + 152) (.own 1) rwPerm 8 (x 1))

/-- The spill slots of `s0`, `s4`, `s8`-`s11`, filled only on the way into the loop. -/
def vcSu (s : Addr) : IP := iprop(
  word8 (s + 56) ∗ word8 (s + 64) ∗ word8 (s + 72) ∗ word8 (s + 80) ∗ word8 (s + 112) ∗
  word8 (s + 144))

omit HG in
theorem vcSaved_mk {s : Addr} {x : Nat → BitVec 64} :
    vcSv s x ∗ ptsN (s + 56) (.own 1) rwPerm 8 (x 27) ∗ ptsN (s + 64) (.own 1) rwPerm 8 (x 26) ∗
      ptsN (s + 72) (.own 1) rwPerm 8 (x 25) ∗ ptsN (s + 80) (.own 1) rwPerm 8 (x 24) ∗
      ptsN (s + 112) (.own 1) rwPerm 8 (x 20) ∗ ptsN (s + 144) (.own 1) rwPerm 8 (x 8) ⊢
      vcSaved s x := by
  unfold vcSv vcSaved
  iintro ⟨⟨S88, S96, S104, S120, S128, S136, S152⟩, S56, S64, S72, S80, S112, S144⟩
  iframe

/-- `vm_call`'s frame after its prologue (`call_depth` already incremented): `fn`, `args`,
`pc = sp = 0` and `ret = undefined` at `sp + 16`. -/
def vcPre (x f : Nat → BitVec 64) (nj d m : Nat) (Φ : Byte → IP) (p a : Addr) : IP := iprop(
  slots (x 2 - 160) 2 ∗ ptsN (x 2 - 144) (.own 1) rwPerm 8 p ∗ ptsN (x 2 - 136) (.own 1) rwPerm 8 a ∗
  ptsN (x 2 - 128) (.own 1) rwPerm 8 0#64 ∗ ptsN (x 2 - 120) (.own 1) rwPerm 8 undefV ∗
  slots (x 2 - 112) 1 ∗ vcSv (x 2 - 160) x ∗ vcSu (x 2 - 160) ∗
  slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) ∗ globalsInv ∗ joinSt nj ∗
  cdIs (d + 1) ∗ vcK x f nj d m Φ)

/-- The registers after `vm_call`'s prologue. -/
structure VP (x y : Nat → BitVec 64) (p a : Addr) (L : Nat) : Prop where
  h0 : y 0 = 0
  h3 : y 3 = gpAddr
  h4 : Clobbers x y loopRegs
  h2 : y 2 = x 2 - 160
  h9 : y 9 = a
  h19 : y 19 = optA
  h21 : y 21 = BitVec.ofNat 64 L
  h23 : y 23 = p
  k8 : y 8 = x 8
  k20 : y 20 = x 20
  k24 : y 24 = x 24
  k25 : y 25 = x 25
  k26 : y 26 = x 26
  k27 : y 27 = x 27

omit G HG in
theorem VP.clob {y y' : Nat → BitVec 64} {L : Nat} (h : VP x y p a L)
    (hc : Clobbers y y' (1 :: callerSaved)) : VP x y' p a L := by
  obtain ⟨h0, h3, h4, h2, h9, h19, h21, h23, k8, k20, k24, k25, k26, k27⟩ := h
  refine ⟨?_, ?_, h4.trans (hc.mono fun _ => lr_of_cs), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hc _ (by decide)]; assumption)

set_option maxHeartbeats 16000000 in
/-- `40004a50`: no JIT code; save the remaining registers and run the loop from `pc = 0`. -/
theorem vc_interp {y g : Nat → BitVec 64} {ls : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr) (hxa : x 11 = a)
    (hy : VP x y p a fi.fc.nlocals) (hg : FKeep f g) (hls : ls.length = fi.fc.nlocals)
    (hm : ls.length + n = m) :
    ⊢ rcx pm Φ E ob p fi -∗ vcPre x f nj d m Φ p a -∗ vstk a ls -∗
      slots (a + BitVec.ofNat 64 (8 * ls.length)) n -∗ rtWorld -∗
      WP (AExpr.run ⟨&vm_call+0x3fc#64, y, g⟩) {{ Φ }} := by
  iintro #HR Hp Hv Hsl HW
  ihave ⟨#HC, -, -, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  have hsl := hxf.sl
  have hsp := hxf.sp
  have h24 : 24 ≤ vcW nj d := by unfold vcW vcR jcW; omega
  obtain ⟨h0, h3, h4, h2, h9, h19, h21, h23, k8, k20, k24, k25, k26, k27⟩ := hy
  unfold vcPre vcSu
  icases Hp with ⟨H1, F0, F8, F16, F24, H6, Hs, ⟨⟨%u56, U56⟩, ⟨%u64, U64⟩, ⟨%u72, U72⟩, ⟨%u80, U80⟩,
    ⟨%u112, U112⟩, ⟨%u144, U144⟩⟩, H7, HG, HJ, HD, HK⟩
  sl_step Hc with U144
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with U112
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with U80
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with U72
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with U64
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with U56
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hd0 : fi.fc.depthAt 0 = ((([] : List (BitVec 64)).length : Nat) : Int) := hfx.wf.1
  iapply vc_go (y := w) (pc := 0) (ls := ls) (st := []) (n := n) hfx hxf hx0 hx3 hxa
    (by rw [← hw]; sl_simp; try exact h0) (by rw [← hw]; sl_simp; try exact h3)
    (by rw [← hw]; lclob h4) (by rw [← hw]; sl_simp; try exact h2) (by rw [← hw]; sl_simp; try exact h9)
    (by rw [← hw]; sl_simp; try exact h19) (by rw [← hw]; sl_simp; rw [h21, hls]; rfl)
    (by rw [← hw]; sl_simp; try rfl) (by rw [← hw]; sl_simp; try exact h23) hg $$ HR
  unfold rsRes
  isplitr
  · ipureintro; exact ⟨hls, hd0, Nat.zero_le _, by simp; omega⟩
  simp only [List.append_nil, List.length_nil, Nat.add_zero]
  iframe Hv Hsl
  unfold rsFr
  iframe H1 F0 F8 H7 HK
  isplitl [F16]; · iexists _; iexact F16
  isplitl [F24 H6]
  · iapply slots_succ.2; isplitl [F24]; · iexists _; iexact F24
    iapply slots_mv (by bv_omega) $$ H6
  isplitl [Hs U56 U64 U72 U80 U112 U144]
  · iapply vcSaved_mk; iframe Hs
    rw [← k27, ← k26, ← k25, ← k24, ← k20, ← k8]
    iframe
  isplitl [HW]; · iexact HW
  isplitl [HG]; · iexact HG
  iframe

/-- `vm_call`'s frame put back together before the loop has saved `s0`, `s4`, `s8`-`s11`. -/
theorem vcFr_close' (x : Nat → BitVec 64) {p a : Addr} (hx : 160 ≤ (x 2).toNat) :
    slots (x 2 - 160) 2 ∗ ptsN (x 2 - 144) (.own 1) rwPerm 8 p ∗ ptsN (x 2 - 136) (.own 1) rwPerm 8 a ∗
      word8 (x 2 - 128) ∗ slots (x 2 - 120) 2 ∗ vcSv (x 2 - 160) x ∗ vcSu (x 2 - 160) ⊢
      slots (x 2 - 160) 20 := by
  unfold vcSv vcSu
  iintro ⟨H1, H2, H3, ⟨%w4, H4⟩, H5, ⟨S88, S96, S104, S120, S128, S136, S152⟩,
    ⟨%u56, S56⟩, ⟨%u64, S64⟩, ⟨%u72, S72⟩, ⟨%u80, S80⟩, ⟨%u112, S112⟩, ⟨%u144, S144⟩⟩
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

set_option maxHeartbeats 16000000 in
/-- `4000479c`: the JIT code returned `ret` in the frame; return it from `vm_call`. -/
theorem vc_ret0 {y g : Nat → BitVec 64} {L : Nat} (hxf : XF x nj d) (hx0 : x 0 = 0)
    (hx3 : x 3 = gpAddr) (hxa : x 11 = a) (hy : VP x y p a L) (hg : FKeep f g) :
    ⊢ textCode -∗ ptsN (x 2 - 144) (.own 1) rwPerm 8 p -∗ ptsN (x 2 - 136) (.own 1) rwPerm 8 a -∗
      anyBytes (x 2 - 128) 8 -∗ (∃ r : BitVec 64, ptsN (x 2 - 120) (.own 1) rwPerm 8 r ∗ □ valOk r) -∗
      slots a m -∗ slots (x 2 - 160) 2 -∗ slots (x 2 - 112) 1 -∗ vcSv (x 2 - 160) x -∗
      vcSu (x 2 - 160) -∗ slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) -∗
      vmWorld nj (d + 1) -∗ vcK x f nj d m Φ -∗
      WP (AExpr.run ⟨&vm_call+0x148#64, y, g⟩) {{ Φ }} := by
  iintro #Hc F0 F8 F16 ⟨%r, F24, #Hr⟩ Hsl H1 H6 Hs Hu H7 ⟨HW, HG, HJ, HD⟩ HK
  have hsl := hxf.sl
  have hsp := hxf.sp
  have h24 : 24 ≤ vcW nj d := by unfold vcW vcR jcW; omega
  obtain ⟨h0, h3, h4, h2, h9, h19, h21, h23, k8, k20, k24, k25, k26, k27⟩ := hy
  unfold vcSv
  icases Hs with ⟨S88, S96, S104, S120, S128, S136, S152⟩
  ihave HD := (show cdIs (d + 1) ⊢ ptsN cdA (.own 1) rwPerm 4 (BitVec.ofNat 32 (d + 1)) from .rfl) $$ HD
  sl_step Hc with HD
  sl_step Hc with F24
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc
  sl_step Hc with HD
  sl_step Hc with S152
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with S136
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with S128
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with S120
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with S104
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with S96
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with S88
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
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
      · rw [← hw]; simp [k8]
      · rw [← hw]; simp
      · have : j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨
          j = 27 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [← hw]; simp [k20, k24, k25, k26, k27])
    · have : j = 4 ∨ 32 ≤ j :=
        if h : j < 32 ∧ j ≠ 4 then absurd (mem_lr h.1 h.2) hl else by omega
      rw [← h4 j hl, ← hw]
      simp (disch := omega) only [updX_ne]
  have hv : w 10 = r := by rw [← hw]; simp
  have hdd : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 (d + 1)) + 18446744073709551615#64))) =
      BitVec.ofNat 32 d := by
    have e : BitVec.ofNat 32 (d + 1) = BitVec.ofNat 32 d + 1 := by
      rw [BitVec.ofNat_add]; rfl
    rw [e]; generalize BitVec.ofNat 32 d = b; bv_decide
  rw [hdd]
  ihave ⟨F16, -⟩ := anyBytes_succ8 0 $$ F16
  ihave Hs := vcFr_close' x (p := p) (a := a) (by omega) $$ [H1 F0 F8 F16 F24 H6 S88 S96 S104 S120 S128
    S136 S152 Hu]
  · iframe H1 F0 F8
    isplitl [F16]; · iexact F16
    isplitl [F24 H6]
    · iapply slots_succ.2; isplitl [F24]; · iexists _; iexact F24
      iapply slots_mv (by bv_omega) $$ H6
    unfold vcSv; iframe
  ihave Hs := vcStack_close x hsl $$ [Hs H7]
  · iframe
  iapply HK $$ %w %g %⟨hc, hg⟩ [] [Hsl] [Hs] [HW HG HJ HD]
  · rw [hv]; iexact Hr
  · rw [hxa]; iexact Hsl
  · iexact Hs
  · ihave HD := (show ptsN cdA (.own 1) rwPerm 4 (BitVec.ofNat 32 d) ⊢ cdIs d from .rfl) $$ HD
    isplitl [HW]; · iexact HW
    isplitl [HG]; · iexact HG
    isplitl [HJ]; · iexact HJ
    iexact HD

set_option maxHeartbeats 16000000 in
/-- `400047d8`: the JIT code deoptimized to the state in the frame; save the remaining
registers, record the deoptimization and resume the loop. -/
theorem vc_deopt {y g : Nat → BitVec 64} {L pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr) (hxa : x 11 = a)
    (hy : VP x y p a L) (hg : FKeep f g) (hpc : pc < fi.fc.len)
    (hm : ls.length + st.length + n = m) :
    ⊢ rcx pm Φ E ob p fi -∗ frameAt (x 2 - 144) p fi a pc ls st n -∗ rtWorld -∗
      slots (x 2 - 160) 2 -∗ slots (x 2 - 112) 1 -∗ vcSv (x 2 - 160) x -∗ vcSu (x 2 - 160) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) -∗ globalsInv -∗ joinSt nj -∗
      cdIs (d + 1) -∗ vcK x f nj d m Φ -∗ WP (AExpr.run ⟨&vm_call+0x184#64, y, g⟩) {{ Φ }} := by
  iintro #HR Hfa HW H1 H5 Hs Hu H7 HG HJ HD HK
  ihave ⟨#HC, -, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  have hsl := hxf.sl
  have hsp := hxf.sp
  have hF : vcF = 20 := rfl
  have h24 : 24 ≤ vcW nj d := by unfold vcW vcR jcW; omega
  obtain ⟨h0, h3, h4, h2, h9, h19, h21, h23, k8, k20, k24, k25, k26, k27⟩ := hy
  unfold frameAt
  icases Hfa with ⟨%hfa, F0, F8, F16, F20, F24, Hv, Hsl⟩
  unfold vcSu
  icases Hu with ⟨⟨%u56, U56⟩, ⟨%u64, U64⟩, ⟨%u72, U72⟩, ⟨%u80, U80⟩, ⟨%u112, U112⟩, ⟨%u144, U144⟩⟩
  have hb : x 2 - 160 - BitVec.ofNat 64 (8 * 4) = x 2 - BitVec.ofNat 64 (8 * vcW nj d) +
      BitVec.ofNat 64 (8 * (vcW nj d - vcF - 4)) := by rw [hF]; bv_omega
  ihave ⟨H7, H8⟩ := (slots_split_top 4 (by omega) hb).1 $$ H7
  sl_step Hc
  sl_step Hc with U144
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with U112
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with U80
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with U72
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with U64
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with U56
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc
  sl_regs w hw
  have hwL : Clobbers x w loopRegs := by rw [← hw]; lclob h4
  iapply handle_deopt_spec (x := w) (by subst hw; sl_simp; try exact h0) rfl (by subst hw; sl_simp; rw [h2]; bv_omega)
    (by subst hw; sl_simp; rw [h2]; bv_omega) (by subst hw; sl_simp; rw [h2]; bv_omega) $$ Hc HRo Ho [F0] [H8] HW
  · subst hw; sl_simp; rw [h2]; iapply ptsN_mv (by bv_omega) $$ F0
  · subst hw; sl_simp; rw [h2]; iapply slots_mv (by bv_omega) $$ H8
  iintro %x1 %hc1 F0 H8 HW
  sl_ret hw
  have hx1 : Clobbers x x1 loopRegs :=
    hwL.trans (hc1.mono fun _ h => lr_of_cs (List.mem_cons_of_mem _ h))
  iapply vc_resume (y := x1) (pc := pc) (ls := ls) (st := st) (n := n) hfx hxf hx0 hx3 hxa
    ((hc1 0 (by decide)).trans (by rw [← hw]; sl_simp; try exact h0))
    ((hc1 3 (by decide)).trans (by rw [← hw]; sl_simp; try exact h3)) hx1
    ((hc1 2 (by decide)).trans (by rw [← hw]; sl_simp; try exact h2))
    ((hc1 19 (by decide)).trans (by rw [← hw]; sl_simp; try exact h19)) hg hpc hm $$ HR
    [F0 F8 F16 F20 F24 Hv Hsl] HW [H1 H5 H7 H8 Hs U56 U64 U72 U80 U112 U144 HG HJ HD HK]
  · unfold frameAt
    isplitr; · ipureintro; exact hfa
    isplitl [F0]; · subst hw; sl_simp; rw [h2]; iapply ptsN_mv (by bv_omega) $$ F0
    iframe
  unfold rsFrX
  iframe H1 H5 HG HJ HD HK
  isplitl [Hs U56 U64 U72 U80 U112 U144]
  · iapply vcSaved_mk; iframe Hs
    rw [← k27, ← k26, ← k25, ← k24, ← k20, ← k8]
    iframe
  iapply (slots_split_top 4 (by omega) hb).2; iframe H7
  subst hw; sl_simp; rw [h2]; iapply slots_mv (by bv_omega) $$ H8

set_option maxHeartbeats 16000000 in
/-- `4000478c`: run the JIT code `j` from `pc = 0`, then return its result or resume the loop
after a deoptimization. -/
theorem vc_enter {y g : Nat → BitVec 64} {ls : List (BitVec 64)} {n : Nat} {j : Addr}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr) (hxa : x 11 = a)
    (hy : VP x y p a fi.fc.nlocals) (hg : FKeep f g) (h10 : y 10 = j)
    (hls : ls.length = fi.fc.nlocals) (hm : ls.length + n = m) :
    ⊢ rcx pm Φ E ob p fi -∗ vcPre x f nj d m Φ p a -∗ vstk a ls -∗
      slots (a + BitVec.ofNat 64 (8 * ls.length)) n -∗ rtWorld -∗ □ jitCode p fi j -∗
      WP (AExpr.run ⟨&vm_call+0x138#64, y, g⟩) {{ Φ }} := by
  iintro #HR Hp Hv Hsl HW #Hjc
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -, #HJH, #HV⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  have hsl := hxf.sl
  have hsp := hxf.sp
  have hdd := hxf.d
  have hal := hfx.al
  have htop := hfx.top
  have hwf := hfx.wf
  have hy' := hy
  obtain ⟨h0, h3, h4, h2, h9, h19, h21, h23, k8, k20, k24, k25, k26, k27⟩ := hy'
  unfold vcPre
  icases Hp with ⟨H1, F0, F8, F16, F24, H6, Hs, Hu, H7, HG, HJ, HD, HK⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hw0 : w 0 = 0 := by rw [← hw]; sl_simp; try exact h0
  have hw3 : w 3 = gpAddr := by rw [← hw]; sl_simp; try exact h3
  have hw2 : w 2 = x 2 - 160 := by rw [← hw]; sl_simp; try exact h2
  have hw10 : w 10 = j := by rw [← hw]; sl_simp; try exact h10
  have hw11 : w 11 = x 2 - 144 := by rw [← hw]; sl_simp; rw [h2]; bv_omega
  have hw12 : w 12 = BitVec.ofNat 64 0 := by rw [← hw]; sl_simp; try rfl
  have hwL : Clobbers y w (1 :: callerSaved) := by rw [← hw]; eclobu (fun _ _ => rfl)
  have hS := osr_stk (nj := nj) hdd
  have hF : vcF = 20 := rfl
  have h24 : 24 ≤ vcW nj d := by unfold vcW vcR jcW; omega
  have hW1 : 8 * (jeW + vcW nj (d + 1)) + 160 ≤ (x 2).toNat := by omega
  obtain ⟨hs1, hs2⟩ := call_sp (k := jeW + vcW nj (d + 1)) hsp hW1
  ihave ⟨F16, F20⟩ := ptsN_84' (u := BitVec.ofNat 32 0) (v := BitVec.ofNat 32 0) (by decide)
    (by decide) $$ F16
  unfold JH
  icases HJH with ⟨-, -, #HE⟩
  iapply HE $$ %w %g %nj %d %Φ %pm %E %ob %p %fi %a %0 %ls %(List.nil) %n [] HC HΦ HRo HV Ho [] [] [F0 F8 F16 F20 F24 Hv Hsl]
    [H7] [HW HG HJ HD]
  · ipureintro
    refine ⟨hw0, hw3, ?_, ?_, hxf.nj, hdd, hw12, hal, by rw [hw11]; bv_omega, by simp; omega, by have := hfx.fits; simp; omega⟩
    · rw [hw2]; exact hs1
    · rw [hw2]; exact hs2
  · rw [hw10]; iexact Hjc
  · ileft; ipureintro; rfl
  · unfold frameAt; rw [hw11]
    isplitr; · ipureintro; exact ⟨hls, by simpa using hwf.1, by simp⟩
    iframe F0
    isplitl [F8]; · iapply ptsN_mv (by bv_omega) $$ F8
    isplitl [F16]; · iapply ptsN_mv (by bv_omega) $$ F16
    isplitl [F20]; · simp only [List.length_nil]; iapply ptsN_mv (by bv_omega) $$ F20
    isplitl [F24]
    · iapply slots_any 1; simp only [slots]; isplitl [F24]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F24
      iempintro
    simp only [List.append_nil, List.length_nil, Nat.add_zero]
    iframe
  · iapply slots_mvk (by rw [hw2]; exact osr_addr _ (by omega) hsl) hS $$ H7
  · isplitl [HW]; · iexact HW
    isplitl [HG]; · iexact HG
    iframe
  iintro %x' %f' %hc H7 Hw R
  sl_ret hw
  obtain ⟨hc, hg'⟩ := hc
  have hyx : Clobbers y x' (1 :: callerSaved) := hwL.trans (hc.mono fun _ h => List.mem_cons_of_mem _ h)
  have hfg : FKeep f f' := hg.trans hg'
  have hx'0 : x' 0 = 0 := (hyx 0 (by decide)).trans h0
  icases Hw with ⟨HW, HG, HJ, HD⟩
  ihave H7 := slots_mvk (b := x 2 - BitVec.ofNat 64 (8 * vcW nj d))
    (by first | (rw [hw2]; exact (osr_addr _ (by omega) hsl).symm) | exact (osr_addr _ (by omega) hsl).symm)
    hS.symm $$ H7
  icases R with (⟨%h10', F0, F8, F16, F24, Hs'⟩ | ⟨%h10', %pc', %ls', %st', %n', %hh, Hfa⟩)
  · sl_step Hc
    simp (config := {decide := true}) only [h10', ↓reduceIte, not_true]
    rw [hw11] at *
    iapply vc_ret0 (y := x') hxf hx0 hx3 hxa (hy.clob hyx) hfg $$ Hc [F0] [F8] [F16] [F24] [Hs'] H1 H6 Hs Hu
      H7 [HW HG HJ HD] HK
    · iexact F0
    · iapply ptsN_mv (by bv_omega) $$ F8
    · rw [show x 2 - 144 + 16 = x 2 - 128 by bv_omega]; iexact F16
    · icases F24 with ⟨%r, F24, #Hr⟩; iexists r; iframe Hr; iapply ptsN_mv (by bv_omega) $$ F24
    · iapply slots_mvk rfl (by simp; omega) $$ Hs'
    · isplitl [HW]; · iexact HW
      isplitl [HG]; · iexact HG
      iframe
  · sl_step Hc
    simp (config := {decide := true}) only [h10', ↓reduceIte, not_false_eq_true]
    iapply vc_deopt (y := x') (pc := pc') (ls := ls') (st := st') (n := n') hfx hxf hx0 hx3 hxa
      (hy.clob hyx) hfg hh.1 (by simp at hh; omega) $$ HR [Hfa] HW H1 H6 Hs Hu H7 HG HJ HD HK
    rw [← hw11]; iexact Hfa

set_option maxHeartbeats 16000000 in
/-- `40004788`: enter the function's JIT code `j` if there is any, else interpret it. -/
theorem vc_jit {y g : Nat → BitVec 64} {ls : List (BitVec 64)} {n : Nat} {j : Addr}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr) (hxa : x 11 = a)
    (hy : VP x y p a fi.fc.nlocals) (hg : FKeep f g) (h10 : y 10 = j)
    (hls : ls.length = fi.fc.nlocals) (hm : ls.length + n = m) :
    ⊢ rcx pm Φ E ob p fi -∗ vcPre x f nj d m Φ p a -∗ vstk a ls -∗
      slots (a + BitVec.ofNat 64 (8 * ls.length)) n -∗ rtWorld -∗ □ jitOk p fi j -∗
      WP (AExpr.run ⟨&vm_call+0x134#64, y, g⟩) {{ Φ }} := by
  iintro #HR Hp Hv Hsl HW #Hjo
  ihave ⟨#HC, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  have h0 := hy.h0
  sl_step Hc
  sl_cases hb
  · iapply vc_interp hfx hxf hx0 hx3 hxa hy hg hls hm $$ HR Hp Hv Hsl HW
  · iapply vc_enter hfx hxf hx0 hx3 hxa hy hg h10 hls hm $$ HR Hp Hv Hsl HW
    have hj : j ≠ 0 := by rw [← h10]; intro e; apply hb; simp [e, h0]
    iapply jitOk_code hj $$ Hjo

set_option maxHeartbeats 16000000 in
/-- `40004a08`: the call count reached `opt.jit_threshold`; compile the function if the JIT is
on and it has no code yet, then enter its code or interpret it. -/
theorem vc_tier {y g : Nat → BitVec 64} {ls : List (BitVec 64)} {n : Nat} {j : Addr}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr) (hxa : x 11 = a)
    (hy : VP x y p a fi.fc.nlocals) (hg : FKeep f g) (h10 : y 10 = j)
    (hls : ls.length = fi.fc.nlocals) (hm : ls.length + n = m) :
    ⊢ rcx pm Φ E ob p fi -∗ vcPre x f nj d m Φ p a -∗ vstk a ls -∗
      slots (a + BitVec.ofNat 64 (8 * ls.length)) n -∗ rtWorld -∗ □ jitOk p fi j -∗
      WP (AExpr.run ⟨&vm_call+0x3b4#64, y, g⟩) {{ Φ }} := by
  iintro #HR Hp Hv Hsl HW #Hjo
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -, #HJH, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpa := objAt_al $$ Ho
  have hsl := hxf.sl
  have hsp := hxf.sp
  have h24 : 20 + jcW ≤ vcW nj d := by unfold vcW vcR jcW; omega
  have hy' := hy
  obtain ⟨h0, h3, h4, h2, h9, h19, h21, h23, k8, k20, k24, k25, k26, k27⟩ := hy'
  ihave #O0 := vmRo_b 0 (by decide) $$ HRo
  sl_step Hc with O0
  try any_goals (rw [h19]; bv_omega)
  sl_step Hc
  sl_regs w1 hw1
  have hy1 : VP x w1 p a fi.fc.nlocals := hy.clob (by rw [← hw1]; eclobu (fun _ _ => rfl))
  have h1_10 : w1 10 = j := by rw [← hw1]; sl_simp; exact h10
  sl_cases hb
  · iapply vc_jit hfx hxf hx0 hx3 hxa hy1 hg h1_10 hls hm $$ HR Hp Hv Hsl HW Hjo
  ihave ⟨Hb, Hcl⟩ := rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j0, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hj, Hjo0, Hn, #Hcs⟩
  sl_step Hc with Hn
  try any_goals (rw [hy1.h23]; try bv_omega)
  sl_step Hc
  sl_regs w2 hw2
  have hy2 : VP x w2 p a fi.fc.nlocals := hy1.clob (by rw [← hw2]; eclobu (fun _ _ => rfl))
  have h2_10 : w2 10 = j := by rw [← hw2]; sl_simp; exact h1_10
  ihave HW := Hcl $$ [Hfb Hca Hlo Hde Hj Hjo0 Hn]
  · iexists fb, calls, loops, deopts, j0, nb; iframe; isplitr; · ipureintro; exact hfb
    iexact Hcs
  sl_cases hb
  · iapply vc_jit hfx hxf hx0 hx3 hxa hy2 hg h2_10 hls hm $$ HR Hp Hv Hsl HW Hjo
  sl_step Hc
  sl_cases hb
  · iapply vc_enter hfx hxf hx0 hx3 hxa hy2 hg h2_10 hls hm $$ HR Hp Hv Hsl HW
    have hj : j ≠ 0 := by rw [← h2_10]; intro e; apply hb; simp [e, hy2.h0]
    iapply jitOk_code hj $$ Hjo
  have hd0 : fi.fc.depthAt 0 = ((0 : Nat) : Int) := hfx.wf.1
  have hpc0 := depth_pc hd0
  unfold vcPre
  icases Hp with ⟨H1, F0, F8, F16, F24, H6, Hs, Hu, H7, HG, HJ, HD, HK⟩
  ihave ⟨H7, Hst⟩ := (slots_split_top jcW (by unfold vcF at *; omega) (jc_addr _ h24 hsl)).1 $$ H7
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hw0 : w 0 = 0 := by rw [← hw]; sl_simp; exact hy2.h0
  have hw2 : w 2 = x 2 - 160 := by rw [← hw]; sl_simp; exact hy2.h2
  have hwL : Clobbers w2 w (1 :: callerSaved) := by rw [← hw]; eclobu (fun _ _ => rfl)
  obtain ⟨hs1, hs2⟩ := call_sp (k := jcW) hsp (by unfold jcW at *; omega)
  unfold JH
  icases HJH with ⟨#HJC, -, -⟩
  iapply HJC $$ %w %g %nj %Φ %pm %E %ob %p %fi [] HC HΦ HRo Ho [Hst] HW HG HJ
  · ipureintro
    refine ⟨hw0, ?_, by rw [hw2]; exact hs1, by rw [hw2]; exact hs2, ?_, hxf.nj⟩
    · rw [← hw]; sl_simp; exact hy2.h3
    · rw [← hw]; sl_simp; exact hy2.h23
  · iapply slots_mv (by rw [hw2]) $$ Hst
  iintro %x' %f' %hc #Hjo' Hst HW HG HJ
  sl_ret hw
  obtain ⟨hc, hg'⟩ := hc
  have hyx : Clobbers w2 x' (1 :: callerSaved) := hwL.trans (hc.mono fun _ h => List.mem_cons_of_mem _ h)
  have hfg : FKeep f f' := hg.trans hg'
  have hy3 : VP x x' p a fi.fc.nlocals := hy2.clob hyx
  ihave H7 := (slots_split_top jcW (by unfold vcF at *; omega) (jc_addr _ h24 hsl)).2 $$ [H7 Hst]
  · iframe H7; iapply slots_mv (by rw [hw2]) $$ Hst
  ihave ⟨%j1, Hj, -, Hcl⟩ := rtWorld_jit $$ Ho HW
  sl_step Hc with Hj
  try any_goals (rw [hy3.h23])
  try any_goals bv_omega
  ihave HW := Hcl $$ Hj Hjo'
  sl_step Hc
  sl_regs z hz
  have hy4 : VP x z p a fi.fc.nlocals := by
    rw [← hz]; first | exact hy3 | exact hy3.clob (by eclobu (fun _ _ => rfl))
  have hz10 : z 10 = x' 10 := by rw [← hz]; try sl_simp
  sl_cases hb
  · have hj : z 10 ≠ 0 := by intro e; apply hb; simp [e, hy4.h0]
    ihave #Hjc := jitOk_code hj $$ Hjo'
    iapply vc_enter hfx hxf hx0 hx3 hxa hy4 hfg rfl hls hm $$ HR [H1 F0 F8 F16 F24 H6 Hs Hu H7 HG HJ HD HK]
      Hv Hsl HW Hjc
    unfold vcPre; iframe
  unfold vcSu
  icases Hu with ⟨⟨%u56, U56⟩, ⟨%u64, U64⟩, ⟨%u72, U72⟩, ⟨%u80, U80⟩, ⟨%u112, U112⟩, ⟨%u144, U144⟩⟩
  have hz2 := hy4.h2
  sl_step Hc with U144
  try any_goals (first | (rw [hz2]; bv_omega) | bv_omega)
  sl_step Hc with U112
  try any_goals (first | (rw [hz2]; bv_omega) | bv_omega)
  sl_step Hc with U80
  try any_goals (first | (rw [hz2]; bv_omega) | bv_omega)
  sl_step Hc with U72
  try any_goals (first | (rw [hz2]; bv_omega) | bv_omega)
  sl_step Hc with U64
  try any_goals (first | (rw [hz2]; bv_omega) | bv_omega)
  sl_step Hc with U56
  try any_goals (first | (rw [hz2]; bv_omega) | bv_omega)
  ihave ⟨Hb, Hcl⟩ := rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j0, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hj, Hjo0, Hn, #Hcs⟩
  sl_step Hc
  sl_step Hc with Hn
  try any_goals (rw [hy4.h23]; try bv_omega)
  sl_step Hc
  sl_regs v hv
  ihave HW := Hcl $$ [Hfb Hca Hlo Hde Hj Hjo0 Hn]
  · iexists fb, calls, loops, deopts, j0, _; iframe; isplitr; · ipureintro; exact hfb
    iexact Hcs
  have hy5 : VP x v p a fi.fc.nlocals := hy4.clob (by rw [← hv]; eclobu (fun _ _ => rfl))
  obtain ⟨-, -, -, -, -, -, -, -, k8', k20', k24', k25', k26', k27'⟩ := hy4
  ihave ⟨F16, F20⟩ := ptsN_84' (u := BitVec.ofNat 32 0) (v := BitVec.ofNat 32 0) (by decide)
    (by decide) $$ F16
  iapply vc_resume (y := v) (pc := 0) (ls := ls) (st := []) (n := n) hfx hxf hx0 hx3 hxa hy5.h0 hy5.h3
    hy5.h4 hy5.h2 hy5.h19 hfg hpc0 (by simp; omega) $$ HR [F0 F8 F16 F20 F24 Hv Hsl] HW
    [H1 H6 H7 Hs U56 U64 U72 U80 U112 U144 HG HJ HD HK]
  · unfold frameAt
    isplitr; · ipureintro; exact ⟨hls, by simpa using hd0, by simp⟩
    iframe F0
    isplitl [F8]; · iapply ptsN_mv (by bv_omega) $$ F8
    isplitl [F16]; · iapply ptsN_mv (by bv_omega) $$ F16
    isplitl [F20]; · simp only [List.length_nil]; iapply ptsN_mv (by bv_omega) $$ F20
    isplitl [F24]
    · iapply slots_any 1; simp only [slots]; isplitl [F24]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F24
      iempintro
    simp only [List.append_nil, List.length_nil, Nat.add_zero]
    iframe
  unfold rsFrX
  iframe H1 H6 H7 HG HJ HD HK
  iapply vcSaved_mk; iframe Hs
  rw [← k27', ← k26', ← k25', ← k24', ← k20', ← k8']
  iframe

theorem valOk_undef : ⊢ valOk undefV := by
  unfold valOk; iright; ileft; ipureintro; unfold IsSpecial ptrMask undefV; constructor <;> decide

set_option maxHeartbeats 16000000 in
/-- The loop at `40004734` filling `k + 1` words from `c` with `undefined`. -/
theorem vc_fill {f : Nat → BitVec 64} {Φ : Byte → IP} :
    ∀ (k : Nat) (y : Nat → BitVec 64) (c : Addr), y 0 = 0 → y 15 = c →
      y 14 = c + BitVec.ofNat 64 (8 * (k + 1)) → y 13 = undefV → c.toNat % 8 = 0 → c.toNat + 8 * (k + 1) < 2 ^ 64 →
      ⊢ textCode -∗ slots c (k + 1) -∗
        (∀ y', ⌜(∀ j, j ≠ 15 → y' j = y j) ∧ y' 15 = y 14⌝ -∗ vstk c (List.replicate (k + 1) undefV) -∗
          WP (AExpr.run ⟨&vm_call+0xec#64, y', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&vm_call+0xe0#64, y, f⟩) {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro y c h0 h15 h14 h13 hal hc
    iintro #Hc Hs K
    ihave ⟨⟨%w, H⟩, -⟩ := slots_succ.1 $$ Hs
    sl_step Hc with H
    try any_goals (rw [h15]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_cases hb
    · exfalso; apply hb; sl_simp; rw [h15, h14]; try bv_omega
    · sl_regs w hw
      iapply K $$ %w %⟨fun j hj => by rw [← hw]; simp (disch := omega) only [updX_ne],
        by rw [← hw]; sl_simp; rw [h15, h14]; try bv_omega⟩
      simp only [List.replicate, vstk]
      isplitl [H]; · rw [← h13]; iexact H
      isplitl; · iapply valOk_undef
      iempintro
  | succ k IH =>
    intro y c h0 h15 h14 h13 hal hc
    iintro #Hc Hs K
    ihave ⟨⟨%w, H⟩, Hs⟩ := slots_succ.1 $$ Hs
    sl_step Hc with H
    try any_goals (rw [h15]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_cases hb
    · sl_regs w hw
      iapply IH w (c + 8) (by rw [← hw]; sl_simp; try exact h0) (by rw [← hw]; sl_simp; try rw [h15]; try rfl)
        (by rw [← hw]; sl_simp; rw [h14]; try bv_omega) (by rw [← hw]; sl_simp; exact h13) (by bv_omega)
        (by bv_omega)
        $$ Hc Hs
      iintro %y' %⟨hy, hy15⟩ Hv
      iapply K $$ %y' %⟨fun j hj => by rw [hy j hj, ← hw]; simp (disch := omega) only [updX_ne],
        by rw [hy15, ← hw]; sl_simp⟩
      simp only [List.replicate, vstk]
      isplitl [H]; · rw [← h13]; iexact H
      isplitr [Hv]; · iapply valOk_undef
      iexact Hv
    · exfalso; apply hb; sl_simp; rw [h15, h14]; try bv_omega

/-- `"RangeError: Maximum call stack size exceeded"` -/
def ovfMsg : List Byte := sb "RangeError: Maximum call stack size exceeded"

omit G HG in
theorem ovf_img : (postText.drop 1780).take (ovfMsg.length + 1) = ovfMsg ++ [0] := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- `40005068`: the call stack overflowed: a `RangeError`. Never returns. -/
theorem vc_ovf {y g : Nat → BitVec 64} (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
    (hsp : (y 2).toNat % 16 = 0) (hsl : 1360 ≤ (y 2).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ vcSu (y 2) -∗ word8 (y 2 + 120) -∗ word8 (y 2 + 96) -∗
      slots (y 2 - 1360) 170 -∗ rtWorld -∗ WP (AExpr.run ⟨&vm_call+0xa14#64, y, g⟩) {{ Φ }} := by
  unfold vcSu
  iintro #HC #HΦ ⟨⟨%u0, H0⟩, ⟨%u1, H1⟩, ⟨%u2, H2⟩, ⟨%u3, H3⟩, ⟨%u4, H4⟩, ⟨%u5, H5⟩⟩ ⟨%u6, H6⟩
    ⟨%u7, H7⟩ Hl HW
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
  ihave ⟨%os, Hos, HS, -, -, -, Hbn, Hd, -⟩ := rtWorld_open.1 $$ HW
  ihave HM := roImg_str (pm := pm) 1780 _ ovf_img (by decide) $$ HI
  sl_step Hc
  sl_step Hc
  sl_step Hc with H5
  sl_step Hc with H6
  sl_step Hc with H4
  sl_step Hc with H7
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc with H0
  try any_goals bv_omega
  sl_step Hc
  sl_regs v hv
  iapply js_error_lit (x := v) (fs := ovfMsg) (by subst hv; sl_simp; try exact hy0)
    (by subst hv; sl_simp; exact hy3) (by subst hv; sl_simp; exact hsp)
    (by subst hv; sl_simp; exact hsl) hpm hpm
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    $$ Hc HF HR [Hl] Hos HS [HM] Hbn Hd HΦ
  · subst hv; sl_simp; iexact Hl
  · subst hv; sl_simp; iexact HM

def nfnPre : List Byte := sb "TypeError: "
def nfnPost : List Byte := sb " is not a function"

omit G HG in
theorem nfn_img : (postText.drop 1748).take ((nfnPre ++ 37 :: 115 :: nfnPost).length + 1) =
    (nfnPre ++ 37 :: 115 :: nfnPost) ++ [0] := by
  decide +kernel

omit G HG in
theorem nfn_fmt (a : Addr) (args : List (BitVec 64)) (s : List Byte) {dq : DFrac} {pm : Perm}
    (ha : a ≠ 0) (hpm : pm.r = true) (h0 : 0 ∉ s) :
    FmtS (nfnPre ++ 37 :: 115 :: nfnPost) (a :: args) [⟨a, dq, pm, s⟩]
      (nfnPre.length + (s.length + (nfnPost.length + 0))) := by
  have hp : parseDir (115#8 :: nfnPost) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := nfnPost } := by rfl
  refine FmtS.lits _ (by decide +kernel) ?_
  refine (show [(⟨a, dq, pm, s⟩ : StrR)] = [⟨a, dq, pm, s⟩] ++ [] from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, hp, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpm]
    exact ⟨ha, fun _ => h0⟩
  · simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
    exact FmtS.lits nfnPost (by decide +kernel) (FmtS.nil _)

set_option maxHeartbeats 4000000 in
/-- `40005094`: calling a non-function: a `TypeError`. Never returns. -/
theorem vc_tyerr {y g : Nat → BitVec 64} (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
    (hsp : (y 2).toNat % 16 = 0) (hsl : 1360 ≤ (y 2).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (y 10) -∗ vcSu (y 2) -∗ word8 (y 2 + 128) -∗
      word8 (y 2 + 120) -∗ word8 (y 2 + 104) -∗ word8 (y 2 + 96) -∗
      slots (y 2 - 1360) 170 -∗ rtWorld -∗ WP (AExpr.run ⟨&vm_call+0xa40#64, y, g⟩) {{ Φ }} := by
  unfold vcSu
  iintro #HC #HΦ #Hv ⟨⟨%u0, H0⟩, ⟨%u1, H1⟩, ⟨%u2, H2⟩, ⟨%u3, H3⟩, ⟨%u4, H4⟩, ⟨%u5, H5⟩⟩
    ⟨%u6, H6⟩ ⟨%u7, H7⟩ ⟨%u8, H8⟩ ⟨%u9, H9⟩ Hl HW
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
  ihave ⟨%os, Hos, HS, -, -, -, Hbn, Hd, -⟩ := rtWorld_open.1 $$ HW
  ihave #HM := roImg_str (pm := pm) 1748 _ nfn_img (by decide) $$ HI
  sl_step Hc with H5
  sl_step Hc with H6
  sl_step Hc with H7
  sl_step Hc with H4
  sl_step Hc with H8
  sl_step Hc with H9
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc with H0
  try any_goals bv_omega
  sl_step Hc
  iapply type_name_spec (by sl_simp; try exact hy0) $$ HC [Hv]
  · sl_simp; iexact Hv
  iintro %x' %hc #HT
  have h2 : x' 2 = y 2 := by rw [hc 2 (by decide)]; sl_simp
  have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hy0
  have h3 : x' 3 = gpAddr := by rw [hc 3 (by decide)]; sl_simp; exact hy3
  sl_simp
  try simp only [BitVec.reduceAnd]
  ihave ⟨%s, %⟨ha, h37, hsl'⟩, %h0s, HT⟩ := (show tyName pm (x' 10) ⊢ iprop(∃ s, ⌜x' 10 ≠ 0 ∧ 37 ∉ s ∧
    s.length < 2 ^ 32⌝ ∗ ⌜0 ∉ s⌝ ∗ bytesQ (x' 10) .discard pm (s ++ [0])) from .rfl) $$ HT
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply js_error_spec (ss := [⟨x' 10, .discard, pm, s⟩]) (fs := nfnPre ++ 37 :: 115 :: nfnPost)
    (by sl_simp; try exact h0) (by sl_simp; exact h3)
    (by sl_simp; rw [h2]; exact hsp) (by sl_simp; rw [h2]; exact hsl) hpm hpm (by decide +kernel)
    (by decide +kernel) ⟨_, by sl_simp; exact nfn_fmt _ _ s ha hpm h0s, by
      simp only [nfnPre, nfnPost, sb]; simp; omega⟩
    $$ Hc HF HR [Hl] Hos HS [HM] [HT] Hbn Hd HΦ
  · sl_simp; rw [h2]; iexact Hl
  · sl_simp; iexact HM
  · simp only [strsAt]; isplitl; · iexact HT
    iempintro

omit G HG in
theorem lo32_ofNat (c : Nat) : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 c) = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq; simp; try omega

omit G HG in
theorem ofNat_shl3 {c : Nat} (h : c < 2 ^ 60) : BitVec.ofNat 64 c <<< 3#6 = BitVec.ofNat 64 (8 * c) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G HG in
theorem fill_c (c : Nat) (h : c < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 c)) <<< 3#6 = BitVec.ofNat 64 (8 * c) := by
  rw [lo32_ofNat, sext32_small h, ofNat_shl3 (by omega)]

omit G HG in
theorem fill_L16 (u v : BitVec 16) (h : u ≤ v) :
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (v.setWidth 64) - BitVec.extractLsb' 0 32 (u.setWidth 64))
        <<< 32#6 >>> 32#6 + BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (u.setWidth 64))) <<< 3#6 =
      v.setWidth 64 <<< 3#6 := by
  bv_decide

omit G HG in
theorem fill_L (c L : Nat) (h : c ≤ L) (hL : L < 2 ^ 16) :
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 L) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 c))
        <<< 32#6 >>> 32#6 + BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 c))) <<< 3#6 =
      BitVec.ofNat 64 (8 * L) := by
  have ec : BitVec.ofNat 64 c = (BitVec.ofNat 16 c).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have eL : BitVec.ofNat 64 L = (BitVec.ofNat 16 L).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hu : BitVec.ofNat 16 c ≤ BitVec.ofNat 16 L := by
    rw [BitVec.le_def]; simp; omega
  rw [ec, eL, fill_L16 _ _ hu, ← eL, ofNat_shl3 (by omega)]

omit G HG in
theorem sext_lo32 (v : BitVec 64) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 v)) =
      BitVec.extractLsb' 0 32 v := by
  bv_decide

set_option maxHeartbeats 16000000 in
/-- `40004740`: fill in the frame, bump `call_depth` and the call count, and tier up or
enter the function. -/
theorem vc_cnt {y g : Nat → BitVec 64} {ls : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr) (hxa : x 11 = a)
    (h0 : y 0 = 0) (h3 : y 3 = gpAddr) (h4 : Clobbers x y loopRegs) (h2 : y 2 = x 2 - 160)
    (h9 : y 9 = a) (h11 : y 11 = BitVec.ofNat 64 d) (h21 : y 21 = BitVec.ofNat 64 fi.fc.nlocals)
    (h23 : y 23 = p) (k8 : y 8 = x 8) (k20 : y 20 = x 20) (k24 : y 24 = x 24) (k25 : y 25 = x 25)
    (k26 : y 26 = x 26) (k27 : y 27 = x 27) (hg : FKeep f g)
    (hls : ls.length = fi.fc.nlocals) (hm : ls.length + n = m) :
    ⊢ rcx pm Φ E ob p fi -∗ slots (x 2 - 160) 2 -∗ word8 (x 2 - 144) -∗ word8 (x 2 - 136) -∗
      word8 (x 2 - 128) -∗ word8 (x 2 - 120) -∗ slots (x 2 - 112) 1 -∗ vcSv (x 2 - 160) x -∗
      vcSu (x 2 - 160) -∗ slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) -∗
      globalsInv -∗ joinSt nj -∗ cdIs d -∗ vcK x f nj d m Φ -∗ vstk a ls -∗
      slots (a + BitVec.ofNat 64 (8 * ls.length)) n -∗ rtWorld -∗
      WP (AExpr.run ⟨&vm_call+0xec#64, y, g⟩) {{ Φ }} := by
  iintro #HR H1 ⟨%u0, F0⟩ ⟨%u8, F8⟩ ⟨%u16, F16⟩ ⟨%u24, F24⟩ H6 Hs Hu H7 HG HJ HD HK Hv Hsl HW
  ihave ⟨#HC, -, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpa := objAt_al $$ Ho
  have hsl := hxf.sl
  have hsp := hxf.sp
  have hdl := hxf.d
  have h24 : 24 ≤ vcW nj d := by unfold vcW vcR jcW; omega
  ihave ⟨Hb, Hcl⟩ := rtWorld_fn $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j0, %nb, %hfb, Hfb, Hca, Hlo, Hde, Hj, #Hjo, Hn, #Hcs⟩
  ihave ⟨%th, #Th⟩ := vmRo_w4 4 (by decide) $$ HRo
  ihave HD := (show cdIs d ⊢ ptsN cdA (.own 1) rwPerm 4 (BitVec.ofNat 32 d) from .rfl) $$ HD
  sl_step Hc with Hca
  try any_goals (rw [h23]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Th
  try any_goals bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with F24
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with F0
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with F8
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with F16
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with HD
  sl_step Hc
  sl_step Hc with Hca
  try any_goals (rw [h23]; bv_omega)
  sl_step Hc with Hj
  try any_goals (rw [h23]; bv_omega)
  ihave HW := Hcl $$ [Hfb Hca Hlo Hde Hj Hn]
  · iexists fb, _, loops, deopts, j0, nb; iframe; isplitr; · ipureintro; exact hfb
    isplitr; · iexact Hjo
    iexact Hcs
  have hd1 : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 11 + 1#64))) =
      BitVec.ofNat 32 (d + 1) := by
    rw [sext_lo32, h11]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    omega
  rw [hd1]
  ihave HD := (show ptsN cdA (.own 1) rwPerm 4 (BitVec.ofNat 32 (d + 1)) ⊢ cdIs (d + 1) from .rfl) $$ HD
  rw [h23, h9, show (18446744073709551613#64 <<< 49#6 + 3#64) = undefV by decide]
  sl_step Hc
  sl_cases hb
  all_goals
    sl_regs w hw
    have hy : VP x w p a fi.fc.nlocals := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← hw] <;> sl_simp
      all_goals first | assumption | (lclob h4) | rfl
    have hw10 : w 10 = j0 := by rw [← hw]; sl_simp
    first
      | iapply vc_tier hfx hxf hx0 hx3 hxa hy hg hw10 hls hm $$ HR
          [H1 F0 F8 F16 F24 H6 Hs Hu H7 HG HJ HD HK] Hv Hsl HW Hjo
      | iapply vc_jit hfx hxf hx0 hx3 hxa hy hg hw10 hls hm $$ HR
          [H1 F0 F8 F16 F24 H6 Hs Hu H7 HG HJ HD HK] Hv Hsl HW Hjo
    unfold vcPre; iframe

theorem vstk_args {b : Addr} (vs : List (BitVec 64)) (c n : Nat) (hc : c ≤ vs.length) :
    vstk b vs ∗ slots (b + BitVec.ofNat 64 (8 * vs.length)) n ⊢
      vstk b (vs.take c) ∗ slots (b + BitVec.ofNat 64 (8 * c)) (vs.length - c + n) := by
  have e := vstk_add (vs.take c) (vs.drop c) b
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hc] at e
  iintro ⟨Hv, Hs⟩
  ihave ⟨H1, H2⟩ := e.1 $$ Hv
  ihave H2 := vstk_slots _ _ $$ H2
  iframe H1
  iapply (slots_split (b := b + BitVec.ofNat 64 (8 * vs.length)) (vs.length - c) n
    (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega)).2
  iframe Hs
  iapply slots_mvk rfl (by simp) $$ H2

set_option maxHeartbeats 16000000 in
/-- `40004700`: `c = min(argc, nparams)` arguments become locals; fill the rest with
`undefined`. -/
theorem vc_args {y g : Nat → BitVec 64} {vs : List (BitVec 64)} {n c : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr) (hxa : x 11 = a)
    (h0 : y 0 = 0) (h3 : y 3 = gpAddr) (h4 : Clobbers x y loopRegs) (h2 : y 2 = x 2 - 160)
    (h9 : y 9 = a) (h11 : y 11 = BitVec.ofNat 64 d) (h13 : y 13 = BitVec.ofNat 64 c)
    (h14 : y 14 = BitVec.ofNat 64 fi.fc.nlocals) (h21 : y 21 = BitVec.ofNat 64 fi.fc.nlocals)
    (h23 : y 23 = p) (k8 : y 8 = x 8) (k20 : y 20 = x 20) (k24 : y 24 = x 24) (k25 : y 25 = x 25)
    (k26 : y 26 = x 26) (k27 : y 27 = x 27) (hg : FKeep f g)
    (hcL : c ≤ fi.fc.nlocals) (hcv : c ≤ vs.length) (hm : vs.length + n = m) :
    ⊢ rcx pm Φ E ob p fi -∗ slots (x 2 - 160) 2 -∗ word8 (x 2 - 144) -∗ word8 (x 2 - 136) -∗
      word8 (x 2 - 128) -∗ word8 (x 2 - 120) -∗ slots (x 2 - 112) 1 -∗ vcSv (x 2 - 160) x -∗
      vcSu (x 2 - 160) -∗ slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) -∗
      globalsInv -∗ joinSt nj -∗ cdIs d -∗ vcK x f nj d m Φ -∗ vstk a vs -∗
      slots (a + BitVec.ofNat 64 (8 * vs.length)) n -∗ rtWorld -∗
      WP (AExpr.run ⟨&vm_call+0xac#64, y, g⟩) {{ Φ }} := by
  iintro #HR H1 F0 F8 F16 F24 H6 Hs Hu H7 HG HJ HD HK Hv Hsl HW
  ihave ⟨#HC, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  have hwf := hfx.wf
  have hnl : fi.fc.nlocals < 2 ^ 16 := by have := hwf.2.2.1; omega
  have hfits := hfx.fits
  have htop := hfx.top
  have hE := hfx.E38
  have hal := hfx.al
  ihave ⟨Hv, Hsl⟩ := vstk_args (b := a) vs c n hcv $$ [Hv Hsl]
  · iframe
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · have hcL' : c = fi.fc.nlocals := by
      apply Nat.le_antisymm hcL; rw [h13, h14] at hb; sl_simp at hb
      rw [lo32_ofNat, sext32_small (by omega)] at hb
      simp [BitVec.slt, BitVec.toInt, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show fi.fc.nlocals < 2 ^ 64 by omega)] at hb
      omega
    sl_regs w hw
    iapply vc_cnt (ls := vs.take c) (n := vs.length - c + n) hfx hxf hx0 hx3 hxa
      (by rw [← hw]; sl_simp; try exact h0) (by rw [← hw]; sl_simp; exact h3) (by rw [← hw]; lclob h4)
      (by rw [← hw]; sl_simp; exact h2) (by rw [← hw]; sl_simp; exact h9)
      (by rw [← hw]; sl_simp; exact h11) (by rw [← hw]; sl_simp; exact h21)
      (by rw [← hw]; sl_simp; exact h23) (by rw [← hw]; sl_simp; exact k8)
      (by rw [← hw]; sl_simp; exact k20) (by rw [← hw]; sl_simp; exact k24)
      (by rw [← hw]; sl_simp; exact k25) (by rw [← hw]; sl_simp; exact k26)
      (by rw [← hw]; sl_simp; exact k27) hg (by simp; omega) (by simp; omega)
      $$ HR H1 F0 F8 F16 F24 H6 Hs Hu H7 HG HJ HD HK Hv [Hsl] HW
    iapply slots_mv (by simp; rw [Nat.min_eq_left hcv]) $$ Hsl
  have hcl : c < fi.fc.nlocals := by
    rw [h13, h14] at hb; sl_simp at hb
    rw [lo32_ofNat, sext32_small (by omega)] at hb
    simp [BitVec.slt, BitVec.toInt, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show fi.fc.nlocals < 2 ^ 64 by omega)] at hb
    omega
  iterate 11 sl_step Hc
  sl_regs w hw
  have e15 := fill_c c (by omega)
  have e14 := fill_L c fi.fc.nlocals (Nat.le_of_lt hcl) hnl
  rw [← h13] at e15; rw [← h13, ← h14] at e14
  simp only [e15, e14] at hw
  have hw4 : Clobbers x w loopRegs := by rw [← hw]; lclob h4
  ihave Hsl := slots_mvk (b := a + BitVec.ofNat 64 (8 * c)) rfl
    (show vs.length - c + n = (fi.fc.nlocals - c - 1 + 1) + (vs.length + n - fi.fc.nlocals) by omega) $$ Hsl
  ihave ⟨Hf, Hsl⟩ := (slots_split (b := a + BitVec.ofNat 64 (8 * fi.fc.nlocals)) (fi.fc.nlocals - c - 1 + 1)
    (vs.length + n - fi.fc.nlocals) (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega)).1 $$ Hsl
  iapply vc_fill (fi.fc.nlocals - c - 1) w (a + BitVec.ofNat 64 (8 * c))
    (by rw [← hw]; sl_simp; try exact h0) (by rw [← hw]; sl_simp; rw [h9])
    (by rw [← hw]; sl_simp; rw [h9, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega)
    (by rw [← hw]; sl_simp; try rfl) (by bv_omega) (by bv_omega) $$ Hc Hf
  iintro %y' %⟨hy', hy15⟩ Hfv
  have hyw : ∀ j, j ≠ 15 → y' j = w j := hy'
  have hy4 : Clobbers x y' loopRegs := fun j hj =>
    (hy' j (fun e => hj (e ▸ by decide))).trans (hw4 j hj)
  ihave Hv := (vstk_split (a := a) (b := a + BitVec.ofNat 64 (8 * c)) (vs.take c)
    (List.replicate (fi.fc.nlocals - c - 1 + 1) undefV) (by simp [Nat.min_eq_left hcv])).2 $$ [Hv Hfv]
  · iframe
  iapply vc_cnt (ls := vs.take c ++ List.replicate (fi.fc.nlocals - c - 1 + 1) undefV)
      (n := vs.length + n - fi.fc.nlocals) hfx hxf hx0 hx3 hxa
      (by rw [hyw 0 (by decide), ← hw]; sl_simp; try exact h0)
      (by rw [hyw 3 (by decide), ← hw]; sl_simp; exact h3) hy4
      (by rw [hyw 2 (by decide), ← hw]; sl_simp; exact h2)
      (by rw [hyw 9 (by decide), ← hw]; sl_simp; exact h9)
      (by rw [hyw 11 (by decide), ← hw]; sl_simp; exact h11)
      (by rw [hyw 21 (by decide), ← hw]; sl_simp; exact h21)
      (by rw [hyw 23 (by decide), ← hw]; sl_simp; exact h23)
      (by rw [hyw 8 (by decide), ← hw]; sl_simp; exact k8)
      (by rw [hyw 20 (by decide), ← hw]; sl_simp; exact k20)
      (by rw [hyw 24 (by decide), ← hw]; sl_simp; exact k24)
      (by rw [hyw 25 (by decide), ← hw]; sl_simp; exact k25)
      (by rw [hyw 26 (by decide), ← hw]; sl_simp; exact k26)
      (by rw [hyw 27 (by decide), ← hw]; sl_simp; exact k27) hg
      (by simp [Nat.min_eq_left hcv]; omega) (by simp [Nat.min_eq_left hcv]; omega)
      $$ HR H1 F0 F8 F16 F24 H6 Hs Hu H7 HG HJ HD HK Hv [Hsl] HW
  iapply slots_mv (by simp [Nat.min_eq_left hcv]; congr 2; omega) $$ Hsl

omit HG in
theorem vmRo_E {E : Addr} {ob : List Byte} :
    vmRo E ob ⊢ ⌜E.toNat ≤ 2 ^ 38⌝ ∗ ptsN vmEndA .discard rwPerm 8 E := by
  unfold vmRo; iintro ⟨%h, H, -⟩; iframe H; ipureintro; exact h.2.2.2.1

set_option maxHeartbeats 4000000 in
theorem vc_ovf' {y g : Nat → BitVec 64} (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * vcW nj d ≤ (x 2).toNat)
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy2 : y 2 = x 2 - 160) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ vcSu (x 2 - 160) -∗ word8 (x 2 - 160 + 120) -∗ word8 (x 2 - 160 + 96) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) -∗ rtWorld -∗
      WP (AExpr.run ⟨&vm_call+0xa14#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ Hu S120 S96 H7 HW
  have hw : 190 ≤ vcW nj d := by unfold vcW vcR; omega
  ihave ⟨-, Hs⟩ := (slots_split_top 170 (by unfold vcF; omega) (b := x 2 - 160 - 1360)
    (by unfold vcF; bv_omega)).1 $$ H7
  iapply vc_ovf (y := y) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega) $$ HC HΦ [Hu] [S120]
    [S96] [Hs] HW
  · rw [hy2]; iexact Hu
  · rw [hy2]; iexact S120
  · rw [hy2]; iexact S96
  · rw [hy2]; iexact Hs

set_option maxHeartbeats 16000000 in
/-- `400046b4`: calling a bytecode function: check the VM and native stacks, save registers,
and set up the arguments. -/
theorem vc_fn {y g : Nat → BitVec 64} {vs : List (BitVec 64)} {n : Nat}
    (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr) (hxa : x 11 = a) (hsp : (x 2).toNat % 16 = 0)
    (hsl : 8 * vcW nj d ≤ (x 2).toNat) (hnj : nj ≤ 1000) (hd : d ≤ 20000) (hvl : vs.length < 2 ^ 31)
    (hal : a.toNat % 8 = 0) (htop : a.toNat + 8 * m = E.toNat) (hm : vs.length + n = m)
    (h0 : y 0 = 0) (h3 : y 3 = gpAddr) (h2 : y 2 = x 2 - 160) (h9 : y 9 = a) (h11 : y 11 = a)
    (h12 : y 12 = BitVec.ofNat 64 vs.length) (h23 : y 23 = p)
    (hk : Clobbers x y (2 :: 9 :: 23 :: callerSaved)) (hg : FKeep f g) :
    ⊢ rcx pm Φ E ob p fi -∗ slots (x 2 - 160) 2 -∗ word8 (x 2 - 144) -∗ word8 (x 2 - 136) -∗
      word8 (x 2 - 128) -∗ word8 (x 2 - 120) -∗ slots (x 2 - 112) 1 -∗ vcSu (x 2 - 160) -∗
      word8 (x 2 - 160 + 96) -∗ word8 (x 2 - 160 + 104) -∗ word8 (x 2 - 160 + 120) -∗
      word8 (x 2 - 160 + 128) -∗ ptsN (x 2 - 160 + 88) (.own 1) rwPerm 8 (x 23) -∗
      ptsN (x 2 - 160 + 136) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 160 + 152) (.own 1) rwPerm 8 (x 1) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * vcW nj d)) (vcW nj d - vcF) -∗
      globalsInv -∗ joinSt nj -∗ cdIs d -∗ vcK x f nj d m Φ -∗ vstk a vs -∗
      slots (a + BitVec.ofNat 64 (8 * vs.length)) n -∗ rtWorld -∗
      WP (AExpr.run ⟨&vm_call+0x60#64, y, g⟩) {{ Φ }} := by
  iintro #HR H1 F0 F8 F16 F24 H6 Hu ⟨%u96, S96⟩ ⟨%u104, S104⟩ ⟨%u120, S120⟩ ⟨%u128, S128⟩ S88 S136
    S152 H7 HG HJ HD HK Hv Hsl HW
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpa := objAt_al $$ Ho
  ihave %hfn := objAt_fn $$ Ho
  ihave ⟨-, #P16, #P20, #P24, -, -⟩ := fn_cells $$ Ho
  ihave ⟨%hE, #HE⟩ := vmRo_E $$ HRo
  have hwf := hfn.1
  have hnl : fi.fc.nlocals < 2 ^ 16 := by have := hwf.2.2.1; omega
  have hms : fi.fc.maxStack < 2 ^ 16 := by have := hwf.2.2.2.1; omega
  have hnp := hfn.2.1
  have k21 : y 21 = x 21 := hk 21 (by decide)
  have k18 : y 18 = x 18 := hk 18 (by decide)
  have k19 : y 19 = x 19 := hk 19 (by decide)
  have k22 : y 22 = x 22 := hk 22 (by decide)
  sl_step Hc with P20
  try any_goals (rw [h23]; bv_omega)
  sl_step Hc with P24
  try any_goals (rw [h23]; bv_omega)
  sl_step Hc with HE
  sl_step Hc
  sl_step Hc
  sl_step Hc with S104
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with S128
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · sl_regs w hw
    iapply vc_ovf' (y := w) hsp hsl (by rw [← hw]; sl_simp; try exact h0)
      (by rw [← hw]; sl_simp; exact h3) (by rw [← hw]; sl_simp; exact h2) $$ HC HΦ Hu [S120] [S96] H7 HW
    · iexists _; iexact S120
    · iexists _; iexact S96
  rw [sext32_small (by omega), sext32_small (by omega), h11] at hb
  have hfit : fi.fc.nlocals + fi.fc.maxStack < m := by
    have : a + (BitVec.ofNat 64 fi.fc.maxStack + BitVec.ofNat 64 fi.fc.nlocals) <<< 3#6 < E := by
      simpa using hb
    rw [← BitVec.ofNat_add, ofNat_shl3 (by omega)] at this
    bv_omega
  have hfx : Fix fi a E m := ⟨hwf, hfn.2.2.1, hal, htop, hE, by omega, hfn.2.2.2.2.2.2.2⟩
  have h4 : Clobbers x y loopRegs := hk.mono (fun j hj => by
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
    exact mem_lr (by omega) (by omega))
  ihave HD := (show cdIs d ⊢ ptsN cdA (.own 1) rwPerm 4 (BitVec.ofNat 32 d) from .rfl) $$ HD
  sl_step Hc with HD
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [sext32_small (by omega)]
  sl_cases hb
  · sl_regs w hw
    iapply vc_ovf' (y := w) hsp hsl (by rw [← hw]; sl_simp; try exact h0)
      (by rw [← hw]; sl_simp; exact h3) (by rw [← hw]; sl_simp; exact h2) $$ HC HΦ Hu [S120] [S96] H7 HW
    · iexists _; iexact S120
    · iexists _; iexact S96
  have hd' : d < 20000 := by
    simp [BitVec.slt, BitVec.toInt, Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega)] at hb
    omega
  have hxf : XF x nj d := ⟨hsp, hsl, hnj, hd'⟩
  ihave HD := (show ptsN cdA (.own 1) rwPerm 4 (BitVec.ofNat 32 d) ⊢ cdIs d from .rfl) $$ HD
  sl_step Hc with P16
  try any_goals (rw [h23]; bv_omega)
  sl_step Hc with S120
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc with S96
  try any_goals (first | (rw [h2]; bv_omega) | bv_omega)
  sl_step Hc
  rw [sext32_small (by omega)]
  sl_step Hc
  sl_cases hb
  · have hc : vs.length < fi.nparams := by
      rw [h12] at hb
      try rw [sext32_small (by omega)] at hb
      simp [BitVec.slt, BitVec.toInt, Nat.mod_eq_of_lt (show vs.length < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show fi.nparams < 2 ^ 64 by omega)] at hb
      omega
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    iapply vc_args (c := vs.length) hfx hxf hx0 hx3 hxa
      (by rw [← hw]; sl_simp; try exact h0) (by rw [← hw]; sl_simp; exact h3) (by rw [← hw]; lclob h4)
      (by rw [← hw]; sl_simp; exact h2) (by rw [← hw]; sl_simp; exact h9)
      (by rw [← hw]; sl_simp; try rfl) (by rw [← hw]; sl_simp; exact h12)
      (by rw [← hw]; sl_simp; try rfl) (by rw [← hw]; sl_simp; try rfl)
      (by rw [← hw]; sl_simp; exact h23)
      (by rw [← hw]; sl_simp; exact hk 8 (by decide)) (by rw [← hw]; sl_simp; exact hk 20 (by decide))
      (by rw [← hw]; sl_simp; exact hk 24 (by decide)) (by rw [← hw]; sl_simp; exact hk 25 (by decide))
      (by rw [← hw]; sl_simp; exact hk 26 (by decide)) (by rw [← hw]; sl_simp; exact hk 27 (by decide))
      hg (by omega) (Nat.le_refl _) hm
      $$ HR H1 F0 F8 F16 F24 H6 [S88 S96 S104 S120 S128 S136 S152] Hu H7 HG HJ HD HK Hv Hsl HW
    unfold vcSv; rw [k21, k18, k19, k22]
    iframe
  have hc : fi.nparams ≤ vs.length := by
    rw [h12] at hb
    try rw [sext32_small (by omega)] at hb
    simp [BitVec.slt, BitVec.toInt, Nat.mod_eq_of_lt (show vs.length < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show fi.nparams < 2 ^ 64 by omega)] at hb
    omega
  sl_regs w hw
  iapply vc_args (c := fi.nparams) hfx hxf hx0 hx3 hxa
    (by rw [← hw]; sl_simp; try exact h0) (by rw [← hw]; sl_simp; exact h3) (by rw [← hw]; lclob h4)
    (by rw [← hw]; sl_simp; exact h2) (by rw [← hw]; sl_simp; exact h9)
    (by rw [← hw]; sl_simp; try rfl) (by rw [← hw]; sl_simp; rw [sext32_small (by omega)])
    (by rw [← hw]; sl_simp; try rfl) (by rw [← hw]; sl_simp; try rfl)
    (by rw [← hw]; sl_simp; exact h23)
    (by rw [← hw]; sl_simp; exact hk 8 (by decide)) (by rw [← hw]; sl_simp; exact hk 20 (by decide))
    (by rw [← hw]; sl_simp; exact hk 24 (by decide)) (by rw [← hw]; sl_simp; exact hk 25 (by decide))
    (by rw [← hw]; sl_simp; exact hk 26 (by decide)) (by rw [← hw]; sl_simp; exact hk 27 (by decide))
    hg hnp hc hm
    $$ HR H1 F0 F8 F16 F24 H6 [S88 S96 S104 S120 S128 S136 S152] Hu H7 HG HJ HD HK Hv Hsl HW
  unfold vcSv; rw [k21, k18, k19, k22]
  iframe

end vc


end JuicySteak.Sep
