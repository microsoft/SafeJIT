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
      WP (AExpr.run ⟨0x40004810#64, y, g⟩) {{ Φ }} := by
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
      rsFrX x f nj d m Φ -∗ WP (AExpr.run ⟨0x400047f8#64, y, g⟩) {{ Φ }} := by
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
      WP (AExpr.run ⟨0x40004a50#64, y, g⟩) {{ Φ }} := by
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

end vc

end JuicySteak.Sep
