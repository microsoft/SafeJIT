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

end vc

end JuicySteak.Sep
