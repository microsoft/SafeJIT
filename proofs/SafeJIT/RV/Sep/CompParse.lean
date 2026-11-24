/-
The expression parser: the shared state of `primary_postfix` (`40001718`) and
`parse_prec_inner` (`40002114`), and the specification of `parse_prec_inner`.
-/
import SafeJIT.RV.Sep.Intf.CompParse
import SafeJIT.RV.Sep.Intf.CompInc
import SafeJIT.RV.Sep.Intf.CompConst
import SafeJIT.RV.Sep.Intf.CompLocals
import SafeJIT.RV.Sep.Intf.Globals
import SafeJIT.RV.Sep.Intf.CompTok

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Sep.syntax_error_lit.Stmt]
variable [Holds SafeJIT.Sep.syntax_error_spec.Stmt]
open Em

def unA : List Byte := cMsg "unexpected '"
/-- The format at `4000e230`: `"unexpected '%.*s'"`. -/
def unF : List Byte := unA ++ 37 :: 46 :: 42 :: 115 :: [39]

omit G HG in
theorem unF_img : (postText.drop 576).take (unF.length + 1) = unF ++ [0] := by
  decide +kernel

omit G HG in
theorem unF_fmt (n b : BitVec 64) (args : List (BitVec 64)) (t : List Byte) (hb : b ≠ 0) (h0' : 0 ∉ t)
    (ht : t.length < 2 ^ 32) :
    ∃ mr, FmtS unF (n :: b :: args) [StrR.mk b .discard rwPerm t] mr ∧ mr < 2 ^ 64 := by
  have h := FmtS.lits unA (by decide) <|
    FmtS.dPS (t := 46 :: 42 :: 115 :: [39]) (n := n) (args := args) (s := StrR.mk b .discard rwPerm t)
      (r := [39]) rfl hb rfl rfl h0' <| FmtS.lit _ _ _ _ _ (by decide) (FmtS.nil _)
  refine ⟨_, h, ?_⟩
  simp [unA, cMsg]; omega

/-! ## `primary_postfix`'s body -/

omit HG in
theorem pp_frame (s : Addr) (a l b c d e g h i j k : BitVec 64) :
    tokW (s - 160) ∗ (∃ a, sv (s - 112) a) ∗ slots (s - 104) 2 ∗ sv (s - 88) a ∗
      sv (s - 80) l ∗ sv (s - 72) b ∗ sv (s - 64) c ∗ sv (s - 56) d ∗ sv (s - 48) e ∗
      sv (s - 40) g ∗ sv (s - 32) h ∗ sv (s - 24) i ∗ sv (s - 16) j ∗ sv (s - 8) k ⊢
    slots (s - 160) 20 := by
  iintro ⟨H6, ⟨%a1, H1⟩, H2, H3, H4, A0, A1, A2, A3, A4, A5, A6, A7, A8⟩
  iapply (slots_split (a := s - 160) (b := s - 112) 6 14 (by bv_omega)).2
  isplitl [H6]; · iapply (slots_tokW _).2; iexact H6
  iapply (slots_split (a := s - 112) (b := s - 104) 1 13 (by bv_omega)).2
  isplitl [H1]; · simp only [slots]; isplitl [H1]; · iexists _; iexact H1
                  iempintro
  iapply (slots_split (a := s - 104) (b := s - 88) 2 11 (by bv_omega)).2
  iframe H2
  iapply (slots_split (a := s - 88) (b := s - 80) 1 10 (by bv_omega)).2
  isplitl [H3]; · simp only [slots]; isplitl [H3]; · iexists _; iexact H3
                  iempintro
  iapply (slots_split (a := s - 80) (b := s - 72) 1 9 (by bv_omega)).2
  isplitl [H4]; · simp only [slots]; isplitl [H4]; · iexists _; iexact H4
                  iempintro
  simp only [slots]
  rw [show s - 72 + 8 = s - 64 by bv_omega, show s - 64 + 8 = s - 56 by bv_omega,
    show s - 56 + 8 = s - 48 by bv_omega, show s - 48 + 8 = s - 40 by bv_omega,
    show s - 40 + 8 = s - 32 by bv_omega, show s - 32 + 8 = s - 24 by bv_omega,
    show s - 24 + 8 = s - 16 by bv_omega, show s - 16 + 8 = s - 8 by bv_omega]
  isplitl [A0]; · iexists _; iexact A0
  isplitl [A1]; · iexists _; iexact A1
  isplitl [A2]; · iexists _; iexact A2
  isplitl [A3]; · iexists _; iexact A3
  isplitl [A4]; · iexists _; iexact A4
  isplitl [A5]; · iexists _; iexact A5
  isplitl [A6]; · iexists _; iexact A6
  isplitl [A7]; · iexists _; iexact A7
  isplitl [A8]; · iexists _; iexact A8
  iempintro

omit HG in
theorem pp_lo_frame {x : Nat → BitVec 64} {n : Nat} (_hs : 8 * (ppW n - 24) ≤ (x 2).toNat) :
    ⊢ ppLo x n -∗ slots (x 2 - 160) 20 -∗
      slots (x 2 - BitVec.ofNat 64 (8 * (ppW n - 24))) (ppW n - 24) := by
  have h1 := ppW_ge n
  have h2 := ppW_le n
  exact slots_join _ _ _ (by bv_omega) (by omega)

section pp
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * (ppW n - 24) ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

set_option maxHeartbeats 16000000 in

spec_holds pp_ret := by
  obtain ⟨hR, h2, h8⟩ := R
  iintro #Hc #HPN ⟨Hlo, ⟨H6, H1, H2, S88, S80, S72, S64, S56, S48, S40, S32, S24, S16, S8⟩, HW, HG, HV, HN, K⟩ HP
  sl_step Hc with S8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S16
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S24
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S40
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S48
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S56
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S64
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S72
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S80
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S88
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc with S32
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hC : Clobbers x w callerSaved := by
    have hA : Clobbers x w ppL := by rw [← hw]; eclobu hR
    refine clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix
      (clob_fix (clob_fix hA ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
    rw [h2]; bv_omega
  iapply K $$ %w %(updF g 8 (f 8)) %e' %kd %i %⟨hC, hF.fin, hok, by rw [← hw]; sl_simp; exact hlv⟩ HPN
    [Hlo H6 H1 H2 S88 S80 S72 S64 S56 S48 S40 S32 S24 S16 S8] HW HG HV HP HN
  have h1 := ppW_ge n
  iapply pp_lo_frame hsl $$ Hlo
  iapply pp_frame $$ [H6 H1 H2 S88 S80 S72 S64 S56 S48 S40 S32 S24 S16 S8]
  iframe

set_option maxHeartbeats 4000000 in

spec_holds pp_se_lit := by
  have h1 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW
  ihave ⟨-, Hs⟩ := (pp_carve 180 (by omega) hsl).1 $$ Hlo
  iapply syntax_error_lit (x := v) (pm := pm) (fa := fa) (fn := fn) j sm hv0 hv3
    (by rw [h2]; bv_omega) (by rw [h2]; bv_omega) h10 h hj h0 h37 hs $$ HC HV [Hs] HW HΦ
  rw [h2, show x 2 - 160 - BitVec.ofNat 64 (8 * 180) = x 2 - 160 - 1440 by rfl]; iexact Hs

set_option maxHeartbeats 4000000 in

spec_holds pp_se_un := by
  have h1 := ppW_ge n
  iintro #HC #HΦ #Hb HV Hlo HW
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) 576 _ unF_img (by unfold postTextLen; omega) $$ HI
  ihave #Hd := cstr_dropQ off hoff $$ Hb
  ihave ⟨%h0d, #Hdb⟩ := (show cstrQ (src + BitVec.ofNat 64 off) .discard rwPerm (bs.drop off) ⊢
    iprop(⌜0 ∉ bs.drop off⌝ ∗ bytesQ (src + BitVec.ofNat 64 off) .discard rwPerm
      (bs.drop off ++ [0])) from .rfl) $$ Hd
  ihave ⟨-, Hs⟩ := (pp_carve 180 (by omega) hsl).1 $$ Hlo
  iapply syntax_error_spec (x := v) (pm := pm) (pf := pm) (dqf := .discard) (fs := unF)
    (ss := [StrR.mk (v 12) .discard rwPerm (bs.drop off)]) hv0 hv3
    (by rw [h2]; bv_omega) (by rw [h2]; bv_omega) hpm (by decide +kernel) (by decide)
    (unF_fmt _ _ _ _ (by rw [h12]; exact src_off_ne hsrc (by omega)) h0d (by simp; omega))
    $$ HC HV [Hs] HW [HM] [] HΦ
  · rw [h2, show x 2 - 160 - BitVec.ofNat 64 (8 * 180) = x 2 - 160 - 1440 by rfl]; iexact Hs
  · rw [h10]; iexact HM
  · simp only [strsAt]; rw [h12]
    isplitl []; · iexact Hdb
    iempintro

set_option maxHeartbeats 4000000 in

spec_holds pp_se_ex := by
  have h1 := ppW_ge n
  iintro #HC #HΦ #Hb HV Hlo HW
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) 384 _ exF_img (by unfold postTextLen; omega) $$ HI
  ihave #HA := roImg_str (pm := pm) j _ h hj $$ HI
  ihave #Hd := cstr_dropQ off hoff $$ Hb
  ihave ⟨%h0d, #Hdb⟩ := (show cstrQ (src + BitVec.ofNat 64 off) .discard rwPerm (bs.drop off) ⊢
    iprop(⌜0 ∉ bs.drop off⌝ ∗ bytesQ (src + BitVec.ofNat 64 off) .discard rwPerm
      (bs.drop off ++ [0])) from .rfl) $$ Hd
  ihave ⟨-, Hs⟩ := (pp_carve 180 (by omega) hsl).1 $$ Hlo
  iapply syntax_error_spec (x := v) (pm := pm) (pf := pm) (dqf := .discard) (fs := exF)
    (ss := [StrR.mk (v 11) .discard pm sm, StrR.mk (v 13) .discard rwPerm (bs.drop off)]) hv0 hv3
    (by rw [h2]; bv_omega) (by rw [h2]; bv_omega) hpm (by decide +kernel) (by decide)
    (exF_fmt _ _ _ _ pm hpm sm _ (by rw [h11]; unfold postTextLen at hj; bv_omega) (by rw [h13]; exact src_off_ne hsrc (by omega))
      h0 h0d hsm (by simp; omega)) $$ HC HV [Hs] HW [HM] [] HΦ
  · rw [h2, show x 2 - 160 - BitVec.ofNat 64 (8 * 180) = x 2 - 160 - 1440 by rfl]; iexact Hs
  · rw [h10]; iexact HM
  · simp only [strsAt]; rw [h11, h13]
    isplitl []; · iexact HA
    isplitl []; · iexact Hdb
    iempintro

end pp

end SafeJIT.Sep
