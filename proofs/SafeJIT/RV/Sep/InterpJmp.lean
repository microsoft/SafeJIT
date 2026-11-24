/-
The interpreter's `JMP`, with on-stack replacement into JIT code at loop back-edges.
-/
import SafeJIT.RV.Sep.Intf.InterpJmp
import SafeJIT.RV.Sep.Intf.InterpCall
import SafeJIT.RV.Sep.Intf.InterpUn
import SafeJIT.RV.Sep.Intf.Disasm
import SafeJIT.RV.Sep.Intf.Natives
import SafeJIT.RV.Sep.Intf.CompErr
import SafeJIT.RV.Sep.Intf.Perror

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `")\n"` -/
def hdA : List Byte := sb ")\n"
/-- `" at pc %d (%s)\n"` -/
def hdE : List Byte := sb " at pc " ++ 37 :: 100 :: sb " (" ++ 37 :: 115 :: hdA
/-- `" in %s at pc %d (%s)\n"` -/
def hdG : List Byte := sb " in " ++ 37 :: 115 :: hdE
/-- The format string at `4000fe80`: `"[jit] deopt #%u in %s at pc %d (%s)\n"`. -/
def hdF : List Byte := sb "[jit] deopt #" ++ 37 :: 117 :: hdG
/-- The format string at `4000fea8`: `"[jit] giving up on %s\n"`. -/
def guF : List Byte := sb "[jit] giving up on " ++ 37 :: 115 :: sb "\n"
/-- `" at pc %d\n"` -/
def osA : List Byte := sb " at pc " ++ 37 :: 100 :: sb "\n"
/-- The format string at `4000ff50`: `"[jit] OSR into %s at pc %d\n"`. -/
def osF : List Byte := sb "[jit] OSR into " ++ 37 :: 115 :: osA

theorem hdF_img : (postText.drop 1840).take (hdF.length + 1) = hdF ++ [0] := by decide +kernel
theorem guF_img : (postText.drop 1880).take (guF.length + 1) = guF ++ [0] := by decide +kernel
theorem osF_img : (postText.drop 2048).take (osF.length + 1) = osF ++ [0] := by decide +kernel

theorem FmtS.dInt {t r : List Byte} {c : Byte} {v : BitVec 64} {args : List (BitVec 64)} {ss : List StrR}
    {m : Nat} (h : parseDir t = ⟨false, 0, none, 0, c, r⟩) (hc : c = 100 ∨ c = 117) (hr : FmtS r args ss m) :
    FmtS (37 :: t) (v :: args) ss (26 + m) := by
  rcases hc with hc | hc <;> subst hc <;>
  · refine (show ss = [] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
    · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, intMax]
    simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

theorem hdF_fmt (u a k b : BitVec 64) (args : List (BitVec 64)) (s t : StrR) (ha : a ≠ 0) (hsa : s.a = a)
    (hsp : s.p.r = true) (hs0 : 0 ∉ s.bs) (hb : b ≠ 0) (htb : t.a = b) (htp : t.p.r = true) (ht0 : 0 ∉ t.bs) :
    FmtS hdF (u :: a :: k :: b :: args) [s, t]
      (13 + (26 + (4 + (s.bs.length + (7 + (26 + (2 + (t.bs.length + (2 + 0))))))))) := by
  unfold hdF
  refine FmtS.lits (sb "[jit] deopt #") (by decide +kernel) <| FmtS.dInt (r := hdG) rfl (.inr rfl) ?_
  unfold hdG
  refine FmtS.lits (sb " in ") (by decide +kernel) <| FmtS.dS (r := hdE) rfl ha hsa hsp hs0 ?_
  unfold hdE
  refine FmtS.lits (sb " at pc ") (by decide +kernel) <|
    FmtS.dInt (r := sb " (" ++ 37 :: 115 :: hdA) rfl (.inl rfl) ?_
  refine FmtS.lits (sb " (") (by decide +kernel) <| FmtS.dS (r := hdA) rfl hb htb htp ht0 ?_
  exact FmtS.lits hdA (by decide +kernel) (FmtS.nil _)

theorem guF_fmt (a : BitVec 64) (args : List (BitVec 64)) (s : StrR) (ha : a ≠ 0) (hsa : s.a = a)
    (hsp : s.p.r = true) (hs0 : 0 ∉ s.bs) :
    FmtS guF (a :: args) [s] (19 + (s.bs.length + (1 + 0))) := by
  unfold guF
  refine FmtS.lits (sb "[jit] giving up on ") (by decide +kernel) <| FmtS.dS (r := sb "\n") rfl ha hsa hsp hs0 ?_
  exact FmtS.lits (sb "\n") (by decide +kernel) (FmtS.nil _)

theorem osF_fmt (a k : BitVec 64) (args : List (BitVec 64)) (s : StrR) (ha : a ≠ 0) (hsa : s.a = a)
    (hsp : s.p.r = true) (hs0 : 0 ∉ s.bs) :
    FmtS osF (a :: k :: args) [s] (15 + (s.bs.length + (7 + (26 + (1 + 0))))) := by
  unfold osF
  refine FmtS.lits (sb "[jit] OSR into ") (by decide +kernel) <| FmtS.dS (r := osA) rfl ha hsa hsp hs0 ?_
  unfold osA
  refine FmtS.lits (sb " at pc ") (by decide +kernel) <| FmtS.dInt (r := sb "\n") rfl (.inl rfl) ?_
  exact FmtS.lits (sb "\n") (by decide +kernel) (FmtS.nil _)

theorem opPtrs_nz : ∀ i < 45, opPtrs.getD i 0 ≠ 0 := by decide

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.vc_ret.Stmt]
variable [Holds SafeJIT.Sep.fprintf_spec.Stmt]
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
theorem vmRo_pure {E : Addr} {ob : List Byte} : vmRo E ob ⊢ ⌜ob.length = 16⌝ := by
  unfold vmRo; iintro ⟨%h, -⟩; ipureintro; exact h.1

theorem jitOk_of_code {p : Addr} {fi : FnInfo} {j : Addr} : jitCode p fi j ⊢ jitOk p fi j := by
  unfold jitOk; iintro H; iright; iexact H

theorem jitOk_zero {p : Addr} {fi : FnInfo} : ⊢ jitOk p fi 0 := by
  unfold jitOk; ileft; ipureintro; rfl

/-- The world with the hole `H` in the heap: `H` closes it. -/
def wX (H : IP) : IP := iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ (H -∗ heapInv) ∗
  bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld)
theorem wX_close {H : IP} : ⊢ wX H -∗ H -∗ rtWorld := by
  unfold wX
  iintro ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ Hh
  ihave HH := HH $$ Hh
  iapply rtWorld_open.2; iexists os; iframe
theorem wX_mono {H H' : IP} : ⊢ wX H -∗ (H' -∗ H) -∗ wX H' := by
  unfold wX
  iintro ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ Hw
  iexists os; iframe
  iintro Hh; iapply HH; iapply Hw $$ Hh
theorem rtWorld_wX : ⊢ rtWorld -∗ wX iprop(emp) := by
  unfold wX
  iintro HW
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  iexists os; iframe Hos HS He HA Hbn Hd Hsd
  iintro -; iexact HH
theorem rtWorld_fnX {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ fnBody p fi ∗ wX (fnBody p fi) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  simp only [objBody]
  icases Hb with ⟨Hb, Hi⟩
  iframe Hb
  unfold wX
  iexists os; iframe
  iintro Hb
  iapply Hcl; iframe
/-- `stderr` (whose pointer is `pe`) out of the world with a hole, with `printf`'s scratch, and
the wand putting them back after `fprintf`. -/
theorem wX_err {pe : Addr} {H : IP} : ⊢ ptsN &stderr#64 .discard rwPerm 8 pe -∗ wX H -∗
    ∃ os fe ue ae qe, osIs os ∗ fileAt pe fe ue ae qe ∗ ⌜OutFd os fe ∧ pe ≠ 0⌝ ∗ bnAt eBn ∗
      anyBytes eDig 780 ∗
      (∀ os', ⌜SameFds os os'⌝ -∗ osIs os' -∗ (∃ fd u af q, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af q) -∗
        bnAt eBn -∗ anyBytes eDig 780 -∗ wX H) := by
  unfold wX
  iintro #Hp ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  icases HS with ⟨%po, %pe', %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %⟨ho, he, hpo, hpe⟩⟩
  ihave %e := (ptsN_agree (p := rwPerm) (dq1 := .discard) (dq2 := .discard) 8 &stderr#64 pe pe') $$ [$Hp $Hpe]
  subst e
  iexists os, fe, ue, ae, qe
  iframe Hos HFe Hbn Hd
  isplitr; · ipureintro; exact ⟨he, hpe⟩
  iintro %os' %hs Hos ⟨%fd, %u, %af, %q, %hfd, HFe⟩ Hbn Hd
  iexists os'; iframe
  iexists po, pe, fo, uo, ao, fd, u, af, qo, q; iframe; iframe Hp
  ipureintro; exact ⟨ho.of_same hs, hfd.of_same hs, hpo, hpe⟩

theorem wX_errP {H : IP} : wX H ⊢ ∃ pe : Addr, ptsN &stderr#64 .discard rwPerm 8 pe ∗ wX H := by
  unfold wX
  iintro ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  icases HS with ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %hs⟩
  iexists pe; iframe Hpe
  iexists os; iframe
  iexists po, pe, fo, uo, ao, fe, ue, ae, qo, qe; iframe; iframe Hpe; ipureintro; exact hs

theorem objAt_name {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ∃ (nm : Addr) (pn : Perm) (s : List Byte), ⌜pn.r = true ∧ nm ≠ 0 ∧ 0 ∉ s ∧ s.length < 2 ^ 32⌝ ∗
      ptsN (p + 8#64) .discard rwPerm 8 nm ∗ bytesQ nm .discard pn (s ++ [0]) := by
  unfold objAt objRo objRest nameAt cstrQ
  iintro ⟨-, -, -, ⟨%nm, %pn, %s, %⟨h1, h2, h3⟩, Hn, %h0, Hs⟩, -⟩
  iexists nm, pn, s; iframe Hn Hs; ipureintro; exact ⟨h1, h2, h0, h3⟩

theorem objAt_codeP {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ptsN (p + 32#64) .discard rwPerm 8 fi.codeP := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, -, H, -⟩, -⟩
  iexact H

theorem hd_body {p : Addr} {fi : FnInfo} :
    ⊢ (∃ fb : List Byte, ⌜fb.length = fi.fc.len⌝ ∗ bytesQ fi.fbP (.own 1) rwPerm fb) -∗
      word8 (p + 88#64) -∗ word4 (p + 96#64) -∗ ptsN (p + 104#64) (.own 1) rwPerm 8 0 -∗
      (∃ nj : BitVec 8, ptsN (p + 112#64) (.own 1) rwPerm 1 nj) -∗
      □ ([∗list] v ∈ fi.consts, valOk v) -∗ fnBody p fi := by
  unfold fnBody
  iintro ⟨%fb, %hfb, Hfb⟩ H88 ⟨%d, Hde⟩ Hj ⟨%nj, Hn⟩ #Hcs
  ihave H88 := (word8_split _).1 $$ H88
  icases H88 with ⟨⟨%ca, Hca⟩, ⟨%lo, Hlo⟩⟩
  iexists fb, ca, lo, d, 0, nj
  iframe Hfb Hca Hde Hj Hn
  isplitr; · ipureintro; exact hfb
  isplitl [Hlo]; · iapply ptsN_mv (by bv_omega) $$ Hlo
  isplitr; · unfold jitOk; ileft; ipureintro; rfl
  iexact Hcs

theorem slots4 {a v1 v2 v3 : Addr} : ⊢ word8 (a - 32) -∗ ptsN (a - 24) (.own 1) rwPerm 8 v1 -∗
    ptsN (a - 16) (.own 1) rwPerm 8 v2 -∗ ptsN (a - 8) (.own 1) rwPerm 8 v3 -∗ slots (a - 32) 4 := by
  simp only [slots]
  iintro H0 H1 H2 H3
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  iempintro

theorem slots4_open {a : Addr} :
    slots (a - 32) 4 ⊢ word8 (a - 32) ∗ word8 (a - 24) ∗ word8 (a - 16) ∗ word8 (a - 8) := by
  simp only [slots]
  iintro ⟨H0, ⟨%v1, H1⟩, ⟨%v2, H2⟩, ⟨%v3, H3⟩, -⟩
  iframe H0
  isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  iexists _; iapply ptsN_mv (by bv_omega) $$ H3

theorem shl3_byte (b : Byte) : BitVec.setWidth 64 b <<< 3#6 = BitVec.ofNat 64 (8 * b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem opName_len (i : Nat) : (opName i).length < 2 ^ 32 := by
  have := (List.takeWhile_prefix (p := fun b : Byte => decide (b ≠ 0)) (l := postText.drop (opOff i))).length_le
  have h2 := postText_length; have h3 := postTextLen_lt
  simp only [opName, List.length_drop] at *; omega

section deopt
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {E : Addr} {ob : List Byte} {p : Addr}
  {fi : FnInfo} {fr : Addr}

set_option maxHeartbeats 8000000 in
/-- `handle_deopt` from `+0x30`: reset the counters and maybe give up on compiling. -/
theorem hd_tail {y g : Nat → BitVec 64} {pe : Addr} {R : IP} {pm : Perm} (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
    (hy2 : y 2 = x 2 - 32) (hy8 : y 8 = p) (hy9 : y 9 = optA)
    (hc : Clobbers x y (1 :: 2 :: 8 :: 9 :: callerSaved)) (hg : FKeep f g)
    (hsp : (x 2).toNat % 16 = 0) (hsp2 : 1360 ≤ (x 2).toNat) :
    ⊢ □ rtCtx pm -∗ □ vmRo E ob -∗ □ objAt p (.fn fi) -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
      slots (x 2 - 1360) 166 -∗ word8 (x 2 - 32) -∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      (∃ fb : List Byte, ⌜fb.length = fi.fc.len⌝ ∗ bytesQ fi.fbP (.own 1) rwPerm fb) -∗
      word8 (p + 88#64) -∗ word4 (p + 96#64) -∗ word8 (p + 104#64) -∗ (∃ nj : BitVec 8, ptsN (p + 112#64) (.own 1) rwPerm 1 nj) -∗
      □ ([∗list] v ∈ fi.consts, valOk v) -∗ wX (fnBody p fi) -∗ R -∗
      (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ R -∗ slots (x 2 - 1360) 170 -∗
        rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&handle_deopt+0x30#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HRo #Ho #Hpe Hl S0 S1 S2 S3 Hfb H88 Hde Hj Hn #Hcs HW R K
  ihave #Ht := rtCtx_text $$ Hc
  ihave #O12 := vmRo_tj $$ HRo
  ihave ⟨%o8, #O8⟩ := vmRo_w4 8 (by decide) $$ HRo
  icases H88 with ⟨%c, H88⟩
  icases Hj with ⟨%j, Hj⟩
  icases Hn with ⟨%nj, Hn⟩
  ihave %hpa := objAt_al $$ Ho
  sl_step Ht with O8
  sl_step Ht
  try any_goals bv_omega
  sl_step Ht
  try any_goals bv_omega
  sl_step Ht
  sl_cases hb
  · sl_step Ht
    try any_goals bv_omega
    sl_step Ht
    try any_goals bv_omega
    sl_step Ht
    try any_goals bv_omega
    sl_step Ht
    sl_step Ht
    sl_regs w hw
    have hw' : Clobbers x w callerSaved := by
      have h : Clobbers x w (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hw; eclobu hc
      refine clob_fix (clob_fix (clob_fix (clob_fix h ?_) ?_) ?_) ?_ <;> subst hw <;> sl_simp <;>
        try bv_omega
    iapply K $$ %w %g [] R [Hl S0 S1 S2 S3] [HW Hfb H88 Hde Hj Hn]
    · ipureintro; exact ⟨hw', hg⟩
    · iapply (slots_split_top 4 (by omega) (b := x 2 - 32) (by bv_omega)).2
      isplitl [Hl]; · iexact Hl
      iapply slots4 $$ S0 S1 S2 S3
    · iapply wX_close $$ HW
      iapply hd_body $$ Hfb [H88] Hde Hj [Hn] Hcs
      · iexists _; iexact H88
      · iexists _; iexact Hn
  sl_step Ht with O12
  sl_step Ht
  sl_step Ht
  try any_goals bv_omega
  sl_step Ht
  sl_cases ht
  · ihave ⟨%nm, %pn, %sn, %⟨hpn, hnm, hs0, hsl⟩, #Hnm, #HB⟩ := objAt_name $$ Ho
    sl_step Ht with Hnm
    try any_goals bv_omega
    sl_step Ht
    try any_goals bv_omega
    sl_step Ht
    try any_goals bv_omega
    sl_step Ht
    try any_goals bv_omega
    sl_step Ht with Hpe
    sl_step Ht
    sl_step Ht
    sl_step Ht
    sl_step Ht
    sl_regs z hz
    have hz' : Clobbers x z callerSaved := by
      have h : Clobbers x z (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hz; eclobu hc
      refine clob_fix (clob_fix (clob_fix (clob_fix h ?_) ?_) ?_) ?_ <;> subst hz <;> sl_simp <;>
        try bv_omega
    have hz2 : z 2 = x 2 := by rw [← hz]; sl_simp; bv_omega
    have hz0 : z 0 = 0 := by rw [← hz]; sl_simp; try exact hy0
    have hz11 : z 11 = &_etext#64 + BitVec.ofNat 64 1880 := by rw [← hz]; sl_simp
    have hz10 : z 10 = pe := by rw [← hz]; sl_simp
    have hz1 : z 1 = x 1 := by rw [← hz]; sl_simp
    ihave #HF := rtCtx_fmt $$ Hc
    ihave %hpm := rtCtx_pm $$ Hc
    ihave HM := roImg_str (pm := pm) 1880 _ guF_img (by decide) $$ [Hc]
    · iapply rtCtx_ro $$ Hc
    ihave Hs := (slots_split_top 4 (by omega) (k := 170) (a := x 2 - 1360) (b := x 2 - 32) (by bv_omega)).2 $$ [Hl S0 S1 S2 S3]
    · isplitl [Hl]; · iexact Hl
      iapply slots4 $$ S0 S1 S2 S3
    ihave ⟨Hb4, Hs⟩ := (slots_split (a := x 2 - 1360) (b := x 2 - 1328) 4 166 (by bv_omega)).1 $$ Hs
    ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨hfe, hpe0⟩, Hbn, Hd, Hwc⟩ := wX_err $$ Hpe HW
    iapply fprintf_spec (x := z) (fs := guF) (ss := [⟨nm, .discard, pn, sn⟩])
      (m := 19 + (sn.length + (1 + 0))) hz0 (by rw [hz2]; exact hsp) hpm (by decide +kernel)
      (by omega) (by decide +kernel) pm hpm
      ⟨_, by rw [← hz]; sl_simp; exact guF_fmt nm _ _ hnm rfl hpn hs0, le_refl _⟩
      (by rw [hz10]; exact hpe0) hfe (by rw [hz2]; omega)
      $$ Ht HF [Hs] Hos [HFe] [HM] [HB] Hbn Hd
    · rw [hz2]; iexact Hs
    · rw [hz10]; iexact HFe
    · rw [hz11]; iexact HM
    · simp only [strsAt]; isplitl [HB]; · iexact HB
      iempintro
    iintro %os1 %x1 %f1 %⟨hc1, hfa, hs1⟩ HL Hos HFe HM HSs Hbn Hd
    ihave HW := Hwc $$ %os1 %hs1 Hos [HFe] Hbn Hd
    · rw [← hz10]; iexact HFe
    rw [hz1]
    iapply K $$ %x1 %f1 [] R [Hb4 HL] [HW Hfb H88 Hde Hj Hn]
    · ipureintro
      exact ⟨hz'.trans hc1, hg.trans fun r hr => hfa r (by omega)⟩
    · iapply (slots_split (a := x 2 - 1360) (b := x 2 - 1328) 4 166 (by bv_omega)).2
      iframe Hb4; rw [hz2]; iexact HL
    · iapply wX_close $$ HW
      iapply hd_body $$ Hfb [H88] Hde Hj [Hn] Hcs
      · iexists _; iexact H88
      · iexists _; iexact Hn
  · sl_step Ht
    try any_goals bv_omega
    sl_step Ht
    try any_goals bv_omega
    sl_step Ht
    try any_goals bv_omega
    sl_step Ht
    sl_step Ht
    sl_regs w hw
    have hw' : Clobbers x w callerSaved := by
      have h : Clobbers x w (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hw; eclobu hc
      refine clob_fix (clob_fix (clob_fix (clob_fix h ?_) ?_) ?_) ?_ <;> subst hw <;> sl_simp <;>
        try bv_omega
    iapply K $$ %w %g [] R [Hl S0 S1 S2 S3] [HW Hfb H88 Hde Hj Hn]
    · ipureintro; exact ⟨hw', hg⟩
    · iapply (slots_split_top 4 (by omega) (b := x 2 - 32) (by bv_omega)).2
      isplitl [Hl]; · iexact Hl
      iapply slots4 $$ S0 S1 S2 S3
    · iapply wX_close $$ HW
      iapply hd_body $$ Hfb [H88] Hde Hj [Hn] Hcs
      · iexists _; iexact H88
      · iexists _; iexact Hn

set_option maxHeartbeats 8000000 in
spec_holds handle_deopt_spec := by
  iintro #Hc #HRo #Ho Hf F16 Hs HW K
  ihave #Ht := rtCtx_text $$ Hc
  ihave #O12 := vmRo_tj $$ HRo
  ihave %hpa := objAt_al $$ Ho
  ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
  ihave ⟨Hb, HW⟩ := rtWorld_fnX $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hca, Hlo, Hde, Hj, -, Hn, #Hcs⟩
  ihave ⟨Hl, Hs⟩ := (slots_split_top 4 (by omega) (k := 170) (a := x 2 - 1360) (b := x 2 - 32)
    (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%s0, S0⟩, ⟨%s1, S1⟩, ⟨%s2, S2⟩, ⟨%s3, S3⟩⟩ := slots4_open $$ Hs
  sl_step Ht
  sl_step Ht
  try any_goals bv_omega
  sl_step Ht
  try any_goals bv_omega
  sl_step Ht
  try any_goals bv_omega
  sl_step Ht
  sl_step Ht
  try any_goals bv_omega
  sl_step Ht
  sl_step Ht with O12
  sl_step Ht
  try any_goals bv_omega
  sl_step Ht
  sl_step Ht
  try any_goals bv_omega
  sl_step Ht
  sl_cases ht
  · ihave %hwf := objAt_fn $$ Ho
    have hcw := hwf.1
    have hlen := hcw.2.1
    have hpcl : pc < fi.fc.len := depth_pc (k := (fi.fc.depthAt pc).toNat) (by omega)
    have hop : fi.fc.byte pc < 45 := (wf_at hcw (k := (fi.fc.depthAt pc).toNat) (by omega)).1
    have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 pc) = BitVec.ofNat 64 pc := sext32_small (by omega)
    ihave #HcP := objAt_codeP $$ Ho
    ihave #Hcc := code_cell (i := pc) hpcl $$ Ho
    ihave ⟨%nm, %pn, %sn, %⟨hpn, hnm, hs0, hsl⟩, #Hnm, #HB⟩ := objAt_name $$ Ho
    obtain ⟨i, hi⟩ : ∃ i, fi.fc.byte pc = i := ⟨_, rfl⟩
    rw [hi] at hop
    ihave ⟨#Hop, #Hos⟩ := rtCtx_opName i hop $$ Hc
    sl_step Ht with F16
    try any_goals bv_omega
    sl_step Ht with HcP
    try any_goals bv_omega
    sl_step Ht
    sl_step Ht
    sl_step Ht
    sl_step Ht with Hcc
    sl_step Ht with Hnm
    try any_goals bv_omega
    sl_step Ht
    sl_step Ht
    sl_step Ht with Hpe
    sl_step Ht with Hop
    try any_goals (rw [shl3_byte, ← hi]; rfl)
    sl_step Ht
    sl_step Ht
    sl_step Ht
    sl_regs z hz
    have hzc : Clobbers x z (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
    have hz2 : z 2 = x 2 - 32 := by rw [← hz]; sl_simp; bv_omega
    have hz0 : z 0 = 0 := by rw [← hz]; sl_simp; try exact hx0
    have hz11 : z 11 = &_etext#64 + BitVec.ofNat 64 1840 := by rw [← hz]; sl_simp
    have hz10 : z 10 = pe := by rw [← hz]; sl_simp
    ihave #HF := rtCtx_fmt $$ Hc
    ihave %hpm := rtCtx_pm $$ Hc
    ihave HM := roImg_str (pm := pm) 1840 _ hdF_img (by decide) $$ [Hc]
    · iapply rtCtx_ro $$ Hc
    ihave ⟨%h0o, HOB⟩ := (show cstrQ (opPtrs.getD i 0) .discard pm (opName i) ⊢
      ⌜0 ∉ opName i⌝ ∗ bytesQ (opPtrs.getD i 0) .discard pm
        (opName i ++ [0]) from by unfold cstrQ; exact .rfl) $$ Hos
    ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨hfe, hpe0⟩, Hbn, Hd, Hwc⟩ := wX_err $$ Hpe HW
    have hon := opName_len i
    have hz13 : z 13 = nm := by rw [← hz]; sl_simp
    have hz15 : z 15 = opPtrs.getD i 0 := by rw [← hz]; sl_simp
    have hfm := hdF_fmt (z 12) nm (z 14) (opPtrs.getD i 0) [z 16, z 17]
      ⟨nm, .discard, pn, sn⟩ ⟨opPtrs.getD i 0, .discard, pm, opName i⟩
      hnm rfl hpn hs0 (opPtrs_nz _ hop) rfl hpm h0o
    iapply fprintf_spec (x := z) (fs := hdF)
      (ss := [⟨nm, .discard, pn, sn⟩, ⟨opPtrs.getD i 0, .discard, pm, opName i⟩])
      (m := 13 + (26 + (4 + (sn.length + (7 + (26 + (2 + ((opName i).length + (2 + 0)))))))))
      hz0 (by rw [hz2]; bv_omega) hpm (by decide +kernel) (by omega) (by decide +kernel) pm hpm
      ⟨_, by simp only [regArgs]; rw [hz13, hz15]; exact hfm, le_refl _⟩
      (by rw [hz10]; exact hpe0) hfe (by rw [hz2]; bv_omega)
      $$ Ht HF [Hl] Hos [HFe] [HM] [HB HOB] Hbn Hd
    · rw [hz2]; iapply slots_mv (by bv_omega) $$ Hl
    · rw [hz10]; iexact HFe
    · rw [hz11]; iexact HM
    · simp only [strsAt]; isplitl [HB]; · iexact HB
      isplitl [HOB]; · iexact HOB
      iempintro
    iintro %os1 %x1 %f1 %⟨hc1, hfa, hs1⟩ HL Hos HFe HM HSs Hbn Hd
    ihave HW := Hwc $$ %os1 %hs1 Hos [HFe] Hbn Hd
    · rw [← hz10]; iexact HFe
    rw [show z 1 &&& 18446744073709551614#64 = &handle_deopt+0x9c#64 by rw [← hz]; sl_simp]
    have hxc : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: callerSaved) := hzc.trans (hc1.mono fun j hj =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
    have h18 : x1 8 = p := by rw [hc1 8 (by decide), ← hz]; sl_simp
    have h19 : x1 9 = optA := by rw [hc1 9 (by decide), ← hz]; sl_simp
    have h12 : x1 2 = x 2 - 32 := by rw [hc1 2 (by decide), hz2]
    sl_step Ht
    sl_step Ht
    sl_regs v hv
    iapply hd_tail (x := x) (y := v) (pe := pe)
      (R := iprop(ptsN fr (.own 1) rwPerm 8 p ∗ ptsN (fr + 16) (.own 1) rwPerm 4 (BitVec.ofNat 32 pc)))
      (by subst hv; sl_simp; rw [hc1 0 (by decide), hz0])
      (by subst hv; sl_simp; rw [hc1 3 (by decide), ← hz]; sl_simp; exact hx3)
      (by subst hv; sl_simp; exact h12) (by subst hv; sl_simp; exact h18) (by subst hv; sl_simp; exact h19)
      (by subst hv; eclobu hxc) (fun r hr => hfa r (by omega)) hsp hsp2
      $$ Hc HRo Ho Hpe [HL] [S0] S1 S2 S3 [Hfb] [Hca Hlo] [Hde] [Hj] [Hn] Hcs [HW] [Hf F16]
    · rw [hz2]; iapply slots_mv (by bv_omega) $$ HL
    · iexists _; iexact S0
    · iexists fb; iframe Hfb; ipureintro; exact hfb
    · iapply (word8_split _).2; isplitl [Hca]; · iexists _; iexact Hca
      iexists _; iapply ptsN_mv (by bv_omega) $$ Hlo
    · iexists _; iexact Hde
    · iexists _; iexact Hj
    · iexists _; iexact Hn
    · unfold fnBody; iexact HW
    · iframe
    iintro %x' %f' %h ⟨Hf, F16⟩ Hs HW
    iapply K $$ %x' %f' %h Hf F16 Hs HW
  sl_regs w hw
  iapply hd_tail (x := x) (y := w) (pe := pe)
    (R := iprop(ptsN fr (.own 1) rwPerm 8 p ∗ ptsN (fr + 16) (.own 1) rwPerm 4 (BitVec.ofNat 32 pc)))
    (by subst hw; sl_simp; try exact hx0) (by subst hw; sl_simp; exact hx3) (by subst hw; sl_simp <;> bv_omega)
    (by subst hw; sl_simp) (by subst hw; sl_simp) (by subst hw; eclobu (fun _ _ => rfl)) FKeep.rfl' hsp hsp2
    $$ Hc HRo Ho Hpe Hl [S0] S1 S2 S3 [Hfb] [Hca Hlo] [Hde] [Hj] [Hn] Hcs [HW] [Hf F16]
  · iexists _; iexact S0
  · iexists fb; iframe Hfb; ipureintro; exact hfb
  · iapply (word8_split _).2; isplitl [Hca]; · iexists _; iexact Hca
    iexists _; iapply ptsN_mv (by bv_omega) $$ Hlo
  · iexists _; iexact Hde
  · iexists _; iexact Hj
  · iexists _; iexact Hn
  · unfold fnBody; iexact HW
  · iframe
  iintro %x' %f' %h ⟨Hf, F16⟩ Hs HW
  iapply K $$ %x' %f' %h Hf F16 Hs HW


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
      slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗ rsFr x f nj d m Φ p fi a t ls st -∗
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
    {vs : List (BitVec 64)}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hrs : RS x z fi p a pc sl) (hg : FKeep f g)
    (hpc : pc' < fi.fc.len) (hm : ls'.length + st'.length + n' = m)
    (hbs : Bc.Steps fi.fc fi.consts ⟨0, entryLs fi vs, []⟩ ⟨pc', ls', st'⟩) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ frameAt (x 2 - 144) p fi a pc' ls' st' n' -∗
      rtWorld -∗ rsFrX x f nj d m Φ p vs -∗ WP (AExpr.run ⟨&vm_call_body+0x878#64, z, g⟩) {{ Φ }} := by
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
  have h170 : 170 ≤ vcW nj d - vcF := by unfold vcW vcR jcW; omega
  have hb : x 2 - 160 - BitVec.ofNat 64 (8 * 170) = x 2 - BitVec.ofNat 64 (8 * vcW nj d) +
      BitVec.ofNat 64 (8 * (vcW nj d - vcF - 170)) := by rw [hF]; bv_omega
  ihave ⟨H7, H8⟩ := (slots_split_top 170 h170 hb).1 $$ H7
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply handle_deopt_spec (x := w) (pm := pm) (pc := pc') (fr := x 2 - 144)
    (by subst hw; sl_simp; try exact h0) (by subst hw; sl_simp; exact h3)
    (by subst hw; sl_simp; rw [h2]; bv_omega)
    (by subst hw; sl_simp; rw [h2]; bv_omega) (by subst hw; sl_simp; rw [h2]; bv_omega)
    (by bv_omega) (by have := hfa.2.1; omega) $$ HC HRo Ho F0 F16 [H8] HW
  · subst hw; sl_simp; rw [h2]; iapply slots_mv (by bv_omega) $$ H8
  iintro %x1 %f1 %⟨hc1, hg1⟩ F0 F16 H8 HW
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
  iapply IH $$ %v %f1 %pc' %ls' %st' %n' [] [Hv Hsl HW H1 H5 H6 H7 H8 HG HJ HD HK F0 F8 F16 F20 F24]
  · ipureintro
    refine ⟨hrs.re (by subst hv; eclobu (hx1.mono (fun j hj => by
        simp only [List.mem_cons] at hj ⊢; rcases hj with h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (by subst h; decide)))
        · exact Or.inr (Or.inr (Or.inr h)))))
      (by subst hv; sl_simp; rw [(hx1 9 (by decide)).trans h9, hls']) (by subst hv; sl_simp), hg.trans hg1⟩
  unfold rsRes
  isplitr
  · ipureintro; exact ⟨hls', hd', hsm', hm⟩
  iframe Hv Hsl
  iapply rsFr_intro hbs
  iapply rsFr_x.2
  iframe HW
  isplitl [H1 H5 H6 H7 H8 HG HJ HD HK]
  · unfold rsFrX; iframe H1 H5 H6 HG HJ HD HK
    iapply (slots_split_top 170 h170 hb).2; iframe H7
    iapply slots_mv (by rw [← hw]; sl_simp; rw [h2]; bv_omega) $$ H8
  isplitl [F0]; · iexact F0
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

/-- The world with the hole for the JIT code pointer of the function at `p`. -/
abbrev jW (p : Addr) (fi : FnInfo) : IP :=
  wX iprop(∃ j', ptsN (p + 104#64) (.own 1) rwPerm 8 j' ∗ jitOk p fi j')

theorem rtWorld_jitX {p : Addr} {fi : FnInfo} :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ ∃ j, ptsN (p + 104#64) (.own 1) rwPerm 8 j ∗ jitOk p fi j ∗ jW p fi := by
  iintro #Ho HW
  ihave ⟨Hb, Hcl⟩ := rtWorld_fnX $$ Ho HW
  unfold fnBody
  icases Hb with ⟨%fb, %calls, %loops, %deopts, %j, %nj, %hfb, Hfb, Hc, Hl, Hd, Hj, Hjo, Hn, #Hcs⟩
  iexists j; iframe Hj Hjo
  iapply wX_mono $$ Hcl
  iintro ⟨%j', Hj, Hjo⟩
  iexists fb, calls, loops, deopts, j', nj
  iframe; isplitr; · ipureintro; exact hfb
  iexact Hcs

set_option maxHeartbeats 16000000 in
/-- `400055c4`: enter the JIT code `j` of the function at the loop header `t` (on-stack
replacement), and either return its result or resume interpreting after a deoptimization. -/
theorem osr_jit {y g : Nat → BitVec 64} {pc t : Nat} {ls st : List (BitVec 64)} {n : Nat} {j : Addr}
    {vs : List (BitVec 64)}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hrs : RS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (h13 : y 13 = BitVec.ofNat 64 t)
    (htg : fi.tgts.getD t 0 ≠ 0) (hd : fi.fc.depthAt t = st.length) (hls : ls.length = fi.fc.nlocals)
    (hsm : st.length ≤ fi.fc.maxStack) (hm : ls.length + st.length + n = m) (hx0 : x 0 = 0)
    (hx3 : x 3 = gpAddr) (hxa : x 11 = a)
    (hbs : Bc.Steps fi.fc fi.consts ⟨0, entryLs fi vs, []⟩ ⟨t, ls, st⟩) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ vstk a (ls ++ st) -∗
      slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗ rsFrX x f nj d m Φ p vs -∗
      ptsN (x 2 - 144) (.own 1) rwPerm 8 p -∗ ptsN (x 2 - 136) (.own 1) rwPerm 8 a -∗
      ptsN (x 2 - 128) (.own 1) rwPerm 4 (BitVec.ofNat 32 t) -∗
      ptsN (x 2 - 124) (.own 1) rwPerm 4 (BitVec.ofNat 32 st.length) -∗
      word8 (x 2 - 120) -∗ ptsN (p + 104#64) (.own 1) rwPerm 8 j -∗
      □ jitCode p fi j -∗ □ jitEntry p fi j t -∗ jW p fi -∗
      WP (AExpr.run ⟨&vm_call_body+0x5f0#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hv Hsl Hx F0 F8 F16 F20 F24 Hj #Hjc #Hje Hcl
  ihave ⟨#HC, #HΦ, #HRo, #Ho, -, #HJH, #HV⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpa := objAt_al $$ Ho
  have hsl := hxf.sl
  have hsp := hxf.sp
  have hdd := hxf.d
  have hal := hfx.al
  have htop := hfx.top
  have hE := hfx.E47
  have ht := depth_pc hd
  obtain ⟨h0, h3, h4, h2, h9, h19, h20, h21, h22, h23, h24', h25, h26, h27⟩ := id hrs
  sl_step Hc
  try any_goals bv_omega
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs w hw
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
  · ihave HW := wX_close $$ Hcl [Hj]
    · iexists j; iframe Hj; iapply jitOk_of_code; iexact Hjc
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
  ihave ⟨-, -, -, #Ho1, -⟩ := rcx_open (HG := HG1) $$ HR1
  icases R with (⟨%h10, F0, F8, F16, ⟨%r, F24, #Hr, %hret⟩, Hs⟩ | ⟨%h10, %pc', %ls', %st', %n', %hh, Hfa⟩)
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
      hvL (by rw [← hv]; sl_simp; exact hx'2) hx0 hx3 hfg $$ Hc [] [] [Hs] [-]
    · rw [← hv]; sl_simp; iexact Hr
    · rw [← hv]; sl_simp; iapply callSpec_fn (Bc.Returns.of_steps hbs hret) $$ Ho1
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
    iapply osr_deopt (z := x') (pc' := pc') (ls' := ls') (st' := st') (n' := n') hfx hxf (hrs.clob hyx) hfg hh.1 (by omega) (hbs.trans hh.2.2) $$ HR1 IH [Hfa] HW
      [H1 H5 H6 H7 HG HJ HD HK]
    · rw [← hw11]; iexact Hfa
    unfold rsFrX; iframe H1 H5 H6 HG HJ HD HK
    iapply slots_mvk (by rw [hw2]; exact (osr_addr _ (by omega) hsl).symm) hS.symm $$ H7

set_option maxHeartbeats 16000000 in
/-- `40005598`: enter the JIT code `j` of the function at the loop header `t` (on-stack
replacement), tracing it if `opt.trace_jit` is set. -/
theorem osr_enter {y g : Nat → BitVec 64} {pc t : Nat} {ls st : List (BitVec 64)} {n : Nat} {j : Addr}
    {vs : List (BitVec 64)}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hrs : RS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (h13 : y 13 = BitVec.ofNat 64 t) (h8 : y 8 = BitVec.ofNat 64 t)
    (htg : fi.tgts.getD t 0 ≠ 0) (hd : fi.fc.depthAt t = st.length) (hls : ls.length = fi.fc.nlocals)
    (hsm : st.length ≤ fi.fc.maxStack) (hm : ls.length + st.length + n = m) (hx0 : x 0 = 0)
    (hx3 : x 3 = gpAddr) (hxa : x 11 = a)
    (hbs : Bc.Steps fi.fc fi.consts ⟨0, entryLs fi vs, []⟩ ⟨t, ls, st⟩) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ vstk a (ls ++ st) -∗
      slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗ rsFrX x f nj d m Φ p vs -∗
      ptsN (x 2 - 144) (.own 1) rwPerm 8 p -∗ ptsN (x 2 - 136) (.own 1) rwPerm 8 a -∗
      word8 (x 2 - 128) -∗ word8 (x 2 - 120) -∗ ptsN (p + 104#64) (.own 1) rwPerm 8 j -∗
      □ jitCode p fi j -∗ □ jitEntry p fi j t -∗ jW p fi -∗
      WP (AExpr.run ⟨&vm_call_body+0x5c4#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hv Hsl Hx F0 F8 F16 F24 Hj #Hjc #Hje Hcl
  ihave ⟨#HC, -, #HRo, #Ho, -⟩ := rcx_open $$ HR
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hnl := fn_nl $$ Ho
  ihave #O12 := vmRo_tj $$ HRo
  ihave %hpa := objAt_al $$ Ho
  have hsl := hxf.sl
  have hsp := hxf.sp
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
  have hst : st.length < 2 ^ 16 := by have := hwf.2.2.2.1; omega
  have hnl : fi.fc.nlocals < 2 ^ 16 := by have := hwf.2.2.1; omega
  have ht16 : t < 2 ^ 16 := by have := hwf.2.1; omega
  obtain ⟨k1, k2⟩ := osr_word ht16 hnl hst
  have hy : y 21 - y 9 = BitVec.ofNat 64 (8 * (fi.fc.nlocals + st.length)) := by
    rw [h21, h9, hls, BitVec.add_comm]; exact BitVec.add_sub_cancel _ _
  rw [← hy, ← h8] at k1 k2
  ihave ⟨F16, F20⟩ := ptsN_84' k1 k2 $$ F16
  sl_step Hc
  sl_cases hb
  · ihave ⟨%nm, %pn, %sn, %⟨hpn, hnm, hs0, hsn⟩, #Hnm, #HB⟩ := objAt_name $$ Ho
    ihave ⟨%pe, #Hpe, Hcl⟩ := wX_errP $$ Hcl
    unfold rsFrX
    icases Hx with ⟨H1, H5, H6, H7, HG, HJ, HD, HK⟩
    ihave ⟨⟨%s0, S0⟩, S1⟩ := slots_succ.1 $$ H1
    sl_step Hc with Hnm
    try any_goals bv_omega
    sl_step Hc with Hpe
    sl_step Hc
    sl_step Hc
    sl_step Hc
    try any_goals (rw [h2]; bv_omega)
    sl_step Hc
    sl_regs z hz
    have hyz : Clobbers y z (1 :: callerSaved) := by rw [← hz]; eclobu (fun _ _ => rfl)
    have hz2 : z 2 = x 2 - 160 := by rw [← hz]; sl_simp; exact h2
    have hz0 : z 0 = 0 := by rw [← hz]; sl_simp; try exact h0
    have hz11 : z 11 = &_etext#64 + BitVec.ofNat 64 2048 := by rw [← hz]; sl_simp
    have hz10 : z 10 = pe := by rw [← hz]; sl_simp
    have hz13 : z 13 = BitVec.ofNat 64 t := by rw [← hz]; sl_simp; exact h13
    ihave #HF := rtCtx_fmt $$ HC
    ihave %hpm := rtCtx_pm $$ HC
    ihave HM := roImg_str (pm := pm) 2048 _ osF_img (by decide) $$ [HC]
    · iapply rtCtx_ro $$ HC
    have hF : vcF = 20 := rfl
    have h166 : 166 ≤ vcW nj d - vcF := by unfold vcW vcR jcW; omega
    have hb6 : x 2 - 160 - BitVec.ofNat 64 (8 * 166) = x 2 - BitVec.ofNat 64 (8 * vcW nj d) +
        BitVec.ofNat 64 (8 * (vcW nj d - vcF - 166)) := by rw [hF]; bv_omega
    ihave ⟨H7, H8⟩ := (slots_split_top 166 h166 hb6).1 $$ H7
    obtain ⟨hsa, hsb⟩ := call_sp (k := 166) hsp (by have : 166 ≤ vcW nj d := by unfold vcW vcR jcW; omega
                                                    omega)
    ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨hfe, hpe0⟩, Hbn, Hd, Hwc⟩ := wX_err $$ Hpe Hcl
    iapply fprintf_spec (x := z) (fs := osF) (ss := [⟨nm, .discard, pn, sn⟩])
      (m := 15 + (sn.length + (7 + (26 + (1 + 0))))) hz0 (by rw [hz2]; exact hsa) hpm (by decide +kernel)
      (by omega) (by decide +kernel) pm hpm
      ⟨_, by rw [← hz]; sl_simp; exact osF_fmt nm _ _ ⟨nm, .discard, pn, sn⟩ hnm rfl hpn hs0, le_refl _⟩
      (by rw [hz10]; exact hpe0) hfe (by rw [hz2]; omega)
      $$ Hc HF [H8] Hos [HFe] [HM] [HB] Hbn Hd
    · rw [hz2]; iexact H8
    · rw [hz10]; iexact HFe
    · rw [hz11]; iexact HM
    · simp only [strsAt]; isplitl [HB]; · iexact HB
      iempintro
    iintro %os1 %x1 %f1 %⟨hc1, hfa, hs1⟩ H8 Hos HFe HM HSs Hbn Hd
    ihave Hcl := Hwc $$ %os1 %hs1 Hos [HFe] Hbn Hd
    · rw [← hz10]; iexact HFe
    sl_ret hz
    have hx2 : x1 2 = x 2 - 160 := (hc1 2 (by decide)).trans hz2
    sl_step Hc
    try any_goals (rw [hx2]; bv_omega)
    sl_step Hc
    sl_regs v hv
    have hyv : Clobbers y v (1 :: callerSaved) := by
      rw [← hv]; refine clob_upd ?_ (by decide)
      exact hyz.trans (hc1.mono fun _ h => List.mem_cons_of_mem _ h)
    have hv13 : v 13 = BitVec.ofNat 64 t := by rw [← hv]; sl_simp; exact h13
    ihave H1 := slots_succ.2 $$ [S0 S1]
    · iframe S1; iexists _; iexact S0
    ihave H7 := (slots_split_top 166 h166 hb6).2 $$ [H7 H8]
    · iframe H7; iapply slots_mv (by rw [hz2]; rfl) $$ H8
    iapply osr_jit hfx hxf (hrs.clob hyv) (hg.trans fun r hr => hfa r (by omega)) hv13 htg hd hls hsm hm hx0 hx3 hxa hbs
      $$ HR IH Hv Hsl [H1 H5 H6 H7 HG HJ HD HK] F0 F8 [F16] [F20] F24 Hj Hjc Hje Hcl
    · unfold rsFrX; iframe
    · iapply ptsN_mv (by bv_omega) $$ F16
    · iapply ptsN_mv (by bv_omega) $$ F20
  · sl_regs u hu
    iapply osr_jit hfx hxf (hrs.clob (by rw [← hu]; eclobu (fun _ _ => rfl))) hg
      (by rw [← hu]; sl_simp; exact h13) htg hd hls hsm hm hx0 hx3 hxa hbs
      $$ HR IH Hv Hsl Hx F0 F8 [F16] [F20] F24 Hj Hjc Hje Hcl
    · iapply ptsN_mv (by bv_omega) $$ F16
    · iapply ptsN_mv (by bv_omega) $$ F20

set_option maxHeartbeats 16000000 in
/-- `40004c04`: ask the JIT code `j` for an entry at the loop header `t`, and enter it if
there is one. -/
theorem osr_try {y g : Nat → BitVec 64} {pc t : Nat} {ls st : List (BitVec 64)} {n : Nat} {j : Addr}
    {vs : List (BitVec 64)}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hrs : RS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (h13 : y 13 = BitVec.ofNat 64 t) (h8 : y 8 = BitVec.ofNat 64 t) (h10 : y 10 = j)
    (htg : fi.tgts.getD t 0 ≠ 0) (hd : fi.fc.depthAt t = st.length) (hls : ls.length = fi.fc.nlocals)
    (hsm : st.length ≤ fi.fc.maxStack) (hm : ls.length + st.length + n = m) (hx0 : x 0 = 0)
    (hx3 : x 3 = gpAddr) (hxa : x 11 = a)
    (hbs : Bc.Steps fi.fc fi.consts ⟨0, entryLs fi vs, []⟩ ⟨t, ls, st⟩) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ vstk a (ls ++ st) -∗
      slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗ rsFrX x f nj d m Φ p vs -∗
      ptsN (x 2 - 144) (.own 1) rwPerm 8 p -∗ ptsN (x 2 - 136) (.own 1) rwPerm 8 a -∗
      word8 (x 2 - 128) -∗ word8 (x 2 - 120) -∗ ptsN (p + 104#64) (.own 1) rwPerm 8 j -∗
      □ jitCode p fi j -∗
      jW p fi -∗ WP (AExpr.run ⟨&vm_call_body+0x5b0#64, y, g⟩) {{ Φ }} := by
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
    iapply rsFr_intro hbs
    iapply rsFr_x.2
    isplitl [Hj Hcl]
    · iapply wX_close $$ Hcl; iexists j; iframe Hj; iapply jitOk_of_code; iexact Hjc
    isplitl [H1 H5 H6 H7 HG HJ HD HK]; · unfold rsFrX; iframe
    iframe
  · sl_cases hb
    · iapply jmp_go hrz hg hz13 hd hls hsm hm $$ Hc IH Hv Hsl
      iapply rsFr_intro hbs
      iapply rsFr_x.2
      isplitl [Hj Hcl]
      · iapply wX_close $$ Hcl; iexists j; iframe Hj; iapply jitOk_of_code; iexact Hjc
      isplitl [H1 H5 H6 H7 HG HJ HD HK]; · unfold rsFrX; iframe
      iframe
    · iapply osr_enter hfx hxf hrz hg hz13 hz8 htg hd hls hsm hm hx0 hx3 hxa hbs $$ HR IH Hv Hsl
        [H1 H5 H6 H7 HG HJ HD HK] F0 F8 F16 F24 Hj Hjc [] Hcl
      · unfold rsFrX; iframe
      · rw [← hw] at *; sl_simp; rw [h10]; iexact Hje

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
      slots (a + BitVec.ofNat 64 (8 * (ls.length + st.length))) n -∗ rsFr x f nj d m Φ p fi a t ls st -∗
      WP (AExpr.run ⟨&vm_call_body+0x700#64, y, g⟩) {{ Φ }} := by
  iintro #HR IH Hv Hsl Hfr
  unfold rsFr
  icases Hfr with ⟨%vs, %hbs, Hfr⟩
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
    iapply rsFr_intro hbs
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
  ihave ⟨%j0, Hj, -, Hcl⟩ := rtWorld_jitX $$ Ho HW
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
    iapply osr_try (j := x' 10) hfx hxf hrz hfg hz13 hz8 hz10 htg hd hls hsm hm hx0 hx3 hxa hbs $$ HR IH Hv Hsl
      [H1 H5 H6 H7 HG HJ HD HK] F0 F8 F16 F24 Hj Hjc Hcl
    unfold rsFrX; iframe
  · rw [hx'0] at hb
    ihave HW := wX_close $$ Hcl [Hj Hjo]
    · iexists _; isplitl [Hj]; · iexact Hj
      iexact Hjo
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
    iapply rsFr_intro hbs
    iapply rsFr_x.2; iframe HW F0 F8 F16 F24
    unfold rsFrX; iframe

set_option maxHeartbeats 16000000 in

spec_holds op_jmp := by
  iintro #HR IH Hs
  unfold rsRes
  icases Hs with ⟨%hs, Hv, Hsl, Hfr⟩
  obtain ⟨hls, hd, hsm, hm⟩ := hs
  have hpc := depth_pc hd
  obtain ⟨-, hdt, hlen⟩ := jmp_wf hop (wf_at hfx.wf hd)
  have htg := hfx.tg pc (by omega) (.inl hop)
  ihave Hfr := rsFr_step (pc := pc) (ls := ls) (st := st) (Bc.Step.jmp hop) $$ Hfr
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
  unfold rsFr
  icases Hfr with ⟨%vs, %hbs, Hfr⟩
  ihave ⟨HW, Hx, F0, F8, F16, F24⟩ := rsFr_x.1 $$ Hfr
  ihave ⟨Hb, Hcl⟩ := rtWorld_fnX $$ Ho HW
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
  · ihave HW := wX_close $$ Hcl [Hfb Hca Hlo Hde Hj Hjo Hn]
    · iexists fb, calls, loops, deopts, j, nb; iframe; isplitr; · ipureintro; exact hfb
      iexact Hcs
    iapply jmp_go hr2 hg h2_13 hdt hls hsm hm $$ Hc IH Hv Hsl
    iapply rsFr_intro hbs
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
  · ihave HW := wX_close $$ Hcl [Hfb Hca Hlo Hde Hj Hjo Hn]
    · iexists fb, calls, loops, deopts, j, nb; iframe; isplitr; · ipureintro; exact hfb
      iexact Hcs
    iapply jmp_compile hfx hxf hr3 hg h3_13 h3_8 htg hdt hls hsm hm hx0 hx3 hxa $$ HR IH Hv Hsl
    iapply rsFr_intro hbs
    iapply rsFr_x.2; iframe
  rw [h2_0] at hb
  ihave #Hjc := jitOk_code hb $$ Hjo
  iapply osr_try hfx hxf hr3 hg h3_13 h3_8 h3_10 htg hdt hls hsm hm hx0 hx3 hxa hbs $$ HR IH Hv Hsl Hx F0 F8 F16 F24 Hj Hjc
  iapply wX_mono $$ Hcl
  iintro ⟨%j', Hj, Hjo⟩
  iexists fb, calls, loops, deopts, j', nb; iframe; isplitr; · ipureintro; exact hfb
  iexact Hcs
