/-
The compiler's error exit, `syntax_error` (`400004e8`).
-/
import JuicySteak.Sep.BinopS

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

/-- `" SyntaxError: "` -/
def seB : List Byte := sb " SyntaxError: "
def seT2 : List Byte := 58 :: seB
def seT1 : List Byte := 58 :: 37 :: 100 :: seT2
/-- The format string at `4000e078`: `"%s:%d: SyntaxError: "`. -/
def seF : List Byte := 37 :: 115 :: seT1

omit G HG in
theorem seF_img : (postText.drop 4).take (seF.length + 1) = seF ++ [0] := by
  decide +kernel

/-! ### Directives with a known parse -/

omit G HG in
theorem FmtS.dS {t r : List Byte} {a : BitVec 64} {args : List (BitVec 64)} {s : StrR} {ss : List StrR}
    {m : Nat} (h : parseDir t = ⟨false, 0, none, 0, 115, r⟩) (ha : a ≠ 0) (hsa : s.a = a)
    (hp : s.p.r = true) (h0 : 0 ∉ s.bs) (hr : FmtS r args ss m) :
    FmtS (37 :: t) (a :: args) (s :: ss) (s.bs.length + m) := by
  refine (show s :: ss = [s] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot]
    refine ⟨fun h => absurd h ha, fun _ => ?_⟩; simp_all
  simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

omit G HG in
theorem FmtS.dPS {t r : List Byte} {n a : BitVec 64} {args : List (BitVec 64)} {s : StrR}
    {ss : List StrR} {m : Nat} (h : parseDir t = ⟨false, 0, some none, 0, 115, r⟩) (ha : a ≠ 0)
    (hsa : s.a = a) (hp : s.p.r = true) (h0 : 0 ∉ s.bs) (hr : FmtS r args ss m) :
    FmtS (37 :: t) (n :: a :: args) (s :: ss) (s.bs.length + m) := by
  refine (show s :: ss = [s] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot]
    refine ⟨fun h => absurd h ha, fun _ => ?_⟩; simp_all
  simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

omit G HG in
theorem FmtS.dD {t r : List Byte} {v : BitVec 64} {args : List (BitVec 64)} {ss : List StrR}
    {m : Nat} (h : parseDir t = ⟨false, 0, none, 0, 100, r⟩) (hr : FmtS r args ss m) :
    FmtS (37 :: t) (v :: args) ss (26 + m) := by
  refine (show ss = [] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, intMax]
  simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

omit G HG in
theorem FmtS.dC {t r : List Byte} {v : BitVec 64} {args : List (BitVec 64)} {ss : List StrR}
    {m : Nat} (h : parseDir t = ⟨false, 0, none, 0, 99, r⟩) (hr : FmtS r args ss m) :
    FmtS (37 :: t) (v :: args) ss (1 + m) := by
  refine (show ss = [] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot]
  simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

omit G HG in
theorem seF_fmt (a l : BitVec 64) (args : List (BitVec 64)) (s : List Byte) (ha : a ≠ 0) (h0 : 0 ∉ s) :
    FmtS seF (a :: l :: args) [⟨a, .discard, rwPerm, s⟩] (s.length + (1 + (26 + (seT2.length + 0)))) :=
  FmtS.dS (r := seT1) rfl ha rfl rfl h0 <| FmtS.lit _ _ _ _ _ (by decide) <|
    FmtS.dD (r := seT2) rfl <| FmtS.lits seT2 (by decide +kernel) (FmtS.nil _)

/-- `cur_filename = fa` and `cur_line`. -/
def cpVarsF (fa : Addr) : IP :=
  iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗ ∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w)

omit HG in
set_option maxHeartbeats 8000000 in
/-- `syntax_error(fmt, ...)` (`400004e8`): print `file:line: SyntaxError: ` and the formatted
message to `stderr`, and exit with status 1. -/
theorem syntax_error_core {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm pf : Perm} {dqf : DFrac}
    {fs : List Byte} {ss : List StrR} {fa : Addr} {fn : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1440 ≤ (x 2).toNat)
    (hpm : pm.r = true) (hpf : pf.r = true) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64)
    (hV : ∃ mr, FmtS fs [x 11, x 12, x 13, x 14, x 15, x 16, x 17] ss mr ∧ mr < 2 ^ 64)
    (hfa : fa ≠ 0) (hfn0 : 0 ∉ fn) (hfn : fn.length < 2 ^ 38) :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ roImg pm -∗ □ bytesQ fa .discard rwPerm (fn ++ [0]) -∗
      cpVarsF fa -∗ slots (x 2 - 1440) 180 -∗ osIs os -∗ stdStreams os -∗
      bytesQ (x 10) dqf pf (fs ++ [0]) -∗ strsAt ss -∗ bnAt eBn -∗ anyBytes eDig 780 -∗ Φ 1 -∗
      WP (AExpr.run ⟨&syntax_error#64, x, f⟩) {{ Φ }} := by
  unfold cpVarsF
  iintro #Hc #HF #HI #HN ⟨Hfa, %wl, Hl⟩ Hs Hos
    ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HB HSs Hbn Hd HΦ
  obtain ⟨ho, he, hpo, hpe⟩ := hout
  ihave HM := roImg_str (pm := pm) 4 _ seF_img (by decide) $$ HI
  ihave ⟨HL, Hs⟩ := (slots_split (a := x 2 - 1440) (b := x 2 - 112) 166 14 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, Hs'⟩ := (slots_split (a := x 2 - 112) (b := x 2 - 56) 7 7 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w6, H6⟩, -⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w7, H7⟩, Hs⟩ := slots_succ.1 $$ Hs'
  ihave ⟨⟨%w8, H8⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w9, H9⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w10, H10⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w11, H11⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w12, H12⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w13, H13⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc with H9
  sl_step Hc with H4
  sl_step Hc with H8
  sl_step Hc with Hfa
  sl_step Hc with Hl
  sl_step Hc with H3
  sl_step Hc
  sl_step Hc with Hpe
  sl_step Hc with H7
  sl_step Hc
  sl_step Hc
  sl_step Hc with H11
  sl_step Hc
  sl_step Hc with H5
  sl_step Hc with H10
  sl_step Hc with H12
  sl_step Hc with H13
  sl_step Hc with H1
  sl_step Hc
  sl_regs y hy
  have hy2 : y 2 = x 2 - 112 := by rw [← hy]; sl_simp; bv_omega
  have hy0 : y 0 = 0 := by rw [← hy]; sl_simp; try exact hx0
  have hy10 : y 10 = pe := by rw [← hy]; sl_simp
  have hy11 : y 11 = &"%s:%d: SyntaxError: "#64 := by rw [← hy]; sl_simp
  ihave HL := slots_mv (b := y 2 - 1328) (by rw [hy2]; bv_omega) $$ HL
  iapply fprintf_spec (x := y) (fs := seF) (ss := [⟨fa, .discard, rwPerm, fn⟩])
    (m := fn.length + (1 + (26 + (seT2.length + 0))))
    hy0 (by rw [hy2]; bv_omega) hpm (by decide +kernel)
    (by rw [show seT2.length = 15 by decide +kernel]; omega) (by decide +kernel) pm hpm
    ⟨_, by rw [← hy]; sl_simp; simp only [regArgs]; exact seF_fmt _ _ _ fn hfa hfn0, le_refl _⟩
    (by rw [hy10]; exact hpe) he (by rw [hy2]; bv_omega)
    $$ Hc HF [HL] Hos [HFe] [HM] [] Hbn Hd
  · iexact HL
  · rw [hy10]; iexact HFe
  · rw [hy11]; iexact HM
  · simp only [strsAt]; isplitl []; · iexact HN
    iempintro
  iintro %os1 %x1 %f1 %⟨hc1, -, hs1⟩ HL Hos ⟨%fd, %u, %af, %pos, %hfd, HFe⟩ - - Hbn Hd
  have h12 : x1 2 = x 2 - 112 := by rw [hc1 2 (by decide), hy2]
  have h10 : x1 0 = 0 := by rw [hc1 0 (by decide), hy0]
  have h13 : x1 3 = gpAddr := by rw [hc1 3 (by decide), ← hy]; sl_simp; exact hgp
  have h19 : x1 9 = x 10 := by rw [hc1 9 (by decide), ← hy]; sl_simp
  rw [show y 1 &&& 18446744073709551614#64 = &syntax_error+0x50#64 by rw [← hy]; sl_simp]
  ihave ⟨-, HL⟩ := (slots_split (a := y 2 - 1328) (b := y 2 - 1248) 10 156 (by rw [hy2]; bv_omega)).1 $$ HL
  sl_step Hc with H1
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  obtain ⟨mr, hV, hmr⟩ := hV
  iapply vfprintf_spec (fs := fs) (ss := ss) (m := mr) (args := [x 11, x 12, x 13, x 14, x 15, x 16, x 17])
    (dqa := .own 1) (pa := rwPerm) (by sl_simp; try exact h10) (by sl_simp; rw [h12]; bv_omega)
    (by sl_simp; bv_omega) hpf rfl h0 hmr hfs pm hpm ⟨mr, hV, le_refl _⟩ (by sl_simp; exact hpe)
    (hfd.of_same hs1) (by sl_simp; rw [h12]; bv_omega)
    $$ Hc HF [HL] Hos [HFe] [HB] [H7 H8 H9 H10 H11 H12 H13] HSs Hbn Hd
  · sl_simp; rw [h12]; iapply slots_mv (by rw [hy2]; try bv_omega) $$ HL
  · sl_simp; rw [← hy10]; iexact HFe
  · sl_simp; rw [h19]; iexact HB
  · sl_simp
    rw [show x 2 + 18446744073709551504#64 + 56#64 = x 2 - 56 by bv_omega]
    simp only [argsAt]
    iframe H7 H8 H9 H10 H11 H12 H13
  iintro %os3 %x3 %f3 %⟨hc3, -, hs3⟩ HL Hos ⟨%fd, %u, %af, %pos, %hfd, HFe⟩ HB HA HSs Hbn Hd
  sl_simp
  have h32 : x3 2 = x 2 - 112 := by rw [hc3 2 (by decide)]; sl_simp; exact h12
  have h30 : x3 0 = 0 := by rw [hc3 0 (by decide)]; sl_simp; try exact h10
  have h33 : x3 3 = gpAddr := by rw [hc3 3 (by decide)]; sl_simp; exact h13
  ihave ⟨HL, HT⟩ := (slots_split (a := x 2 - 1360) (b := x 2 - 256) 138 18 (by bv_omega)).1 $$ [HL]
  · rw [h12]; iapply slots_mv (by bv_omega) $$ HL
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  iapply fputc_spec (fd := fd) (by sl_simp; try exact h30) (by sl_simp; rw [h32]; bv_omega)
    (hfd.of_same hs3) $$ Hc [HT] Hos [HFe]
  · sl_simp; rw [h32, show x 2 - 112 - 144 = x 2 - 256 by bv_omega]; iexact HT
  · sl_simp; iexact HFe
  iintro %os4 %x4 %pos4 %⟨hc4, hs4⟩ HT Hos HFe
  sl_simp
  have h42 : x4 2 = x 2 - 112 := by rw [hc4 2 (by decide)]; sl_simp; exact h32
  have h40 : x4 0 = 0 := by rw [hc4 0 (by decide)]; sl_simp; try exact h30
  have h43 : x4 3 = gpAddr := by rw [hc4 3 (by decide)]; sl_simp; exact h33
  sl_step Hc
  sl_step Hc
  ihave HL := (slots_split (a := x 2 - 1360) (b := x 2 - 256) 138 18 (by bv_omega)).2 $$ [HL HT]
  · iframe HL; iapply slots_mv (by bv_omega) $$ HT
  ihave ⟨-, HL⟩ := (slots_split (a := x 2 - 1360) (b := x 2 - 192) 146 10 (by bv_omega)).1 $$ HL
  have hs := hs1.trans (hs3.trans hs4)
  iapply libc_exit_spec (by sl_simp; try exact h40) (by sl_simp; rw [h42]; bv_omega)
    (by sl_simp; exact h43) $$ Hc [HL] Hos [Hpo Hpe HFo HFe] [HΦ]
  · sl_simp; rw [h42, show x 2 - 112 - 80 = x 2 - 192 by bv_omega]; iexact HL
  · iexists po, pe, fo, uo, ao, fd, u, af, qo, pos4
    iframe Hpo Hpe HFo HFe
    ipureintro; exact ⟨ho.of_same hs, (hfd.of_same (hs3.trans hs4)), hpo, hpe⟩
  · sl_simp; (try rw [h40]); iexact HΦ


/-- The compiler's persistent context: the runtime's, and the NUL-terminated file name `fn` at
`fa` (`cur_filename`), and `opt.dump_bytecode = 0`. -/
def cCtx (pm : Perm) (fa : Addr) (fn : List Byte) : IP :=
  iprop(rtCtx pm ∗ ⌜fa ≠ 0 ∧ 0 ∉ fn ∧ fn.length < 2 ^ 38⌝ ∗ bytesQ fa .discard rwPerm (fn ++ [0]) ∗
    ptsN &opt+0xe#64 .discard rwPerm 1 0#8)

instance {pm fa fn} : Persistent (cCtx pm fa fn) := by unfold cCtx rtCtx roImg; infer_instance

omit HG in
theorem cCtx_rt {pm : Perm} {fa : Addr} {fn : List Byte} : cCtx pm fa fn ⊢ rtCtx pm := by
  unfold cCtx; iintro ⟨H, -⟩; iexact H

set_option maxHeartbeats 4000000 in
/-- `syntax_error(fmt, ...)` over the runtime's world. -/
theorem syntax_error_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm pf : Perm} {dqf : DFrac}
    {fs : List Byte} {ss : List StrR} {fa : Addr} {fn : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1440 ≤ (x 2).toNat)
    (hpf : pf.r = true) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64)
    (hV : ∃ mr, FmtS fs [x 11, x 12, x 13, x 14, x 15, x 16, x 17] ss mr ∧ mr < 2 ^ 64) :
    ⊢ □ cCtx pm fa fn -∗ cpVarsF fa -∗ slots (x 2 - 1440) 180 -∗ rtWorld -∗
      bytesQ (x 10) dqf pf (fs ++ [0]) -∗ strsAt ss -∗ Φ 1 -∗
      WP (AExpr.run ⟨&syntax_error#64, x, f⟩) {{ Φ }} := by
  iintro #HC HV Hs HW HB HSs HΦ
  unfold cCtx rtCtx
  icases HC with ⟨⟨%hpm, Hc, HF, -, -, HI⟩, %⟨hfa, hfn0, hfn⟩, HN, -⟩
  ihave ⟨%os, Hos, HS, -, -, -, Hbn, Hd, -⟩ := rtWorld_open.1 $$ HW
  iapply syntax_error_core hx0 hgp hsp hsl hpm hpf h0 hfs hV hfa hfn0 hfn
    $$ Hc HF HI HN HV Hs Hos HS HB HSs Hbn Hd HΦ

set_option maxHeartbeats 4000000 in
/-- `syntax_error(msg)` with a literal message `s` at offset `j` of the read-only data. -/
theorem syntax_error_lit {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} (j : Nat) (s : List Byte)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1440 ≤ (x 2).toNat)
    (h10 : x 10 = &_etext#64 + BitVec.ofNat 64 j)
    (h : (postText.drop j).take (s.length + 1) = s ++ [0]) (hj : j ≤ 18560) (h0 : 0 ∉ s)
    (h37 : 37 ∉ s) (hs : s.length < 2 ^ 64) :
    ⊢ □ cCtx pm fa fn -∗ cpVarsF fa -∗ slots (x 2 - 1440) 180 -∗ rtWorld -∗ Φ 1 -∗
      WP (AExpr.run ⟨&syntax_error#64, x, f⟩) {{ Φ }} := by
  iintro #HC HV Hs HW HΦ
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, -, -, -, -, HI⟩
  ihave HM := roImg_str (pm := pm) j s h hj $$ HI
  iapply syntax_error_spec (dqf := .discard) (pf := pm) (fs := s) (ss := []) hx0 hgp hsp hsl hpm h0 hs
    ⟨_, by simpa using FmtS.lits (args := [x 11, x 12, x 13, x 14, x 15, x 16, x 17]) s h37 (FmtS.nil _),
      by omega⟩ $$ HC HV Hs HW [HM] [] HΦ
  · rw [h10]; iexact HM
  · simp only [strsAt]; iempintro

end JuicySteak.Sep
