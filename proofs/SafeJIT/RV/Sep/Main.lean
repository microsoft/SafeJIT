/-
`main` (`4000017c`): option parsing, reading the script, compiling it and running it.

`main_spec` reduces the safety of `main` to the specifications of the runtime (`VC`, the
interpreter) and of the bytecode compiler (`CP`), for all command-line arguments.
-/
import SafeJIT.RV.Sep.Intf.Main
import SafeJIT.RV.Sep.Intf.StrEq
import SafeJIT.RV.Sep.Intf.BinopS

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Sep.atoi_spec.Stmt]
variable [Holds SafeJIT.Sep.fprintf_spec.Stmt]
variable [Holds SafeJIT.Sep.libc_exit_spec.Stmt]
variable [Holds SafeJIT.Sep.strcmp_eq_spec.Stmt]
variable [Holds SafeJIT.Sep.strncmp_spec.Stmt]
/-! ## `usage` -/

/-- `"usage: "` -/
def usPre : List Byte := sb "usage: "
/-- The usage text between `%s` and the first `%d`. -/
def usA : List Byte := sb " [options] file.js\n  --no-jit            interpret only\n  --jit-threshold=N   calls/loop iterations before JIT compiling (default "
/-- The usage text between the two `%d`s. -/
def usB : List Byte := sb ")\n  --max-deopts=N      deopts per function before giving up on it (default "
/-- The usage text after the second `%d`. -/
def usC : List Byte := sb ")\n  --trace-jit         log compilations, OSR entries and deopts\n  --dump-jit          print generated RV64 code with feedback per bytecode\n  --dump-bytecode     print bytecode of every function\n"

/-- The format string at `4000e8f0`. -/
def usF : List Byte := usPre ++ 37 :: 115 :: usA ++ 37 :: 100 :: usB ++ 37 :: 100 :: usC

omit G HG in
theorem usF_img : (postText.drop 2080).take (usF.length + 1) = usF ++ [0] := by
  decide +kernel

/-- The string `usage` prints for `argv[0]`: none for `NULL`. -/
def usStr (a : Addr) (pa : Perm) (s : List Byte) : List StrR :=
  if a = 0 then [] else [⟨a, .discard, pa, s⟩]

set_option maxRecDepth 100000 in
omit G HG in
theorem usF_fmt (a b c : BitVec 64) (args : List (BitVec 64)) (s : List Byte) {pa : Perm}
    (hpa : pa.r = true) (h0 : 0 ∉ s) :
    FmtS usF (a :: b :: c :: args) (usStr a pa s)
      (usPre.length + (max s.length 6 + (usA.length + (26 + (usB.length + (26 + (usC.length + 0))))))) := by
  have hs : parseDir (115#8 :: (usA ++ 37#8 :: 100#8 :: (usB ++ 37#8 :: 100#8 :: usC))) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115,
        rest := usA ++ 37#8 :: 100#8 :: (usB ++ 37#8 :: 100#8 :: usC) } := by rfl
  have hd1 : parseDir (100#8 :: (usB ++ 37#8 :: 100#8 :: usC)) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 100,
        rest := usB ++ 37#8 :: 100#8 :: usC } := by rfl
  have hd2 : parseDir (100#8 :: usC) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 100, rest := usC } := by rfl
  unfold usF
  refine FmtS.lits usPre (by decide +kernel) ?_
  refine (show usStr a pa s = usStr a pa s ++ [] from (List.append_nil _).symm) ▸
    FmtS.dir (115#8 :: (usA ++ 37#8 :: 100#8 :: (usB ++ 37#8 :: 100#8 :: usC))) _ _ _ _ _ ?_ ?_
  · by_cases ha : a = 0
    · simp [DirS, hs, usStr, ha, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot]
      exact Nat.le_max_right _ _
    · simp [DirS, hs, usStr, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot]
      exact ⟨fun h => absurd h ha, fun _ => ⟨_, if_neg ha, rfl, hpa, h0, Nat.le_max_left _ _⟩⟩
  simp only [hs, Dir.hasArg, Dir.isInt, Dir.nargs]
  refine FmtS.lits usA (by decide +kernel) ?_
  refine (show ([] : List StrR) = [] ++ [] from rfl) ▸
    FmtS.dir (100#8 :: (usB ++ 37#8 :: 100#8 :: usC)) _ _ _ _ _ ?_ ?_
  · simp [DirS, hd1, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, intMax]
  simp only [hd1, Dir.hasArg, Dir.isInt, Dir.nargs]
  refine FmtS.lits usB (by decide +kernel) ?_
  refine (show ([] : List StrR) = [] ++ [] from rfl) ▸ FmtS.dir (100#8 :: usC) _ _ _ _ _ ?_ ?_
  · simp [DirS, hd2, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, intMax]
  simp only [hd2, Dir.hasArg, Dir.isInt, Dir.nargs]
  exact FmtS.lits usC (by decide +kernel) (FmtS.nil _)

instance {a pa s} : Persistent (argv0 (G := G) a pa s) := by unfold argv0; infer_instance

set_option maxRecDepth 100000 in
theorem usLens : usPre.length = 7 ∧ usA.length = 130 ∧ usB.length = 76 ∧ usC.length = 195 := by
  decide +kernel

theorem argv0_strs {a : Addr} {pa : Perm} {s : List Byte} :
    argv0 a pa s ⊢ strsAt (usStr a pa s) ∗ ⌜0 ∉ s⌝ ∗ ⌜s.length < 2 ^ 47⌝ := by
  unfold argv0 usStr cstrQ
  iintro (%⟨h, hs⟩ | ⟨%⟨h, hl⟩, ⟨%h0, H⟩⟩)
  · rw [if_pos h]; simp only [strsAt]; isplitl []; · iempintro
    subst hs; ipureintro; simp
  · rw [if_neg h]; simp only [strsAt]
    isplitl [H]; · isplitl [H]; · iexact H
                   iempintro
    ipureintro; exact ⟨h0, hl⟩

set_option maxHeartbeats 8000000 in

spec_holds usage_spec := by
  iintro #Hc #HF #HI #HA Hs Ht Hm HW HΦ
  ihave ⟨%os, Hos, ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩,
    -, -, -, Hbn, Hd, -⟩ := rtWorld_open.1 $$ HW
  obtain ⟨ho, he, hpo, hpe⟩ := hout
  ihave ⟨HSs, %h0s, %hls⟩ := argv0_strs $$ HA
  ihave HM := roImg_str (pm := pm) 2080 _ usF_img (by decide) $$ HI
  ihave ⟨HL, Hs⟩ := (slots_split (a := x 2 - 1344) (b := x 2 - 16) 166 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have hy2 : y 2 = x 2 - 16 := by rw [← hy]; sl_simp; bv_omega
  have hy0 : y 0 = 0 := by rw [← hy]; sl_simp; try exact hx0
  have hy12 : y 12 = x 10 := by rw [← hy]; sl_simp
  have hy11 : y 11 = &rodata+0x820#64 := by rw [← hy]; sl_simp
  have hy10 : y 10 = pe := by rw [← hy]; sl_simp
  iapply fprintf_spec (x := y) (fs := usF) (ss := usStr (x 10) pa s)
    (m := usPre.length + (max s.length 6 + (usA.length + (26 + (usB.length + (26 + (usC.length + 0)))))))
    hy0 (by rw [hy2]; bv_omega) hpm (by decide +kernel) (by rw [usLens.1, usLens.2.1, usLens.2.2.1, usLens.2.2.2]; omega)
    (by decide +kernel) pm hpm
    ⟨_, by rw [← hy]; sl_simp; exact usF_fmt _ _ _ _ s hpa h0s, le_refl _⟩
    (by rw [hy10]; exact hpe) he (by rw [hy2]; bv_omega)
    $$ Hc HF [HL] Hos [HFe] [HM] [HSs] Hbn Hd
  · rw [hy2, show x 2 - 16 - 1328 = x 2 - 1344 by bv_omega]; iexact HL
  · rw [hy10]; iexact HFe
  · rw [hy11]; iexact HM
  · iexact HSs
  iintro %os1 %x1 %f1 %⟨hc1, -, hs1⟩ HL Hos ⟨%fd, %u, %af, %pos, %hfd, HFe⟩ HB HSs Hbn Hd
  have h12 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide), hy2]
  have h10 : x1 0 = 0 := by rw [hc1 0 (by decide), hy0]
  have h13 : x1 3 = gpAddr := by rw [hc1 3 (by decide), ← hy]; sl_simp; exact hgp
  rw [show y 1 &&& 18446744073709551614#64 = &usage+0x2c#64 by rw [← hy]; sl_simp]
  sl_step Hc
  sl_step Hc
  ihave ⟨-, HL⟩ := (slots_split (a := y 2 - 1328) (b := y 2 - 80) 156 10 (by rw [hy2]; bv_omega)).1 $$ HL
  iapply libc_exit_spec (by sl_simp; try exact h10) (by sl_simp; rw [h12]; bv_omega)
    (by sl_simp; exact h13) $$ Hc [HL] Hos [Hpo Hpe HFo HFe] [HΦ]
  · sl_simp; rw [h12, ← hy2]; iexact HL
  · iexists po, pe, fo, uo, ao, fd, u, af, qo, pos
    iframe Hpo Hpe HFo
    rw [← hy10]
    iframe HFe
    ipureintro; exact ⟨ho.of_same hs1, hfd.of_same hs1, hpo, hy10 ▸ hpe⟩
  · sl_simp; iexact HΦ

/-! ## Option parsing -/

def sNoJit : List Byte := sb "--no-jit"
def sThr : List Byte := sb "--jit-threshold="
def sMd : List Byte := sb "--max-deopts="

theorem rtWorld_errno : rtWorld ⊢ errno ∗ (errno -∗ rtWorld) := by
  iintro HW
  ihave ⟨%os, Hos, HS, He, Ha, Hh, Hb, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  iframe He; iintro He; iapply rtWorld_open.2; iexists os; iframe

instance {a} : Persistent (argvHd (G := G) a) := by unfold argvHd; infer_instance

instance {a} : Persistent (fileArg (G := G) a) := by unfold fileArg; infer_instance

theorem mCtx_open {pm : Perm} {Φ : Byte → IP} :
    mCtx pm Φ ⊢ ⌜pm.r = true⌝ ∗ textCode ∗ fmtRo pm ∗ roImg pm ∗ Φ 2 := by unfold mCtx; exact .rfl

omit G in
theorem MLSt.clob {sp av : Addr} {y z : Nat → BitVec 64} {rs : List Nat} (h : MLSt sp av y)
    (hc : Clobbers y z rs) (hrs : ∀ r ∈ [0, 2, 3, 19, 20, 21, 22, 23, 25, 26, 27], r ∉ rs := by decide) :
    MLSt sp av z :=
  ⟨(hc 0 (hrs 0 (by simp))).trans h.x0, (hc 3 (hrs 3 (by simp))).trans h.gp,
    (hc 2 (hrs 2 (by simp))).trans h.sp, (hc 19 (hrs 19 (by simp))).trans h.s3,
    (hc 20 (hrs 20 (by simp))).trans h.s4, (hc 21 (hrs 21 (by simp))).trans h.s5,
    (hc 22 (hrs 22 (by simp))).trans h.s6, (hc 23 (hrs 23 (by simp))).trans h.s7,
    (hc 25 (hrs 25 (by simp))).trans h.s9, (hc 26 (hrs 26 (by simp))).trans h.s10,
    (hc 27 (hrs 27 (by simp))).trans h.s11⟩

section mloop
variable {sp av : Addr} {f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
  (hsp : sp.toNat % 16 = 0) (hsl : 1344 ≤ sp.toNat) (hav : av.toNat % 8 = 0)

/-- `step: s0 += 8; if (s0 == s2) exit; else loop` (`40000204`). -/
theorem ml_next {P : IP} {y : Nat → BitVec 64} {s0 : Addr} {m : Nat} (hst : MLSt sp av y)
    (h8 : y 8 = s0) (h18 : y 18 = s0 + BitVec.ofNat 64 (8 * (m + 1))) (hb : s0.toNat + 8 * (m + 1) < 2 ^ 64)
    (hn : 0 < m → ∀ y', MLSt sp av y' → y' 8 = s0 + 8 → y' 18 = y 18 → y' 24 = y 24 →
      ⊢ mlAt P sp av f Φ pm &main+0x90#64 y') :
    ⊢ mlAt P sp av f Φ pm &main+0x88#64 y := by
  iintro #HP #HC #HH #HF Hs Ho HW K
  ihave ⟨%hpm, #Hc, -⟩ := mCtx_open $$ HC
  sl_step Hc
  sl_step Hc
  sl_cases hbr
  · sl_regs z hz
    have hzs : MLSt sp av z := hst.clob (rs := [8]) (by subst hz; eclobu (fun _ _ => rfl))
    iapply K $$ %_ %hzs [] Hs Ho HW
    rw [show z 24 = y 24 by subst hz; sl_simp]; iexact HF
  · have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; exfalso; apply hbr; rw [h8, h18]
      · exact h
    sl_regs z hz
    iapply hn hm z (hst.clob (rs := [8]) (by subst hz; eclobu (fun _ _ => rfl))) (by subst hz; sl_simp; first | (rw [h8]; done) | simp [h8, updX] | trace_state)
      (by subst hz; sl_simp) (by subst hz; sl_simp) $$ HP HC HH [] Hs Ho HW K
    rw [show z 24 = y 24 by subst hz; sl_simp]; iexact HF

/-- `s0 += 8; if (s0 != s2) loop; else exit`, after `--trace-jit` (`4000025c`). -/
theorem ml_next_tr {P : IP} {y : Nat → BitVec 64} {s0 : Addr} {m : Nat} (hst : MLSt sp av y)
    (h8 : y 8 = s0) (h18 : y 18 = s0 + BitVec.ofNat 64 (8 * (m + 1))) (hb : s0.toNat + 8 * (m + 1) < 2 ^ 64)
    (hn : 0 < m → ∀ y', MLSt sp av y' → y' 8 = s0 + 8 → y' 18 = y 18 → y' 24 = y 24 →
      ⊢ mlAt P sp av f Φ pm &main+0x90#64 y') :
    ⊢ mlAt P sp av f Φ pm &main+0xe0#64 y := by
  iintro #HP #HC #HH #HF Hs Ho HW K
  ihave ⟨%hpm, #Hc, -⟩ := mCtx_open $$ HC
  sl_step Hc
  sl_step Hc
  sl_cases hbr
  · have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; exfalso; apply hbr; rw [h8, h18]
      · exact h
    sl_regs z hz
    iapply hn hm z (hst.clob (rs := [8]) (by subst hz; eclobu (fun _ _ => rfl))) (by subst hz; sl_simp; first | (rw [h8]; done) | simp [h8, updX] | trace_state)
      (by subst hz; sl_simp) (by subst hz; sl_simp) $$ HP HC HH [] Hs Ho HW K
    rw [show z 24 = y 24 by subst hz; sl_simp]; iexact HF
  · sl_regs z hz
    have hzs : MLSt sp av z := hst.clob (rs := [8]) (by subst hz; eclobu (fun _ _ => rfl))
    iapply K $$ %_ %hzs [] Hs Ho HW
    rw [show z 24 = y 24 by subst hz; sl_simp]; iexact HF

include hsp hsl hav in
/-- Exit through `usage(argv[0])` (`40000404`). -/
theorem ml_usage {P : IP} {y : Nat → BitVec 64} (hst : MLSt sp av y) :
    ⊢ mlAt P sp av f Φ pm &main+0x288#64 y := by
  iintro #HP #HC #HH #HF Hs Ho HW K
  ihave ⟨%hpm, #Hc, #HFm, #HI, #HΦ⟩ := mCtx_open $$ HC
  ihave ⟨%p, %s, #Hp, #H0⟩ := argvHd_open $$ HH
  ihave ⟨%b, %thr, %md, %tj, %dj, %db, Hb, Ht, Hm, Htj, Hdj, Hdb⟩ := optSt_open $$ Ho
  have h26 := hst.s10
  sl_step Hc with Hp
  sl_step Hc
  sl_regs z hz
  iapply usage_spec (x := z) (s := s) (pa := rwPerm) (by subst hz; sl_simp; exact hst.x0) (by subst hz; sl_simp; exact hst.gp)
    (by subst hz; sl_simp; rw [hst.sp]; exact hsp) (by subst hz; sl_simp; rw [hst.sp]; exact hsl) hpm rfl
    $$ Hc HFm HI [] [Hs] Ht Hm HW HΦ
  · rw [show z 10 = p by subst hz; sl_simp]; iexact H0
  · rw [show z 2 = sp by subst hz; sl_simp; exact hst.sp]; iexact Hs

/-- The state inside an iteration for the argument `e`. -/
structure ItSt (sp av s0 : Addr) (m : Nat) (e : Addr × List Byte) (z : Nat → BitVec 64) : Prop where
  ml : MLSt sp av z
  r8 : z 8 = s0
  r9 : z 9 = e.1
  r18 : z 18 = s0 + BitVec.ofNat 64 (8 * (m + 1))

omit G in
theorem ItSt.clob {s0 : Addr} {m : Nat} {e : Addr × List Byte} {y z : Nat → BitVec 64} {rs : List Nat}
    (h : ItSt sp av s0 m e y) (hc : Clobbers y z rs)
    (hrs : ∀ r ∈ [0, 2, 3, 8, 9, 18, 19, 20, 21, 22, 23, 25, 26, 27], r ∉ rs := by decide) :
    ItSt sp av s0 m e z :=
  ⟨h.ml.clob hc (fun r hr => hrs r (by simp at hr ⊢; omega)), (hc 8 (hrs 8 (by simp))).trans h.r8,
    (hc 9 (hrs 9 (by simp))).trans h.r9, (hc 18 (hrs 18 (by simp))).trans h.r18⟩

/-- The persistent facts of an iteration. -/
abbrev miP (t : List (Addr × List Byte)) (s0 : Addr) (e : Addr × List Byte) : IP :=
  iprop(argvAt (s0 + 8) t ∗ cstrQ e.1 .discard rwPerm e.2)

section iter
variable {t : List (Addr × List Byte)} {s0 : Addr} {e : Addr × List Byte} {m : Nat}
  (hb : s0.toNat + 8 * (m + 1) < 2 ^ 64) (he : e.1 ≠ 0 ∧ e.2.length < 2 ^ 47)
  (hn : 0 < m → ∀ y', MLSt sp av y' → y' 8 = s0 + 8 → y' 18 = s0 + BitVec.ofNat 64 (8 * (m + 1)) →
    ⊢ mlAt (argvAt (s0 + 8) t) sp av f Φ pm &main+0x90#64 y')

include hb hn in
/-- Continue with the next argument (`40000204`). -/
theorem mi_next {y : Nat → BitVec 64} (hst : ItSt sp av s0 m e y) :
    ⊢ □ cstrQ e.1 .discard rwPerm e.2 -∗ mlAt (argvAt (s0 + 8) t) sp av f Φ pm &main+0x88#64 y := by
  iintro - 
  iapply ml_next hst.ml hst.r8 hst.r18 hb (fun hm y' h1 h2 h3 _ => hn hm y' h1 h2 (h3.trans hst.r18))

include hsp hsl hav hb he hn in
/-- A non-option argument: the script, unless it starts with `-` or is the second one (`400003c4`). -/
theorem mi_file {y : Nat → BitVec 64} (hst : ItSt sp av s0 m e y) :
    ⊢ mlAt (miP t s0 e) sp av f Φ pm &main+0x248#64 y := by
  iintro #⟨HT, HS⟩ #HC #HH #HF Hs Ho HW K
  ihave ⟨%hpm, #Hc, -⟩ := mCtx_open $$ HC
  ihave ⟨%h0, HB⟩ := (show cstrQ e.1 .discard rwPerm e.2 ⊢ ⌜0 ∉ e.2⌝ ∗ bytesQ e.1 .discard rwPerm (e.2 ++ [0]) from by unfold cstrQ; exact .rfl) $$ HS
  ihave ⟨Ha, -⟩ := bytesQ_read (e.2 ++ [0]) 0 e.1 (by simp) $$ HB
  have h9 := hst.r9
  sl_step Hc with Ha
  sl_step Hc
  sl_step Hc
  sl_cases hd
  · iapply ml_usage hsp hsl hav (hst.ml.clob (rs := [14, 15]) (by eclobu (fun _ _ => rfl)))
      $$ HT HC HH [] Hs Ho HW K
    sl_simp; iexact HF
  sl_step Hc
  sl_cases h8
  · iapply ml_usage hsp hsl hav (hst.ml.clob (rs := [14, 15]) (by eclobu (fun _ _ => rfl)))
      $$ HT HC HH [] Hs Ho HW K
    sl_simp; iexact HF
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz' : ItSt sp av s0 m e z := hst.clob (rs := [14, 15, 24]) (by subst hz; eclobu (fun _ _ => rfl))
  iapply mi_next hb hn hz' $$ HS HT HC HH [] Hs Ho HW K
  rw [show z 24 = e.1 by subst hz; sl_simp; exact h9]
  unfold fileArg; iright; iexists e.2; isplitr; · ipureintro; exact he
  iexact HS

include hsp hsl hav hb he hn in
/-- `--dump-bytecode` (`400003a0`). -/
theorem mi_db {y : Nat → BitVec 64} (hst : ItSt sp av s0 m e y) :
    ⊢ mlAt (miP t s0 e) sp av f Φ pm &main+0x224#64 y := by
  iintro #HP #HC #HH #HF Hs Ho HW K
  ihave ⟨#HT, #HS⟩ := HP
  ihave ⟨%hpm, #Hc, -, #HI, -⟩ := mCtx_open $$ HC
  ihave #HD := ro_cstr (pm := pm) 2584 sDb &"--dump-bytecode"#64 rfl (by decide +kernel) (by decide) (by decide +kernel) $$ HI
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  iapply strcmp_eq_spec z f .discard .discard rwPerm pm rfl hpm e.2 sDb
    (by subst hz; sl_simp; exact hst.ml.x0) Φ $$ Hc [] [] [Hs Ho HW K]
  · rw [show z 10 = e.1 by subst hz; sl_simp; exact hst.r9]; iexact HS
  · rw [show z 11 = &"--dump-bytecode"#64 by subst hz; sl_simp <;> (try simp only [hst.ml.s4, hst.ml.s7, hst.ml.s11]) <;> (try rfl)]; iexact HD
  iintro - - %x1 %⟨hc1, hr1⟩
  have hs1 : ItSt sp av s0 m e x1 :=
    (hst.clob (rs := [1, 10, 11, 15]) (by subst hz; eclobu (fun _ _ => rfl))).clob hc1
  rw [show z 1 &&& ~~~1#64 = &main+0x234#64 by subst hz; sl_simp]
  sl_step Hc
  sl_cases hr
  · iapply mi_file hsp hsl hav hb he hn hs1 $$ HP HC HH [] Hs Ho HW K
    rw [show x1 24 = y 24 by rw [hc1 24 (by decide)]; subst hz; sl_simp]; iexact HF
  · ihave ⟨%b, %thr, %md, %tj, %dj, %db, Hb, Ht, Hm, Htj, Hdj, Hdb⟩ := optSt_open $$ Ho
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    iapply mi_next hb hn (hs1.clob (rs := [14, 15]) (by subst hw; eclobu (fun _ _ => rfl)))
      $$ HS HT HC HH [] Hs [Hb Ht Hm Htj Hdj Hdb] HW K
    · rw [show w 24 = y 24 by subst hw; sl_simp; rw [hc1 24 (by decide)]; subst hz; sl_simp]; iexact HF
    · unfold optSt; iexists _, _, _, _, _, _; iframe

include hsp hsl hav hb he hn in
/-- `--dump-jit` (`40000378`). -/
theorem mi_dj {y : Nat → BitVec 64} (hst : ItSt sp av s0 m e y) :
    ⊢ mlAt (miP t s0 e) sp av f Φ pm &main+0x1fc#64 y := by
  iintro #HP #HC #HH #HF Hs Ho HW K
  ihave ⟨#HT, #HS⟩ := HP
  ihave ⟨%hpm, #Hc, -, #HI, -⟩ := mCtx_open $$ HC
  ihave #HD := ro_cstr (pm := pm) 2568 sDj &"--dump-jit"#64 rfl (by decide +kernel) (by decide) (by decide +kernel) $$ HI
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  iapply strcmp_eq_spec z f .discard .discard rwPerm pm rfl hpm e.2 sDj
    (by subst hz; sl_simp; exact hst.ml.x0) Φ $$ Hc [] [] [Hs Ho HW K]
  · rw [show z 10 = e.1 by subst hz; sl_simp; exact hst.r9]; iexact HS
  · rw [show z 11 = &"--dump-jit"#64 by subst hz; sl_simp <;> (try simp only [hst.ml.s4, hst.ml.s7, hst.ml.s11]) <;> (try rfl)]; iexact HD
  iintro - - %x1 %⟨hc1, hr1⟩
  have hs1 : ItSt sp av s0 m e x1 :=
    (hst.clob (rs := [1, 10, 11, 15]) (by subst hz; eclobu (fun _ _ => rfl))).clob hc1
  rw [show z 1 &&& ~~~1#64 = &main+0x208#64 by subst hz; sl_simp]
  sl_step Hc
  sl_cases hr
  · iapply mi_db hsp hsl hav hb he hn hs1 $$ HP HC HH [] Hs Ho HW K
    rw [show x1 24 = y 24 by rw [hc1 24 (by decide)]; subst hz; sl_simp]; iexact HF
  · ihave ⟨%b, %thr, %md, %tj, %dj, %db, Hb, Ht, Hm, Htj, Hdj, Hdb⟩ := optSt_open $$ Ho
    have h19 := hs1.ml.s3
    have h25 := hs1.ml.s9
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    iapply mi_next hb hn (hs1.clob (rs := []) (by subst hw; eclobu (fun _ _ => rfl)))
      $$ HS HT HC HH [] Hs [Hb Ht Hm Htj Hdj Hdb] HW K
    · rw [show w 24 = y 24 by subst hw; sl_simp; rw [hc1 24 (by decide)]; subst hz; sl_simp]; iexact HF
    · unfold optSt; iexists _, _, _, _, _, _; iframe

include hsp hsl hav hb he hn in
/-- `--trace-jit` (`40000248`). -/
theorem mi_tr {y : Nat → BitVec 64} (hst : ItSt sp av s0 m e y) :
    ⊢ mlAt (miP t s0 e) sp av f Φ pm &main+0xcc#64 y := by
  iintro #HP #HC #HH #HF Hs Ho HW K
  ihave ⟨#HT, #HS⟩ := HP
  ihave ⟨%hpm, #Hc, -, #HI, -⟩ := mCtx_open $$ HC
  ihave #HD := ro_cstr (pm := pm) 2552 sTr &"--trace-jit"#64 rfl (by decide +kernel) (by decide) (by decide +kernel) $$ HI
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  iapply strcmp_eq_spec z f .discard .discard rwPerm pm rfl hpm e.2 sTr
    (by subst hz; sl_simp; exact hst.ml.x0) Φ $$ Hc [] [] [Hs Ho HW K]
  · rw [show z 10 = e.1 by subst hz; sl_simp; exact hst.r9]; iexact HS
  · rw [show z 11 = &"--trace-jit"#64 by subst hz; sl_simp <;> (try simp only [hst.ml.s4, hst.ml.s7, hst.ml.s11]) <;> (try rfl)]; iexact HD
  iintro - - %x1 %⟨hc1, hr1⟩
  have hs1 : ItSt sp av s0 m e x1 :=
    (hst.clob (rs := [1, 10, 11, 15]) (by subst hz; eclobu (fun _ _ => rfl))).clob hc1
  rw [show z 1 &&& ~~~1#64 = &main+0xd8#64 by subst hz; sl_simp]
  sl_step Hc
  sl_cases hr
  · iapply mi_dj hsp hsl hav hb he hn hs1 $$ HP HC HH [] Hs Ho HW K
    rw [show x1 24 = y 24 by rw [hc1 24 (by decide)]; subst hz; sl_simp]; iexact HF
  · ihave ⟨%b, %thr, %md, %tj, %dj, %db, Hb, Ht, Hm, Htj, Hdj, Hdb⟩ := optSt_open $$ Ho
    have h19 := hs1.ml.s3
    have h25 := hs1.ml.s9
    sl_step Hc
    sl_regs w hw
    have hw' : ItSt sp av s0 m e w := hs1.clob (rs := []) (by subst hw; eclobu (fun _ _ => rfl))
    iapply ml_next_tr hw'.ml hw'.r8 hw'.r18 hb (fun hm y' h1 h2 h3 _ => hn hm y' h1 h2 (h3.trans hw'.r18))
      $$ HT HC HH [] Hs [Hb Ht Hm Htj Hdj Hdb] HW K
    · rw [show w 24 = y 24 by subst hw; sl_simp; rw [hc1 24 (by decide)]; subst hz; sl_simp]; iexact HF
    · unfold optSt; iexists _, _, _, _, _, _; iframe

include hsp hsl hav hb hn in
/-- `opt.jit_threshold = atoi(s1 + 16)` (`40000368`). -/
theorem mi_thrA {y : Nat → BitVec 64} (hst : ItSt sp av s0 m e y) (hk : 16 ≤ e.2.length) :
    ⊢ mlAt (miP t s0 e) sp av f Φ pm &main+0x1ec#64 y := by
  iintro #HP #HC #HH #HF Hs Ho HW K
  ihave ⟨#HT, #HS⟩ := HP
  ihave ⟨%hpm, #Hc, -⟩ := mCtx_open $$ HC
  ihave ⟨%b, %thr, %md, %tj, %dj, %db, Hb, Ht, Hm, Htj, Hdj, Hdb⟩ := optSt_open $$ Ho
  ihave ⟨He, Hw⟩ := rtWorld_errno $$ HW
  ihave ⟨Hs, Hs4⟩ := (slots_split_top (a := sp - 1344) (b := sp - 32) (k := 168) 4 (by omega)
    (by bv_omega)).1 $$ Hs
  ihave #HB := cstr_drop 16 hk $$ HS
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply atoi_spec z f .discard rwPerm (e.2.drop 16) Φ (by subst hz; sl_simp; exact hst.ml.x0)
    (by subst hz; sl_simp; exact hst.ml.gp) (by subst hz; sl_simp; rw [hst.ml.sp]; exact hsp) rfl
    $$ Hc [Hs4] He [] [Hs Hb Ht Hm Htj Hdj Hdb Hw K]
  · rw [show z 2 = sp by subst hz; sl_simp; exact hst.ml.sp]; iexact Hs4
  · rw [show z 10 = e.1 + BitVec.ofNat 64 16 by subst hz; sl_simp; rw [hst.r9]]; iexact HB
  iintro %x1 %hc1 Hs4 He -
  have hs1 : ItSt sp av s0 m e x1 :=
    (hst.clob (rs := [1, 10]) (by subst hz; eclobu (fun _ _ => rfl))).clob hc1 (by simp [callerSaved])
  rw [show z 1 &&& ~~~1#64 = &main+0x1f4#64 by subst hz; sl_simp]
  have h19 := hs1.ml.s3
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply mi_next hb hn (hs1.clob (rs := []) (by subst hw; eclobu (fun _ _ => rfl)))
    $$ HS HT HC HH [] [Hs Hs4] [Hb Ht Hm Htj Hdj Hdb] [He Hw] K
  · rw [show w 24 = y 24 by subst hw; sl_simp; rw [hc1 24 (by decide)]; subst hz; sl_simp]; iexact HF
  · iapply (slots_split_top (a := sp - 1344) (b := sp - 32) (k := 168) 4 (by omega) (by bv_omega)).2
    rw [show z 2 = sp by subst hz; sl_simp; exact hst.ml.sp]; iframe
  · unfold optSt; iexists _, _, _, _, _, _; iframe
  · iapply Hw; iexact He

include hsp hsl hav hb hn in
/-- `opt.max_deopts = atoi(s1 + 13)` (`40000390`). -/
theorem mi_mdA {y : Nat → BitVec 64} (hst : ItSt sp av s0 m e y) (hk : 13 ≤ e.2.length) :
    ⊢ mlAt (miP t s0 e) sp av f Φ pm &main+0x214#64 y := by
  iintro #HP #HC #HH #HF Hs Ho HW K
  ihave ⟨#HT, #HS⟩ := HP
  ihave ⟨%hpm, #Hc, -⟩ := mCtx_open $$ HC
  ihave ⟨%b, %thr, %md, %tj, %dj, %db, Hb, Ht, Hm, Htj, Hdj, Hdb⟩ := optSt_open $$ Ho
  ihave ⟨He, Hw⟩ := rtWorld_errno $$ HW
  ihave ⟨Hs, Hs4⟩ := (slots_split_top (a := sp - 1344) (b := sp - 32) (k := 168) 4 (by omega)
    (by bv_omega)).1 $$ Hs
  ihave #HB := cstr_drop 13 hk $$ HS
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply atoi_spec z f .discard rwPerm (e.2.drop 13) Φ (by subst hz; sl_simp; exact hst.ml.x0)
    (by subst hz; sl_simp; exact hst.ml.gp) (by subst hz; sl_simp; rw [hst.ml.sp]; exact hsp) rfl
    $$ Hc [Hs4] He [] [Hs Hb Ht Hm Htj Hdj Hdb Hw K]
  · rw [show z 2 = sp by subst hz; sl_simp; exact hst.ml.sp]; iexact Hs4
  · rw [show z 10 = e.1 + BitVec.ofNat 64 13 by subst hz; sl_simp; rw [hst.r9]]; iexact HB
  iintro %x1 %hc1 Hs4 He -
  have hs1 : ItSt sp av s0 m e x1 :=
    (hst.clob (rs := [1, 10]) (by subst hz; eclobu (fun _ _ => rfl))).clob hc1 (by simp [callerSaved])
  rw [show z 1 &&& ~~~1#64 = &main+0x21c#64 by subst hz; sl_simp]
  have h19 := hs1.ml.s3
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply mi_next hb hn (hs1.clob (rs := []) (by subst hw; eclobu (fun _ _ => rfl)))
    $$ HS HT HC HH [] [Hs Hs4] [Hb Ht Hm Htj Hdj Hdb] [He Hw] K
  · rw [show w 24 = y 24 by subst hw; sl_simp; rw [hc1 24 (by decide)]; subst hz; sl_simp]; iexact HF
  · iapply (slots_split_top (a := sp - 1344) (b := sp - 32) (k := 168) 4 (by omega) (by bv_omega)).2
    rw [show z 2 = sp by subst hz; sl_simp; exact hst.ml.sp]; iframe
  · unfold optSt; iexists _, _, _, _, _, _; iframe
  · iapply Hw; iexact He

include hsp hsl hav hb he hn in
/-- `strncmp(s1, "sMd", 13)` (`40000234`). -/
theorem mi_md {y : Nat → BitVec 64} (hst : ItSt sp av s0 m e y) :
    ⊢ mlAt (miP t s0 e) sp av f Φ pm &main+0xb8#64 y := by
  iintro #HP #HC #HH #HF Hs Ho HW K
  ihave ⟨#HT, #HS⟩ := HP
  ihave ⟨%hpm, #Hc, -, #HI, -⟩ := mCtx_open $$ HC
  ihave #HD := ro_cstr (pm := pm) 2536 sMd &"--max-deopts="#64 rfl (by decide +kernel) (by decide) (by decide +kernel) $$ HI
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have hz12 : (z 12).toNat = 13 := by subst hz; sl_simp; rw [hst.ml.x0]; rfl
  iapply strncmp_spec z f .discard .discard rwPerm pm rfl hpm e.2 sMd
    (by subst hz; sl_simp; exact hst.ml.x0) Φ $$ Hc [] [] [Hs Ho HW K]
  · rw [show z 10 = e.1 by subst hz; sl_simp; exact hst.r9]; iexact HS
  · rw [show z 11 = &"--max-deopts="#64 by subst hz; sl_simp <;> (try simp only [hst.ml.s6]) <;> (try rfl)]
    iexact HD
  iintro - - %x1 %⟨hc1, hr1⟩
  have hs1 : ItSt sp av s0 m e x1 :=
    (hst.clob (rs := [1, 10, 11, 12]) (by subst hz; eclobu (fun _ _ => rfl))).clob hc1
  rw [show z 1 &&& ~~~1#64 = &main+0xc8#64 by subst hz; sl_simp]
  sl_step Hc
  sl_cases hr
  · have hk : 13 ≤ e.2.length := by
      have h := hr1 (by simpa [hs1.ml.x0] using hr)
      rw [hz12, show sMd.length = 13 by decide +kernel] at h; omega
    iapply mi_mdA hsp hsl hav hb hn hs1 hk $$ HP HC HH [] Hs Ho HW K
    rw [show x1 24 = y 24 by rw [hc1 24 (by decide)]; subst hz; sl_simp]; iexact HF
  · iapply mi_tr hsp hsl hav hb he hn hs1 $$ HP HC HH [] Hs Ho HW K
    rw [show x1 24 = y 24 by rw [hc1 24 (by decide)]; subst hz; sl_simp]; iexact HF

include hsp hsl hav hb he hn in
/-- `strncmp(s1, "sThr", 16)` (`40000220`). -/
theorem mi_thr {y : Nat → BitVec 64} (hst : ItSt sp av s0 m e y) :
    ⊢ mlAt (miP t s0 e) sp av f Φ pm &main+0xa4#64 y := by
  iintro #HP #HC #HH #HF Hs Ho HW K
  ihave ⟨#HT, #HS⟩ := HP
  ihave ⟨%hpm, #Hc, -, #HI, -⟩ := mCtx_open $$ HC
  ihave #HD := ro_cstr (pm := pm) 2512 sThr &"--jit-threshold="#64 rfl (by decide +kernel) (by decide) (by decide +kernel) $$ HI
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have hz12 : (z 12).toNat = 16 := by subst hz; sl_simp; rw [hst.ml.x0]; rfl
  iapply strncmp_spec z f .discard .discard rwPerm pm rfl hpm e.2 sThr
    (by subst hz; sl_simp; exact hst.ml.x0) Φ $$ Hc [] [] [Hs Ho HW K]
  · rw [show z 10 = e.1 by subst hz; sl_simp; exact hst.r9]; iexact HS
  · rw [show z 11 = &"--jit-threshold="#64 by subst hz; sl_simp <;> (try simp only [hst.ml.s5]) <;> (try rfl)]
    iexact HD
  iintro - - %x1 %⟨hc1, hr1⟩
  have hs1 : ItSt sp av s0 m e x1 :=
    (hst.clob (rs := [1, 10, 11, 12]) (by subst hz; eclobu (fun _ _ => rfl))).clob hc1
  rw [show z 1 &&& ~~~1#64 = &main+0xb4#64 by subst hz; sl_simp]
  sl_step Hc
  sl_cases hr
  · have hk : 16 ≤ e.2.length := by
      have h := hr1 (by simpa [hs1.ml.x0] using hr)
      rw [hz12, show sThr.length = 16 by decide +kernel] at h; omega
    iapply mi_thrA hsp hsl hav hb hn hs1 hk $$ HP HC HH [] Hs Ho HW K
    rw [show x1 24 = y 24 by rw [hc1 24 (by decide)]; subst hz; sl_simp]; iexact HF
  · iapply mi_md hsp hsl hav hb he hn hs1 $$ HP HC HH [] Hs Ho HW K
    rw [show x1 24 = y 24 by rw [hc1 24 (by decide)]; subst hz; sl_simp]; iexact HF

end iter

include hsp hsl hav in
/-- One iteration: `s1 = *s0; if (!strcmp(s1, "--no-jit")) opt.jit = 0; else …` (`4000020c`). -/
theorem ml_iter {t : List (Addr × List Byte)} {s0 : Addr} {e : Addr × List Byte} {m : Nat}
    {y : Nat → BitVec 64} (hal : s0.toNat % 8 = 0) (hb : s0.toNat + 8 * (m + 1) < 2 ^ 64)
    (hn : 0 < m → ∀ y', MLSt sp av y' → y' 8 = s0 + 8 → y' 18 = s0 + BitVec.ofNat 64 (8 * (m + 1)) →
      ⊢ mlAt (argvAt (s0 + 8) t) sp av f Φ pm &main+0x90#64 y')
    (hst : MLSt sp av y) (h8 : y 8 = s0) (h18 : y 18 = s0 + BitVec.ofNat 64 (8 * (m + 1))) :
    ⊢ mlAt (argvAt s0 (e :: t)) sp av f Φ pm &main+0x90#64 y := by
  iintro #HP #HC #HH #HF Hs Ho HW K
  ihave ⟨#Hp, %he, #HS, #HT⟩ := argvAt_cons $$ HP
  ihave ⟨%hpm, #Hc, -, #HI, -⟩ := mCtx_open $$ HC
  ihave #HD := ro_cstr (pm := pm) 2496 sNoJit &"--no-jit"#64 rfl (by decide +kernel) (by decide) (by decide +kernel) $$ HI
  have h20 := hst.s4
  sl_step Hc with Hp
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have hz' : ItSt sp av s0 m e z := ⟨hst.clob (rs := [1, 9, 10, 11]) (by subst hz; eclobu (fun _ _ => rfl)),
    by subst hz; sl_simp; exact h8, by subst hz; sl_simp, by subst hz; sl_simp; exact h18⟩
  iapply strcmp_eq_spec z f .discard .discard rwPerm pm rfl hpm e.2 sNoJit
    (by subst hz; sl_simp; exact hst.x0) Φ $$ Hc [] [] [Hs Ho HW K]
  · rw [show z 10 = e.1 by subst hz; sl_simp]; iexact HS
  · rw [show z 11 = &"--no-jit"#64 by subst hz; sl_simp <;> (try simp only [hst.s4]) <;> (try rfl)]; iexact HD
  iintro - - %x1 %⟨hc1, -⟩
  have hs1 : ItSt sp av s0 m e x1 := hz'.clob hc1
  rw [show z 1 &&& ~~~1#64 = &main+0xa0#64 by subst hz; sl_simp]
  sl_step Hc
  sl_cases hr
  · ihave ⟨%b, %thr, %md, %tj, %dj, %db, Hb, Ht, Hm, Htj, Hdj, Hdb⟩ := optSt_open $$ Ho
    have h19 := hs1.ml.s3
    sl_step Hc
    sl_regs w hw
    iapply mi_next hb hn (hs1.clob (rs := []) (by subst hw; eclobu (fun _ _ => rfl)))
      $$ HS HT HC HH [] Hs [Hb Ht Hm Htj Hdj Hdb] HW K
    · rw [show w 24 = y 24 by subst hw; rw [hc1 24 (by decide)]; subst hz; sl_simp]; iexact HF
    · unfold optSt; iexists _, _, _, _, _, _; iframe
  · iapply mi_thr hsp hsl hav hb he hn hs1 $$ [] HC HH [] Hs Ho HW K
    · isplitl []; · iexact HT
      iexact HS
    · rw [show x1 24 = y 24 by rw [hc1 24 (by decide)]; subst hz; sl_simp]; iexact HF

include hsp hsl hav in

spec_holds ml_loop := by
  induction t generalizing s0 e y with
  | nil => exact ml_iter hsp hsl hav hal hb (fun h => absurd h (by decide)) hst h8 h18
  | cons e' t ih =>
    refine ml_iter hsp hsl hav hal hb (fun _ y' h1 h2 h3 => ?_) hst h8 h18
    refine ih (by bv_omega)
      (by simp at hb ⊢; bv_omega) h1 h2 ?_
    rw [h3]; apply BitVec.eq_of_toNat_eq
    have h8n : (8 : BitVec 64).toNat = 8 := rfl
    simp only [List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat, h8n] at hb ⊢
    omega

end mloop

end SafeJIT.Sep
