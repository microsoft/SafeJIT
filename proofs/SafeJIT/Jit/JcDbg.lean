import SafeJIT.Jit.Intf.JcDbg
import SafeJIT.Sep.Intf.BinopE
import SafeJIT.Sep.Intf.BinopF
import SafeJIT.Sep.Intf.BinopT
import SafeJIT.Sep.Intf.InterpRun

set_option linter.unusedSectionVars false

/-! # `jit_compile`'s debugging output (`opt.trace_jit`, `opt.dump_jit`) -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Sep.fprintf_spec.Stmt]
variable [Holds SafeJIT.Sep.fputc_spec.Stmt]
variable [Holds SafeJIT.Sep.fwrite_spec.Stmt]
variable [Holds SafeJIT.Sep.rv_disasm_spec.Stmt]
variable [Holds SafeJIT.Sep.disasm_insn_spec.Stmt]
variable [Holds SafeJIT.Jit.strategy_spec.Stmt]

omit G HG in
theorem FAg.agS {f g : Nat → BitVec 64} (h : FAg f g) : FAgS f g := fun r hr _ _ => h r hr
omit G HG in
theorem FAgS.trans {f g h : Nat → BitVec 64} (h1 : FAgS f g) (h2 : FAgS g h) : FAgS f h :=
  fun r a b c => (h2 r a b c).trans (h1 r a b c)
omit G HG in
theorem FAgS.rfl' {f : Nat → BitVec 64} : FAgS f f := fun _ _ _ _ => rfl

omit HG in
/-- The top `W` words of a stack chunk of `K` words below `a`. -/
theorem stk_top {a : Addr} {K W : Nat} (hW : W ≤ K) (hK : 8 * K ≤ a.toNat) :
    slots (a - BitVec.ofNat 64 (8 * K)) K ⊣⊢
      slots (a - BitVec.ofNat 64 (8 * K)) (K - W) ∗ slots (a - BitVec.ofNat 64 (8 * W)) W :=
  slots_split_top W hW (by bv_omega)

/-- `stderr` out of the world, with a closer that forgets the stream's state. -/
theorem rtWorld_err' {pe : Addr} : ⊢ ptsN &stderr#64 .discard rwPerm 8 pe -∗ rtWorld -∗
    ∃ os fe ue ae qe, osIs os ∗ fileAt pe fe ue ae qe ∗ ⌜OutFd os fe ∧ pe ≠ 0⌝ ∗ bnAt eBn ∗
      anyBytes eDig 780 ∗
      (∀ os' fd u af q, ⌜SameFds os os' ∧ OutFd os fd⌝ -∗ osIs os' -∗ fileAt pe fd u af q -∗ bnAt eBn -∗
        anyBytes eDig 780 -∗ rtWorld) := by
  iintro #Hp HW
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  icases HS with ⟨%po, %pe', %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %⟨ho, he, hpo, hpe⟩⟩
  ihave %e := (ptsN_agree (p := rwPerm) (dq1 := .discard) (dq2 := .discard) 8 &stderr#64 pe pe') $$ [$Hp $Hpe]
  subst e
  iexists os, fe, ue, ae, qe
  iframe Hos HFe Hbn Hd
  isplitr; · ipureintro; exact ⟨he, hpe⟩
  iintro %os' %fd %u %af %q %⟨hs, hfd⟩ Hos HFe Hbn Hd
  iapply rtWorld_open.2; iexists os'; iframe
  iexists po, pe, fo, uo, ao, fd, u, af, qo, q; iframe; iframe Hp
  ipureintro; exact ⟨ho.of_same hs, hfd.of_same hs, hpo, hpe⟩

theorem rtCtx_fmt {pr : Perm} : rtCtx pr ⊢ fmtRo pr := by
  unfold rtCtx; iintro ⟨-, -, H, -⟩; iexact H

/-! ### Library calls on `stderr`, with the world and a stack chunk of `K` words -/

section calls
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {K : Nat}

/-- `fprintf(stderr, fs, …)`. -/
theorem err_fprintf {fs : List Byte} {ss : List StrR} {mr : Nat} {dqf : DFrac} {pf : Perm}
    (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hK : 8 * K ≤ (x 2).toNat) (hK1 : 166 ≤ K)
    (hpr : pr.r = true) (hpf : pf.r = true) (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 63)
    (hV : FmtS fs (regArgs x) ss mr) (hmr : mr < 2 ^ 63) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 10) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ bytesQ (x 11) dqf pf (fs ++ [0]) -∗ strsAt ss -∗
      (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f'⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗
        rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fprintf#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HC #Hpe Hs HW HB HSs K
  ihave #HF := rtCtx_fmt $$ HC
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨ho, hpe⟩, Hbn, Hd, Hcl⟩ := rtWorld_err' $$ Hpe HW
  ihave ⟨Hlo, Hhi⟩ := (stk_top (a := x 2) (W := 166) hK1 hK).1 $$ Hs
  iapply fprintf_spec (x := x) (m := mr) hx0 hsp hpf h0 (by omega) (by omega) pr hpr ⟨mr, hV, le_refl _⟩
    hpe ho (by omega) $$ Hc HF [Hhi] Hos HFe HB HSs Hbn Hd
  · rw [show x 2 - 1328 = x 2 - BitVec.ofNat 64 (8 * 166) from rfl]; iexact Hhi
  iintro %os' %x' %f' %⟨hc, hg, hs⟩ Hhi Hos ⟨%fd, %u, %af, %pos, %hfd, HFe⟩ - - Hbn Hd
  iapply K $$ %x' %f' %⟨hc, FAg.agS hg⟩ [Hlo Hhi] [Hos HFe Hbn Hd Hcl]
  · iapply (stk_top (a := x 2) (W := 166) hK1 hK).2; iframe Hlo; iexact Hhi
  · iapply Hcl $$ %os' %fd %u %af %pos %⟨hs, hfd⟩ Hos HFe Hbn Hd

/-- `fputc(c, stderr)`. -/
theorem err_fputc (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hK : 8 * K ≤ (x 2).toNat) (hK1 : 18 ≤ K) :
    ⊢ textCode -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 11) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗
        rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fputc#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #Hpe Hs HW K
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨ho, hpe⟩, Hbn, Hd, Hcl⟩ := rtWorld_err' $$ Hpe HW
  ihave ⟨Hlo, Hhi⟩ := (stk_top (a := x 2) (W := 18) hK1 hK).1 $$ Hs
  iapply fputc_spec (x := x) hx0 hsp ho $$ Hc [Hhi] Hos HFe
  · rw [show x 2 - 144 = x 2 - BitVec.ofNat 64 (8 * 18) from rfl]; iexact Hhi
  iintro %os' %x' %pos %⟨hc, hs⟩ Hhi Hos HFe
  iapply K $$ %x' %hc [Hlo Hhi] [Hos HFe Hbn Hd Hcl]
  · iapply (stk_top (a := x 2) (W := 18) hK1 hK).2; iframe Hlo; iexact Hhi
  · iapply Hcl $$ %os' %fe %ue %ae %pos %⟨hs, ho⟩ Hos HFe Hbn Hd

/-- `fwrite(p, 1, n, stderr)`. -/
theorem err_fwrite {dq : DFrac} {p : Perm} {bs : List Byte} (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0)
    (hK : 8 * K ≤ (x 2).toNat) (hK1 : 16 ≤ K) (hlen : bs.length = (x 11).toNat * (x 12).toNat)
    (hr : p.r = true) :
    ⊢ textCode -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 13) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ bytesQ (x 10) dq p bs -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗
        rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fwrite#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #Hpe Hs HW HB K
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨ho, hpe⟩, Hbn, Hd, Hcl⟩ := rtWorld_err' $$ Hpe HW
  ihave ⟨Hlo, Hhi⟩ := (stk_top (a := x 2) (W := 16) hK1 hK).1 $$ Hs
  iapply fwrite_spec (x := x) (Φ := Φ) (f := f) hx0 hsp ho hlen hr $$ Hc [Hhi] Hos HFe HB
  · rw [show x 2 - 128 = x 2 - BitVec.ofNat 64 (8 * 16) from rfl]; iexact Hhi
  iintro %os' %x' %pos %⟨hc, hs⟩ Hhi Hos HFe -
  iapply K $$ %x' %hc [Hlo Hhi] [Hos HFe Hbn Hd Hcl]
  · iapply (stk_top (a := x 2) (W := 16) hK1 hK).2; iframe Hlo; iexact Hhi
  · iapply Hcl $$ %os' %fe %ue %ae %pos %⟨hs, ho⟩ Hos HFe Hbn Hd

/-- `rv_disasm(stderr, w, addr)`. -/
theorem err_rv (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hK : 8 * K ≤ (x 2).toNat)
    (hK1 : rvW ≤ K) (hpr : pr.r = true) :
    ⊢ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 10) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f'⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗
        rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rv_disasm#64, x, f⟩) {{ Φ }} := by
  iintro #HC #Hpe Hs HW K
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨ho, hpe⟩, Hbn, Hd, Hcl⟩ := rtWorld_err' $$ Hpe HW
  ihave ⟨Hlo, Hhi⟩ := (stk_top (a := x 2) (W := rvW) hK1 hK).1 $$ Hs
  iapply rv_disasm_spec (x := x) (f := f) (Φ := Φ) hx0 hgp hsp (by unfold rvW at *; omega) pr hpr hpe ho
    $$ HC Hhi Hos HFe Hbn Hd
  iintro %os' %x' %f' %⟨hc, hg, hs⟩ Hhi Hos ⟨%fd, %u, %af, %pos, %hfd, HFe⟩ Hbn Hd
  iapply K $$ %x' %f' %⟨hc, FAg.agS hg⟩ [Hlo Hhi] [Hos HFe Hbn Hd Hcl]
  · iapply (stk_top (a := x 2) (W := rvW) hK1 hK).2; iframe Hlo; iexact Hhi
  · iapply Hcl $$ %os' %fd %u %af %pos %⟨hs, hfd⟩ Hos HFe Hbn Hd

end calls

/-! ### The format strings -/

omit G HG in
theorem FmtS.dI {t r : List Byte} {wl : Nat} {c : Byte} {v : BitVec 64} {args : List (BitVec 64)}
    {ss : List StrR} {m : Nat} (h : parseDir t = ⟨false, wl, none, 0, c, r⟩) (hc : c = 100 ∨ c = 120)
    (hw : wl ≤ 26) (hr : FmtS r args ss m) : FmtS (37 :: t) (v :: args) ss (26 + m) := by
  refine (show ss = [] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · rcases hc with rfl | rfl <;>
    simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, intMax] <;> omega
  rcases hc with rfl | rfl <;> simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

/-- `"[jit] failed to compile %s\n"` -/
def failA : List Byte := sb "[jit] failed to compile "
def failF : List Byte := failA ++ 37 :: 115 :: [10]

omit G HG in
theorem failF_img : (postText.drop 2152).take (failF.length + 1) = failF ++ [0] := by decide +kernel

omit G HG in
theorem failF_fmt (a : BitVec 64) (args : List (BitVec 64)) (pn : Perm) (s : List Byte) (ha : a ≠ 0)
    (hp : pn.r = true) (h0 : 0 ∉ s) :
    FmtS failF (a :: args) [⟨a, .discard, pn, s⟩] (failA.length + (s.length + (1 + 0))) :=
  FmtS.lits failA (by decide +kernel) <| FmtS.dS (r := [10]) rfl ha rfl hp h0 <|
    FmtS.lits [10] (by decide) (FmtS.nil _)

-- `40007de0` (`+0x7f0`): `opt.trace_jit`'s failure line.
spec_holds jc_fail := by
  iintro #Hc #HC #Ho #O12 Hs HW K
  sl_step Hc
  sl_step Hc with O12
  sl_step Hc
  by_cases hb : b12 = 0
  · subst hb
    rw [if_neg (by rw [hE.r0]; simp)]
    sl_step Hc
    iapply K $$ %_ %f %⟨by jce hE, by simp [updX, hE.r0], FAgS.rfl'⟩ Hs HW
  rw [if_pos (by rw [hE.r0]; revert hb; bv_decide)]
  ihave %hal := objAt_al $$ Ho
  ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
  ihave #HN := objAt_name $$ Ho
  unfold nameAt
  icases HN with ⟨%nm, %pn, %s, %⟨hpn, hnm, hs⟩, #H8, #Hs0⟩
  unfold cstrQ
  icases Hs0 with ⟨%h0, #Hs0⟩
  sl_step Hc with H8
  all_goals try (rw [hE.r8])
  all_goals try bv_omega
  sl_step Hc with Hpe
  all_goals try (rw [hE.r3]; rfl)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have g : JcE x z S fp := by subst hz; jce hE
  have hS0 : (0 : Nat) < 1 := by omega
  ihave HM := roImg_str (pm := pr) 2152 failF failF_img (by decide) $$ [HC]
  · unfold rtCtx; icases HC with ⟨-, -, -, -, -, HI⟩; iexact HI
  iapply err_fprintf (x := z) (K := K) (pr := pr) (fs := failF) (ss := [⟨nm, .discard, pn, s⟩]) g.r0
    (by rw [g.r2]; exact hS) (by rw [g.r2]; exact hK) hK1 hpr hpr (by decide +kernel) (by decide +kernel)
    (by rw [← hz]; simp only [updX, regArgs]; simp; exact failF_fmt nm _ pn s hnm hpn h0)
    (by simp [failA, sb]; omega) $$ Hc HC [] [Hs] HW [HM] [Hs0]
  · rw [← hz]; simp [updX]; iexact Hpe
  · rw [g.r2]; iexact Hs
  · rw [← hz]; simp [updX]; iexact HM
  · simp only [strsAt]; iframe Hs0
  iintro %z' %f' %⟨hc, hg⟩ Hs HW
  have g' : JcE x z' S fp := g.clob hc
  rw [show z 1 &&& 18446744073709551614#64 = 1073774364#64 by rw [← hz]; simp [updX]]
  sl_step Hc
  sl_step Hc
  iapply K $$ %_ %f' %⟨by jce g', by simp [updX, g'.r0], hg⟩ [Hs] HW
  · rw [g.r2]; iexact Hs

end

end SafeJIT.Jit

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ### The dump's strings -/

/-- `"[jit] compiled %s: %d bytecode bytes -> %d RV64 insns, %d guards\n"` -/
def trF3 : List Byte := sb " RV64 insns, " ++ 37 :: 100 :: sb " guards\n"
def trF2 : List Byte := sb " bytecode bytes -> " ++ 37 :: 100 :: trF3
def trF1 : List Byte := sb ": " ++ 37 :: 100 :: trF2
def trF : List Byte := sb "[jit] compiled " ++ 37 :: 115 :: trF1
/-- `"== RV64 code for %s (%d insns, %d guards) ==\n"` -/
def hdF2 : List Byte := sb " insns, " ++ 37 :: 100 :: sb " guards) ==\n"
def hdF1 : List Byte := sb " (" ++ 37 :: 100 :: hdF2
def hdF : List Byte := sb "== RV64 code for " ++ 37 :: 115 :: hdF1
/-- `"    %4x:  %08x  "` -/
def inF1 : List Byte := sb ":  " ++ 37 :: 48 :: 56 :: 120 :: sb "  "
def inF : List Byte := sb "    " ++ 37 :: 52 :: 120 :: inF1
/-- `"%s%s"` -/
def ssF : List Byte := [37, 115, 37, 115]
/-- `" -> %s"` -/
def arF : List Byte := sb " -> " ++ [37, 115]

theorem trF_img : (postText.drop 2080).take (trF.length + 1) = trF ++ [0] := by decide +kernel
theorem hdF_img : (postText.drop 2184).take (hdF.length + 1) = hdF ++ [0] := by decide +kernel
theorem inF_img : (postText.drop 2232).take (inF.length + 1) = inF ++ [0] := by decide +kernel
theorem ssF_img : (postText.drop 2280).take (ssF.length + 1) = ssF ++ [0] := by decide +kernel
theorem arF_img : (postText.drop 2288).take (arF.length + 1) = arF ++ [0] := by decide +kernel
theorem emp_img : (postText.drop 2248).take (([] : List Byte).length + 1) = [] ++ [0] := by decide +kernel
theorem com_img : (postText.drop 536).take ([44].length + 1) = [(44 : Byte)] ++ [0] := by decide +kernel
theorem semi_img : (postText.drop 2256).take (sb "  ;").length = sb "  ;" := by decide +kernel
theorem fbk_img : (postText.drop 2264).take (sb "   feedback=").length = sb "   feedback=" := by
  decide +kernel

/-- The feedback names (`"int"`, …, `"other"`) and `strategy_names`. -/
def fbNames : List (BitVec 64) := [0x40010048, 0x40010050, 0x40010058, 0x40010060, 0x40010068]
def stNames : List (BitVec 64) := [0x40010070, 0x40010048, 0x40010078, 0x40010058, 0x40010510, 0x40010080]
theorem fbNames_img : (postText.drop 7840).take (wordsBytes fbNames).length = wordsBytes fbNames := by
  decide +kernel
theorem stNames_img : (postText.drop 7880).take (wordsBytes stNames).length = wordsBytes stNames := by
  decide +kernel

/-- The C string at offset `j` of the read-only data. -/
def roStr (j : Nat) : List Byte := (postText.drop j).takeWhile (· ≠ 0)
theorem fbNames_ok : ∀ i < 5, (fbNames.getD i 0 - &_etext#64).toNat ≤ postTextLen ∧
    &_etext#64 + BitVec.ofNat 64 (fbNames.getD i 0 - &_etext#64).toNat = fbNames.getD i 0 ∧
    (postText.drop (fbNames.getD i 0 - &_etext#64).toNat).take
      ((roStr (fbNames.getD i 0 - &_etext#64).toNat).length + 1) =
      roStr (fbNames.getD i 0 - &_etext#64).toNat ++ [0] ∧
    (roStr (fbNames.getD i 0 - &_etext#64).toNat).length < 16 := by decide +kernel
theorem stNames_ok : ∀ i < 6, (stNames.getD i 0 - &_etext#64).toNat ≤ postTextLen ∧
    &_etext#64 + BitVec.ofNat 64 (stNames.getD i 0 - &_etext#64).toNat = stNames.getD i 0 ∧
    (postText.drop (stNames.getD i 0 - &_etext#64).toNat).take
      ((roStr (stNames.getD i 0 - &_etext#64).toNat).length + 1) =
      roStr (stNames.getD i 0 - &_etext#64).toNat ++ [0] ∧
    (roStr (stNames.getD i 0 - &_etext#64).toNat).length < 16 := by decide +kernel


theorem trF_fmt (a b c d e g : BitVec 64) (pn : Perm) (s : List Byte) (ha : a ≠ 0) (hp : pn.r = true)
    (h0 : 0 ∉ s) : ∃ m, m ≤ s.length + 200 ∧ FmtS trF [a, b, c, d, e, g] [⟨a, .discard, pn, s⟩] m :=
  ⟨_, by simp [sb]; omega,
    FmtS.lits (sb "[jit] compiled ") (t := 37 :: 115 :: trF1) (by decide +kernel) <|
    FmtS.dS (r := trF1) rfl ha rfl hp h0 <|
    FmtS.lits (sb ": ") (t := 37 :: 100 :: trF2) (by decide +kernel) <|
    FmtS.dI (r := trF2) (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    FmtS.lits (sb " bytecode bytes -> ") (t := 37 :: 100 :: trF3) (by decide +kernel) <|
    FmtS.dI (r := trF3) (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    FmtS.lits (sb " RV64 insns, ") (t := 37 :: 100 :: sb " guards\n") (by decide +kernel) <|
    FmtS.dI (r := sb " guards\n") (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    (List.append_nil (sb " guards\n")) ▸ FmtS.lits (sb " guards\n") (by decide +kernel) (FmtS.nil _)⟩

theorem hdF_fmt (a b c d e g : BitVec 64) (pn : Perm) (s : List Byte) (ha : a ≠ 0) (hp : pn.r = true)
    (h0 : 0 ∉ s) : ∃ m, m ≤ s.length + 200 ∧ FmtS hdF [a, b, c, d, e, g] [⟨a, .discard, pn, s⟩] m :=
  ⟨_, by simp [sb]; omega,
    FmtS.lits (sb "== RV64 code for ") (t := 37 :: 115 :: hdF1) (by decide +kernel) <|
    FmtS.dS (r := hdF1) rfl ha rfl hp h0 <|
    FmtS.lits (sb " (") (t := 37 :: 100 :: hdF2) (by decide +kernel) <|
    FmtS.dI (r := hdF2) (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    FmtS.lits (sb " insns, ") (t := 37 :: 100 :: sb " guards) ==\n") (by decide +kernel) <|
    FmtS.dI (r := sb " guards) ==\n") (wl := 0) (c := 100) rfl (by decide) (by decide) <|
    (List.append_nil (sb " guards) ==\n")) ▸ FmtS.lits (sb " guards) ==\n") (by decide +kernel) (FmtS.nil _)⟩

theorem inF_fmt (a b c d e g : BitVec 64) : ∃ m, m ≤ 200 ∧ FmtS inF [a, b, c, d, e, g] [] m :=
  ⟨_, by simp [sb],
    FmtS.lits (sb "    ") (t := 37 :: 52 :: 120 :: inF1) (by decide +kernel) <|
    FmtS.dI (r := inF1) (wl := 4) (c := 120) rfl (by decide) (by decide) <|
    FmtS.lits (sb ":  ") (t := 37 :: 48 :: 56 :: 120 :: sb "  ") (by decide +kernel) <|
    FmtS.dI (r := sb "  ") (wl := 8) (c := 120) rfl (by decide) (by decide) <|
    (List.append_nil (sb "  ")) ▸ FmtS.lits (sb "  ") (by decide +kernel) (FmtS.nil _)⟩

theorem ssF_fmt (a b c d e g : BitVec 64) (p1 p2 : Perm) (s1 s2 : List Byte) (ha : a ≠ 0) (hb : b ≠ 0)
    (hp1 : p1.r = true) (hp2 : p2.r = true) (h1 : 0 ∉ s1) (h2 : 0 ∉ s2) :
    ∃ m, m ≤ s1.length + s2.length ∧
      FmtS ssF [a, b, c, d, e, g] [⟨a, .discard, p1, s1⟩, ⟨b, .discard, p2, s2⟩] m :=
  ⟨_, by simp, FmtS.dS (r := [37, 115]) rfl ha rfl hp1 h1 <| FmtS.dS (r := []) rfl hb rfl hp2 h2 (FmtS.nil _)⟩

theorem arF_fmt (a b c d e g : BitVec 64) (pn : Perm) (s : List Byte) (ha : a ≠ 0) (hp : pn.r = true)
    (h0 : 0 ∉ s) : ∃ m, m ≤ s.length + 10 ∧ FmtS arF [a, b, c, d, e, g] [⟨a, .discard, pn, s⟩] m :=
  ⟨_, by simp [sb]; omega,
    FmtS.lits (sb " -> ") (t := [37, 115]) (by decide +kernel) <| FmtS.dS (r := []) rfl ha rfl hp h0 (FmtS.nil _)⟩

/-- Registers kept by a segment: the callee-saved ones except `L`. -/
def Kp (z z' : Nat → BitVec 64) (L : List Nat) : Prop := ∀ r, r ∉ callerSaved → r ∉ L → z' r = z r
theorem Kp.trans {z1 z2 z3 : Nat → BitVec 64} {L : List Nat} (h1 : Kp z1 z2 L) (h2 : Kp z2 z3 L) : Kp z1 z3 L :=
  fun r a b => (h2 r a b).trans (h1 r a b)
theorem Kp.mono {z z' : Nat → BitVec 64} {L L' : List Nat} (h : Kp z z' L) (hL : ∀ r ∈ L, r ∈ L') :
    Kp z z' L' := fun r a b => h r a (fun h' => b (hL r h'))
theorem ncs {r : Nat} (a : r ∉ callerSaved) : r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧
    r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 31 := by
  simp [callerSaved] at a; omega
theorem Kp.clob {z z' : Nat → BitVec 64} {L : List Nat} (h : Clobbers z z' callerSaved) : Kp z z' L :=
  fun r a _ => h r a

/-- `kp hz`: `Kp z z' L` for `z'` an update chain of `z` (given as `hz : chain = z'`). -/
macro "kp" hz:ident : tactic => `(tactic| (
  intro r h1 h2; rw [← $hz]; simp only [updX]
  repeat (first | (rw [if_neg (by rintro ⟨rfl, -⟩; simp [callerSaved] at h1 h2)])
                | (rw [if_neg (by rintro ⟨rfl, -⟩; simp at h2)]))))

section dump
variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Sep.fprintf_spec.Stmt]
variable [Holds SafeJIT.Sep.fputc_spec.Stmt]
variable [Holds SafeJIT.Sep.fwrite_spec.Stmt]
variable [Holds SafeJIT.Sep.rv_disasm_spec.Stmt]
variable [Holds SafeJIT.Sep.disasm_insn_spec.Stmt]
variable [Holds SafeJIT.Jit.strategy_spec.Stmt]

theorem rtCtx_ro {pr : Perm} : rtCtx pr ⊢ roImg pr := by
  unfold rtCtx; iintro ⟨-, -, -, -, -, H⟩; iexact H

/-- A pointer `vs[i]` of a table at offset `o` of the read-only data, and its C string. -/
theorem ro_tbl {pr : Perm} (vs : List (BitVec 64)) (o : Nat)
    (himg : (postText.drop o).take (wordsBytes vs).length = wordsBytes vs) (ho : o ≤ postTextLen)
    (i : Nat) (hi : i < vs.length)
    (hok : (vs.getD i 0 - &_etext#64).toNat ≤ postTextLen ∧
      &_etext#64 + BitVec.ofNat 64 (vs.getD i 0 - &_etext#64).toNat = vs.getD i 0 ∧
      (postText.drop (vs.getD i 0 - &_etext#64).toNat).take
        ((roStr (vs.getD i 0 - &_etext#64).toNat).length + 1) =
        roStr (vs.getD i 0 - &_etext#64).toNat ++ [0]) :
    rtCtx pr ⊢ ptsN (&_etext#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * i)) .discard pr 8 (vs.getD i 0) ∗
      bytesQ (vs.getD i 0) .discard pr (roStr (vs.getD i 0 - &_etext#64).toNat ++ [0]) := by
  iintro #HC
  ihave #HR := rtCtx_ro $$ HC
  obtain ⟨h1, h2, h3⟩ := hok
  isplitl []
  · ihave #Hd := roImg_bytes o _ himg ho $$ HR
    ihave ⟨Hw, -⟩ := args_elem vs i _ hi $$ Hd
    rw [show vs.getD i 0 = vs[i] by simp [hi]]; iexact Hw
  · ihave Hs := roImg_str _ _ h3 h1 $$ HR
    rw [h2]; iexact Hs

/-- The feedback list's separator: `","` or `""`. -/
theorem sep_str {pr : Perm} {v : BitVec 64} (hv : v = 0x4000f968#64 ∨ v = 0x40010018#64) :
    rtCtx pr ⊢ ∃ s : List Byte, ⌜0 ∉ s ∧ s.length ≤ 1⌝ ∗ bytesQ v .discard pr (s ++ [0]) := by
  iintro #HC
  ihave #HR := rtCtx_ro $$ HC
  rcases hv with rfl | rfl
  · iexists [44]
    isplitr; · ipureintro; decide
    ihave H := roImg_str (pm := pr) 536 [44] com_img (by decide) $$ HR
    rw [show (0x4000f968#64 : BitVec 64) = &_etext#64 + BitVec.ofNat 64 536 by decide]
    iexact H
  · iexists []
    isplitr; · ipureintro; decide
    ihave H := roImg_str (pm := pr) 2248 [] emp_img (by decide) $$ HR
    rw [show (0x40010018#64 : BitVec 64) = &_etext#64 + BitVec.ofNat 64 2248 by decide]
    iexact H

/-- Where the feedback loop goes after bit `j - 1`. -/
def fbNext (j : Nat) : Addr := if j < 5 then &jit_compile+0x6a4#64 else &jit_compile+0x6dc#64

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x6d0`: the feedback loop's step. -/
theorem d_fbtail {x z f : Nat → BitVec 64} {Φ : Byte → IP} {S pe : Addr} {j : Nat} (hj : j < 5)
    (g : JcE x z S pe) (h27 : z 27 = BitVec.ofNat 64 j) (h26 : z 26 = 0x400115f0#64 + BitVec.ofNat 64 (8 * j))
    (h25 : z 25 = 5#64) :
    ⊢ textCode -∗
      (∀ z', ⌜JcE x z' S pe ∧ Kp z z' [1, 26, 27] ∧ z' 27 = BitVec.ofNat 64 (j + 1) ∧
          z' 26 = 0x400115f0#64 + BitVec.ofNat 64 (8 * (j + 1))⌝ -∗
        WP (AExpr.run ⟨fbNext (j + 1), z', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x6d0#64, z, f⟩) {{ Φ }} := by
  iintro #Hc K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have ek : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (z 27 + 1#64)) = BitVec.ofNat 64 (j + 1) := by
    rw [h27, show BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) by apply BitVec.eq_of_toNat_eq; simp,
      show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (j + 1)) = BitVec.ofNat 32 (j + 1) by
        apply BitVec.eq_of_toNat_eq; simp]
    exact sext_ofNat (by omega)
  have ec : (¬BitVec.ofNat 64 (j + 1) = z 25) = (j + 1 < 5) := by
    rw [h25]; apply propext; have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [ek]; simp only [ec]
  rw [show (if j + 1 < 5 then (1073773716#64 : BitVec 64) else 1073773772#64) = fbNext (j + 1) from rfl]
  iapply K
  ipureintro
  refine ⟨by jce g, ?_, by simp [updX], by simp [updX, h26]; bv_omega⟩
  intro r a b
  have : r ≠ 26 ∧ r ≠ 27 := by simp at b; omega
  simp [updX, this]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x6bc`: a set feedback bit's name, after the separator `a2`. -/
theorem d_fbcall {x z f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {S pe : Addr} {K j : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 166 ≤ K) (hpr : pr.r = true) (hj : j < 5)
    (g : JcE x z S pe) (h12 : z 12 = 0x4000f968#64 ∨ z 12 = 0x40010018#64)
    (h26 : z 26 = 0x400115f0#64 + BitVec.ofNat 64 (8 * j)) (h24 : z 24 = 0x40010000#64) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ z' f', ⌜JcE x z' S pe ∧ Kp z z' [1] ∧ FAgS f f'⌝ -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗
        rtWorld -∗ WP (AExpr.run ⟨&jit_compile+0x6d0#64, z', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x6bc#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HC #Hpe Hs HW K
  obtain ⟨o1, o2, o3, o4⟩ := fbNames_ok j hj
  ihave ⟨#Hp, #Hn⟩ := ro_tbl (pr := pr) fbNames 7840 fbNames_img (by decide) j (by simp [fbNames]; omega)
    ⟨o1, o2, o3⟩ $$ HC
  ihave ⟨%s1, %⟨hs1, hs1l⟩, #H1⟩ := sep_str h12 $$ HC
  sl_step Hc with Hp
  all_goals try (rw [h26, show (0x400115f0#64 : BitVec 64) = &_etext#64 + BitVec.ofNat 64 7840 by decide])
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  have g1 : JcE x z1 S pe := by subst hz1; jce g
  ihave HM := roImg_str (pm := pr) 2280 ssF ssF_img (by decide) $$ [HC]
  · iapply rtCtx_ro; iexact HC
  have hnz : ∀ j < 5, fbNames.getD j 0 ≠ 0 := by decide
  obtain ⟨m1, hm1, hf1⟩ := ssF_fmt (z1 12) (z1 13) (z1 14) (z1 15) (z1 16) (z1 17) pr pr s1
    (roStr (fbNames.getD j 0 - &_etext#64).toNat)
    (by rw [← hz1]; simp [updX]; rcases h12 with h | h <;> rw [h] <;> decide)
    (by rw [← hz1]; simp [updX]; exact hnz j hj) hpr hpr hs1 (nz_takeWhile _)
  iapply err_fprintf (x := z1) (K := K) (pr := pr) (fs := ssF)
    (ss := [⟨z1 12, .discard, pr, s1⟩, ⟨z1 13, .discard, pr, roStr (fbNames.getD j 0 - &_etext#64).toNat⟩]) g1.r0
    (by rw [g1.r2]; exact hS) (by rw [g1.r2]; exact hK) hK1 hpr hpr
    (by decide +kernel) (by decide +kernel) hf1 (by omega) $$ Hc HC [] [Hs] HW [HM] []
  · rw [← hz1]; simp [updX, g.r8]; iexact Hpe
  · rw [g1.r2]; iexact Hs
  · rw [← hz1]; simp [updX, h24]
    rw [show (1073807416#64 : BitVec 64) = &_etext#64 + BitVec.ofNat 64 2280 by decide]; iexact HM
  · simp only [strsAt]
    rw [← hz1]; simp [updX]
    isplitl []; · iexact H1
    isplitl []; · iexact Hn
    iempintro
  iintro %z2 %f2 %⟨hc2, hg2⟩ Hs HW
  have g2 : JcE x z2 S pe := g1.clob hc2
  rw [show z1 1 &&& 18446744073709551614#64 = 1073773756#64 by rw [← hz1]; simp [updX]]
  sl_step Hc
  sl_regs z3 hz3
  have kp3 : Kp z z3 [1] := by
    intro r a b
    have : r ≠ 16 ∧ r ≠ 1 ∧ r ≠ 13 ∧ r ≠ 11 ∧ r ≠ 10 := by simp [callerSaved] at a b; omega
    rw [← hz3]; simp [updX, this]; rw [hc2 r a, ← hz1]; simp [updX, this]
  iapply K $$ %z3 %f2 %⟨by subst hz3; jce g2, kp3, hg2⟩ [Hs] HW
  · rw [g1.r2]; iexact Hs

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x6a4`: feedback bit `j`. -/
theorem d_fbstep {x z f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {S pe : Addr} {K j : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 166 ≤ K) (hpr : pr.r = true) (hj : j < 5)
    (g : JcE x z S pe) (h23 : z 23 = 0x4000f968#64) (h24 : z 24 = 0x40010000#64) (h25 : z 25 = 5#64)
    (h26 : z 26 = 0x400115f0#64 + BitVec.ofNat 64 (8 * j)) (h27 : z 27 = BitVec.ofNat 64 j) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
      ptsN (S + 16) (.own 1) rwPerm 8 0x40010018#64 -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ z' f', ⌜JcE x z' S pe ∧ Kp z z' [1, 26, 27] ∧ z' 27 = BitVec.ofNat 64 (j + 1) ∧
          z' 26 = 0x400115f0#64 + BitVec.ofNat 64 (8 * (j + 1)) ∧ FAgS f f'⌝ -∗
        ptsN (S + 16) (.own 1) rwPerm 8 0x40010018#64 -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        WP (AExpr.run ⟨fbNext (j + 1), z', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x6a4#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HC #Hpe H16 Hs HW K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  have g1 : JcE x z1 S pe := by subst hz1; jce g
  have k1 : ∀ r, r ≠ 14 → z1 r = z r := by intro r h; rw [← hz1]; simp [updX, h]
  have kp1 : Kp z z1 [1] := fun r a _ => k1 r (by rintro rfl; simp [callerSaved] at a)
  split
  · iapply (d_fbtail (f := f) hj g1 (by rw [k1 27 (by decide), h27]) (by rw [k1 26 (by decide), h26])
      (by rw [k1 25 (by decide), h25])) $$ Hc
    iintro %z' %⟨g', kp', e27, e26⟩
    iapply K $$ %z' %f %⟨g', Kp.trans (kp1.mono (by simp)) kp', e27, e26, FAgS.rfl'⟩ H16 Hs HW
  sl_step Hc
  sl_step Hc
  sl_regs z2 hz2
  have g2 : JcE x z2 S pe := by subst hz2; jce g1
  have k2 : ∀ r, r ≠ 12 → z2 r = z1 r := by intro r h; rw [← hz2]; simp [updX, h]
  have kp2 : Kp z z2 [1] := fun r a b => (k2 r (by rintro rfl; simp [callerSaved] at a)).trans (kp1 r a b)
  have fin : ∀ z3, JcE x z3 S pe → Kp z z3 [1] → (z3 12 = 0x4000f968#64 ∨ z3 12 = 0x40010018#64) →
      ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
        ptsN (S + 16) (.own 1) rwPerm 8 0x40010018#64 -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        (∀ z' f', ⌜JcE x z' S pe ∧ Kp z z' [1, 26, 27] ∧ z' 27 = BitVec.ofNat 64 (j + 1) ∧
          z' 26 = 0x400115f0#64 + BitVec.ofNat 64 (8 * (j + 1)) ∧ FAgS f f'⌝ -∗
          ptsN (S + 16) (.own 1) rwPerm 8 0x40010018#64 -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
          WP (AExpr.run ⟨fbNext (j + 1), z', f'⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&jit_compile+0x6bc#64, z3, f⟩) {{ Φ }} := by
    intro z3 g3 kp3 h3
    have q : ∀ r ∈ [24, 25, 26, 27], z3 r = z r := by
      intro r hr; simp at hr; exact kp3 r (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
    iintro #Hc #HC #Hpe H16 Hs HW K
    iapply (d_fbcall (f := f) (j := j) hS hK hK1 hpr hj g3 h3 (by rw [q 26 (by simp), h26])
      (by rw [q 24 (by simp), h24])) $$ Hc HC Hpe Hs HW
    iintro %z4 %f4 %⟨g4, kp4, hg4⟩ Hs HW
    have kp5 := Kp.trans kp3 kp4
    have q4 : ∀ r ∈ [25, 26, 27], z4 r = z r := by
      intro r hr; simp at hr
      exact kp5 r (by rcases hr with rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl <;> decide)
    iapply (d_fbtail (f := f4) hj g4 (by rw [q4 27 (by simp), h27]) (by rw [q4 26 (by simp), h26])
      (by rw [q4 25 (by simp), h25])) $$ Hc
    iintro %z' %⟨g', kp', e27, e26⟩
    iapply K $$ %z' %f4 %⟨g', Kp.trans (kp5.mono (by simp)) kp', e27, e26, hg4⟩ H16 Hs HW
  split
  · iapply (fin z2 g2 kp2 (Or.inl (by rw [← hz2]; simp [updX, k1 23 (by decide), h23]))) $$ Hc HC Hpe H16 Hs HW K
  sl_step Hc with H16
  all_goals try (rw [g2.r2]; rfl)
  sl_regs z3 hz3
  iapply (fin z3 (by subst hz3; jce g2)
    (fun r a b => (show z3 r = z2 r by
      rw [← hz3]; simp [updX, show r ≠ 12 by rintro rfl; simp [callerSaved] at a]).trans (kp2 r a b))
    (Or.inr (by rw [← hz3]; simp [updX]))) $$ Hc HC Hpe H16 Hs HW K

set_option maxRecDepth 20000 in
/-- `+0x6a4`: the feedback bits `j`, …, `4`. -/
theorem d_fb {x : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {S pe : Addr} {K : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 166 ≤ K) (hpr : pr.r = true) :
    ∀ (n j : Nat) (z f : Nat → BitVec 64), j + n + 1 = 5 → JcE x z S pe → z 23 = 0x4000f968#64 →
      z 24 = 0x40010000#64 → z 25 = 5#64 → z 26 = 0x400115f0#64 + BitVec.ofNat 64 (8 * j) →
      z 27 = BitVec.ofNat 64 j →
      ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗
        ptsN (S + 16) (.own 1) rwPerm 8 0x40010018#64 -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        (∀ z' f', ⌜JcE x z' S pe ∧ Kp z z' [1, 26, 27] ∧ FAgS f f'⌝ -∗
          ptsN (S + 16) (.own 1) rwPerm 8 0x40010018#64 -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
          WP (AExpr.run ⟨&jit_compile+0x6dc#64, z', f'⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&jit_compile+0x6a4#64, z, f⟩) {{ Φ }} := by
  intro n
  induction n with
  | zero =>
    intro j z f hj g h23 h24 h25 h26 h27
    iintro #Hc #HC #Hpe H16 Hs HW K
    iapply (d_fbstep hS hK hK1 hpr (by omega) g h23 h24 h25 h26 h27) $$ Hc HC Hpe H16 Hs HW
    iintro %z' %f' %⟨g', kp', -, -, hf'⟩ H16 Hs HW
    unfold fbNext; rw [if_neg (by omega)]
    iapply K $$ %_ %_ %⟨g', kp', hf'⟩ H16 Hs HW
  | succ n ih =>
    intro j z f hj g h23 h24 h25 h26 h27
    iintro #Hc #HC #Hpe H16 Hs HW K
    iapply (d_fbstep hS hK hK1 hpr (by omega) g h23 h24 h25 h26 h27) $$ Hc HC Hpe H16 Hs HW
    iintro %z' %f' %⟨g', kp', e27, e26, hf'⟩ H16 Hs HW
    unfold fbNext; rw [if_pos (by omega)]
    have kq : ∀ r, r ∉ callerSaved → r ∉ [1, 26, 27] → z' r = z r := kp'
    iapply (ih (j + 1) z' f' (by omega) g' (by rw [kq 23 (by decide) (by decide), h23])
      (by rw [kq 24 (by decide) (by decide), h24]) (by rw [kq 25 (by decide) (by decide), h25]) e26 e27)
      $$ Hc HC Hpe H16 Hs HW
    iintro %z'' %f'' %⟨g'', kp'', hf''⟩ H16 Hs HW
    iapply K $$ %_ %_ %⟨g'', Kp.trans kp' kp'', FAgS.trans hf' hf''⟩ H16 Hs HW

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x65c`: an instruction's feedback and strategy, `"   feedback={…} -> strategy"`. -/
theorem d_fbk {x z f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo} {S pe fp : Addr}
    {K pc : Nat} {w0 : BitVec 64}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 166 ≤ K) (hpr : pr.r = true)
    (hpc : pc < fi.fc.len) (g : JcE x z S pe) (h21 : z 21 = fp) (h19 : z 19 = BitVec.ofNat 64 pc)
    (h20 : z 20 = BitVec.ofNat 64 pc) (h23 : z 23 = 0x4000f968#64) (h24 : z 24 = 0x40010000#64) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt fp (.fn fi) -∗
      ptsN S (.own 1) rwPerm 8 w0 -∗ ptsN (S + 16) (.own 1) rwPerm 8 0x40010018#64 -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ z' f', ⌜JcE x z' S pe ∧ Kp z z' [1, 18, 25, 26, 27] ∧ FAgS f f'⌝ -∗
        ptsN S (.own 1) rwPerm 8 w0 -∗ ptsN (S + 16) (.own 1) rwPerm 8 0x40010018#64 -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        WP (AExpr.run ⟨&jit_compile+0x71c#64, z', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x65c#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HC #Hpe #Ho H0 H16 Hs HW K
  ihave #Hfn := objAt_fnRo $$ Ho
  unfold fnRo
  icases Hfn with ⟨%hwf, -, -, -, #Hcp, -, -, -, -, -, #Hfbp, #Hcode, -⟩
  ihave #HR := rtCtx_ro $$ HC
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  have g1 : JcE x z1 S pe := by subst hz1; jce g
  ihave HB := roImg_bytes (pm := pr) 2264 _ fbk_img (by decide) $$ HR
  iapply err_fwrite (x := z1) (K := K) (bs := sb "   feedback=") g1.r0 (by rw [g1.r2]; exact hS)
    (by rw [g1.r2]; exact hK) (by omega) (by rw [← hz1]; simp [updX, g.r0]; decide) hpr $$ Hc [] [Hs] HW [HB]
  · rw [← hz1]; simp [updX, g.r8]; iexact Hpe
  · rw [g1.r2]; iexact Hs
  · rw [← hz1]; simp [updX]
    rw [show (1073807400#64 : BitVec 64) = &_etext#64 + BitVec.ofNat 64 2264 by decide]; iexact HB
  iintro %z2 %hc2 Hs HW
  have g2 : JcE x z2 S pe := g1.clob hc2
  rw [show z1 1 &&& 18446744073709551614#64 = 1073773668#64 by rw [← hz1]; simp [updX]]
  have q2 : ∀ r, r ∉ callerSaved → r ≠ 1 → z2 r = z r := by
    intro r a b; rw [hc2 r a, ← hz1]; simp [updX, ncs a, b]
  ihave ⟨%fb, %hfb, Hfb, Hfcl⟩ := rtWorld_fb $$ Ho HW
  ihave ⟨Hf0, Hfr⟩ := bytesQ_read fb pc fi.fbP (by omega) $$ Hfb
  ihave %hal := objAt_al $$ Ho
  sl_step Hc with Hfbp
  all_goals try (rw [q2 21 (by decide) (by decide), h21])
  all_goals try omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hf0
  all_goals try (simp [updX, q2 19 (by decide) (by decide), h19])
  sl_step Hc
  sl_regs z3 hz3
  have g3 : JcE x z3 S pe := by subst hz3; jce g2
  ihave HW := Hfcl $$ [Hf0 Hfr]
  · iapply Hfr; iexact Hf0
  iapply err_fputc (x := z3) (K := K) g3.r0 (by rw [g3.r2]; exact hS) (by rw [g3.r2]; exact hK) (by omega)
    $$ Hc [] [Hs] HW
  · rw [← hz3]; simp [updX, g2.r8]; iexact Hpe
  · rw [g3.r2, g1.r2]; iexact Hs
  iintro %z4 %hc4 Hs HW
  have g4 : JcE x z4 S pe := g3.clob hc4
  rw [show z3 1 &&& 18446744073709551614#64 = 1073773692#64 by rw [← hz3]; simp [updX]]
  have q4 : ∀ r, r ∉ callerSaved → r ≠ 1 → r ≠ 18 → z4 r = z r := by
    intro r a b c; rw [hc4 r a, ← hz3]; simp [updX, ncs a, b, c]; exact q2 r a b
  sl_step Hc
  sl_step Hc with H0
  all_goals try (rw [g4.r2])
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z5 hz5
  have g5 : JcE x z5 S pe := by subst hz5; jce g4
  have q5 : ∀ r, r ∉ callerSaved → r ∉ [1, 18, 25, 26, 27] → z5 r = z r := by
    intro r a b; have : r ≠ 1 ∧ r ≠ 18 ∧ r ≠ 25 ∧ r ≠ 26 ∧ r ≠ 27 := by simp at b; omega
    rw [← hz5]; simp [updX, ncs a, this]; exact q4 r a this.1 this.2.1
  iapply (d_fb hS hK hK1 hpr 4 0 z5 f rfl g5 (by rw [q5 23 (by decide) (by decide), h23])
    (by rw [q5 24 (by decide) (by decide), h24]) (by rw [← hz5]; simp [updX, g4.r0])
    (by rw [← hz5]; simp [updX]) (by rw [← hz5]; simp [updX, g4.r0])) $$ Hc HC Hpe H16 [Hs] HW
  · rw [g3.r2]; iexact Hs
  iintro %z6 %f6 %⟨g6, kp6, hg6⟩ H16 Hs HW
  have q6 : Kp z z6 [1, 18, 25, 26, 27] := Kp.trans q5 (kp6.mono (by simp))
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z7 hz7
  have g7 : JcE x z7 S pe := by subst hz7; jce g6
  iapply err_fputc (x := z7) (K := K) g7.r0 (by rw [g7.r2]; exact hS) (by rw [g7.r2]; exact hK) (by omega)
    $$ Hc [] [Hs] HW
  · rw [← hz7]; simp [updX, g6.r8]; iexact Hpe
  · rw [g7.r2]; iexact Hs
  iintro %z8 %hc8 Hs HW
  have g8 : JcE x z8 S pe := g7.clob hc8
  rw [show z7 1 &&& 18446744073709551614#64 = 1073773784#64 by rw [← hz7]; simp [updX]]
  have q8 : Kp z z8 [1, 18, 25, 26, 27] := by
    refine Kp.trans q6 (fun r a b => ?_)
    have : r ≠ 1 := by simp at b; omega
    rw [hc8 r a, ← hz7]; simp [updX, ncs a, this]
  have k8 : ∀ r ∈ [19, 20, 21], z8 r = z r := by
    intro r hr; simp at hr; exact q8 r (by rcases hr with rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl <;> decide)
  sl_step Hc with Hfbp
  all_goals try (rw [k8 21 (by simp), h21])
  all_goals try omega
  sl_step Hc with Hcp
  all_goals try (simp [updX, k8 21 (by simp), h21])
  all_goals try omega
  sl_step Hc
  sl_step Hc
  sl_regs z9 hz9
  ihave ⟨%fb', %hfb', Hfb, Hfcl⟩ := rtWorld_fb $$ Ho HW
  ihave ⟨Hf0, Hfr⟩ := bytesQ_read fb' pc fi.fbP (by omega) $$ Hfb
  ihave ⟨#Hb0, -⟩ := bytesQ_read _ pc fi.codeP (by unfold Sep.FnCode.len at hpc; omega) $$ Hcode
  have e10 : z9 10 = fi.codeP := by subst hz9; simp [updX]
  have e11 : z9 11 = fi.fbP := by subst hz9; simp [updX]
  have e12 : z9 12 = BitVec.ofNat 64 pc := by subst hz9; simp [updX, k8 20 (by simp), h20]
  let i : JIn := { fc := fi.fc, consts := [], tgts := [], fb := fb', ics := 0 }
  have SS := strategy_spec (x := z9) (f := f6) (Φ := Φ) (dq1 := .discard) (dq2 := .own 1)
    (o := fi.fc.code.getD pc 0) (b := fb'.getD pc 0) (i := i)
    (by subst hz9; simp [updX, g8.r0]) e12 rfl rfl
  rw [e10, e11] at SS
  iapply SS $$ Hc Hb0 Hf0
  iintro - Hf0 %z10 %⟨hc10, hst⟩
  ihave HW := Hfcl $$ [Hf0 Hfr]
  · iapply Hfr; iexact Hf0
  have g10 : JcE x z10 S pe := by
    have g9 : JcE x z9 S pe := by subst hz9; jce g8
    exact g9.clob hc10
  rw [show z9 1 &&& 18446744073709551614#64 = 1073773800#64 by subst hz9; simp [updX]]
  have hsl := strategy_le i pc
  obtain ⟨o1, o2, o3, o4⟩ := stNames_ok (strategy i pc) (by omega)
  ihave ⟨#Hp, #Hn⟩ := ro_tbl (pr := pr) stNames 7880 stNames_img (by decide) (strategy i pc)
    (by simp [stNames]; omega) ⟨o1, o2, o3⟩ $$ HC
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have ha : ∀ s ≤ 5, (1073812856#64 + BitVec.ofNat 64 s <<< (3#6) + 160#64 : BitVec 64) =
      1073813016#64 + BitVec.ofNat 64 (8 * s) := by
    intro s hs
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  sl_step Hc with Hp
  all_goals try (rw [hst]; exact ha _ hsl)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z11 hz11
  have g11 : JcE x z11 S pe := by subst hz11; jce g10
  ihave HM := roImg_str (pm := pr) 2288 arF arF_img (by decide) $$ [HC]
  · iapply rtCtx_ro; iexact HC
  have hnz : ∀ j ≤ 5, stNames.getD j 0 ≠ 0 := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨m1, hm1, hf1⟩ := arF_fmt (z11 12) (z11 13) (z11 14) (z11 15) (z11 16) (z11 17) pr
    (roStr (stNames.getD (strategy i pc) 0 - &_etext#64).toNat)
    (by rw [← hz11]; simp [updX]; exact hnz _ hsl) hpr (nz_takeWhile _)
  iapply err_fprintf (x := z11) (K := K) (pr := pr) (fs := arF)
    (ss := [⟨z11 12, .discard, pr, roStr (stNames.getD (strategy i pc) 0 - &_etext#64).toNat⟩]) g11.r0
    (by rw [g11.r2]; exact hS) (by rw [g11.r2]; exact hK) hK1 hpr hpr
    (by decide +kernel) (by decide +kernel) hf1 (by omega) $$ Hc HC [] [Hs] HW [HM] []
  · rw [← hz11]; simp [updX, g10.r8]; iexact Hpe
  · rw [g11.r2, ← g7.r2]; iexact Hs
  · rw [← hz11]; simp [updX]
    rw [show (1073807424#64 : BitVec 64) = &_etext#64 + BitVec.ofNat 64 2288 by decide]; iexact HM
  · simp only [strsAt]
    rw [← hz11]; simp [updX]
    isplitl []; · iexact Hn
    iempintro
  iintro %z12 %f12 %⟨hc12, hg12⟩ Hs HW
  have g12 : JcE x z12 S pe := g11.clob hc12
  rw [show z11 1 &&& 18446744073709551614#64 = 1073773836#64 by rw [← hz11]; simp [updX]]
  have q12 : Kp z z12 [1, 18, 25, 26, 27] := by
    refine Kp.trans q8 (fun r a b => ?_)
    have : r ≠ 1 := by simp at b; omega
    rw [hc12 r a, ← hz11]; simp only [updX, ncs a, this, if_false]
    rw [hc10 r a, ← hz9]; simp [updX, ncs a, this]
  iapply K $$ %z12 %f12 %⟨g12, q12, FAgS.trans hg6 hg12⟩ H0 H16 [Hs] HW
  rw [← g11.r2]; iexact Hs

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x5bc`: one iteration (code word `k`). -/
theorem d_step {x z f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {S pe mem : Addr} {C : List W}
    {K e k : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : rvW ≤ K) (hpr : pr.r = true)
    (hC : C.length < 2 ^ 28) (he : e ≤ C.length) (hm : mem.toNat % 4 = 0)
    (hk : k < e) (g : JcE x z S pe) (h26 : z 26 = BitVec.ofNat 64 k)
    (h25 : z 25 = mem + BitVec.ofNat 64 (4 * k)) (h9 : z 9 = BitVec.ofNat 64 e) (h18 : z 18 = 0x40010000#64) :
      ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ codeRd mem C -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        (∀ z' f', ⌜JcE x z' S pe ∧ Kp z z' [1, 25, 26] ∧ z' 26 = BitVec.ofNat 64 (k + 1) ∧
            z' 25 = mem + BitVec.ofNat 64 (4 * (k + 1)) ∧ FAgS f f'⌝ -∗
          slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
          WP (AExpr.run ⟨if k + 1 < e then &jit_compile+0x5bc#64 else &jit_compile+0x5fc#64, z', f'⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&jit_compile+0x5bc#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HC #Hpe #HCd Hs HW K
  ihave #Hw : ptsN (mem + BitVec.ofNat 64 (4 * k)) .discard (Perm.ofProt 5#64) 4 (C.getD k 0) $$ [HCd]
  · unfold codeRd; iapply HCd; ipureintro; omega
  sl_step Hc with Hw
  all_goals try (rw [h25])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  have g1 : JcE x z1 S pe := by subst hz1; jce g
  have e1 : z1 10 = pe := by rw [← hz1, ← g.r8]; simp [updX]
  ihave HM := roImg_str (pm := pr) 2232 inF inF_img (by decide) $$ [HC]
  · iapply rtCtx_ro; iexact HC
  obtain ⟨m1, hm1, hf1⟩ := inF_fmt (z1 12) (z1 13) (z1 14) (z1 15) (z1 16) (z1 17)
  iapply err_fprintf (x := z1) (K := K) (pr := pr) (fs := inF) (ss := []) g1.r0
    (by rw [g1.r2]; exact hS) (by rw [g1.r2]; exact hK) (by unfold rvW at hK1; omega) hpr hpr
    (by decide +kernel) (by decide +kernel) hf1 (by omega) $$ Hc HC [] [Hs] HW [HM] []
  · rw [e1]; iexact Hpe
  · rw [g1.r2]; iexact Hs
  · rw [← hz1]; simp [updX, h18]; iexact HM
  · simp only [strsAt]; iempintro
  iintro %z2 %f2 %⟨hc2, hg2⟩ Hs HW
  have g2 : JcE x z2 S pe := g1.clob hc2
  rw [show z1 1 &&& 18446744073709551614#64 = 1073773504#64 by rw [← hz1]; simp [updX]]
  sl_step Hc with Hw
  all_goals try (rw [hc2 25 (by decide), ← hz1]; simp [updX, h25])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z3 hz3
  have g3 : JcE x z3 S pe := by subst hz3; jce g2
  rw [g1.r2]
  iapply err_rv (x := z3) (K := K) (pr := pr) g3.r0 g3.r3 (by rw [g3.r2]; exact hS)
    (by rw [g3.r2]; exact hK) hK1 hpr $$ HC [] [Hs] HW
  · rw [← hz3]; simp [updX, g2.r8]; iexact Hpe
  · rw [g3.r2]; iexact Hs
  iintro %z4 %f4 %⟨hc4, hg4⟩ Hs HW
  have g4 : JcE x z4 S pe := g3.clob hc4
  rw [show z3 1 &&& 18446744073709551614#64 = 1073773520#64 by rw [← hz3]; simp [updX]]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z5 hz5
  have g5 : JcE x z5 S pe := by subst hz5; jce g4
  iapply err_fputc (x := z5) (K := K) g5.r0 (by rw [g5.r2]; exact hS)
    (by rw [g5.r2]; exact hK) (by unfold rvW at hK1; omega) $$ Hc [] [Hs] HW
  · rw [← hz5]; simp [updX, g4.r8]; iexact Hpe
  · rw [g5.r2, g3.r2]; iexact Hs
  iintro %z6 %hc6 Hs HW
  have g6 : JcE x z6 S pe := g5.clob hc6
  rw [show z5 1 &&& 18446744073709551614#64 = 1073773532#64 by rw [← hz5]; simp [updX]]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have q : ∀ r, r ∉ callerSaved → r ≠ 1 → z6 r = z r := by
    intro r a b
    have : r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 := by simp [callerSaved] at a; omega
    rw [hc6 r a, ← hz5]; simp [updX, this, b]
    rw [hc4 r a, ← hz3]; simp [updX, this, b]
    rw [hc2 r a, ← hz1]; simp [updX, this, b]
  rw [q 26 (by decide) (by decide), q 9 (by decide) (by decide), h26, h9,
    show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) by apply BitVec.eq_of_toNat_eq; simp,
    show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (k + 1)) = BitVec.ofNat 32 (k + 1) by
      apply BitVec.eq_of_toNat_eq; simp,
    sext_ofNat (by omega), slt_ofNat64 (by omega) (by omega)]
  sl_regs z7 hz7
  simp only [decide_eq_true_eq]
  have p1 : Kp z z7 [1, 25, 26] := by
    intro r a b
    have : r ≠ 1 ∧ r ≠ 25 ∧ r ≠ 26 ∧ r ≠ 13 := by simp [callerSaved] at a b; omega
    rw [← hz7]; simp [updX, this]; exact q r a this.1
  have p2 : z7 26 = BitVec.ofNat 64 (k + 1) := by rw [← hz7]; simp [updX]
  have p3 : z7 25 = mem + BitVec.ofNat 64 (4 * (k + 1)) := by
    rw [← hz7]; simp [updX, q 25 (by decide) (by decide), h25]; bv_omega
  iapply K $$ %_ %_ %⟨by subst hz7; jce g6, p1, p2, p3, FAgS.trans hg2 hg4⟩ [Hs] [HW]
  · rw [g5.r2]; iexact Hs
  · iexact HW

set_option maxRecDepth 20000 in
/-- `+0x5bc`: the code words `k`, …, `e - 1`. -/
theorem d_inner {x : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {S pe mem : Addr} {C : List W} {K e : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : rvW ≤ K) (hpr : pr.r = true)
    (hC : C.length < 2 ^ 28) (he : e ≤ C.length) (hm : mem.toNat % 4 = 0) :
    ∀ (n k : Nat) (z f : Nat → BitVec 64), k + n + 1 = e → JcE x z S pe → z 26 = BitVec.ofNat 64 k →
      z 25 = mem + BitVec.ofNat 64 (4 * k) → z 9 = BitVec.ofNat 64 e → z 18 = 0x40010000#64 →
      ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ codeRd mem C -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        (∀ z' f', ⌜JcE x z' S pe ∧ Kp z z' [1, 25, 26] ∧ FAgS f f'⌝ -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗
          rtWorld -∗ WP (AExpr.run ⟨&jit_compile+0x5fc#64, z', f'⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&jit_compile+0x5bc#64, z, f⟩) {{ Φ }} := by
  intro n
  induction n with
  | zero =>
    intro k z f hk g h26 h25 h9 h18
    iintro #Hc #HC #Hpe #HCd Hs HW K
    iapply (d_step hS hK hK1 hpr hC he hm (by omega) g h26 h25 h9 h18) $$ Hc HC Hpe HCd Hs HW
    iintro %z' %f' %⟨g', kp', -, -, hf'⟩ Hs HW
    rw [if_neg (by omega)]
    iapply K $$ %_ %_ %⟨g', kp', hf'⟩ Hs HW
  | succ n ih =>
    intro k z f hk g h26 h25 h9 h18
    iintro #Hc #HC #Hpe #HCd Hs HW K
    iapply (d_step hS hK hK1 hpr hC he hm (by omega) g h26 h25 h9 h18) $$ Hc HC Hpe HCd Hs HW
    iintro %z' %f' %⟨g', kp', e26, e25, hf'⟩ Hs HW
    rw [if_pos (by omega)]
    have kq : ∀ r, r ∉ callerSaved → r ∉ [1, 25, 26] → z' r = z r := kp'
    iapply (ih (k + 1) z' f' (by omega) g' e26 e25 (by rw [kq 9 (by decide) (by decide), h9])
      (by rw [kq 18 (by decide) (by decide), h18])) $$ Hc HC Hpe HCd Hs HW
    iintro %z'' %f'' %⟨g'', kp'', hf''⟩ Hs HW
    iapply K $$ %_ %_ %⟨g'', Kp.trans kp' kp'', FAgS.trans hf' hf''⟩ Hs HW

omit G HG in
theorem dsext_ofInt {v : Int} (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 v) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    Int.bmod_eq_of_le_mul_two (by omega) (by omega), Int.bmod_eq_of_le_mul_two (by omega) (by omega)]

omit G HG in
theorem dinc_bv {k : Nat} (h : k + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k + 1#64)) = BitVec.ofNat 64 (k + 1) := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k + 1#64) = BitVec.ofNat 32 (k + 1) by
    apply BitVec.eq_of_toNat_eq; simp; try omega]
  exact sext_ofNat h

/-- `disasm_insn(stderr, p, pc)` on the top `diW nj` words of the stack chunk. -/
theorem err_di {x f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo} {p : Addr} {K pc nj : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hK : 8 * K ≤ (x 2).toNat)
    (hK1 : diW nj ≤ K) (hpr : pr.r = true) (hp : x 11 = p) (hpc : x 12 = BitVec.ofNat 64 pc)
    (hd : 0 ≤ fi.fc.depthAt pc) :
    ⊢ □ rtCtx pr -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 10) -∗ □ objAt p (.fn fi) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f'⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * K)) K -∗
        rtWorld -∗ globalsInv -∗ joinSt nj -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&disasm_insn#64, x, f⟩) {{ Φ }} := by
  iintro #HC #H1 #Hpe #Ho Hs HW HG HJ K
  ihave ⟨Hlo, Hhi⟩ := (stk_top (a := x 2) (W := diW nj) hK1 hK).1 $$ Hs
  iapply disasm_insn_spec (x := x) (f := f) (Φ := Φ) (nj := nj) (pm := pr) (fi := fi) (pc := pc)
    hx0 hgp hsp (by omega) hpr hp hpc hd $$ HC H1 Hpe Ho Hhi HW HG HJ
  iintro %x' %f' %⟨hc, hg, -⟩ Hhi HW HG HJ
  iapply K $$ %x' %f' %⟨hc, hg⟩ [Hlo Hhi] HW HG HJ
  iapply (stk_top (a := x 2) (W := diW nj) hK1 hK).2; iframe Hlo; iexact Hhi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x71c`: the line's newline, and the reload of `a4 = fn->len` and `a5 = s1`. -/
theorem d_nl {x z f : Nat → BitVec 64} {Φ : Byte → IP} {fi : FnInfo} {S pe fp : Addr} {K : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 18 ≤ K) (g : JcE x z S pe) (h21 : z 21 = fp) :
    ⊢ textCode -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt fp (.fn fi) -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ z', ⌜JcE x z' S pe ∧ Kp z z' [1] ∧ z' 14 = BitVec.ofNat 64 fi.fc.len ∧ z' 15 = z 9⌝ -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        WP (AExpr.run ⟨&jit_compile+0x730#64, z', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x71c#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #Hpe #Ho Hs HW K
  ihave #Hfn := objAt_fnRo $$ Ho
  ihave %hb := fnRo_bnd $$ Hfn
  unfold fnRo
  icases Hfn with ⟨-, -, -, -, -, #Hlen, -⟩
  ihave %hal := objAt_al $$ Ho
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  have g1 : JcE x z1 S pe := by subst hz1; jce g
  iapply err_fputc (x := z1) (K := K) g1.r0 (by rw [g1.r2]; exact hS) (by rw [g1.r2]; exact hK) hK1
    $$ Hc [] [Hs] HW
  · rw [← hz1]; simp [updX, g.r8]; iexact Hpe
  · rw [g1.r2]; iexact Hs
  iintro %z2 %hc2 Hs HW
  have g2 : JcE x z2 S pe := g1.clob hc2
  rw [show z1 1 &&& 18446744073709551614#64 = 1073773848#64 by rw [← hz1]; simp [updX]]
  have q2 : ∀ r, r ∉ callerSaved → r ≠ 1 → z2 r = z r := by
    intro r a b; rw [hc2 r a, ← hz1]; simp [updX, ncs a, b]
  sl_step Hc with Hlen
  all_goals try (rw [q2 21 (by decide) (by decide), h21])
  all_goals try omega
  sl_step Hc
  sl_regs z3 hz3
  have e14 : z3 14 = BitVec.ofNat 64 fi.fc.len := by subst hz3; simp [updX]; exact sext_ofNat (by omega)
  have e15 : z3 15 = z 9 := by subst hz3; simp [updX]; exact q2 9 (by decide) (by decide)
  have kp : Kp z z3 [1] := fun r a b => by
    have : r ≠ 1 := by simpa using b
    subst hz3; simp [updX, ncs a]; exact q2 r a this
  iapply K $$ %z3 %⟨by subst hz3; jce g2, kp, e14, e15⟩ [Hs] HW
  rw [← g1.r2]; iexact Hs

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x600` for `pc < fn->len`: the line of the bytecode instruction at `pc`, up to `+0x730`. -/
theorem d_body {x z f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo} {S pe fp : Addr}
    {K pc nj : Nat} {w0 : BitVec 64}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hKd : diW nj ≤ K) (hpr : pr.r = true)
    (hpc : pc < fi.fc.len) (hd : 0 ≤ fi.fc.depthAt pc) (g : JcE x z S pe) (h21 : z 21 = fp)
    (h19 : z 19 = BitVec.ofNat 64 pc) (h20 : z 20 = BitVec.ofNat 64 pc)
    (h14 : z 14 = BitVec.ofNat 64 fi.fc.len) (h23 : z 23 = 0x4000f968#64) (h24 : z 24 = 0x40010000#64) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt fp (.fn fi) -∗
      ptsN S (.own 1) rwPerm 8 w0 -∗ ptsN (S + 16) (.own 1) rwPerm 8 0x40010018#64 -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ z' f' w', ⌜JcE x z' S pe ∧ Kp z z' [1, 18, 25, 26, 27] ∧ z' 14 = BitVec.ofNat 64 fi.fc.len ∧
          z' 15 = z 9 ∧ FAgS f f'⌝ -∗
        ptsN S (.own 1) rwPerm 8 w' -∗ ptsN (S + 16) (.own 1) rwPerm 8 0x40010018#64 -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run ⟨&jit_compile+0x730#64, z', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x600#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HC #H1 #Hpe #Ho H0 H16 Hs HW HG HJ K
  ihave #Hfn := objAt_fnRo $$ Ho
  ihave %hb := fnRo_bnd $$ Hfn
  unfold fnRo
  icases Hfn with ⟨-, -, -, -, #Hcp, -, -, -, -, -, -, #Hcode, -⟩
  ihave %hal := objAt_al $$ Ho
  ihave #HR := rtCtx_ro $$ HC
  have hdK : 218 ≤ K := by have := tsW_ge nj; unfold diW at hKd; omega
  sl_step Hc
  sl_cases hb0
  · exfalso; rw [h14, h20] at hb0
    have := congrArg BitVec.toNat hb0; simp at this; omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  have g1 : JcE x z1 S pe := by subst hz1; jce g
  ihave HB := roImg_bytes (pm := pr) 2256 _ semi_img (by decide) $$ HR
  iapply err_fwrite (x := z1) (K := K) (bs := sb "  ;") g1.r0 (by rw [g1.r2]; exact hS)
    (by rw [g1.r2]; exact hK) (by omega) (by rw [← hz1]; simp [updX, g.r0]; decide) hpr $$ Hc [] [Hs] HW [HB]
  · rw [← hz1]; simp [updX, g.r8]; iexact Hpe
  · rw [g1.r2]; iexact Hs
  · rw [← hz1]; simp [updX]
    rw [show (1073807392#64 : BitVec 64) = &_etext#64 + BitVec.ofNat 64 2256 by decide]; iexact HB
  iintro %z2 %hc2 Hs HW
  have g2 : JcE x z2 S pe := g1.clob hc2
  rw [show z1 1 &&& 18446744073709551614#64 = 1073773580#64 by rw [← hz1]; simp [updX]]
  have q2 : ∀ r, r ∉ callerSaved → r ≠ 1 → z2 r = z r := by
    intro r a b; rw [hc2 r a, ← hz1]; simp [updX, ncs a, b]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z3 hz3
  have g3 : JcE x z3 S pe := by subst hz3; jce g2
  iapply err_di (x := z3) (K := K) (fi := fi) (pc := pc) (nj := nj) g3.r0 g3.r3 (by rw [g3.r2]; exact hS)
    (by rw [g3.r2]; exact hK) hKd hpr (by rw [← hz3]; simp [updX, q2 21 (by decide) (by decide), h21])
    (by rw [← hz3]; simp [updX, q2 20 (by decide) (by decide), h20]) hd $$ HC H1 [] Ho [Hs] HW HG HJ
  · rw [← hz3]; simp [updX, g2.r8]; iexact Hpe
  · rw [g3.r2, ← g1.r2]; iexact Hs
  iintro %z4 %f4 %⟨hc4, hg4⟩ Hs HW HG HJ
  have g4 : JcE x z4 S pe := g3.clob hc4
  rw [show z3 1 &&& 18446744073709551614#64 = 1073773596#64 by rw [← hz3]; simp [updX]]
  have q4 : ∀ r, r ∉ callerSaved → r ≠ 1 → z4 r = z r := by
    intro r a b; rw [hc4 r a, ← hz3]; simp [updX, ncs a, b]; exact q2 r a b
  ihave ⟨#Hb0, -⟩ := bytesQ_read _ pc fi.codeP (by unfold Sep.FnCode.len at hpc; omega) $$ Hcode
  sl_step Hc with Hcp
  all_goals try (rw [q4 21 (by decide) (by decide), h21])
  all_goals try omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hb0
  all_goals try (simp [updX, q4 19 (by decide) (by decide), h19])
  sl_step Hc
  sl_regs z5 hz5
  have g5 : JcE x z5 S pe := by subst hz5; jce g4
  have k5 : Kp z z5 [1, 18, 25, 26, 27] := fun r a b => by
    have : r ≠ 1 := by simp at b; omega
    rw [← hz5]; simp [updX, ncs a]; exact q4 r a this
  sl_cases hb1
  · iapply d_nl (fi := fi) (f := f4) hS hK (by omega) g5 (by rw [k5 21 (by decide) (by decide), h21])
      $$ Hc Hpe Ho [Hs] HW
    · rw [← g3.r2]; iexact Hs
    iintro %z6 %⟨g6, kp6, e14, e15⟩ Hs HW
    iapply K $$ %z6 %f4 %w0 %⟨g6, Kp.trans k5 (kp6.mono (by simp)), e14,
      by rw [e15, k5 9 (by decide) (by decide)], hg4⟩ H0 H16 Hs HW HG HJ
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H0
  all_goals try (simp [updX, g5.r2])
  sl_step Hc
  sl_regs z6 hz6
  have g6 : JcE x z6 S pe := by subst hz6; jce g5
  have k6 : Kp z z6 [1, 18, 25, 26, 27] := fun r a b => by
    rw [← hz6]; simp [updX, ncs a]; exact k5 r a b
  sl_cases hb2
  · iapply d_nl (fi := fi) (f := f4) hS hK (by omega) g6 (by rw [k6 21 (by decide) (by decide), h21])
      $$ Hc Hpe Ho [Hs] HW
    · rw [← g3.r2]; iexact Hs
    iintro %z7 %⟨g7, kp7, e14, e15⟩ Hs HW
    iapply K $$ %z7 %f4 %_ %⟨g7, Kp.trans k6 (kp7.mono (by simp)), e14,
      by rw [e15, k6 9 (by decide) (by decide)], hg4⟩ H0 H16 Hs HW HG HJ
  iapply d_fbk (pr := pr) (fi := fi) (f := f4) hS hK (by omega) hpr hpc g6
    (by rw [k6 21 (by decide) (by decide), h21]) (by rw [k6 19 (by decide) (by decide), h19])
    (by rw [k6 20 (by decide) (by decide), h20]) (by rw [k6 23 (by decide) (by decide), h23])
    (by rw [k6 24 (by decide) (by decide), h24]) $$ Hc HC Hpe Ho H0 H16 [Hs] HW
  · rw [← g3.r2]; iexact Hs
  iintro %z7 %f7 %⟨g7, kp7, hg7⟩ H0 H16 Hs HW
  iapply d_nl (fi := fi) (f := f7) hS hK (by omega) g7 (by rw [kp7 21 (by decide) (by decide),
    k6 21 (by decide) (by decide), h21]) $$ Hc Hpe Ho Hs HW
  iintro %z8 %⟨g8, kp8, e14, e15⟩ Hs HW
  iapply K $$ %z8 %f7 %_ %⟨g8, Kp.trans k6 (Kp.trans kp7 (kp8.mono (by simp))), e14,
    by rw [e15, kp7 9 (by decide) (by decide), k6 9 (by decide) (by decide)], FAgS.trans hg4 hg7⟩
    H0 H16 Hs HW HG HJ

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x5a4` to `+0x600`: the generated code `C[k..e)` of a bytecode instruction (or of the end). -/
theorem d_mid {x z f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo} {S pe fp mem : Addr}
    {C : List W} {K k e : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : rvW ≤ K) (hpr : pr.r = true)
    (hC : C.length < 2 ^ 28) (hm : mem.toNat % 4 = 0) (hk : k ≤ C.length) (he : e ≤ C.length)
    (g : JcE x z S pe) (h21 : z 21 = fp) (h15 : z 15 = BitVec.ofNat 64 k) (h9 : z 9 = BitVec.ofNat 64 e)
    (h14 : z 14 = BitVec.ofNat 64 fi.fc.len) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt fp (.fn fi) -∗
      codeRd mem C -∗ ptsN (S + 8) (.own 1) rwPerm 8 mem -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ z' f', ⌜JcE x z' S pe ∧ Kp z z' [1, 18, 25, 26, 27] ∧ z' 14 = BitVec.ofNat 64 fi.fc.len ∧ FAgS f f'⌝ -∗
        ptsN (S + 8) (.own 1) rwPerm 8 mem -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        WP (AExpr.run ⟨&jit_compile+0x600#64, z', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x5a4#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HC #Hpe #Ho #HCd H8 Hs HW K
  ihave #Hfn := objAt_fnRo $$ Ho
  ihave %hb := fnRo_bnd $$ Hfn
  unfold fnRo
  icases Hfn with ⟨-, -, -, -, -, #Hlen, -⟩
  ihave %hal := objAt_al $$ Ho
  sl_step Hc
  sl_cases hb0
  · iapply K $$ %z %f %⟨g, fun _ _ _ => rfl, h14, FAgS.rfl'⟩ H8 Hs HW
  rw [h15, h9, slt_ofNat64 (by omega) (by omega)] at hb0
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hb0
  sl_step Hc
  sl_step Hc
  sl_step Hc with H8
  all_goals try (rw [g.r2])
  sl_step Hc
  sl_step Hc
  sl_regs z1 hz1
  have g1 : JcE x z1 S pe := by subst hz1; jce g
  iapply (d_inner (x := x) (Φ := Φ) (pr := pr) hS hK hK1 hpr hC he hm (e - k - 1) k z1 f (by omega) g1
    (by rw [← hz1]; simp [updX, h15]) (by
      rw [← hz1]; simp [updX, h15]
      apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [← hz1]; simp [updX, h9]) (by rw [← hz1]; simp [updX])) $$ Hc HC Hpe HCd Hs HW
  iintro %z2 %f2 %⟨g2, kp2, hf2⟩ Hs HW
  sl_step Hc with Hlen
  all_goals try (rw [kp2 21 (by decide) (by decide), ← hz1]; simp [updX, h21])
  all_goals try omega
  sl_regs z3 hz3
  have k3 : Kp z z3 [1, 18, 25, 26, 27] := fun r a b => by
    rw [← hz3]; simp [updX, ncs a]
    rw [kp2 r a (by simp at b ⊢; omega), ← hz1]; simp at b; simp [updX, ncs a, b]
  iapply K $$ %z3 %f2 %⟨by subst hz3; jce g2, k3, by subst hz3; simp [updX]; exact sext_ofNat (by omega), hf2⟩
    H8 Hs HW

omit G HG in
theorem shl2_ofNat {k : Nat} (hk : k < 2 ^ 60) : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; rw [Nat.mod_eq_of_lt (by omega)]; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x590`: the line(s) of the bytecode position `pc < fn->len`, up to `+0x730`. -/
theorem d_590 {x z f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo} {S pe fp mem pmA : Addr}
    {C : List W} {P : List Int} {K pc k nj : Nat} {w0 : BitVec 64}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hKd : diW nj ≤ K) (hpr : pr.r = true)
    (hC : C.length < 2 ^ 28) (hm : mem.toNat % 4 = 0) (hP : P.length = fi.fc.len)
    (hPv : ∀ (t : Nat) (v : Int), P[t]? = some v → 0 ≤ v → v ≤ C.length ∧ 0 ≤ fi.fc.depthAt t)
    (hP1 : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) (hpm : pmA.toNat % 4 = 0)
    (hpc : pc < fi.fc.len) (hk : k ≤ C.length) (g : JcE x z S pe) (h21 : z 21 = fp)
    (h19 : z 19 = BitVec.ofNat 64 pc) (h20 : z 20 = BitVec.ofNat 64 pc)
    (h14 : z 14 = BitVec.ofNat 64 fi.fc.len) (h15 : z 15 = BitVec.ofNat 64 k)
    (h23 : z 23 = 0x4000f968#64) (h24 : z 24 = 0x40010000#64) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt fp (.fn fi) -∗
      codeRd mem C -∗ ptsN S (.own 1) rwPerm 8 w0 -∗ ptsN (S + 8) (.own 1) rwPerm 8 mem -∗
      ptsN (S + 16) (.own 1) rwPerm 8 0x40010018#64 -∗ ptsN (S + 56) (.own 1) rwPerm 8 pmA -∗
      bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ z' f' w' k', ⌜JcE x z' S pe ∧ Kp z z' [1, 9, 18, 25, 26, 27] ∧ z' 14 = BitVec.ofNat 64 fi.fc.len ∧
          z' 15 = BitVec.ofNat 64 k' ∧ k' ≤ C.length ∧ FAgS f f'⌝ -∗
        ptsN S (.own 1) rwPerm 8 w' -∗ ptsN (S + 8) (.own 1) rwPerm 8 mem -∗
        ptsN (S + 16) (.own 1) rwPerm 8 0x40010018#64 -∗ ptsN (S + 56) (.own 1) rwPerm 8 pmA -∗
        bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run ⟨&jit_compile+0x730#64, z', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x590#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HC #H1 #Hpe #Ho #HCd H0 H8 H16 H56 HPb Hs HW HG HJ K
  have hkP : pc < P.length := by omega
  have hvk : -2 ^ 31 ≤ P[pc]?.getD (-1) ∧ P[pc]?.getD (-1) < 2 ^ 28 := by
    simp [hkP]; exact hP1 _ (List.getElem_mem hkP)
  ihave #Hfn := objAt_fnRo $$ Ho
  ihave %hb := fnRo_bnd $$ Hfn
  ihave ⟨Hw, Hpb⟩ := code_rd0 (P.map (BitVec.ofInt 32)) pmA pc (BitVec.ofInt 32 (P[pc]?.getD (-1)))
    (by simp [hkP]) $$ HPb
  sl_step Hc with H56
  all_goals try (rw [g.r2])
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw
  all_goals try (simp [updX, h19, shl2_ofNat (show pc < 2 ^ 60 by omega)])
  all_goals try bv_omega
  rw [dsext_ofInt (by omega) (by omega)]
  ihave HPb := Hpb $$ Hw
  sl_step Hc
  sl_regs z1 hz1
  have g1 : JcE x z1 S pe := by subst hz1; jce g
  have k1 : Kp z z1 [1, 9, 18, 25, 26, 27] := fun r a b => by
    have : r ≠ 9 := by simp at b; omega
    rw [← hz1]; simp [updX, ncs a, this]
  sl_cases hb0
  · iapply K $$ %z1 %f %w0 %k %⟨g1, k1, by rw [← hz1]; simp [updX, h14],
      by rw [← hz1]; simp [updX, h15], hk, FAgS.rfl'⟩ H0 H8 H16 H56 HPb Hs HW HG HJ
  have hv0 : 0 ≤ P[pc]?.getD (-1) := by
    rw [g.r0] at hb0
    exact Int.not_lt.1 (fun h => hb0 ((slt_ofInt0 hvk.1 (by omega)).2 h))
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le hv0
  have hPe := hPv pc (P[pc]?.getD (-1)) (by simp [hkP]) hv0
  rw [he] at hPe
  have h9 : z1 9 = BitVec.ofNat 64 e := by rw [← hz1]; simp only [updX, he]; simp
  iapply d_mid (fi := fi) (k := k) (e := e) hS hK (by have := tsW_ge nj; unfold diW at hKd; unfold rvW; omega)
    hpr hC hm hk (by omega) g1 (by rw [k1 21 (by decide) (by decide), h21])
    (by rw [← hz1]; simp [updX, h15]) h9 (by rw [← hz1]; simp [updX, h14]) $$ Hc HC Hpe Ho HCd H8 Hs HW
  iintro %z2 %f2 %⟨g2, kp2, e14, hf2⟩ H8 Hs HW
  have k2 : Kp z z2 [1, 9, 18, 25, 26, 27] := Kp.trans k1 (kp2.mono (by simp))
  iapply d_body (pc := pc) (nj := nj) (w0 := w0) hS hK hKd hpr hpc (by rw [he] at *; exact hPe.2) g2
    (by rw [k2 21 (by decide) (by decide), h21]) (by rw [k2 19 (by decide) (by decide), h19])
    (by rw [k2 20 (by decide) (by decide), h20]) e14 (by rw [k2 23 (by decide) (by decide), h23])
    (by rw [k2 24 (by decide) (by decide), h24]) $$ Hc HC H1 Hpe Ho H0 H16 Hs HW HG HJ
  iintro %z3 %f3 %w3 %⟨g3, kp3, e14', e15', hf3⟩ H0 H16 Hs HW HG HJ
  iapply K $$ %z3 %f3 %w3 %e %⟨g3, Kp.trans k2 (kp3.mono (by simp)), e14',
    by rw [e15', kp2 9 (by decide) (by decide), h9], by omega, FAgS.trans hf2 hf3⟩ H0 H8 H16 H56 HPb Hs HW HG HJ

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x730`: the rest of the listing after the line of `pc`. -/
theorem d_loop {x : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo} {S pe fp mem pmA : Addr}
    {C : List W} {P : List Int} {K nj : Nat}
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hKd : diW nj ≤ K) (hpr : pr.r = true)
    (hC : C.length < 2 ^ 28) (hm : mem.toNat % 4 = 0) (hP : P.length = fi.fc.len)
    (hPv : ∀ (t : Nat) (v : Int), P[t]? = some v → 0 ≤ v → v ≤ C.length ∧ 0 ≤ fi.fc.depthAt t)
    (hP1 : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) (hpm : pmA.toNat % 4 = 0) :
    ∀ (n pc k : Nat) (z f : Nat → BitVec 64) (w0 : BitVec 64), pc + 1 + n = fi.fc.len → k ≤ C.length →
      JcE x z S pe → z 21 = fp → z 19 = BitVec.ofNat 64 pc → z 20 = BitVec.ofNat 64 pc →
      z 14 = BitVec.ofNat 64 fi.fc.len → z 15 = BitVec.ofNat 64 k → z 23 = 0x4000f968#64 →
      z 24 = 0x40010000#64 →
      ⊢ textCode -∗ □ rtCtx pr -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 pe -∗ □ objAt fp (.fn fi) -∗
        codeRd mem C -∗ ptsN S (.own 1) rwPerm 8 w0 -∗ ptsN (S + 8) (.own 1) rwPerm 8 mem -∗
        ptsN (S + 16) (.own 1) rwPerm 8 0x40010018#64 -∗
        ptsN (S + 48) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗ ptsN (S + 56) (.own 1) rwPerm 8 pmA -∗
        bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        (∀ z' f' w', ⌜JcE x z' S pe ∧ Kp z z' [1, 9, 18, 19, 20, 25, 26, 27] ∧ FAgS f f'⌝ -∗
          ptsN S (.own 1) rwPerm 8 w' -∗ ptsN (S + 8) (.own 1) rwPerm 8 mem -∗
          ptsN (S + 16) (.own 1) rwPerm 8 0x40010018#64 -∗
          ptsN (S + 48) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗ ptsN (S + 56) (.own 1) rwPerm 8 pmA -∗
          bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
          slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
          WP (AExpr.run ⟨&jit_compile+0x800#64, z', f'⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&jit_compile+0x730#64, z, f⟩) {{ Φ }} := by
  intro n
  induction n with
  | zero =>
    intro pc k z f w0 hn hk g h21 h19 h20 h14 h15 h23 h24
    iintro #Hc #HC #H1 #Hpe #Ho #HCd H0 H8 H16 H48 H56 HPb Hs HW HG HJ K
    ihave #Hfn := objAt_fnRo $$ Ho
    ihave %hb := fnRo_bnd $$ Hfn
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [h14, h19, dinc_bv (by omega), slt_ofNat64 (by omega) (by omega), if_neg (by simp; omega)]
    sl_step Hc
    try rw [h14]
    rw [slt_ofNat64 (by omega) (by omega), if_neg (by simp; omega)]
    sl_step Hc with H48
    all_goals try (simp [updX, g.r2])
    sl_step Hc
    sl_regs z1 hz1
    have g1 : JcE x z1 S pe := by subst hz1; jce g
    have k1 : Kp z z1 [1, 9, 18, 19, 20, 25, 26, 27] := fun r a b => by
      have : r ≠ 9 ∧ r ≠ 19 ∧ r ≠ 20 := by simp at b; omega
      rw [← hz1]; simp [updX, ncs a, this]
    iapply d_mid (fi := fi) (k := k) (e := C.length) hS hK
      (by have := tsW_ge nj; unfold diW at hKd; unfold rvW; omega) hpr hC hm hk (by omega) g1
      (by rw [k1 21 (by decide) (by decide), h21]) (by rw [← hz1]; simp [updX, h15])
      (by rw [← hz1]; simp [updX]; exact sext_ofNat (by omega)) (by rw [← hz1]; simp [updX, h14])
      $$ Hc HC Hpe Ho HCd H8 Hs HW
    iintro %z2 %f2 %⟨g2, kp2, e14, hf2⟩ H8 Hs HW
    have e20 : z2 20 = BitVec.ofNat 64 fi.fc.len := by
      rw [kp2 20 (by decide) (by decide), ← hz1]; simp [updX]; rw [show pc + 1 = fi.fc.len by omega]
    sl_step Hc
    rw [e14, e20, if_pos rfl]
    iapply K $$ %z2 %f2 %w0 %⟨g2, Kp.trans k1 (kp2.mono (by simp)), hf2⟩ H0 H8 H16 H48 H56 HPb Hs HW HG HJ
  | succ n ih =>
    intro pc k z f w0 hn hk g h21 h19 h20 h14 h15 h23 h24
    iintro #Hc #HC #H1 #Hpe #Ho #HCd H0 H8 H16 H48 H56 HPb Hs HW HG HJ K
    ihave #Hfn := objAt_fnRo $$ Ho
    ihave %hb := fnRo_bnd $$ Hfn
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [h14, h19, dinc_bv (by omega), slt_ofNat64 (by omega) (by omega), if_neg (by simp; omega)]
    sl_step Hc
    try rw [h14]
    rw [slt_ofNat64 (by omega) (by omega), if_pos (by simp; omega)]
    sl_regs z1 hz1
    have g1 : JcE x z1 S pe := by subst hz1; jce g
    have k1 : Kp z z1 [1, 9, 18, 19, 20, 25, 26, 27] := fun r a b => by
      have : r ≠ 19 ∧ r ≠ 20 := by simp at b; omega
      rw [← hz1]; simp [updX, ncs a, this]
    have e19 : z1 19 = BitVec.ofNat 64 (pc + 1) := by
      rw [← hz1]; simp [updX]; apply BitVec.eq_of_toNat_eq; simp
    have e20 : z1 20 = BitVec.ofNat 64 (pc + 1) := by rw [← hz1]; simp [updX]
    iapply d_590 (fi := fi) (pc := pc + 1) (k := k) (w0 := w0) hS hK hKd hpr hC hm hP hPv hP1 hpm (by omega) hk g1
      (by rw [k1 21 (by decide) (by decide), h21]) e19 e20 (by rw [← hz1]; simp [updX, h14])
      (by rw [← hz1]; simp [updX, h15]) (by rw [k1 23 (by decide) (by decide), h23])
      (by rw [k1 24 (by decide) (by decide), h24]) $$ Hc HC H1 Hpe Ho HCd H0 H8 H16 H56 HPb Hs HW HG HJ
    iintro %z2 %f2 %w2 %k2 %⟨g2, kp2, e14, e15, hk2, hf2⟩ H0 H8 H16 H56 HPb Hs HW HG HJ
    have k12 : Kp z z2 [1, 9, 18, 19, 20, 25, 26, 27] := Kp.trans k1 (kp2.mono (by simp))
    iapply ih (pc + 1) k2 z2 f2 w2 (by omega) hk2 g2 (by rw [k12 21 (by decide) (by decide), h21])
      (by rw [kp2 19 (by decide) (by decide), e19]) (by rw [kp2 20 (by decide) (by decide), e20]) e14 e15
      (by rw [k12 23 (by decide) (by decide), h23]) (by rw [k12 24 (by decide) (by decide), h24])
      $$ Hc HC H1 Hpe Ho HCd H0 H8 H16 H48 H56 HPb Hs HW HG HJ
    iintro %z3 %f3 %w3 %⟨g3, kp3, hf3⟩ H0 H8 H16 H48 H56 HPb Hs HW HG HJ
    iapply K $$ %z3 %f3 %w3 %⟨g3, Kp.trans k12 kp3, FAgS.trans hf2 hf3⟩ H0 H8 H16 H48 H56 HPb Hs HW HG HJ

omit G HG in
theorem JcE.set8 {x y : Nat → BitVec 64} {S fp : Addr} (h : JcE x y S fp) (v : BitVec 64) :
    JcE x (updX y 8 v) S v :=
  ⟨by simp [updX, h.r0], by simp [updX, h.r2], by simp [updX, h.r3], by simp [updX],
   fun j h1 h2 => by
    have : j ≠ 8 := by rintro rfl; exact h2 (by decide)
    simp [updX, this]; exact h.ro j h1 h2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `+0x52c`: the `opt.dump_jit` listing. -/
theorem d_hdr {x y f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo}
    {S fp jc mem pmA : Addr} {C : List W} {P : List Int} {nj K : Nat} {b13 : BitVec 8} {g : BitVec 32}
    (hE : JcE x y S fp) (h22 : y 22 = jc) (h9 : y 9 = 0x40015168#64) (hjc : jc.toNat % 8 = 0)
    (hS : S.toNat % 16 = 0)
    (hK : 8 * K ≤ S.toNat) (hKd : diW nj ≤ K) (hpr : pr.r = true) (hC : C.length < 2 ^ 28)
    (hm : mem.toNat % 4 = 0) (hpm : pmA.toNat % 4 = 0) (hP : P.length = fi.fc.len)
    (hPv : ∀ (t : Nat) (v : Int), P[t]? = some v → 0 ≤ v → v ≤ C.length ∧ 0 ≤ fi.fc.depthAt t)
    (hP1 : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ Φ 1 -∗ □ objAt fp (.fn fi) -∗
      □ ((&opt#64 + 13#64) ↦ₘ{.discard} ⟨rwPerm, b13⟩) -∗
      □ ptsN jc .discard rwPerm 8 mem -∗ codeRd mem C -∗
      (∃ w : BitVec 64, ptsN S (.own 1) rwPerm 8 w) -∗ (∃ w : BitVec 64, ptsN (S + 8) (.own 1) rwPerm 8 w) -∗
      (∃ w : BitVec 64, ptsN (S + 16) (.own 1) rwPerm 8 w) -∗ ptsN (S + 32) (.own 1) rwPerm 8 fp -∗
      ptsN (S + 48) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗ ptsN (S + 56) (.own 1) rwPerm 8 pmA -∗
      bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗ ptsN (S + 32 + 316#64) (.own 1) rwPerm 4 g -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ y' f' fp', ⌜JcE x y' S fp' ∧ y' 22 = jc ∧ FAgS f f'⌝ -∗
        (∃ w : BitVec 64, ptsN S (.own 1) rwPerm 8 w) -∗ (∃ w : BitVec 64, ptsN (S + 8) (.own 1) rwPerm 8 w) -∗
        (∃ w : BitVec 64, ptsN (S + 16) (.own 1) rwPerm 8 w) -∗ ptsN (S + 32) (.own 1) rwPerm 8 fp -∗
        ptsN (S + 48) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗ ptsN (S + 56) (.own 1) rwPerm 8 pmA -∗
        bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗ ptsN (S + 32 + 316#64) (.own 1) rwPerm 4 g -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run ⟨&jit_compile+0x800#64, y', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x52c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HC #H1 #Ho #O13 #Hjc #HCd ⟨%w0, H0⟩ ⟨%w8, H8⟩ ⟨%w16, H16⟩ H32 H48 H56 HPb Hg Hs HW HG HJ K
  have hdK : 218 ≤ K := by have := tsW_ge nj; unfold diW at hKd; omega
  sl_step Hc with O13
  all_goals try (rw [h9]; rfl)
  sl_step Hc
  by_cases hb : b13 = 0
  · subst hb
    rw [if_pos (by rw [hE.r0]; simp)]
    iapply K $$ %_ %f %fp %⟨by jce hE, by simp [updX, h22], FAgS.rfl'⟩ [H0] [H8] [H16] H32 H48 H56 HPb Hg Hs HW HG HJ
    · iexists w0; iexact H0
    · iexists w8; iexact H8
    · iexists w16; iexact H16
  rw [if_neg (by rw [hE.r0]; revert hb; bv_decide)]
  ihave %hal := objAt_al $$ Ho
  ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
  ihave #HN := objAt_name $$ Ho
  unfold nameAt
  icases HN with ⟨%nm, %pn, %s, %⟨hpn, hnm, hs⟩, #Hn8, #Hs0⟩
  unfold cstrQ
  icases Hs0 with ⟨%h0, #Hs0⟩
  ihave #Hfn := objAt_fnRo $$ Ho
  ihave %hb := fnRo_bnd $$ Hfn
  unfold fnRo
  icases Hfn with ⟨-, -, -, -, -, #Hlen, -⟩
  sl_step Hc with H32
  all_goals try (rw [hE.r2])
  sl_step Hc with Hpe
  all_goals try (simp [updX, hE.r3]; rfl)
  sl_step Hc with Hg
  all_goals try (simp [updX, hE.r2])
  all_goals try bv_omega
  sl_step Hc with Hjc
  all_goals try (simp [updX, h22])
  all_goals try omega
  sl_step Hc with H48
  all_goals try (simp [updX, hE.r2])
  sl_step Hc with Hn8
  all_goals try (simp [updX])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H8
  all_goals try (simp [updX, hE.r2])
  sl_step Hc
  sl_regs z hz
  have g : JcE x z S pe := by
    subst hz; repeat refine JcE.upd ?_ _ (by decide)
    exact JcE.set8 ((hE.upd (r := 15) _ (by decide)).upd (r := 21) _ (by decide)) pe
  ihave HM := roImg_str (pm := pr) 2184 hdF hdF_img (by decide) $$ [HC]
  · unfold rtCtx; icases HC with ⟨-, -, -, -, -, HI⟩; iexact HI
  obtain ⟨mr, hmr, hV⟩ := hdF_fmt nm (z 13) (z 14) (z 15) (z 16) (z 17) pn s hnm hpn h0
  iapply err_fprintf (x := z) (K := K) (pr := pr) (fs := hdF) (ss := [⟨nm, .discard, pn, s⟩]) g.r0
    (by rw [g.r2]; exact hS) (by rw [g.r2]; exact hK) (by omega) hpr hpr (by decide +kernel) (by decide +kernel)
    (by rw [show regArgs z = [nm, z 13, z 14, z 15, z 16, z 17] by rw [← hz]; simp [updX, regArgs]]; exact hV)
    (by omega) $$ Hc HC [] [Hs] HW [HM] [Hs0]
  · rw [← hz]; simp [updX]; iexact Hpe
  · rw [g.r2]; iexact Hs
  · rw [← hz]; simp [updX]; iexact HM
  · simp only [strsAt]; iframe Hs0
  iintro %z1 %f1 %⟨hc, hg⟩ Hs HW
  have g1 : JcE x z1 S pe := g.clob hc
  rw [show z 1 &&& 18446744073709551614#64 = 1073773392#64 by rw [← hz]; simp [updX]]
  have h21 : z1 21 = fp := by rw [hc 21 (by decide), ← hz]; simp [updX]
  sl_step Hc with Hlen
  all_goals try (rw [h21])
  all_goals try omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [g1.r0, sext_ofNat (by omega), show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    slt_ofNat64 (by omega) (by omega), if_neg (by simp)]
  repeat sl_step Hc
  sl_step Hc with H16
  all_goals try (simp [updX, g1.r2])
  repeat sl_step Hc
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, slt_ofNat64 (by omega) (by omega), if_neg (by simp; omega)]
  sl_regs z2 hz2
  have g2 : JcE x z2 S pe := by subst hz2; (jce g1)
  icases Hpe with #Hpe
  iapply d_590 (x := x) (z := z2) (f := f1) (pc := 0) (k := 0) hS hK hKd hpr hC hm hP hPv hP1 hpm (by omega)
    (by omega) g2 (by rw [← hz2]; simp [updX, h21]) (by rw [← hz2]; simp [updX]) (by rw [← hz2]; simp [updX])
    (by rw [← hz2]; simp [updX]) (by rw [← hz2]; simp [updX]) (by rw [← hz2]; simp [updX])
    (by rw [← hz2]; simp [updX]) $$ Hc HC H1 Hpe Ho HCd H0 H8 H16 H56 HPb [Hs] HW HG HJ
  · first | iexact Hs | (rw [← g.r2]; iexact Hs) | (rw [← g1.r2]; iexact Hs)
  iintro %z3 %f3 %w3 %k3 %⟨g3, kp3, h314, h315, hk3, hf3⟩ H0 H8 H16 H56 HPb Hs HW HG HJ
  iapply d_loop (x := x) hS hK hKd hpr hC hm hP hPv hP1 hpm (fi.fc.len - 1) 0 k3 z3 f3 w3 (by omega) hk3 g3
    (by rw [kp3 21 (by decide) (by decide), ← hz2]; simp [updX, h21])
    (by rw [kp3 19 (by decide) (by decide), ← hz2]; simp [updX])
    (by rw [kp3 20 (by decide) (by decide), ← hz2]; simp [updX]) h314 h315
    (by rw [kp3 23 (by decide) (by decide), ← hz2]; simp [updX])
    (by rw [kp3 24 (by decide) (by decide), ← hz2]; simp [updX]) $$ Hc HC H1 Hpe Ho HCd H0 H8 H16 H48 H56 HPb Hs HW HG HJ
  iintro %z4 %f4 %w4 %⟨g4, kp4, hf4⟩ H0 H8 H16 H48 H56 HPb Hs HW HG HJ
  have h22' : z4 22 = jc := by
    rw [kp4 22 (by decide) (by decide), kp3 22 (by decide) (by decide), ← hz2]
    simp [updX]; rw [hc 22 (by decide), ← hz]; simp [updX, h22]
  iapply K $$ %z4 %f4 %pe %⟨g4, h22', FAgS.trans hg (FAgS.trans hf3 hf4)⟩ [H0] [H8] [H16] H32 H48 H56 HPb Hg Hs HW HG HJ
  · iexists w4; iexact H0
  · iexists mem; iexact H8
  · iexists _; iexact H16

-- `40007af0` (`+0x500`): `opt.trace_jit`'s line, then `d_hdr`.
spec_holds jc_dbg := by
  iintro #Hc #HC #H1 #Ho #O12 #O13 #Hjc #HCd H0 H8 H16 H32 H48 H56 HPb Hg Hs HW HG HJ K
  have hdK : 218 ≤ K := by have := tsW_ge nj; unfold diW at hKd; omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with O12
  all_goals try rfl
  sl_step Hc
  by_cases hb : b12 = 0
  · subst hb
    rw [if_pos (by rw [hE.r0]; simp)]
    sl_regs z hz
    iapply d_hdr (x := x) (y := z) (fi := fi) (jc := jc) (b13 := b13) (by subst hz; (jce hE)) (by rw [← hz]; simp [updX, h22])
      (by rw [← hz]; simp [updX]) hjc hS hK hKd hpr hC hm hpm hP hPv hP1 $$ Hc HC H1 Ho [] Hjc HCd H0 H8 H16 H32
      H48 H56 HPb Hg Hs HW HG HJ K
    · rw [show (1073828200#64 + 13#64 : BitVec 64) = 1073828213#64 by decide]; imodintro; iexact O13
  rw [if_neg (by rw [hE.r0]; revert hb; bv_decide)]
  ihave %hal := objAt_al $$ Ho
  ihave ⟨%pe, #Hpe, HW⟩ := rtWorld_errP $$ HW
  ihave #HN := objAt_name $$ Ho
  unfold nameAt
  icases HN with ⟨%nm, %pn, %s, %⟨hpn, hnm, hs⟩, #Hn8, #Hs0⟩
  unfold cstrQ
  icases Hs0 with ⟨%h0, #Hs0⟩
  sl_step Hc with Hpe
  all_goals try (simp [updX, hE.r3]; rfl)
  sl_step Hc with Hg
  all_goals try (simp [updX, hE.r2])
  all_goals try bv_omega
  sl_step Hc with H48
  all_goals try (simp [updX, hE.r2])
  sl_step Hc with Hn8
  all_goals try (simp [updX, hE.r8])
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have g : JcE x z S fp := by subst hz; (jce hE)
  icases Hpe with #Hpe
  ihave HM := roImg_str (pm := pr) 2080 trF trF_img (by decide) $$ [HC]
  · unfold rtCtx; icases HC with ⟨-, -, -, -, -, HI⟩; iexact HI
  obtain ⟨mr, hmr, hV⟩ := trF_fmt nm (z 13) (z 14) (z 15) (z 16) (z 17) pn s hnm hpn h0
  iapply err_fprintf (x := z) (K := K) (pr := pr) (fs := trF) (ss := [⟨nm, .discard, pn, s⟩]) g.r0
    (by rw [g.r2]; exact hS) (by rw [g.r2]; exact hK) (by omega) hpr hpr (by decide +kernel) (by decide +kernel)
    (by rw [show regArgs z = [nm, z 13, z 14, z 15, z 16, z 17] by rw [← hz]; simp [updX, regArgs]]; exact hV)
    (by omega) $$ Hc HC [] [Hs] HW [HM] [Hs0]
  · rw [← hz]; simp [updX]; iexact Hpe
  · rw [g.r2]; iexact Hs
  · rw [← hz]; simp [updX]; iexact HM
  · simp only [strsAt]; iframe Hs0
  iintro %z1 %f1 %⟨hc, hg⟩ Hs HW
  have g1 : JcE x z1 S fp := g.clob hc
  rw [show z 1 &&& 18446744073709551614#64 = 1073773340#64 by rw [← hz]; simp [updX]]
  iapply d_hdr (x := x) (fi := fi) (jc := jc) (b13 := b13) g1 (by rw [hc 22 (by decide), ← hz]; simp [updX, h22])
    (by rw [hc 9 (by decide), ← hz]; simp [updX]) hjc hS hK hKd hpr hC hm hpm hP hPv hP1 $$ Hc HC H1 Ho []
    Hjc HCd H0 H8 H16 H32 H48 H56 HPb Hg [Hs] HW HG HJ
  · rw [show (1073828200#64 + 13#64 : BitVec 64) = 1073828213#64 by decide]; imodintro; iexact O13
  · rw [← g.r2]; iexact Hs
  iintro %y' %f' %fp' %⟨a, b, c⟩
  iapply K $$ %y' %f' %fp' %⟨a, b, FAgS.trans hg c⟩

end dump

end SafeJIT.Jit
