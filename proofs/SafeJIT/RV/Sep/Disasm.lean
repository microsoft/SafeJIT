/-
The bytecode disassembler: `print_value` (`src/runtime.c`), `disasm_insn` and `disasm_function`
(`src/compiler.c`), which print to `stderr`.
-/
import SafeJIT.RV.Sep.Intf.Disasm
import SafeJIT.RV.Sep.Intf.Natives
import SafeJIT.RV.Sep.Intf.InterpProp
import SafeJIT.RV.Sep.Intf.CompErr
import SafeJIT.RV.Sep.Intf.Perror
import SafeJIT.RV.Sep.Intf.PropGet
import SafeJIT.RV.Sep.Intf.InterpRun
import SafeJIT.RV.Sep.PropOp
import SafeJIT.RV.Sep.InterpRun

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.fprintf_spec.Stmt]
variable [Holds SafeJIT.Sep.fputc_spec.Stmt]
variable [Holds SafeJIT.Sep.fwrite_spec.Stmt]
variable [Holds SafeJIT.Sep.to_string_spec.Stmt]
variable [HG : HeapGS]

/-! ## `stderr` out of the world -/

/-- `stderr` (whose pointer is `pe`) and the heap out of the world: after writes, any output
descriptor may be put back. -/
theorem rtWorld_errH {pe : Addr} : ⊢ ptsN &stderr#64 .discard rwPerm 8 pe -∗ rtWorld -∗
    ∃ os fe ue ae qe, osIs os ∗ fileAt pe fe ue ae qe ∗ ⌜OutFd os fe ∧ pe ≠ 0⌝ ∗ bnAt eBn ∗
      anyBytes eDig 780 ∗ heapInv ∗
      (∀ os' fe' ue' ae' q', ⌜SameFds os os' ∧ OutFd os' fe'⌝ -∗ osIs os' -∗ fileAt pe fe' ue' ae' q' -∗
        bnAt eBn -∗ anyBytes eDig 780 -∗ heapInv -∗ rtWorld) := by
  iintro #Hp HW
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  icases HS with ⟨%po, %pe', %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %⟨ho, he, hpo, hpe⟩⟩
  ihave %e := (ptsN_agree (p := rwPerm) (dq1 := .discard) (dq2 := .discard) 8 &stderr#64 pe pe') $$ [$Hp $Hpe]
  subst e
  iexists os, fe, ue, ae, qe
  iframe Hos HFe Hbn Hd HH
  isplitr; · ipureintro; exact ⟨he, hpe⟩
  iintro %os' %fe' %ue' %ae' %q' %⟨hs, he'⟩ Hos HFe Hbn Hd HH
  iapply rtWorld_open.2; iexists os'; iframe
  iexists po, pe, fo, uo, ao, fe', ue', ae', qo, q'; iframe; iframe Hp
  ipureintro; exact ⟨ho.of_same hs, he', hpo, hpe⟩


section calls
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}

/-- `fprintf(stderr, fs, …)` with the world. -/
theorem fp_err {fs : List Byte} {ss : List StrR} {dqf : DFrac} {pf : Perm}
    (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsl : 1328 ≤ (x 2).toNat) (hpf : pf.r = true)
    (h0 : 0 ∉ fs) (hfs : fs.length < 2 ^ 64) (hV : ∃ mr, FmtS fs (regArgs x) ss mr ∧ mr < 2 ^ 64) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 10) -∗ slots (x 2 - 1328) 166 -∗ rtWorld -∗
      bytesQ (x 11) dqf pf (fs ++ [0]) -∗ strsAt ss -∗
      (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAg f f'⌝ -∗ slots (x 2 - 1328) 166 -∗ rtWorld -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fprintf#64, x, f⟩) {{ Φ }} := by
  iintro #HC #Hp Hl HW Hf Hs K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, #HF, -, -⟩ := rtCtx_open $$ HC
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨he, hpe⟩, Hbn, Hd, HH, Hcl⟩ := rtWorld_errH $$ Hp HW
  obtain ⟨mr, hmr, hlt⟩ := hV
  iapply fprintf_spec (m := mr) hx0 hsp hpf h0 hlt hfs pm hpm ⟨mr, hmr, Nat.le_refl _⟩ hpe he hsl
    $$ Hc HF Hl Hos HFe Hf Hs Hbn Hd
  iintro %os' %x' %f' %⟨hc, hf, hs⟩ Hl Hos ⟨%fd, %u, %af, %pos, %hfd, HFe⟩ Hf Hs Hbn Hd
  iapply K $$ %x' %f' %⟨hc, hf⟩ Hl
  iapply Hcl $$ %os' %fd %u %af %pos %⟨hs, hfd.of_same hs⟩ Hos HFe Hbn Hd HH

/-- `fputc(c, stderr)` with the world. -/
theorem fc_err (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 11) -∗ slots (x 2 - 144) 18 -∗ rtWorld -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 144) 18 -∗ rtWorld -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fputc#64, x, f⟩) {{ Φ }} := by
  iintro #HC #Hp Hl HW K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨he, hpe⟩, Hbn, Hd, HH, Hcl⟩ := rtWorld_errH $$ Hp HW
  iapply fputc_spec hx0 hsp he $$ Hc Hl Hos HFe
  iintro %os' %x' %pos' %⟨hc, hs⟩ Hl Hos HFe
  iapply K $$ %x' %hc Hl
  iapply Hcl $$ %os' %fe %ue %ae %pos' %⟨hs, he.of_same hs⟩ Hos HFe Hbn Hd HH

/-- `fwrite(s->chars, 1, s->len, stderr)` of the live string `s`, with the world. -/
theorem fw_err {s : Addr} {cs : List Byte} (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0)
    (h10 : x 10 = s + 8#64) (h11 : x 11 = 1#64) (h12 : x 12 = BitVec.ofNat 64 cs.length) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 13) -∗ □ objAt s (.str cs) -∗
      slots (x 2 - 128) 16 -∗ rtWorld -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 128) 16 -∗ rtWorld -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fwrite#64, x, f⟩) {{ Φ }} := by
  iintro #HC #Hp #Ho Hl HW K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨-, %hcs⟩ := objAt_str_open $$ Ho
  ihave ⟨%os, %fe, %ue, %ae, %qe, Hos, HFe, %⟨he, hpe⟩, Hbn, Hd, HH, Hcl⟩ := rtWorld_errH $$ Hp HW
  ihave ⟨%dq, Ht, Hn, Hb, Hret⟩ := heap_str $$ HH Ho
  ihave ⟨Hcs, Hz⟩ := (bytesQ_append _ _ _).1 $$ Hb
  iapply fwrite_spec (bs := cs) (dq := dq) (p := rwPerm) hx0 hsp he
    (by rw [h11, h12]; unfold maxStrLen at hcs; simp; omega) rfl $$ Hc Hl Hos HFe [Hcs]
  · rw [h10]; iexact Hcs
  iintro %os' %x' %pos' %⟨hc, hs⟩ Hl Hos HFe Hcs
  iapply K $$ %x' %hc Hl
  ihave HH := Hret $$ Ht Hn [Hcs Hz]
  · iapply (bytesQ_append _ _ _).2; iframe Hz; rw [← h10]; iexact Hcs
  iapply Hcl $$ %os' %fe %ue %ae %pos' %⟨hs, he.of_same hs⟩ Hos HFe Hbn Hd HH

end calls

/-! ## Format strings -/

/-- `"%-13s"` -/
def fA2 : List Byte := [37, 45, 49, 51, 115]
/-- `"%5d  %-13s"` (`4000fa60`) -/
def fA : List Byte := 37 :: 53 :: 100 :: 32 :: 32 :: fA2
/-- `"#%-5d ; "` (`4000fa70`) -/
def fK : List Byte := [35, 37, 45, 53, 100, 32, 59, 32]
/-- `"%s"`, `".%s"` -/
def fS : List Byte := [37, 115]
/-- `"%-6d ; %s"` (`4000fa80`) -/
def fG : List Byte := 37 :: 45 :: 54 :: 100 :: 32 :: 59 :: 32 :: fS
/-- `"%-6d ; .%s"` (`4000fa90`) -/
def fP : List Byte := 37 :: 45 :: 54 :: 100 :: 32 :: 59 :: 32 :: 46 :: fS
/-- `"%d"` (`40010758`) -/
def fD : List Byte := [37, 100]
def fH4 : List Byte := [41, 32, 61, 61, 10]
def fH3 : List Byte := 37 :: 100 :: fH4
def fH2 : List Byte := 37 :: 100 :: [32, 115, 116, 97, 99, 107, 61] ++ fH3
def fH1 : List Byte := 37 :: 100 :: [32, 108, 111, 99, 97, 108, 115, 61] ++ fH2
def fH0 : List Byte := 37 :: 115 :: [32, 40, 112, 97, 114, 97, 109, 115, 61] ++ fH1
/-- `"== bytecode for %s (params=%d locals=%d stack=%d) ==\n"` (`4000faa0`) -/
def fH : List Byte := [61, 61, 32, 98, 121, 116, 101, 99, 111, 100, 101, 32, 102, 111, 114, 32] ++ fH0

omit G HG in
theorem fA_img : (postText.drop 784).take (fA.length + 1) = fA ++ [0] := by decide +kernel
omit G HG in
theorem fK_img : (postText.drop 800).take (fK.length + 1) = fK ++ [0] := by decide +kernel
omit G HG in
theorem fG_img : (postText.drop 816).take (fG.length + 1) = fG ++ [0] := by decide +kernel
omit G HG in
theorem fP_img : (postText.drop 832).take (fP.length + 1) = fP ++ [0] := by decide +kernel
omit G HG in
theorem fH_img : (postText.drop 848).take (fH.length + 1) = fH ++ [0] := by decide +kernel
omit G HG in
theorem fD_img : (postText.drop 3824).take (fD.length + 1) = fD ++ [0] := by decide +kernel

/-- A `%s` argument: `NULL` (printed as `(null)`) or a C string. -/
def SArg (a : Addr) (ss : List StrR) (l : Nat) : Prop :=
  (a = 0 ∧ ss = [] ∧ l = 6) ∨
  (∃ s : StrR, a ≠ 0 ∧ ss = [s] ∧ s.a = a ∧ s.p.r = true ∧ 0 ∉ s.bs ∧ s.bs.length = l ∧ l < 2 ^ 47)

omit G HG in
theorem FmtS.dWd {t r : List Byte} {w : Nat} {v : BitVec 64} {args : List (BitVec 64)} {ss : List StrR}
    {m : Nat} (h : parseDir t = ⟨false, w, none, 0, 100, r⟩) (hw : w < 2 ^ 64) (hr : FmtS r args ss m) :
    FmtS (37 :: t) (v :: args) ss (max w 26 + m) := by
  refine (show ss = [] ++ ss from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, intMax,
      Nat.mod_eq_of_lt hw]
  simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

omit G HG in
theorem FmtS.dWs {t r : List Byte} {w : Nat} {a : BitVec 64} {args : List (BitVec 64)} {s1 ss : List StrR}
    {l m : Nat} (h : parseDir t = ⟨false, w, none, 0, 115, r⟩) (hw : w < 2 ^ 64) (ha : SArg a s1 l)
    (hr : FmtS r args ss m) : FmtS (37 :: t) (a :: args) (s1 ++ ss) (max w l + m) := by
  refine FmtS.dir _ _ _ _ _ _ ?_ ?_
  · rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨s, ha, rfl, hsa, hp, h0, hl, -⟩
    · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot,
        Nat.mod_eq_of_lt hw]
    · simp [DirS, h, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot,
        Nat.mod_eq_of_lt hw]
      exact ⟨ha, fun _ => ⟨hsa, hp, h0, by omega⟩⟩
  simpa [h, Dir.hasArg, Dir.isInt, Dir.nargs] using hr

omit G HG in
theorem fA_fmt (v a : BitVec 64) (args : List (BitVec 64)) (ss : List StrR) (l : Nat) (ha : SArg a ss l) :
    ∃ mr, FmtS fA (v :: a :: args) ss mr ∧ mr < 2 ^ 64 := by
  have hl : l < 2 ^ 47 := by rcases ha with ⟨-, -, rfl⟩ | ⟨_, -, -, -, -, -, -, h⟩ <;> omega
  refine ⟨_, FmtS.dWd (w := 5) (r := 32 :: 32 :: fA2) rfl (by decide) <| FmtS.lits [32, 32] (by decide) <|
    (List.append_nil ss) ▸ FmtS.dWs (w := 13) (r := []) rfl (by decide) ha (FmtS.nil _), ?_⟩
  simp only [List.length_cons, List.length_nil]; omega

omit G HG in
theorem fK_fmt (v : BitVec 64) (args : List (BitVec 64)) : ∃ mr, FmtS fK (v :: args) [] mr ∧ mr < 2 ^ 64 :=
  ⟨_, FmtS.lit _ _ _ _ _ (by decide) <| FmtS.dWd (w := 5) (r := [32, 59, 32]) rfl (by decide) <|
    FmtS.lits [32, 59, 32] (by decide) (FmtS.nil _), by decide⟩

omit G HG in
theorem fG_fmt (v a : BitVec 64) (args : List (BitVec 64)) (ss : List StrR) (l : Nat) (ha : SArg a ss l) :
    ∃ mr, FmtS fG (v :: a :: args) ss mr ∧ mr < 2 ^ 64 := by
  have hl : l < 2 ^ 47 := by rcases ha with ⟨-, -, rfl⟩ | ⟨_, -, -, -, -, -, -, h⟩ <;> omega
  refine ⟨_, FmtS.dWd (w := 6) (r := 32 :: 59 :: 32 :: fS) rfl (by decide) <| FmtS.lits [32, 59, 32] (by decide) <|
    (List.append_nil ss) ▸ FmtS.dWs (w := 0) (r := []) rfl (by decide) ha (FmtS.nil _), ?_⟩
  simp only [List.length_cons, List.length_nil]; omega

omit G HG in
theorem fP_fmt (v a : BitVec 64) (args : List (BitVec 64)) (ss : List StrR) (l : Nat) (ha : SArg a ss l) :
    ∃ mr, FmtS fP (v :: a :: args) ss mr ∧ mr < 2 ^ 64 := by
  have hl : l < 2 ^ 47 := by rcases ha with ⟨-, -, rfl⟩ | ⟨_, -, -, -, -, -, -, h⟩ <;> omega
  refine ⟨_, FmtS.dWd (w := 6) (r := 32 :: 59 :: 32 :: 46 :: fS) rfl (by decide) <|
    FmtS.lits [32, 59, 32, 46] (by decide) <|
    (List.append_nil ss) ▸ FmtS.dWs (w := 0) (r := []) rfl (by decide) ha (FmtS.nil _), ?_⟩
  simp only [List.length_cons, List.length_nil]; omega

omit G HG in
theorem fD_fmt (v : BitVec 64) (args : List (BitVec 64)) : ∃ mr, FmtS fD (v :: args) [] mr ∧ mr < 2 ^ 64 :=
  ⟨_, FmtS.dWd (w := 0) (r := []) rfl (by decide) (FmtS.nil _), by decide⟩

omit G HG in
theorem fH_fmt (a b c d : BitVec 64) (args : List (BitVec 64)) (ss : List StrR) (l : Nat) (ha : SArg a ss l) :
    ∃ mr, FmtS fH (a :: b :: c :: d :: args) ss mr ∧ mr < 2 ^ 64 := by
  have hl : l < 2 ^ 47 := by rcases ha with ⟨-, -, rfl⟩ | ⟨_, -, -, -, -, -, -, h⟩ <;> omega
  refine ⟨_, FmtS.lits _ (by decide) <|
    (List.append_nil ss) ▸ FmtS.dWs (w := 0) (r := [32, 40, 112, 97, 114, 97, 109, 115, 61] ++ fH1) rfl (by decide) ha <|
    FmtS.lits _ (by decide) <| FmtS.dWd (w := 0) (r := [32, 108, 111, 99, 97, 108, 115, 61] ++ fH2) rfl (by decide) <|
    FmtS.lits _ (by decide) <| FmtS.dWd (w := 0) (r := [32, 115, 116, 97, 99, 107, 61] ++ fH3) rfl (by decide) <|
    FmtS.lits _ (by decide) <| FmtS.dWd (w := 0) (r := fH4) rfl (by decide) <|
    (List.append_nil fH4) ▸ FmtS.lits _ (by decide) (FmtS.nil _), ?_⟩
  simp only [fH4, List.length_cons, List.length_nil]; omega

/-! ## Frames -/

omit G in
theorem FAgS.ofFAg {f g h : Nat → BitVec 64} (a : FAgS f g) (b : FAg g h) : FAgS f h :=
  fun r h1 h2 h3 => (b r h1).trans (a r h1 h2 h3)

theorem joinSt_le {nj : Nat} : joinSt nj ⊢ ⌜nj ≤ 1000⌝ ∗ joinSt nj := by
  unfold joinSt; iintro ⟨%h, H1, H2⟩; isplitr; · ipureintro; exact h
  iframe; ipureintro; exact h

/-- Split a stack of `4 + t + 4` words into the bottom `4`, a callee's `t` and the frame's `4`. -/
theorem frame_split {x2 : Addr} {t W : Nat} (hW : W = t + 8) (hsl : 8 * W ≤ x2.toNat) :
    slots (x2 - BitVec.ofNat 64 (8 * W)) W ⊣⊢
      slots (x2 - BitVec.ofNat 64 (8 * W)) 4 ∗ slots (x2 - 32 - BitVec.ofNat 64 (8 * t)) t ∗
        slots (x2 - 32) 4 := by
  subst hW
  constructor
  · iintro H
    ihave H := slots_mvk (k' := 4 + (t + 4)) rfl (by omega) $$ H
    ihave ⟨H1, H2⟩ := (slots_split (a := x2 - BitVec.ofNat 64 (8 * (t + 8)))
      (b := x2 - 32 - BitVec.ofNat 64 (8 * t)) 4 (t + 4) (by bv_omega)).1 $$ H
    ihave ⟨H2, H3⟩ := (slots_split (a := x2 - 32 - BitVec.ofNat 64 (8 * t)) (b := x2 - 32) t 4
      (by bv_omega)).1 $$ H2
    iframe
  · iintro ⟨H1, H2, H3⟩
    iapply slots_mvk (k := 4 + (t + 4)) rfl (by omega)
    iapply (slots_split (a := x2 - BitVec.ofNat 64 (8 * (t + 8)))
      (b := x2 - 32 - BitVec.ofNat 64 (8 * t)) 4 (t + 4) (by bv_omega)).2
    iframe H1
    iapply (slots_split (a := x2 - 32 - BitVec.ofNat 64 (8 * t)) (b := x2 - 32) t 4 (by bv_omega)).2
    iframe

/-- The top `j` words of a callee's stack. -/
theorem stk_top {a b : Addr} {t : Nat} (j : Nat) (hj : j ≤ t)
    (hb : b = a - BitVec.ofNat 64 (8 * j)) :
    slots (a - BitVec.ofNat 64 (8 * t)) t ⊣⊢ slots (a - BitVec.ofNat 64 (8 * t)) (t - j) ∗ slots b j :=
  slots_split_top j hj (by subst hb; bv_omega)

/-! ## `print_value` -/

omit G in
theorem tag_not_num {v : BitVec 64} (h : v >>> 48#6 = 65532#64) : ¬ IsNum v := by
  unfold IsNum; bv_decide
omit G in
theorem tag_not_special {v : BitVec 64} (h : v >>> 48#6 = 65532#64) : ¬ IsSpecial v := by
  unfold IsSpecial; rintro ⟨h1, -⟩; bv_decide
omit G in
theorem shl_shr_mask (v : BitVec 64) : v <<< 16#6 >>> 16#6 = v &&& ptrMask := by
  unfold ptrMask; bv_decide

/-- Put `print_value`'s stack back together after taking the top `j + 4` words. -/
theorem pv_close {x2 : Addr} {nj : Nat} {j : Nat} (hj : j ≤ tsW nj) (hsl : 8 * pvW nj ≤ x2.toNat) :
    slots (x2 - BitVec.ofNat 64 (8 * pvW nj)) 4 ∗
      slots (x2 - 32 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj - j) ∗
      slots (x2 - 32 - BitVec.ofNat 64 (8 * j)) (j + 4) ⊢
    slots (x2 - BitVec.ofNat 64 (8 * pvW nj)) (pvW nj) := by
  iintro ⟨HB, HT, H⟩
  ihave ⟨H1, H2⟩ := (slots_split (a := x2 - 32 - BitVec.ofNat 64 (8 * j)) (b := x2 - 32) j 4 (by unfold pvW at hsl; bv_omega)).1 $$ H
  iapply (frame_split (W := pvW nj) (t := tsW nj) rfl hsl).2
  iframe HB H2
  iapply (stk_top (a := x2 - 32) (b := x2 - 32 - BitVec.ofNat 64 (8 * j)) j hj rfl).2
  iframe

omit G in
theorem cs5 {x y : Nat → BitVec 64} {a b c d e : Nat} (h : Clobbers x y callerSaved) :
    Clobbers x y (a :: b :: c :: d :: e :: callerSaved) :=
  h.mono fun _ hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))

section pv
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}

set_option maxHeartbeats 16000000 in
spec_holds print_value_spec := by
  iintro #HC #HΦ #Hp #Hv Hl HW HG HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hnj, HJ⟩ := joinSt_le $$ HJ
  have := tsW_ge nj
  ihave ⟨HB, HT, HF⟩ := (frame_split (W := pvW nj) (t := tsW nj) rfl hsl).1 $$ Hl
  sl_steps Hc
  sl_step Hc
  sl_regs u hu
  have hu0 : u 0 = 0 := by subst hu; sl_simp; try exact hx0
  have hu3 : u 3 = gpAddr := by subst hu; sl_simp; try exact hgp
  have hu2 : u 2 = x 2 - 32 := by subst hu; sl_simp; try bv_omega
  have huA : Clobbers x u (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by subst hu; eclobu (fun _ _ => rfl)
  have hu10 : u 10 = x 11 := by subst hu; sl_simp
  iapply to_string_spec (pm := pm) nj hnj u f Φ hu0 hu3 (by rw [hu2]; bv_omega)
    (by rw [hu2]; unfold pvW at hsl; bv_omega) $$ HC HΦ [] [HT] HW HJ [HB Hs_0 Hs_2 Hs_4 Hs_1 HG K]
  · rw [hu10]; iexact Hv
  · iapply slots_mv (by rw [hu2]) $$ HT
  iintro %x1 %f1 %cs %⟨hc1, hf1⟩ #Ho HT HW HJ
  sl_ret hu
  have hx1A : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := huA.trans (cs5 hc1)
  have hx12 : x1 2 = x 2 - 32 := by rw [hc1 2 (by decide), hu2]
  have hx18 : x1 8 = x 11 := by rw [hc1 8 (by decide)]; subst hu; sl_simp
  have hx118 : x1 18 = x 10 := by rw [hc1 18 (by decide)]; subst hu; sl_simp
  sl_steps Hc
  sl_step Hc
  ihave HT := slots_mv (by rw [hu2]) $$ HT
  ihave ⟨%hp, %hcs⟩ := objAt_str_open $$ Ho
  sl_cases h
  rotate_left
  · ihave ⟨%dq, H0, H4, Hb, HWc⟩ := rtWorld_str $$ HW Ho
    sl_steps Hc
    ihave HW := HWc $$ H0 H4 Hb
    sl_step Hc
    sl_regs y hy
    have hyA : Clobbers x y callerSaved := by
      have h1 : Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by subst hy; eclobu hx1A
      exact clob_fix (clob_fix (clob_fix (clob_fix (clob_fix h1 (by subst hy; sl_simp))
        (by subst hy; sl_simp; rw [hx12]; bv_omega)) (by subst hy; sl_simp)) (by subst hy; sl_simp))
        (by subst hy; sl_simp)
    ihave ⟨HT, H12⟩ := (stk_top (t := tsW nj) (a := x 2 - 32) (b := x 2 - 128) 12 (by unfold tsW; omega)
      (by bv_omega)).1 $$ HT
    sl_slots H16 : slots (x 2 - 128) 16
    iapply fw_err (x := y) (s := x1 10) (cs := cs) (by subst hy; sl_simp; exact (hx1A 0 (by decide)).trans hx0)
      (by subst hy; sl_simp; rw [hx12]; bv_omega) (by subst hy; sl_simp) (by subst hy; sl_simp; rw [(hx1A 0 (by decide)).trans hx0]; rfl)
      (by subst hy; sl_simp; unfold maxStrLen at hcs; bv_omega) $$ HC [] Ho [H16] HW
    · rw [show y 13 = x 10 by subst hy; sl_simp; exact hx118]; iexact Hp
    · iapply slots_mv (by subst hy; sl_simp; rw [hx12]; bv_omega) $$ H16
    iintro %x' %hc H16 HW
    rw [show y 1 = x 1 by subst hy; sl_simp]
    iapply K $$ %x' %f1 %⟨hyA.trans hc, hf1, trivial⟩ [HB HT H16] HW HG HJ
    iapply pv_close (j := 12) (by unfold tsW; omega) hsl
    iframe HB HT
    iapply slots_mv (by subst hy; sl_simp; rw [hx12]; bv_omega) $$ H16
  · rw [hx18] at h
    unfold valOk; icases Hv with (%hn | %hs | ⟨%k, %hk, #Hk⟩)
    · exact absurd hn (tag_not_num h)
    · exact absurd hs (tag_not_special h)
    ihave ⟨%dq, Ht, HWc⟩ := rtWorld_ty $$ HW Hk
    sl_step Hc
    sl_step Hc
    have hpv : x1 8 <<< 16#6 >>> 16#6 = x 11 &&& ptrMask := by rw [hx18, shl_shr_mask]
    ihave Ht := ptsN_mv (b := x1 8 <<< 16#6 >>> 16#6) hpv.symm $$ Ht
    ihave %hka := objAt_pure $$ Hk
    sl_step Hc with Ht
    ihave HW := HWc $$ [Ht]
    · iapply ptsN_mv hpv $$ Ht
    sl_step Hc
    sl_cases h2
    · have hk0 : BitVec.signExtend 64 k.code = 0 := by rw [h2, (hx1A 0 (by decide)).trans hx0]
      sl_steps Hc
      sl_step Hc
      sl_regs y hy
      have hyA : Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by subst hy; eclobu hx1A
      have hy2 : y 2 = x 2 - 32 := by subst hy; sl_simp; exact hx12
      ihave ⟨HT, H18⟩ := (stk_top (t := tsW nj) (a := x 2 - 32) (b := x 2 - 32 - 144) 18 (by unfold tsW; omega)
        (by bv_omega)).1 $$ HT
      iapply fc_err (x := y) (by subst hy; sl_simp; exact (hx1A 0 (by decide)).trans hx0)
        (by rw [hy2]; bv_omega) $$ HC [] [H18] HW
      · rw [show y 11 = x 10 by subst hy; sl_simp; exact hx118]; iexact Hp
      · iapply slots_mv (by rw [hy2]) $$ H18
      iintro %x2 %hc2 H18 HW
      sl_ret hy
      have hx2A : Clobbers x x2 (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := hyA.trans (cs5 hc2)
      have hx22 : x2 2 = x 2 - 32 := by rw [hc2 2 (by decide), hy2]
      have hx29 : x2 9 = x1 10 := by rw [hc2 9 (by decide)]; subst hy; sl_simp
      have hx218 : x2 18 = x 10 := by rw [hc2 18 (by decide)]; subst hy; sl_simp; exact hx118
      have hx28 : x2 8 = x1 8 <<< 16#6 >>> 16#6 := by rw [hc2 8 (by decide)]; subst hy; sl_simp
      ihave HT := (stk_top (t := tsW nj) (a := x 2 - 32) (b := x 2 - 32 - 144) 18 (by unfold tsW; omega)
        (by bv_omega)).2 $$ [HT H18]
      · iframe HT; iapply slots_mv (by rw [hy2]) $$ H18
      ihave Ho2 := Ho
      rw [← hx29]
      ihave ⟨%dq', H0, H4, Hb, HWc⟩ := rtWorld_str $$ HW Ho
      sl_steps Hc
      ihave HW := HWc $$ H0 H4 Hb
      sl_step Hc
      sl_regs z hz
      have hzA : Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by subst hz; eclobu hx2A
      have hz2 : z 2 = x 2 - 32 := by subst hz; sl_simp; exact hx22
      ihave ⟨HT, H16⟩ := (stk_top (t := tsW nj) (a := x 2 - 32) (b := x 2 - 32 - 128) 16 (by unfold tsW; omega)
        (by bv_omega)).1 $$ HT
      iapply fw_err (x := z) (s := x2 9) (cs := cs) (by subst hz; sl_simp; exact (hx2A 0 (by decide)).trans hx0)
        (by rw [hz2]; bv_omega) (by subst hz; sl_simp) (by subst hz; sl_simp; rw [(hx2A 0 (by decide)).trans hx0]; rfl)
        (by subst hz; sl_simp; unfold maxStrLen at hcs; bv_omega) $$ HC [] Ho [H16] HW
      · rw [show z 13 = x 10 by subst hz; sl_simp; exact hx218]; iexact Hp
      · iapply slots_mv (by rw [hz2]) $$ H16
      iintro %x3 %hc3 H16 HW
      sl_ret hz
      have hx3A : Clobbers x x3 (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := hzA.trans (cs5 hc3)
      have hx38 : x3 8 = x1 8 <<< 16#6 >>> 16#6 := by rw [hc3 8 (by decide)]; subst hz; sl_simp; exact hx28
      have hx32 : x3 2 = x 2 - 32 := by rw [hc3 2 (by decide), hz2]
      have hx318 : x3 18 = x 10 := by rw [hc3 18 (by decide)]; subst hz; sl_simp; exact hx218
      ihave HT := (stk_top (t := tsW nj) (a := x 2 - 32) (b := x 2 - 32 - 128) 16 (by unfold tsW; omega)
        (by bv_omega)).2 $$ [HT H16]
      · iframe HT; iapply slots_mv (by rw [hz2]) $$ H16
      ihave ⟨%dq2, Ht, HWc⟩ := rtWorld_ty $$ HW Hk
      ihave Ht := ptsN_mv (b := x3 8) (by rw [hx38, hpv]) $$ Ht
      sl_step Hc with Ht
      ihave HW := HWc $$ [Ht]
      · iapply ptsN_mv (by rw [hx38, hpv]) $$ Ht
      sl_step Hc
      sl_cases h3
      · exact absurd (hk0.trans (by rw [(hx3A 0 (by decide)).trans hx0])) h3
      sl_steps Hc
      sl_step Hc
      sl_regs w hw
      have hwA : Clobbers x w callerSaved := by
        have h1 : Clobbers x w (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by subst hw; eclobu hx3A
        exact clob_fix (clob_fix (clob_fix (clob_fix (clob_fix h1 (by subst hw; sl_simp))
          (by subst hw; sl_simp; rw [hx32]; bv_omega)) (by subst hw; sl_simp)) (by subst hw; sl_simp))
          (by subst hw; sl_simp)
      ihave ⟨HT, H14⟩ := (stk_top (t := tsW nj) (a := x 2 - 32) (b := x 2 - 144) 14 (by unfold tsW; omega)
        (by bv_omega)).1 $$ HT
      sl_slots H18 : slots (x 2 - 144) 18
      iapply fc_err (x := w) (by subst hw; sl_simp; exact (hx3A 0 (by decide)).trans hx0)
        (by subst hw; sl_simp; rw [hx32]; bv_omega) $$ HC [] [H18] HW
      · rw [show w 11 = x 10 by subst hw; sl_simp; exact hx318]; iexact Hp
      · iapply slots_mv (by subst hw; sl_simp; rw [hx32]; bv_omega) $$ H18
      iintro %x4 %hc4 H18 HW
      rw [show w 1 = x 1 by subst hw; sl_simp]
      iapply K $$ %x4 %f1 %⟨hwA.trans hc4, hf1, trivial⟩ [HB HT H18] HW HG HJ
      iapply pv_close (j := 14) (by unfold tsW; omega) hsl
      iframe HB HT
      iapply slots_mvk (by subst hw; sl_simp; rw [hx32]; bv_omega) rfl $$ H18
    · ihave ⟨%dq', H0, H4, Hb, HWc⟩ := rtWorld_str $$ HW Ho
      sl_steps Hc
      ihave HW := HWc $$ H0 H4 Hb
      sl_step Hc
      sl_regs y hy
      have hyA : Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by subst hy; eclobu hx1A
      have hy2 : y 2 = x 2 - 32 := by subst hy; sl_simp; exact hx12
      ihave ⟨HT, H16⟩ := (stk_top (t := tsW nj) (a := x 2 - 32) (b := x 2 - 32 - 128) 16 (by unfold tsW; omega)
        (by bv_omega)).1 $$ HT
      iapply fw_err (x := y) (s := x1 10) (cs := cs) (by subst hy; sl_simp; exact (hx1A 0 (by decide)).trans hx0)
        (by rw [hy2]; bv_omega) (by subst hy; sl_simp) (by subst hy; sl_simp; rw [(hx1A 0 (by decide)).trans hx0]; rfl)
        (by subst hy; sl_simp; unfold maxStrLen at hcs; bv_omega) $$ HC [] Ho [H16] HW
      · rw [show y 13 = x 10 by subst hy; sl_simp; exact hx118]; iexact Hp
      · iapply slots_mv (by rw [hy2]) $$ H16
      iintro %x2 %hc2 H16 HW
      sl_ret hy
      have hx2A : Clobbers x x2 (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := hyA.trans (cs5 hc2)
      have hx28 : x2 8 = x1 8 <<< 16#6 >>> 16#6 := by rw [hc2 8 (by decide)]; subst hy; sl_simp
      have hx22 : x2 2 = x 2 - 32 := by rw [hc2 2 (by decide), hy2]
      ihave ⟨%dq2, Ht, HWc⟩ := rtWorld_ty $$ HW Hk
      ihave Ht := ptsN_mv (b := x2 8) (by rw [hx28, hpv]) $$ Ht
      sl_step Hc with Ht
      ihave HW := HWc $$ [Ht]
      · iapply ptsN_mv (by rw [hx28, hpv]) $$ Ht
      sl_step Hc
      sl_cases h3
      · exact absurd (h3.trans (by rw [(hx2A 0 (by decide)).trans hx0, (hx1A 0 (by decide)).trans hx0])) h2
      sl_steps Hc
      sl_step Hc
      sl_regs w hw
      have hwA : Clobbers x w callerSaved := by
        have h1 : Clobbers x w (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by subst hw; eclobu hx2A
        exact clob_fix (clob_fix (clob_fix (clob_fix (clob_fix h1 (by subst hw; sl_simp))
          (by subst hw; sl_simp; rw [hx22]; bv_omega)) (by subst hw; sl_simp)) (by subst hw; sl_simp))
          (by subst hw; sl_simp)
      iapply K $$ %w %f1 %⟨hwA, hf1, trivial⟩ [HB HT H16 Hs_0 Hs_1 Hs_2 Hs_4] HW HG HJ
      iapply pv_close (j := 16) (by unfold tsW; omega) hsl
      iframe HB HT
      ihave H16 := slots_mv (b := x 2 - 160) (by rw [hy2]; bv_omega) $$ H16
      sl_slots H20 : slots (x 2 - 160) 20
      iapply slots_mvk (by bv_omega) rfl $$ H20

end pv

/-! ## `disasm_insn` -/

omit G in
theorem FAg.toS {f g : Nat → BitVec 64} (h : FAg f g) : FAgS f g := fun r h1 _ _ => h r h1
omit G in
theorem FAgS.ofFAg' {f g h : Nat → BitVec 64} (a : FAg f g) (b : FAgS g h) : FAgS f h :=
  fun r h1 h2 h3 => (b r h1 h2 h3).trans (a r h1)

theorem fn_parts {p : Addr} {fi : FnInfo} : objAt p (.fn fi) ⊢ nameAt p ∗ fnRo p fi := by
  unfold objAt objRo objRest
  iintro ⟨-, -, -, Hn, Hr, -⟩; iframe

/-- The name field of the `k`-th inline cache of a live function. -/
theorem ic_name {p : Addr} {fi : FnInfo} {k : Nat} (hk : k < fi.ics.length) :
    ⊢ objAt p (.fn fi) -∗ rtWorld -∗ icLoans -∗
      ptsN (icAddr fi k + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 fi.ics[k]) ∗
      (ptsN (icAddr fi k + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 fi.ics[k]) -∗ rtWorld ∗ icLoans) := by
  iintro #Ho HW Ha
  unfold icLoans; icases Ha with ⟨%m, %hm, Ha⟩
  ihave ⟨Hi, Hcl⟩ := rtWorld_ics $$ Ho HW
  unfold fnIcs
  ihave ⟨Hs, Hacc⟩ := (BigSepL.bigSepL_lookup_acc (List.getElem?_eq_getElem hk)).1 $$ Hi
  unfold icSlot
  icases Hs with (Hc | Hl)
  · unfold icCell
    icases Hc with ⟨%sh, %nx, %sl, H0, H8, H16, H20, Hok⟩
    iframe H16
    iintro H16
    ihave Hi := Hacc $$ %fi.ics[k] [H0 H8 H16 H20 Hok]
    · ileft; iexists sh, nx, sl; iframe
    rw [List.set_getElem_self hk]
    ihave HW := Hcl $$ Hi
    iframe HW; iexists m; iframe Ha; ipureintro; exact hm
  · unfold icLent
    ihave %h := ghost_map_lookup $$ Ha Hl
    rw [hm] at h; cases h

/-- The name of global `i` (`NULL` if undefined). -/
theorem globals_name {i : Nat} (hi : i < 4096) :
    globalsInv ⊢ ∃ a, ptsN (gNames + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 a ∗ (⌜a = 0⌝ ∨ □ gName a) ∗
      (ptsN (gNames + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 a -∗ globalsInv) := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %hl, Hc, Hn, Hv, #Hns, #Hvs, HPo⟩
  have h' : i < (ns ++ rest.map fun _ => 0).length := by simp; omega
  ihave ⟨Hp, Hcl⟩ := args_elem (dq := .own 1) (p := rwPerm) _ i gNames h' $$ Hn
  iexists _; iframe Hp
  isplitl []
  · by_cases hl' : i < ns.length
    · iright; rw [List.getElem_append_left hl']
      ihave #Hg := BigSepL.bigSepL_lookup (Φ := fun _ a => gName a) (List.getElem?_eq_getElem hl') $$ Hns
      imodintro; iexact Hg
    · ileft; ipureintro; rw [List.getElem_append_right (by omega)]; simp
  iintro Hp
  ihave Hn := Hcl $$ Hp
  iexists ns, rest, vals
  isplitl []; · ipureintro; exact hl
  iframe Hc Hn Hv HPo
  isplit <;> imodintro <;> iassumption

/-- A `%s` argument that is `NULL` or a constant C string. -/
theorem wp_sarg {r : ARegs} {Φ : Byte → IP} {a : Addr} :
    ⊢ (⌜a = 0⌝ ∨ □ gName a) -∗ (∀ ss l, ⌜SArg a ss l⌝ -∗ strsAt ss -∗ WP (AExpr.run r) {{ Φ }}) -∗
      WP (AExpr.run r) {{ Φ }} := by
  iintro Ha K
  by_cases h0 : a = 0
  · iapply K $$ %([] : List StrR) %6 %(Or.inl ⟨h0, rfl, rfl⟩)
    simp only [strsAt]; iempintro
  · icases Ha with (%h | #Hg)
    · exact absurd h h0
    unfold gName; icases Hg with ⟨%pn, %s, %hpn, Hs⟩
    unfold cstrQ; icases Hs with ⟨%hz, Hb⟩
    iapply wp_cstr_len $$ Hb
    iintro %hl Hb
    iapply K $$ %([⟨a, .discard, pn, s⟩] : List StrR) %s.length %(Or.inr ⟨_, h0, rfl, rfl, hpn, hz, rfl, hl⟩)
    simp only [strsAt]; iframe Hb

omit G HG in
theorem opPtrs_nz : ∀ i < 45, opPtrs.getD i 0 ≠ 0 := by decide

theorem opName_sarg {pm : Perm} (op : Nat) (hop : op < 45) (hpm : pm.r = true) :
    rtCtx pm ⊢ ⌜SArg (opPtrs.getD op 0) [⟨opPtrs.getD op 0, .discard, pm, opName op⟩] (opName op).length⌝ ∗
      strsAt [⟨opPtrs.getD op 0, .discard, pm, opName op⟩] := by
  iintro #HC
  ihave ⟨-, Hs⟩ := rtCtx_opName op hop $$ HC
  unfold cstrQ; icases Hs with ⟨%hz, Hb⟩
  isplitl []
  · ipureintro
    exact Or.inr ⟨_, opPtrs_nz op hop, rfl, rfl, hpm, hz, rfl, by have := (opNames_ok op hop).2.2.2; omega⟩
  simp only [strsAt]; iframe Hb

/-- `disasm_insn`'s stack: the rest, `fprintf`'s `166` words and its `6`-word frame. -/
theorem di_split {x2 : Addr} {nj : Nat} :
    slots (x2 - BitVec.ofNat 64 (8 * diW nj)) (diW nj) ⊣⊢
      slots (x2 - BitVec.ofNat 64 (8 * diW nj)) (tsW nj - 156) ∗ slots (x2 - 1376) 166 ∗ slots (x2 - 48) 6 := by
  have := tsW_ge nj
  unfold diW
  have e1 := slots_split_top (a := x2 - BitVec.ofNat 64 (8 * (tsW nj + 16))) (b := x2 - 48) (k := tsW nj + 16) 6
    (by omega) (by rw [show tsW nj + 16 - 6 = tsW nj + 10 by omega]; bv_omega)
  have e2 := slots_split_top (a := x2 - BitVec.ofNat 64 (8 * (tsW nj + 16))) (b := x2 - 1376) (k := tsW nj + 10) 166
    (by omega) (by rw [show tsW nj + 10 - 166 = tsW nj - 156 by omega]; bv_omega)
  rw [show tsW nj + 16 - 6 = tsW nj + 10 by omega] at e1
  rw [show tsW nj + 10 - 166 = tsW nj - 156 by omega] at e2
  exact e1.trans ((sep_congr e2 .rfl).trans sep_assoc)

/-- `print_value`'s stack below `disasm_insn`'s frame. -/
theorem di_pv {x2 : Addr} {nj : Nat} :
    slots (x2 - BitVec.ofNat 64 (8 * diW nj)) (tsW nj - 156) ∗ slots (x2 - 1376) 166 ⊣⊢
      slots (x2 - BitVec.ofNat 64 (8 * diW nj)) 2 ∗ slots (x2 - 48 - BitVec.ofNat 64 (8 * pvW nj)) (pvW nj) := by
  have := tsW_ge nj
  unfold diW
  have e2 := slots_split_top (a := x2 - BitVec.ofNat 64 (8 * (tsW nj + 16))) (b := x2 - 1376) (k := tsW nj + 10) 166
    (by omega) (by rw [show tsW nj + 10 - 166 = tsW nj - 156 by omega]; bv_omega)
  have e3 := slots_split_top (a := x2 - BitVec.ofNat 64 (8 * (tsW nj + 16))) (b := x2 - 48 - BitVec.ofNat 64 (8 * pvW nj))
    (k := tsW nj + 10) (pvW nj) (by unfold pvW; omega) (by unfold pvW; rw [show tsW nj + 10 - (tsW nj + 8) = 2 by omega]; bv_omega)
  rw [show tsW nj + 10 - 166 = tsW nj - 156 by omega] at e2
  rw [show tsW nj + 10 - pvW nj = 2 by unfold pvW; omega] at e3
  exact e2.symm.trans e3


theorem bytesQ_addr {a b : Addr} {dq : DFrac} {p : Perm} {s : List Byte} (h : a = b) :
    bytesQ a dq p s ⊢ bytesQ b dq p s := h ▸ .rfl

omit G in
theorem csm {x y : Nat → BitVec 64} {rs : List Nat} (h : Clobbers x y callerSaved) :
    Clobbers x y (rs ++ callerSaved) :=
  h.mono fun _ hj => List.mem_append_right _ hj

omit G HG in
theorem di_byte_of {b : Byte} {k : Nat} (h : BitVec.setWidth 64 b = BitVec.ofNat 64 k) (hk : k < 256) :
    b.toNat = k := by
  have := congrArg BitVec.toNat h
  simp at this; have e : k % 18446744073709551616 = k := Nat.mod_eq_of_lt (by omega)
  omega

omit G in
theorem clob_close {x w : Nat → BitVec 64} (h : Clobbers x w ([1, 2, 8, 9, 18, 19] ++ callerSaved))
    (h1 : w 1 = x 1) (h2 : w 2 = x 2) (h8 : w 8 = x 8) (h9 : w 9 = x 9) (h18 : w 18 = x 18)
    (h19 : w 19 = x 19) : Clobbers x w callerSaved :=
  clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix h h1) h2) h8) h9) h18) h19

omit G HG in
theorem ret_val {k pc : Nat} {s : BitVec 64} (hk : k ≤ 2) (hpc : pc ≤ 65535) (hs : s = BitVec.ofNat 64 k) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (s + 1#64))) + BitVec.extractLsb' 0 32 (BitVec.ofNat 64 pc)) =
      BitVec.ofNat 64 (pc + (1 + k)) := by
  subst hs
  have hP : BitVec.ofNat 64 pc < 65536#64 := by rw [BitVec.lt_def]; simp; omega
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 pc = P at hP ⊢
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp only [Nat.reduceAdd] <;> bv_decide

omit G HG in
theorem di_shl3_byte (b : Byte) : BitVec.setWidth 64 b <<< 3#6 = BitVec.ofNat 64 (8 * b.toNat) := by
  apply BitVec.eq_of_toNat_eq; have := b.isLt
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- `disasm_insn`'s epilogue at `0x4000342c`, with `s0 = k` argument bytes. -/
theorem di_tail {x w f' : Nat → BitVec 64} {k pc : Nat} {Φ : Byte → IP} {v : BitVec 64} (hk : k ≤ 2)
    (hpc : pc ≤ 65535) (hA : Clobbers x w ([1, 2, 8, 9, 18, 19] ++ callerSaved)) (h2 : w 2 = x 2 - 48)
    (h8 : w 8 = BitVec.ofNat 64 k) (h9 : w 9 = BitVec.ofNat 64 pc)
    (hsp : (x 2).toNat % 16 = 0) (hsl : 48 ≤ (x 2).toNat) :
    ⊢ textCode -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) -∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 v -∗
      (∀ w', ⌜Clobbers x w' callerSaved ∧ w' 10 = BitVec.ofNat 64 (pc + (1 + k))⌝ -∗ slots (x 2 - 48) 6 -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, w', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨1073755180#64, w, f'⟩) {{ Φ }} := by
  iintro #Hc H1 H2 H3 H4 H5 H6 K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w' hw
  sl_step Hc
  have hwA : Clobbers x w' callerSaved := clob_close (by subst hw; eclobu hA)
    (by subst hw; sl_simp) (by subst hw; sl_simp; rw [h2]; bv_omega) (by subst hw; sl_simp)
    (by subst hw; sl_simp) (by subst hw; sl_simp) (by subst hw; sl_simp)
  have hw10 : w' 10 = BitVec.ofNat 64 (pc + (1 + k)) := by
    subst hw; sl_simp; rw [h9]; exact ret_val hk hpc h8
  rw [show w' 1 = x 1 by subst hw; sl_simp]
  iapply K $$ %w' %⟨hwA, hw10⟩
  sl_slots H7 : slots (x 2 - 48) 6
  iexact H7

omit G HG in
theorem sext_arg (op : Nat) : BitVec.signExtend 64 (opArgTbl op) = BitVec.ofNat 64 (opArgBytes op) := by
  unfold opArgTbl opArgBytes; split <;> (try split) <;> decide

/-- `disasm_insn`'s default case at `0x40003450`: `"%d"` of the operand if it has two bytes. -/
theorem di_dflt {x w f : Nat → BitVec 64} {pc : Nat} {Φ : Byte → IP} {pm : Perm} {p : Addr} {fi : FnInfo}
    (hpm : pm.r = true) (hop : fi.fc.byte pc < 45) (hsz : pc + opSize (fi.fc.byte pc) ≤ fi.fc.len)
    (hlen : fi.fc.len ≤ 65535)
    (hA : Clobbers x w (20 :: ([1, 2, 8, 9, 18, 19] ++ callerSaved))) (h2 : w 2 = x 2 - 48)
    (h9 : w 9 = BitVec.ofNat 64 pc) (h19 : w 19 = x 10) (h20 : w 20 = BitVec.ofNat 64 (fi.fc.byte pc))
    (h15 : w 15 = fi.codeP + BitVec.ofNat 64 (pc + 1))
    (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsl : 1376 ≤ (x 2).toNat) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 10) -∗ □ objAt p (.fn fi) -∗
      slots (x 2 - 1376) 166 -∗ rtWorld -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) -∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗
      (∀ w' f', ⌜Clobbers x w' callerSaved ∧ FAg f f' ∧ w' 10 = BitVec.ofNat 64 (pc + opSize (fi.fc.byte pc))⌝ -∗
        slots (x 2 - 48) 6 -∗ slots (x 2 - 1376) 166 -∗ rtWorld -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, w', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨1073755216#64, w, f⟩) {{ Φ }} := by
  iintro #HC #Hp #Ho HF HW H1 H2 H3 H4 H5 H6 K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨-, -, -, #HI⟩ := rtCtx_open $$ HC
  ihave HT := roImg_bytes (pm := pm) 6864 _ opArgTbl_img (by decide) $$ HI
  ihave ⟨Ht, -⟩ := tbl_rd _ 45 _ hop (&_etext#64 + BitVec.ofNat 64 6864)
    (&_etext#64 + BitVec.ofNat 64 6864 + BitVec.ofNat 64 (4 * fi.fc.byte pc)) rfl $$ HT
  have hw0 : w 0 = 0 := (hA 0 (by decide)).trans hx0
  have hk2 : opArgBytes (fi.fc.byte pc) ≤ 2 := by have := @opSize_lt (fi.fc.byte pc); unfold opSize at this; omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Ht
  case haa => rw [h20, shl2_ofNat]; bv_omega
  sl_step Hc
  sl_step Hc
  sl_cases heq
  · rw [sext_arg] at heq
    have hk : opArgBytes (fi.fc.byte pc) = 2 := by
      have := congrArg BitVec.toNat heq; simp at this; omega
    have hsz' : pc + 3 ≤ fi.fc.len := by unfold opSize at hsz; omega
    ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
    ihave #Hb2 := code_cell (i := pc + 1 + 1) (by omega) $$ Ho
    ihave HfD := roImg_str (pm := pm) 3824 fD fD_img (by decide) $$ HI
    sl_step Hc with Hb2
    sl_step Hc with Hb1
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    iapply fp_err (x := y) (fs := fD) (ss := []) (dqf := .discard) (pf := pm) (by subst hy; sl_simp; try exact hw0)
      (by subst hy; sl_simp; rw [h2]; bv_omega) (by subst hy; sl_simp; rw [h2]; bv_omega) hpm (by decide) (by decide)
      (fD_fmt _ _) $$ HC [] [HF] HW [HfD] []
    · rw [show y 10 = x 10 by subst hy; sl_simp; exact h19]; iexact Hp
    · iapply slots_mv (by subst hy; sl_simp; rw [h2]; bv_omega) $$ HF
    · iapply bytesQ_addr (by subst hy; sl_simp; try rfl) $$ HfD
    · simp only [strsAt]; iempintro
    iintro %x2 %f2 %⟨hc2, hf2⟩ HF HW
    ihave HF := slots_mv (b := x 2 - 1376) (by subst hy; sl_simp; rw [h2]; bv_omega) $$ HF
    sl_ret hy
    have hx2A : Clobbers x x2 ((20 :: [1, 2, 8, 9, 18, 19]) ++ callerSaved) :=
      (show Clobbers x y ((20 :: [1, 2, 8, 9, 18, 19]) ++ callerSaved) by subst hy; eclobu hA).trans (csm hc2)
    have hx22 : x2 2 = x 2 - 48 := by rw [hc2 2 (by decide)]; subst hy; sl_simp; exact h2
    have hx28 : x2 8 = BitVec.ofNat 64 2 := by rw [hc2 8 (by decide)]; subst hy; sl_simp; rw [sext_arg, hk]
    have hx29 : x2 9 = BitVec.ofNat 64 pc := by rw [hc2 9 (by decide)]; subst hy; sl_simp; exact h9
    sl_step Hc with H6
    sl_step Hc
    sl_regs w2 hw2
    iapply di_tail (w := w2) (k := 2) (pc := pc) (by omega) (by omega)
      (clob_fix (j := 20) (rs := [1, 2, 8, 9, 18, 19] ++ callerSaved) (by subst hw2; eclobu hx2A) (by subst hw2; sl_simp))
      (by subst hw2; sl_simp; exact hx22) (by subst hw2; sl_simp; exact hx28) (by subst hw2; sl_simp; exact hx29)
      hsp (by omega) $$ Hc H1 H2 H3 H4 H5 H6
    iintro %w' %⟨hwA, hw10⟩ H6
    iapply K $$ %w' %f2 %⟨hwA, hf2, by rw [hw10]; unfold opSize; rw [hk]⟩ H6 HF HW
  · sl_step Hc with H6
    sl_step Hc
    sl_regs w2 hw2
    iapply di_tail (w := w2) (k := opArgBytes (fi.fc.byte pc)) (pc := pc) hk2 (by omega)
      (clob_fix (j := 20) (rs := [1, 2, 8, 9, 18, 19] ++ callerSaved) (by subst hw2; eclobu hA) (by subst hw2; sl_simp))
      (by subst hw2; sl_simp; exact h2) (by subst hw2; sl_simp; rw [sext_arg]) (by subst hw2; sl_simp; exact h9)
      hsp (by omega) $$ Hc H1 H2 H3 H4 H5 H6
    iintro %w' %⟨hwA, hw10⟩ H6
    iapply K $$ %w' %f %⟨hwA, fun _ _ => rfl, by rw [hw10]; rfl⟩ H6 HF HW

/-- `disasm_insn`'s `GET_GLOBAL`/`SET_GLOBAL`/`GET_PROP`/`SET_PROP` printing at `0x4000340c`. -/
theorem di_str {x w f : Nat → BitVec 64} {pc : Nat} {Φ : Byte → IP} {pm : Perm} {op : Nat}
    {fs : List Byte} {ss : List StrR} {l : Nat}
    (hpm : pm.r = true) (hop : op < 45) (hpc : pc ≤ 65535)
    (hA : Clobbers x w (20 :: ([1, 2, 8, 9, 18, 19] ++ callerSaved))) (h2 : w 2 = x 2 - 48)
    (h9 : w 9 = BitVec.ofNat 64 pc) (h19 : w 19 = x 10) (h20 : w 20 = BitVec.ofNat 64 op)
    (h0 : 0 ∉ fs) (hfl : fs.length < 2 ^ 64) (h13 : SArg (w 13) ss l)
    (hfs : ∀ v a args, SArg a ss l → ∃ mr, FmtS fs (v :: a :: args) ss mr ∧ mr < 2 ^ 64)
    (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsl : 1376 ≤ (x 2).toNat) :
    ⊢ □ rtCtx pm -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 10) -∗
      slots (x 2 - 1376) 166 -∗ rtWorld -∗ bytesQ (w 11) .discard pm (fs ++ [0]) -∗ strsAt ss -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) -∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗
      (∀ w' f', ⌜Clobbers x w' callerSaved ∧ FAg f f' ∧ w' 10 = BitVec.ofNat 64 (pc + opSize op)⌝ -∗
        slots (x 2 - 48) 6 -∗ slots (x 2 - 1376) 166 -∗ rtWorld -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, w', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨1073755148#64, w, f⟩) {{ Φ }} := by
  iintro #HC #Hp HF HW Hf Hs H1 H2 H3 H4 H5 H6 K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨-, -, -, #HI⟩ := rtCtx_open $$ HC
  ihave HT := roImg_bytes (pm := pm) 6864 _ opArgTbl_img (by decide) $$ HI
  ihave ⟨Ht, -⟩ := tbl_rd _ 45 _ hop (&_etext#64 + BitVec.ofNat 64 6864)
    (&_etext#64 + BitVec.ofNat 64 6864 + BitVec.ofNat 64 (4 * op)) rfl $$ HT
  have hw0 : w 0 = 0 := (hA 0 (by decide)).trans hx0
  have hk2 : opArgBytes op ≤ 2 := by have := @opSize_lt op; unfold opSize at this; omega
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  iapply fp_err (x := y) (fs := fs) (ss := ss) (dqf := .discard) (pf := pm) (by subst hy; sl_simp; try exact hw0)
    (by subst hy; sl_simp; rw [h2]; bv_omega) (by subst hy; sl_simp; rw [h2]; bv_omega) hpm h0 hfl
    (hfs _ _ _ (show SArg (y 13) ss l by rw [show y 13 = w 13 by subst hy; sl_simp]; exact h13)) $$ HC [] [HF] HW [Hf] Hs
  · rw [show y 10 = x 10 by subst hy; sl_simp; exact h19]; iexact Hp
  · iapply slots_mv (by subst hy; sl_simp; rw [h2]; bv_omega) $$ HF
  · iapply bytesQ_addr (by subst hy; sl_simp; try rfl) $$ Hf
  iintro %x2 %f2 %⟨hc2, hf2⟩ HF HW
  ihave HF := slots_mv (b := x 2 - 1376) (by subst hy; sl_simp; rw [h2]; bv_omega) $$ HF
  sl_ret hy
  have hx2A : Clobbers x x2 ((20 :: [1, 2, 8, 9, 18, 19]) ++ callerSaved) :=
    (show Clobbers x y ((20 :: [1, 2, 8, 9, 18, 19]) ++ callerSaved) by subst hy; eclobu hA).trans (csm hc2)
  have hx22 : x2 2 = x 2 - 48 := by rw [hc2 2 (by decide)]; subst hy; sl_simp; exact h2
  have hx29 : x2 9 = BitVec.ofNat 64 pc := by rw [hc2 9 (by decide)]; subst hy; sl_simp; exact h9
  have hx220 : x2 20 = BitVec.ofNat 64 op := by rw [hc2 20 (by decide)]; subst hy; sl_simp; exact h20
  have hx20 : x2 0 = 0 := (hx2A 0 (by decide)).trans hx0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Ht
  case haa => rw [hx220, shl2_ofNat]; bv_omega
  sl_step Hc with H6
  sl_regs w2 hw2
  iapply di_tail (w := w2) (k := opArgBytes op) (pc := pc) hk2 hpc
    (clob_fix (j := 20) (rs := [1, 2, 8, 9, 18, 19] ++ callerSaved) (by subst hw2; eclobu hx2A) (by subst hw2; sl_simp))
    (by subst hw2; sl_simp; exact hx22) (by subst hw2; sl_simp; rw [sext_arg]) (by subst hw2; sl_simp; exact hx29)
    hsp (by omega) $$ Hc H1 H2 H3 H4 H5 H6
  iintro %w' %⟨hwA, hw10⟩ H6
  iapply K $$ %w' %f2 %⟨hwA, hf2, by rw [hw10]; rfl⟩ H6 HF HW

omit G in
theorem FAgS.trans {f g h : Nat → BitVec 64} (a : FAgS f g) (b : FAgS g h) : FAgS f h :=
  fun r h1 h2 h3 => (b r h1 h2 h3).trans (a r h1 h2 h3)

omit G HG in
theorem u16_ofNat (m : FnCode) (j : Nat) :
    BitVec.setWidth 64 (m.code.getD (j + 1) 0) <<< 8#6 ||| BitVec.setWidth 64 (m.code.getD j 0) =
      BitVec.ofNat 64 (m.u16 j) := by
  have e : ∀ a b : BitVec 8, BitVec.setWidth 64 b <<< 8#6 ||| BitVec.setWidth 64 a =
      BitVec.setWidth 64 a + BitVec.setWidth 64 b * 256#64 := by intro a b; bv_decide
  rw [e]
  unfold FnCode.u16 FnCode.byte
  apply BitVec.eq_of_toNat_eq
  have := (m.code.getD j 0).isLt; have := (m.code.getD (j + 1) 0).isLt
  simp; omega

omit G HG in
theorem di_u16_lt (m : FnCode) (j : Nat) : m.u16 j < 65536 := by
  unfold FnCode.u16 FnCode.byte
  have := (m.code.getD j 0).isLt; have := (m.code.getD (j + 1) 0).isLt; omega

omit G HG in
theorem mul24 {k : Nat} :
    (BitVec.ofNat 64 k <<< 1#6 + BitVec.ofNat 64 k) <<< 3#6 = BitVec.ofNat 64 (24 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G HG in
theorem shl3_nat {k : Nat} : BitVec.ofNat 64 k <<< 3#6 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G HG in
theorem shl3_32 {k : Nat} (hk : k < 65536) :
    BitVec.setWidth 64 (BitVec.ofNat 32 k) <<< 3#6 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G HG in
theorem sext_byte (b : Byte) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.setWidth 64 b)) = BitVec.ofNat 64 b.toNat := by
  rw [show BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.setWidth 64 b)) = BitVec.setWidth 64 b by
    bv_decide]
  apply BitVec.eq_of_toNat_eq; simp

omit G HG in
theorem br43 : ∀ b < 45, ¬1#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.ofNat 64 b + 18446744073709551573#64)) &&& 255#64 → 36#64 < BitVec.ofNat 64 b →
    b = 43 ∨ b = 44 := by decide

omit G HG in
theorem br6 : ∀ b < 45, ¬1#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.ofNat 64 b + 18446744073709551610#64)) &&& 255#64 → ¬36#64 < BitVec.ofNat 64 b →
    b = 6 ∨ b = 7 := by decide

section di
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
variable [Holds SafeJIT.Sep.print_value_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds disasm_insn_spec := by
  iintro #HC #HΦ #Hp #Ho Hl HW HG HJ K
  subst hp
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨-, -, -, #HI⟩ := rtCtx_open $$ HC
  ihave %⟨hwf, -, hnc, -, hcal, -, -, -⟩ := objAt_fn $$ Ho
  ihave ⟨%⟨hics, hical, hicr⟩, #H120, #Hpn⟩ := objAt_ics $$ Ho
  ihave ⟨%hpal, -⟩ := objAt_al $$ Ho
  obtain ⟨d, hdk⟩ : ∃ d : Nat, fi.fc.depthAt pc = d := ⟨(fi.fc.depthAt pc).toNat, by omega⟩
  have hpcl := depth_pc hdk
  have hw := wf_at hwf hdk
  have hlen : fi.fc.len ≤ 65535 := hwf.2.1
  obtain ⟨hop, hsz, -, -, -, -, hcst, -, hglb, -⟩ := hw
  ihave ⟨#Hn, #Hr⟩ := fn_parts $$ Ho
  unfold fnRo
  icases Hr with ⟨-, -, -, -, #H32, -, #H48, -, -, -, -, -, -, -, -, -⟩
  ihave #Hb0 := code_cell (i := pc) hpcl $$ Ho
  ihave ⟨#Hon, -⟩ := rtCtx_opName (fi.fc.byte pc) hop $$ HC
  ihave ⟨%hnj, HJ⟩ := joinSt_le $$ HJ
  have := tsW_ge nj
  have hsl' : 1376 ≤ (x 2).toNat := by unfold diW at hsl; omega
  ihave HfA := roImg_str (pm := pm) 784 fA fA_img (by decide) $$ HI
  ihave ⟨%hsa, Hss⟩ := opName_sarg (fi.fc.byte pc) hop hpm $$ HC
  ihave ⟨HL, HF, HS⟩ := (di_split (x2 := x 2) (nj := nj)).1 $$ Hl
  sl_step Hc with H32
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hb0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hon
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rotate_left
  · rw [di_shl3_byte]; rfl
  sl_regs y hy
  iapply fp_err (x := y) (fs := fA) (dqf := .discard) (pf := pm) (by subst hy; sl_simp; try exact hx0)
    (by subst hy; sl_simp; bv_omega) (by subst hy; sl_simp; bv_omega) hpm (by decide) (by decide)
    (fA_fmt _ _ _ _ _ (show SArg (y 13) _ _ by rw [show y 13 = opPtrs.getD (fi.fc.byte pc) 0 by subst hy; sl_simp]; exact hsa))
    $$ HC [] [HF] HW [HfA] Hss
  · rw [show y 10 = x 10 by subst hy; sl_simp]; iexact Hp
  · iapply slots_mv (by subst hy; sl_simp; bv_omega) $$ HF
  · iapply bytesQ_addr (by subst hy; sl_simp; try rfl) $$ HfA
  iintro %x1 %f1 %⟨hc1, hf1⟩ HF HW
  ihave HF := slots_mv (b := x 2 - 1376) (by subst hy; sl_simp; bv_omega) $$ HF
  sl_ret hy
  have hyA : Clobbers x y ([1, 2, 8, 9, 18, 19] ++ callerSaved) := by subst hy; eclobu (fun _ _ => rfl)
  have hx1A : Clobbers x x1 ([1, 2, 8, 9, 18, 19] ++ callerSaved) := hyA.trans (csm hc1)
  have hx10 : x1 0 = 0 := (hx1A 0 (by decide)).trans hx0
  have hx12 : x1 2 = x 2 - 48 := by rw [hc1 2 (by decide)]; subst hy; sl_simp; bv_omega
  have hx13 : x1 3 = gpAddr := (hx1A 3 (by decide)).trans hgp
  have hx18 : x1 8 = BitVec.setWidth 64 (fi.fc.code.getD pc 0) := by rw [hc1 8 (by decide)]; subst hy; sl_simp
  have hx19 : x1 9 = BitVec.ofNat 64 pc := by rw [hc1 9 (by decide)]; subst hy; sl_simp; exact hpc
  have hx118 : x1 18 = x 11 := by rw [hc1 18 (by decide)]; subst hy; sl_simp
  have hx119 : x1 19 = x 10 := by rw [hc1 19 (by decide)]; subst hy; sl_simp
  have hx11 : x1 1 = 1073754964#64 := by rw [hc1 1 (by decide)]; subst hy; sl_simp
  have hx18b : (x1 8).toNat = fi.fc.byte pc := by
    rw [hx18]; unfold FnCode.byte; have := (fi.fc.code.getD pc 0).isLt; simp; omega
  sl_step Hc with H32
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h36
  · have hop' : fi.fc.byte pc = 36 := by
      unfold FnCode.byte; rw [hx18] at h36; exact di_byte_of h36 (by decide)
    have hpc2 : pc + 2 ≤ fi.fc.len := by
      have := hsz; rw [hop'] at this; simpa [opSize, opArgBytes] using this
    ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
    ihave HfD := roImg_str (pm := pm) 3824 fD fD_img (by decide) $$ HI
    sl_step Hc with Hb1
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y2 hy2
    iapply fp_err (x := y2) (fs := fD) (ss := []) (dqf := .discard) (pf := pm) (by subst hy2; sl_simp; try exact hx10)
      (by subst hy2; sl_simp; rw [hx12]; bv_omega) (by subst hy2; sl_simp; rw [hx12]; bv_omega) hpm (by decide) (by decide)
      (fD_fmt _ _) $$ HC [] [HF] HW [HfD] []
    · rw [show y2 10 = x 10 by subst hy2; sl_simp; exact hx119]; iexact Hp
    · iapply slots_mv (by subst hy2; sl_simp; rw [hx12]; bv_omega) $$ HF
    · iapply bytesQ_addr (by subst hy2; sl_simp; try rfl) $$ HfD
    · simp only [strsAt]; iempintro
    iintro %x2 %f2 %⟨hc2, hf2⟩ HF HW
    ihave HF := slots_mv (b := x 2 - 1376) (by subst hy2; sl_simp; rw [hx12]; bv_omega) $$ HF
    sl_ret hy2
    have hx2A : Clobbers x x2 ([1, 2, 8, 9, 18, 19] ++ callerSaved) := by
      have : Clobbers x y2 ([1, 2, 8, 9, 18, 19] ++ callerSaved) := by subst hy2; eclobu hx1A
      exact this.trans (csm hc2)
    have hx22 : x2 2 = x 2 - 48 := by rw [hc2 2 (by decide)]; subst hy2; sl_simp; exact hx12
    have hx29 : x2 9 = BitVec.ofNat 64 pc := by rw [hc2 9 (by decide)]; subst hy2; sl_simp; exact hx19
    sl_steps Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    sl_step Hc
    have hwA : Clobbers x w callerSaved := clob_close (by subst hw; eclobu hx2A)
      (by subst hw; sl_simp) (by subst hw; sl_simp; rw [hx22]; bv_omega) (by subst hw; sl_simp)
      (by subst hw; sl_simp) (by subst hw; sl_simp) (by subst hw; sl_simp)
    have hw10 : w 10 = BitVec.ofNat 64 (pc + opSize (fi.fc.byte pc)) := by
      subst hw; sl_simp; rw [hx29, hop']
      exact ret_val (k := 1) (by omega) (by omega) (by rw [(hx2A 0 (by decide)).trans hx0]; rfl)
    rw [show w 1 = x 1 by subst hw; sl_simp]
    iapply K $$ %w %f2 %⟨hwA, (FAg.toS hf1).ofFAg hf2, hw10⟩ [HL HF Hs_0 Hs_2 Hs_3 Hs_4 Hs_5 HS] HW HG HJ
    sl_slots H6 : slots (x 2 - 48) 6
    iapply (di_split (x2 := x 2) (nj := nj)).2; iframe
  · have hn36 : fi.fc.byte pc ≠ 36 := by
      intro h; apply h36; apply BitVec.eq_of_toNat_eq; rw [hx18b, h]; rfl
    sl_step Hc
    sl_step Hc
    sl_step Hc
    have hx120 : x1 20 = x 20 := hx1A 20 (by decide)
    have hx1B : Clobbers x x1 (20 :: ([1, 2, 8, 9, 18, 19] ++ callerSaved)) :=
      hx1A.mono fun _ hj => List.mem_cons_of_mem _ hj
    have hx18' : x1 8 = BitVec.ofNat 64 (fi.fc.byte pc) := by
      apply BitVec.eq_of_toNat_eq; rw [hx18b]; simp; omega
    have hx115 : fi.codeP + (x1 9 + 1#64) = fi.codeP + BitVec.ofNat 64 (pc + 1) := by
      rw [hx19, BitVec.ofNat_add]
    have hx120' : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x1 8)) = BitVec.ofNat 64 (fi.fc.byte pc) := by
      rw [hx18, sext_byte]; rfl
    ihave Hs_1 : ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) $$ [Hs_1]
    · rw [← hx12, ← hx120]; iexact Hs_1
    sl_cases hgt
    · sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_cases hc43
      · sl_regs w hw
        iapply di_dflt (w := w) (pc := pc) (p := x 11) hpm hop hsz hlen (by subst hw; eclobu hx1B)
          (by subst hw; sl_simp; try exact hx12) (by subst hw; sl_simp; try exact hx19)
          (by subst hw; sl_simp; try exact hx119) (by subst hw; sl_simp; try exact hx120')
          (by subst hw; sl_simp; try exact hx115) hx0 hsp hsl' $$ HC Hp Ho HF HW Hs_4 Hs_5 Hs_0 Hs_2 Hs_3 Hs_1
        iintro %w' %f' %⟨hwA, hf', hw10⟩ H6 HF HW
        iapply K $$ %w' %f' %⟨hwA, (FAg.toS hf1).ofFAg hf', hw10⟩ [HL HF H6] HW HG HJ
        iapply (di_split (x2 := x 2) (nj := nj)).2; iframe
      · have hb : fi.fc.byte pc = 43 ∨ fi.fc.byte pc = 44 :=
          br43 _ hop (by rw [← hx18']; exact hc43) (by rw [← hx18']; exact hgt)
        have hk := hicr pc hd (by unfold Op.GET_PROP Op.SET_PROP; exact hb)
        have hsz3 : pc + 3 ≤ fi.fc.len := by
          have := hsz; rcases hb with h | h <;> rw [h] at this <;> simpa [opSize, opArgBytes] using this
        ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
        ihave #Hb2 := code_cell (i := pc + 1 + 1) (by omega) $$ Ho
        ihave ⟨Hsh, Hil, Hgcl⟩ := globalsInv_ic $$ HG
        ihave ⟨Hic, Hicl⟩ := ic_name hk $$ Ho HW Hil
        ihave #Hpn1 := BigSepL.bigSepL_lookup (Φ := fun _ n => propName n) (List.getElem?_eq_getElem hk) $$ Hpn
        unfold propName
        icases Hpn1 with ⟨%a, %hn, #Hpa, #Hga⟩
        ihave HfP := roImg_str (pm := pm) 832 fP fP_img (by decide) $$ HI
        sl_step Hc with Hb2
        sl_step Hc with Hb1
        sl_step Hc with H120
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc with Hic
        case haa => rw [u16_ofNat, mul24]
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc with Hpa
        case haa => rw [shl3_32 (by omega)]; try rfl
        sl_step Hc
        sl_step Hc
        ihave ⟨HW, Hil⟩ := Hicl $$ Hic
        ihave HG := Hgcl $$ Hsh Hil
        sl_regs w hw
        iapply wp_sarg (a := a) $$ [Hga]
        · iright; iexact Hga
        iintro %ss %l %hsa Hss
        iapply di_str (w := w) (pc := pc) (op := fi.fc.byte pc) (fs := fP) (ss := ss) (l := l) hpm hop (by omega)
          (by subst hw; eclobu hx1B) (by subst hw; sl_simp; try exact hx12) (by subst hw; sl_simp; try exact hx19)
          (by subst hw; sl_simp; try exact hx119) (by subst hw; sl_simp; try exact hx120') (by decide) (by decide)
          (by rw [show w 13 = a by subst hw; sl_simp]; exact hsa) (fun v a args ha => fP_fmt v a args _ _ ha)
          hx0 hsp hsl' $$ HC Hp HF HW [HfP] Hss Hs_4 Hs_5 Hs_0 Hs_2 Hs_3 Hs_1
        · iapply bytesQ_addr (by subst hw; sl_simp; try rfl) $$ HfP
        iintro %w' %f' %⟨hwA, hf', hw10⟩ H6 HF HW
        iapply K $$ %w' %f' %⟨hwA, (FAg.toS hf1).ofFAg hf', hw10⟩ [HL HF H6] HW HG HJ
        iapply (di_split (x2 := x 2) (nj := nj)).2; iframe
    · sl_step Hc
      sl_cases hz
      · have hb0 : fi.fc.byte pc = 0 := by rw [← hx18b, hz]; rfl
        have hci : fi.fc.u16 (pc + 1) < fi.consts.length := by
          rw [hnc]; exact hcst (by unfold Op.CONST; exact hb0)
        have hsz3 : pc + 3 ≤ fi.fc.len := by
          have := hsz; rw [hb0] at this; simpa [opSize, opArgBytes] using this
        ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
        ihave #Hb2 := code_cell (i := pc + 1 + 1) (by omega) $$ Ho
        ihave HfK := roImg_str (pm := pm) 800 fK fK_img (by decide) $$ HI
        ihave ⟨-, #Hcv⟩ := const_cell hci $$ Ho
        ihave ⟨HW, #Hvs⟩ := rtWorld_consts $$ Ho HW
        ihave #Hv := BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hci) $$ Hvs
        sl_step Hc with Hb2
        sl_step Hc with Hb1
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_regs y2 hy2
        iapply fp_err (x := y2) (fs := fK) (ss := []) (dqf := .discard) (pf := pm) (by subst hy2; sl_simp; try exact hx10)
          (by subst hy2; sl_simp; rw [hx12]; bv_omega) (by subst hy2; sl_simp; rw [hx12]; bv_omega) hpm (by decide)
          (by decide) (fK_fmt _ _) $$ HC [] [HF] HW [HfK] []
        · rw [show y2 10 = x 10 by subst hy2; sl_simp; exact hx119]; iexact Hp
        · iapply slots_mv (by subst hy2; sl_simp; rw [hx12]; bv_omega) $$ HF
        · iapply bytesQ_addr (by subst hy2; sl_simp; try rfl) $$ HfK
        · simp only [strsAt]; iempintro
        iintro %x2 %f2 %⟨hc2, hf2⟩ HF HW
        ihave HF := slots_mv (b := x 2 - 1376) (by subst hy2; sl_simp; rw [hx12]; bv_omega) $$ HF
        sl_ret hy2
        have hx2A : Clobbers x x2 ((20 :: [1, 2, 8, 9, 18, 19]) ++ callerSaved) :=
          (show Clobbers x y2 ((20 :: [1, 2, 8, 9, 18, 19]) ++ callerSaved) by subst hy2; eclobu hx1B).trans
            (csm hc2)
        have hx20 : x2 0 = 0 := (hx2A 0 (by decide)).trans hx0
        have hx23 : x2 3 = gpAddr := (hx2A 3 (by decide)).trans hgp
        have hx22 : x2 2 = x 2 - 48 := by rw [hc2 2 (by decide)]; subst hy2; sl_simp; exact hx12
        have hx28 : x2 8 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
          rw [hc2 8 (by decide)]; subst hy2; sl_simp; exact u16_ofNat _ _
        have hx29 : x2 9 = BitVec.ofNat 64 pc := by rw [hc2 9 (by decide)]; subst hy2; sl_simp; exact hx19
        have hx218 : x2 18 = x 11 := by rw [hc2 18 (by decide)]; subst hy2; sl_simp; exact hx118
        have hx219 : x2 19 = x 10 := by rw [hc2 19 (by decide)]; subst hy2; sl_simp; exact hx119
        sl_step Hc with H48
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc with Hcv
        case haa => rw [hx28, shl3_nat]
        sl_step Hc
        sl_step Hc
        sl_regs y3 hy3
        ihave ⟨HL2, HPV⟩ := (di_pv (x2 := x 2) (nj := nj)).1 $$ [HL HF]
        · iframe
        iapply print_value_spec (x := y3) (f := f2) (nj := nj) (Φ := Φ) (pm := pm)
          (by subst hy3; sl_simp; try exact hx20) (by subst hy3; sl_simp; try exact hx23)
          (by subst hy3; sl_simp; rw [hx22]; bv_omega)
          (by subst hy3; sl_simp; rw [hx22]; unfold pvW; unfold diW at hsl; bv_omega) hpm
          $$ HC HΦ [] [] [HPV] HW HG HJ [HL2 Hs_4 Hs_5 Hs_0 Hs_2 Hs_3 Hs_1 K]
        · rw [show y3 10 = x 10 by subst hy3; sl_simp; exact hx219]; iexact Hp
        · rw [show y3 11 = fi.consts[fi.fc.u16 (pc + 1)] by subst hy3; sl_simp]; iexact Hv
        · iapply slots_mv (by subst hy3; sl_simp; rw [hx22]) $$ HPV
        iintro %x3 %f3 %⟨hc3, hf3, -⟩ HPV HW HG HJ
        ihave HPV := slots_mv (b := x 2 - 48 - BitVec.ofNat 64 (8 * pvW nj)) (by subst hy3; sl_simp; rw [hx22]) $$ HPV
        sl_ret hy3
        have hx3A : Clobbers x x3 ((20 :: [1, 2, 8, 9, 18, 19]) ++ callerSaved) :=
          (show Clobbers x y3 ((20 :: [1, 2, 8, 9, 18, 19]) ++ callerSaved) by subst hy3; eclobu hx2A).trans
            (csm hc3)
        have hx32 : x3 2 = x 2 - 48 := by rw [hc3 2 (by decide)]; subst hy3; sl_simp; exact hx22
        have hx38 : x3 8 = BitVec.ofNat 64 2 := by rw [hc3 8 (by decide)]; subst hy3; sl_simp
        have hx39 : x3 9 = BitVec.ofNat 64 pc := by rw [hc3 9 (by decide)]; subst hy3; sl_simp; exact hx29
        sl_step Hc with Hs_1
        sl_step Hc
        sl_regs w2 hw2
        iapply di_tail (w := w2) (k := 2) (pc := pc) (by omega) (by omega)
          (clob_fix (j := 20) (rs := [1, 2, 8, 9, 18, 19] ++ callerSaved) (by subst hw2; eclobu hx3A)
            (by subst hw2; sl_simp))
          (by subst hw2; sl_simp; exact hx32) (by subst hw2; sl_simp; exact hx38) (by subst hw2; sl_simp; exact hx39)
          hsp (by omega) $$ Hc Hs_4 Hs_5 Hs_0 Hs_2 Hs_3 Hs_1
        iintro %w' %⟨hwA, hw10⟩ H6
        iapply K $$ %w' %f3 %⟨hwA, ((FAg.toS hf1).ofFAg hf2).trans hf3, by show w' 10 = _; rw [hw10, hb0]; rfl⟩ [HL2 HPV H6] HW HG HJ
        ihave HLF := (di_pv (x2 := x 2) (nj := nj)).2 $$ [HL2 HPV]
        · iframe
        icases HLF with ⟨HL, HF⟩
        iapply (di_split (x2 := x 2) (nj := nj)).2; iframe
      · sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_cases hc6
        · sl_regs w hw
          iapply di_dflt (w := w) (pc := pc) (p := x 11) hpm hop hsz hlen (by subst hw; eclobu hx1B)
            (by subst hw; sl_simp; try exact hx12) (by subst hw; sl_simp; try exact hx19)
            (by subst hw; sl_simp; try exact hx119) (by subst hw; sl_simp; try exact hx120')
            (by subst hw; sl_simp; try exact hx115) hx0 hsp hsl' $$ HC Hp Ho HF HW Hs_4 Hs_5 Hs_0 Hs_2 Hs_3 Hs_1
          iintro %w' %f' %⟨hwA, hf', hw10⟩ H6 HF HW
          iapply K $$ %w' %f' %⟨hwA, (FAg.toS hf1).ofFAg hf', hw10⟩ [HL HF H6] HW HG HJ
          iapply (di_split (x2 := x 2) (nj := nj)).2; iframe
        · have hb : fi.fc.byte pc = 6 ∨ fi.fc.byte pc = 7 :=
            br6 _ hop (by rw [← hx18']; exact hc6) (by rw [← hx18']; exact hgt)
          have hgi := hglb (by unfold Op.GET_GLOBAL Op.SET_GLOBAL; exact hb)
          have hsz3 : pc + 3 ≤ fi.fc.len := by
            have := hsz; rcases hb with h | h <;> rw [h] at this <;> simpa [opSize, opArgBytes] using this
          ihave #Hb1 := code_cell (i := pc + 1) (by omega) $$ Ho
          ihave #Hb2 := code_cell (i := pc + 1 + 1) (by omega) $$ Ho
          ihave ⟨%a, Hga, Hgo, Hgcl⟩ := globals_name hgi $$ HG
          ihave HfG := roImg_str (pm := pm) 816 fG fG_img (by decide) $$ HI
          sl_step Hc with Hb2
          sl_step Hc with Hb1
          sl_step Hc
          sl_step Hc
          sl_step Hc
          sl_step Hc
          sl_step Hc
          sl_step Hc
          sl_step Hc
          sl_step Hc with Hga
          case haa => rw [u16_ofNat, shl3_nat]
          sl_step Hc
          sl_step Hc
          ihave HG := Hgcl $$ Hga
          sl_regs w hw
          iapply wp_sarg (a := a) $$ Hgo
          iintro %ss %l %hsa Hss
          iapply di_str (w := w) (pc := pc) (op := fi.fc.byte pc) (fs := fG) (ss := ss) (l := l) hpm hop (by omega)
            (by subst hw; eclobu hx1B) (by subst hw; sl_simp; try exact hx12) (by subst hw; sl_simp; try exact hx19)
            (by subst hw; sl_simp; try exact hx119) (by subst hw; sl_simp; try exact hx120') (by decide) (by decide)
            (by rw [show w 13 = a by subst hw; sl_simp]; exact hsa) (fun v a args ha => fG_fmt v a args _ _ ha)
            hx0 hsp hsl' $$ HC Hp HF HW [HfG] Hss Hs_4 Hs_5 Hs_0 Hs_2 Hs_3 Hs_1
          · iapply bytesQ_addr (by subst hw; sl_simp; try rfl) $$ HfG
          iintro %w' %f' %⟨hwA, hf', hw10⟩ H6 HF HW
          iapply K $$ %w' %f' %⟨hwA, (FAg.toS hf1).ofFAg hf', hw10⟩ [HL HF H6] HW HG HJ
          iapply (di_split (x2 := x 2) (nj := nj)).2; iframe

end di

/-! ## `disasm_function` -/

/-- A jump-target flag of a live function. -/
theorem tgt_cell {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.tgts.length) :
    objAt p (.fn fi) ⊢ (fi.tgtP + BitVec.ofNat 64 i) ↦ₘ{.discard} ⟨rwPerm, fi.tgts.getD i 0⟩ := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, Ht, -⟩, -⟩
  ihave ⟨Hb, -⟩ := bytesQ_read _ i _ h $$ Ht
  iexact Hb

/-- `disasm_function`'s stack: the rest, `disasm_insn`'s and its 4-word frame. -/
theorem df_split {x2 : Addr} {nj : Nat} (_hsl : 8 * dfW nj ≤ x2.toNat) :
    slots (x2 - BitVec.ofNat 64 (8 * dfW nj)) (dfW nj) ⊣⊢
      slots (x2 - BitVec.ofNat 64 (8 * dfW nj)) 4 ∗ slots (x2 - 32 - BitVec.ofNat 64 (8 * diW nj)) (diW nj) ∗
        slots (x2 - 32) 4 := by
  have e1 := slots_split_top (a := x2 - BitVec.ofNat 64 (8 * dfW nj)) (b := x2 - 32) (k := dfW nj) 4
    (by unfold dfW; omega) (by unfold dfW at *; rw [show tsW nj + 24 - 4 = tsW nj + 20 by omega]; bv_omega)
  have e2 := slots_split (a := x2 - BitVec.ofNat 64 (8 * dfW nj)) (b := x2 - 32 - BitVec.ofNat 64 (8 * diW nj))
    4 (diW nj) (by unfold dfW diW at *; bv_omega)
  rw [show dfW nj - 4 = 4 + diW nj by unfold dfW diW; omega] at e1
  exact e1.trans ((sep_congr e2 .rfl).trans sep_assoc)

/-- `fprintf`'s stack below `disasm_function`'s frame. -/
theorem df_fp {b : Addr} {nj : Nat} (_hb : 8 * diW nj ≤ b.toNat) :
    slots (b - BitVec.ofNat 64 (8 * diW nj)) (diW nj) ⊣⊢
      slots (b - BitVec.ofNat 64 (8 * diW nj)) (diW nj - 166) ∗ slots (b - 1328) 166 := by
  have := tsW_ge nj
  exact slots_split_top 166 (by unfold diW; omega) (by unfold diW at *; bv_omega)

/-- `fputc`'s stack below `disasm_function`'s frame. -/
theorem df_fc {b : Addr} {nj : Nat} (_hb : 8 * diW nj ≤ b.toNat) :
    slots (b - BitVec.ofNat 64 (8 * diW nj)) (diW nj) ⊣⊢
      slots (b - BitVec.ofNat 64 (8 * diW nj)) (diW nj - 18) ∗ slots (b - 144) 18 := by
  have := tsW_ge nj
  exact slots_split_top 18 (by unfold diW; omega) (by unfold diW at *; bv_omega)

section df
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
variable [Holds SafeJIT.Sep.disasm_insn_spec.Stmt]

omit G HG in
theorem slt_nat {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 64 a).slt (BitVec.signExtend 64 (BitVec.ofNat 32 b)) = decide (a < b) := by
  have k : ∀ (A : BitVec 64) (B : BitVec 32), A.ult 2147483648#64 = true → B.ult 2147483648#32 = true →
      A.slt (BitVec.signExtend 64 B) = A.ult (BitVec.setWidth 64 B) := by intro A B; bv_decide
  rw [k _ _ (by simp [BitVec.ult]; omega) (by simp [BitVec.ult]; omega)]
  simp [BitVec.ult]; omega

/-- `disasm_function`'s epilogue at `0x40003590`. -/
theorem df_tail {w g : Nat → BitVec 64} (hA : Clobbers x w ([1, 2, 9, 18] ++ callerSaved))
    (h2 : w 2 = x 2 - 32) (hsp : (x 2).toNat % 16 = 0) (hsl : 32 ≤ (x 2).toNat) :
    ⊢ textCode -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
      (∀ w', ⌜Clobbers x w' callerSaved⌝ -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
        ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, w', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨1073755536#64, w, g⟩) {{ Φ }} := by
  iintro #Hc H1 H3 H4 K
  sl_step Hc with H1
  sl_step Hc with H3
  sl_step Hc with H4
  sl_step Hc
  sl_regs w' hw
  sl_step Hc
  have hwA : Clobbers x w' callerSaved :=
    clob_fix (clob_fix (clob_fix (clob_fix (j := 1) (rs := [2, 9, 18] ++ callerSaved) (by subst hw; eclobu hA)
      (by subst hw; sl_simp)) (by subst hw; sl_simp; rw [h2]; bv_omega)) (by subst hw; sl_simp))
      (by subst hw; sl_simp)
  rw [show w' 1 = x 1 by subst hw; sl_simp]
  iapply K $$ %w' %hwA H1 H3 H4

theorem df_loop {p : Addr} {fi : FnInfo} (hpm : pm.r = true) (hwf : fi.fc.CodeWF) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * dfW nj ≤ (x 2).toNat) :
    ∀ n pc (w g : Nat → BitVec 64), fi.fc.len - pc = n → 0 ≤ fi.fc.depthAt pc →
      Clobbers x w ([1, 2, 8, 9, 18] ++ callerSaved) → w 2 = x 2 - 32 → w 8 = BitVec.ofNat 64 pc →
      w 9 = p → w 18 = x 10 → FAgS f g →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &stderr#64 .discard rwPerm 8 (x 10) -∗ □ objAt p (.fn fi) -∗
      slots (x 2 - 32 - BitVec.ofNat 64 (8 * diW nj)) (diW nj) -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
      (∀ w' g', ⌜Clobbers x w' callerSaved ∧ FAgS f g'⌝ -∗
        slots (x 2 - 32 - BitVec.ofNat 64 (8 * diW nj)) (diW nj) -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
        ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, w', g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨1073755460#64, w, g⟩) {{ Φ }} := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro pc w g hn hd hA h2 h8 h9 h18 hg
  iintro #HC #HΦ #Hp #Ho HD HW HG HJ H1 H2 H3 H4 K
  ihave #Hc := rtCtx_text $$ HC
  have hpl : pc < fi.fc.len := depth_pc (Int.toNat_of_nonneg hd).symm
  have hiw := hwf.2.2.2.2.2 pc hd
  have hlen := hwf.2.1
  ihave ⟨%hpal, -⟩ := objAt_al $$ Ho
  ihave %⟨hro, -⟩ := objAt_fn $$ Ho
  ihave ⟨-, #Hr⟩ := fn_parts $$ Ho
  unfold fnRo
  icases Hr with ⟨%hro', -, -, -, -, #H40, -, -, -, #H72, -⟩
  have htl : pc < fi.tgts.length := by rw [hro'.2.2.2.1]; exact hpl
  ihave #Ht := tgt_cell htl $$ Ho
  have hw0 : w 0 = 0 := (hA 0 (by decide)).trans hx0
  obtain ⟨-, hsz, -, -, -, -, -, -, -, -, -, hnx⟩ := hiw
  have hos : 1 ≤ opSize (fi.fc.byte pc) := by unfold opSize; omega
  have hb32 : 8 * diW nj ≤ (x 2 - 32).toNat := by unfold dfW diW at *; bv_omega
  ihave ⟨HD1, HD2⟩ := (df_fc hb32).1 $$ HD
  sl_step Hc with H72
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Ht
  sl_step Hc
  sl_cases ht
  rotate_left
  sl_step Hc
  rotate_left
  all_goals (
    sl_step Hc
    sl_regs y hy
    iapply fc_err (x := y) (Φ := Φ) (pm := pm) (by subst hy; sl_simp; try exact hw0)
      (by subst hy; sl_simp; rw [h2]; bv_omega) $$ HC [] [HD2] HW
    · rw [show y 11 = x 10 by subst hy; sl_simp; exact h18]; iexact Hp
    · iapply slots_mv (by subst hy; sl_simp; rw [h2]) $$ HD2
    iintro %y1 %hc1 HD2 HW
    ihave HD2 := slots_mv (b := x 2 - 32 - 144) (by subst hy; sl_simp; rw [h2]) $$ HD2
    sl_ret hy
    have hy1A : Clobbers x y1 ([1, 2, 8, 9, 18] ++ callerSaved) :=
      (show Clobbers x y ([1, 2, 8, 9, 18] ++ callerSaved) by subst hy; eclobu hA).trans (csm hc1)
    have hy12 : y1 2 = x 2 - 32 := by rw [hc1 2 (by decide)]; subst hy; sl_simp; exact h2
    have hy18 : y1 8 = BitVec.ofNat 64 pc := by rw [hc1 8 (by decide)]; subst hy; sl_simp; exact h8
    have hy19 : y1 9 = p := by rw [hc1 9 (by decide)]; subst hy; sl_simp; exact h9
    have hy118 : y1 18 = x 10 := by rw [hc1 18 (by decide)]; subst hy; sl_simp; exact h18
    clear hy hc1
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y2 hy2
    ihave HD := (df_fc hb32).2 $$ [HD1 HD2]
    · iframe
    iapply disasm_insn_spec (x := y2) (f := g) (nj := nj) (Φ := Φ) (pm := pm) (p := p) (fi := fi) (pc := pc)
      (by subst hy2; sl_simp; exact (hy1A 0 (by decide)).trans hx0)
      (by subst hy2; sl_simp; exact (hy1A 3 (by decide)).trans hgp)
      (by subst hy2; sl_simp; rw [hy12]; bv_omega) (by subst hy2; sl_simp; rw [hy12]; exact hb32) hpm
      (by subst hy2; sl_simp; exact hy19) (by subst hy2; sl_simp; exact hy18) hd $$ HC HΦ [] Ho [HD] HW HG HJ
    · rw [show y2 10 = x 10 by subst hy2; sl_simp; exact hy118]; iexact Hp
    · iapply slots_mv (by subst hy2; sl_simp; rw [hy12]) $$ HD
    iintro %y3 %g3 %⟨hc3, hg3, h10⟩ HD HW HG HJ
    ihave HD := slots_mv (b := x 2 - 32 - BitVec.ofNat 64 (8 * diW nj)) (by subst hy2; sl_simp; rw [hy12]) $$ HD
    sl_ret hy2
    have hy3A : Clobbers x y3 ([1, 2, 8, 9, 18] ++ callerSaved) :=
      (show Clobbers x y2 ([1, 2, 8, 9, 18] ++ callerSaved) by subst hy2; eclobu hy1A).trans (csm hc3)
    have hy32 : y3 2 = x 2 - 32 := by rw [hc3 2 (by decide)]; subst hy2; sl_simp; exact hy12
    have hy39 : y3 9 = p := by rw [hc3 9 (by decide)]; subst hy2; sl_simp; exact hy19
    have hy318 : y3 18 = x 10 := by rw [hc3 18 (by decide)]; subst hy2; sl_simp; exact hy118
    clear hy2 hc3 hy1A hy12 hy18 hy19 hy118
    ihave ⟨HD1, HD2⟩ := (df_fc hb32).1 $$ HD
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y4 hy4
    iapply fc_err (x := y4) (Φ := Φ) (pm := pm) (by subst hy4; sl_simp; exact (hy3A 0 (by decide)).trans hx0)
      (by subst hy4; sl_simp; rw [hy32]; bv_omega) $$ HC [] [HD2] HW
    · rw [show y4 11 = x 10 by subst hy4; sl_simp; exact hy318]; iexact Hp
    · iapply slots_mv (by subst hy4; sl_simp; rw [hy32]) $$ HD2
    iintro %y5 %hc5 HD2 HW
    ihave HD2 := slots_mv (b := x 2 - 32 - 144) (by subst hy4; sl_simp; rw [hy32]) $$ HD2
    sl_ret hy4
    have hy5A : Clobbers x y5 ([1, 2, 8, 9, 18] ++ callerSaved) :=
      (show Clobbers x y4 ([1, 2, 8, 9, 18] ++ callerSaved) by subst hy4; eclobu hy3A).trans (csm hc5)
    have hy52 : y5 2 = x 2 - 32 := by rw [hc5 2 (by decide)]; subst hy4; sl_simp; exact hy32
    have hy58 : y5 8 = BitVec.ofNat 64 (pc + opSize (fi.fc.byte pc)) := by
      rw [hc5 8 (by decide)]; subst hy4; sl_simp; exact h10
    have hy59 : y5 9 = p := by rw [hc5 9 (by decide)]; subst hy4; sl_simp; exact hy39
    have hy518 : y5 18 = x 10 := by rw [hc5 18 (by decide)]; subst hy4; sl_simp; exact hy318
    clear hy4 hc5 hy3A hy32 hy39 hy318
    ihave HD := (df_fc hb32).2 $$ [HD1 HD2]
    · iframe
    sl_step Hc with H40
    sl_step Hc
    sl_cases hlt
    · rw [hy58, slt_nat (by omega) (by omega)] at hlt
      have hlt' : pc + opSize (fi.fc.byte pc) < fi.fc.len := of_decide_eq_true hlt
      sl_regs y6 hy6
      iapply IH (fi.fc.len - (pc + opSize (fi.fc.byte pc))) (by omega) (pc + opSize (fi.fc.byte pc)) y6 g3 rfl
        (hnx hlt') (by subst hy6; eclobu hy5A) (by subst hy6; sl_simp; exact hy52)
        (by subst hy6; sl_simp; exact hy58) (by subst hy6; sl_simp; exact hy59)
        (by subst hy6; sl_simp; exact hy518) (hg.trans hg3) $$ HC HΦ Hp Ho HD HW HG HJ H1 H2 H3 H4 K
    · sl_step Hc with H2
      sl_regs y6 hy6
      iapply df_tail (w := y6) (g := g3) (Φ := Φ)
        (clob_fix (j := 8) (rs := [1, 2, 9, 18] ++ callerSaved)
          ((show Clobbers x y6 ([1, 2, 8, 9, 18] ++ callerSaved) by subst hy6; eclobu hy5A).mono (by decide))
          (by subst hy6; sl_simp))
        (by subst hy6; sl_simp; exact hy52) hsp (by unfold dfW at hsl; omega) $$ Hc H1 H3 H4
      iintro %w' %hw' H1 H3 H4
      iapply K $$ %w' %g3 %⟨hw', hg.trans hg3⟩ HD HW HG HJ H1 H2 H3 H4)

set_option maxHeartbeats 16000000 in
spec_holds disasm_function_spec := by
  iintro #HC #HΦ #Hp #Ho Hl HW HG HJ K
  subst hp
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨-, -, -, #HI⟩ := rtCtx_open $$ HC
  ihave %⟨hwf, -, -, -, -, -, -, -⟩ := objAt_fn $$ Ho
  ihave ⟨#Hn, #Hr⟩ := fn_parts $$ Ho
  unfold fnRo
  icases Hr with ⟨-, #H16, #H20, #H24, -, #H40, -⟩
  unfold nameAt
  icases Hn with ⟨%nm, %pn, %s, %⟨hpn, hnm, hs32⟩, #H8, #Hs⟩
  unfold cstrQ
  icases Hs with ⟨%hz, #Hb⟩
  ihave HfH := roImg_str (pm := pm) 848 fH fH_img (by decide) $$ HI
  have := tsW_ge nj
  ihave ⟨HA, HD, HT⟩ := (df_split (x2 := x 2) (nj := nj) hsl).1 $$ Hl
  have hb32 : 8 * diW nj ≤ (x 2 - 32).toNat := by unfold dfW diW at *; bv_omega
  ihave ⟨HD1, HD2⟩ := (df_fp hb32).1 $$ HD
  ihave ⟨%hpal, -⟩ := objAt_al $$ Ho
  sl_step Hc
  sl_step Hc with H24
  sl_step Hc with H20
  sl_step Hc with H16
  sl_step Hc with H8
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have hSA : SArg (y 12) [⟨nm, .discard, pn, s⟩] s.length := by
    rw [show y 12 = nm by subst hy; sl_simp]; exact Or.inr ⟨_, hnm, rfl, rfl, hpn, hz, rfl, by omega⟩
  iapply fp_err (x := y) (fs := fH) (ss := [⟨nm, .discard, pn, s⟩]) (dqf := .discard) (pf := pm)
    (by subst hy; sl_simp; try exact hx0) (by subst hy; sl_simp; bv_omega)
    (by subst hy; sl_simp; unfold dfW at hsl; bv_omega) hpm (by decide) (by decide)
    (fH_fmt _ _ _ _ _ _ _ hSA) $$ HC [] [HD2] HW [HfH] [Hb]
  · rw [show y 10 = x 10 by subst hy; sl_simp]; iexact Hp
  · iapply slots_mv (by subst hy; sl_simp; bv_omega) $$ HD2
  · iapply bytesQ_addr (by subst hy; sl_simp; try rfl) $$ HfH
  · simp only [strsAt]; iframe Hb
  iintro %y1 %f1 %⟨hc1, hf1⟩ HD2 HW
  ihave HD2 := slots_mv (b := x 2 - 32 - 1328) (by subst hy; sl_simp; bv_omega) $$ HD2
  sl_ret hy
  have hy1A : Clobbers x y1 ([1, 2, 8, 9, 18] ++ callerSaved) :=
    (show Clobbers x y ([1, 2, 8, 9, 18] ++ callerSaved) by subst hy; eclobu (fun _ _ => rfl)).trans (csm hc1)
  have hy1B : Clobbers x y1 ([1, 2, 9, 18] ++ callerSaved) :=
    (show Clobbers x y ([1, 2, 9, 18] ++ callerSaved) by subst hy; eclobu (fun _ _ => rfl)).trans (csm hc1)
  have hy12 : y1 2 = x 2 - 32 := by rw [hc1 2 (by decide)]; subst hy; sl_simp; bv_omega
  have hy19 : y1 9 = x 11 := by rw [hc1 9 (by decide)]; subst hy; sl_simp
  have hy118 : y1 18 = x 10 := by rw [hc1 18 (by decide)]; subst hy; sl_simp
  clear hy hc1
  ihave HD := (df_fp hb32).2 $$ [HD1 HD2]
  · iframe
  sl_step Hc with H40
  sl_step Hc
  sl_cases hle
  · sl_regs y2 hy2
    iapply df_tail (w := y2) (g := f1) (Φ := Φ) (by subst hy2; eclobu hy1B)
      (by subst hy2; sl_simp; exact hy12) hsp (by unfold dfW at hsl; omega) $$ Hc Hs_3 Hs_0 Hs_2
    iintro %w' %hw' H1 H3 H4
    sl_slots HT : slots (x 2 - 32) 4
    iapply K $$ %w' %f1 %⟨hw', FAg.toS hf1, trivial⟩ [HA HD HT] HW HG HJ
    iapply (df_split (x2 := x 2) (nj := nj) hsl).2; iframe
  · ihave ⟨⟨%v, Hs1⟩, -⟩ := slots_succ.1 $$ Hs_1
    sl_step Hc with Hs1
    sl_step Hc
    sl_regs y2 hy2
    iapply df_loop (x := x) (f := f) (nj := nj) (Φ := Φ) (pm := pm) (p := x 11) (fi := fi) hpm hwf hx0 hgp hsp hsl
      _ 0 y2 f1 rfl (by rw [hwf.1]; decide) (by subst hy2; eclobu hy1A) (by subst hy2; sl_simp; exact hy12)
      (by subst hy2; sl_simp; exact (hy1A 0 (by decide)).trans hx0) (by subst hy2; sl_simp; exact hy19) (by subst hy2; sl_simp; exact hy118)
      (FAg.toS hf1) $$ HC HΦ Hp Ho HD HW HG HJ Hs_3 [Hs1] Hs_0 Hs_2
    · rw [show y1 8 = x 8 from hy1B 8 (by decide)]; iexact Hs1
    iintro %w' %g' %⟨hw', hg'⟩ HD HW HG HJ H1 H2 H3 H4
    sl_slots HT : slots (x 2 - 32) 4
    iapply K $$ %w' %g' %⟨hw', hg', trivial⟩ [HA HD HT] HW HG HJ
    iapply (df_split (x2 := x 2) (nj := nj) hsl).2; iframe

end df

end SafeJIT.Sep
