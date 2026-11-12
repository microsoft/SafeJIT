/-
`main` after the option loop (`40000264`): read the script, compile it and run it.
-/
import JuicySteak.Sep.Main
import JuicySteak.Sep.Interp

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

/-! ## Error exits -/

/-- `": not a regular file or too large\n"` -/
def tbA : List Byte := sb ": not a regular file or too large\n"
/-- The format string at `4000eb30`. -/
def tbF : List Byte := 37 :: 115 :: tbA

omit G HG in
theorem tbF_img : (postText.drop 2940).take (tbF.length + 1) = tbF ++ [0] := by
  decide +kernel

omit G HG in
theorem tbF_fmt (a : Addr) (args : List (BitVec 64)) (s : List Byte) (ha : a ≠ 0) (h0 : 0 ∉ s) :
    FmtS tbF (a :: args) [⟨a, .discard, rwPerm, s⟩] (max s.length 6 + (tbA.length + 0)) := by
  have hs : parseDir (115#8 :: tbA) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := tbA } := by rfl
  unfold tbF
  refine (show ([⟨a, .discard, rwPerm, s⟩] : List StrR) = [⟨a, .discard, rwPerm, s⟩] ++ [] from rfl) ▸
    FmtS.dir (115#8 :: tbA) _ _ _ _ _ ?_ ?_
  · simp [DirS, hs, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot]
    exact ⟨fun h => absurd h ha, fun _ => ⟨h0, Nat.le_max_left _ _⟩⟩
  simp only [hs, Dir.hasArg, Dir.isInt, Dir.nargs]
  exact FmtS.lits tbA (by decide +kernel) (FmtS.nil _)

omit HG in
/-- Rebuild `stdStreams` after a change to a descriptor that is not an output stream. -/
theorem stdStreams_only {os os' : OS} {fd : BitVec 32} (h : OnlyFd os os' fd) (hn : ¬ OutFd os fd) :
    stdStreams os ⊢ stdStreams os' := by
  iintro ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %⟨ho, he, hpo, hpe⟩⟩
  have hof : ∀ g, OutFd os g → OutFd os' g := by
    intro g ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [h.2 _ (fun e => hn ⟨s, e ▸ hs⟩)]; exact hs
  iexists po, pe, fo, uo, ao, fe, ue, ae, qo, qe
  iframe; ipureintro; exact ⟨hof _ ho, hof _ he, hpo, hpe⟩

section err
variable {y f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {a : Addr} {fn : List Byte}
  (hx0 : y 0 = 0) (hgp : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hsl : 1376 ≤ (y 2).toNat)
  (hpm : pm.r = true) (h24 : y 24 = a) (ha : a ≠ 0) (hfn : fn.length < 2 ^ 38)

include hx0 hgp hsp hsl hpm h24 ha hfn in
set_option maxHeartbeats 8000000 in
/-- `fprintf(stderr, "%s: not a regular file or too large\n", s8); exit(1)` (`4000040c`). -/
theorem mt_big :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ roImg pm -∗ □ cstrQ a .discard rwPerm fn -∗
      slots (y 2 - 1376) 172 -∗ rtWorld -∗ Φ 1 -∗ WP (AExpr.run ⟨&main+0x290#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HF #HI #HS Hs HW HΦ
  ihave ⟨%os, Hos, ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩,
    -, -, -, Hbn, Hd, -⟩ := rtWorld_open.1 $$ HW
  obtain ⟨ho, he, hpo, hpe⟩ := hout
  ihave ⟨%h0s, HB⟩ := (show cstrQ a .discard rwPerm fn ⊢ ⌜0 ∉ fn⌝ ∗ bytesQ a .discard rwPerm (fn ++ [0])
    from by unfold cstrQ; exact .rfl) $$ HS
  ihave HM := roImg_str (pm := pm) 2940 _ tbF_img (by decide) $$ HI
  ihave ⟨-, Hs⟩ := (slots_split (a := y 2 - 1376) (b := y 2 - 1328) 6 166 (by bv_omega)).1 $$ Hs
  sl_step Hc with Hpe
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have hz2 : z 2 = y 2 := by rw [← hz]; sl_simp
  have hz0 : z 0 = 0 := by rw [← hz]; sl_simp; try exact hx0
  have hz11 : z 11 = &rodata+0xb78#64 := by rw [← hz]; sl_simp
  have hz10 : z 10 = pe := by rw [← hz]; sl_simp
  iapply fprintf_spec (x := z) (fs := tbF) (ss := [⟨a, .discard, rwPerm, fn⟩])
    (m := max fn.length 6 + (tbA.length + 0))
    hz0 (by rw [hz2]; exact hsp) hpm (by decide +kernel)
    (by rw [show tbA.length = 34 by decide +kernel]; omega) (by decide +kernel) pm hpm
    ⟨_, by rw [← hz]; sl_simp; rw [h24]; exact tbF_fmt a _ fn ha h0s, le_refl _⟩
    (by rw [hz10]; exact hpe) he (by rw [hz2]; omega)
    $$ Hc HF [Hs] Hos [HFe] [HM] [HB] Hbn Hd
  · rw [hz2]; iexact Hs
  · rw [hz10]; iexact HFe
  · rw [hz11]; iexact HM
  · simp only [strsAt]; isplitl [HB]; · iexact HB
    iempintro
  iintro %os1 %x1 %f1 %⟨hc1, -, hs1⟩ HL Hos ⟨%fd, %u, %af, %pos, %hfd, HFe⟩ HB HSs Hbn Hd
  have h12 : x1 2 = y 2 := by rw [hc1 2 (by decide), hz2]
  have h10 : x1 0 = 0 := by rw [hc1 0 (by decide), hz0]
  have h13 : x1 3 = gpAddr := by rw [hc1 3 (by decide), ← hz]; sl_simp; exact hgp
  rw [show z 1 &&& 18446744073709551614#64 = &main+0x2a4#64 by rw [← hz]; sl_simp]
  sl_step Hc
  sl_step Hc
  ihave ⟨-, HL⟩ := (slots_split (a := z 2 - 1328) (b := z 2 - 80) 156 10 (by rw [hz2]; bv_omega)).1 $$ HL
  iapply libc_exit_spec (by sl_simp; try exact h10) (by sl_simp; rw [h12]; exact hsp)
    (by sl_simp; exact h13) $$ Hc [HL] Hos [Hpo Hpe HFo HFe] [HΦ]
  · sl_simp; rw [h12, ← hz2]; iexact HL
  · iexists po, pe, fo, uo, ao, fd, u, af, qo, pos
    iframe Hpo Hpe HFo
    rw [← hz10]
    iframe HFe
    ipureintro; exact ⟨ho.of_same hs1, hfd.of_same hs1, hpo, hz10 ▸ hpe⟩
  · sl_simp; iexact HΦ

include hx0 hgp hsp hsl hpm h24 hfn in
set_option maxHeartbeats 8000000 in
/-- `perror(s8); exit(1)` (`40000428`). -/
theorem mt_perr :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ perrRo pm -∗ □ cstrQ a .discard rwPerm fn -∗
      slots (y 2 - 1376) 172 -∗ rtWorld -∗ Φ 1 -∗ WP (AExpr.run ⟨&main+0x2ac#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HF #HP #HS Hs HW HΦ
  ihave ⟨%os, Hos, ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩,
    He, -, -, Hbn, Hd, -⟩ := rtWorld_open.1 $$ HW
  obtain ⟨ho, he, hpo, hpe⟩ := hout
  sl_step Hc; sl_step Hc
  sl_regs z hz
  have hz2 : z 2 = y 2 := by rw [← hz]; sl_simp
  have hz0 : z 0 = 0 := by rw [← hz]; sl_simp; try exact hx0
  have hz10 : z 10 = a := by rw [← hz]; sl_simp; exact h24
  iapply perror_spec (x := z) (pe := pe) (s := fn) (dqe := .own 1) (dqs := .discard) hz0 (by rw [hz2]; exact hsl) (by rw [hz2]; exact hsp)
    (by rw [← hz]; sl_simp; exact hgp) hpe (ps := rwPerm) rfl (by omega) pm hpm
    $$ Hc HF HP [Hs] Hos [HFe] [Hpe He Hbn Hd]
  · rw [hz2]; iexact Hs
  · iexists fe, ue, ae, qe; iframe; ipureintro; exact he
  · unfold pRest; rw [hz10]; iframe; iexact HS
  iintro %os1 %x1 %f1 %⟨hc1, -, hs1⟩ HL Hos ⟨%fd, %u, %af, %pos, %hfd, HFe⟩ ⟨Hpe, -, -, -, -⟩
  have h12 : x1 2 = y 2 := by rw [hc1 2 (by decide), hz2]
  have h10 : x1 0 = 0 := by rw [hc1 0 (by decide), hz0]
  have h13 : x1 3 = gpAddr := by rw [hc1 3 (by decide), ← hz]; sl_simp; exact hgp
  rw [show z 1 &&& 18446744073709551614#64 = &main+0x2b4#64 by rw [← hz]; sl_simp]
  sl_step Hc
  sl_step Hc
  ihave ⟨-, HL⟩ := (slots_split (a := z 2 - 1376) (b := z 2 - 80) 162 10 (by rw [hz2]; bv_omega)).1 $$ HL
  iapply libc_exit_spec (by sl_simp; try exact h10) (by sl_simp; rw [h12]; exact hsp)
    (by sl_simp; exact h13) $$ Hc [HL] Hos [Hpo Hpe HFo HFe] [HΦ]
  · sl_simp; rw [h12, ← hz2]; iexact HL
  · iexists po, pe, fo, uo, ao, fd, u, af, qo, pos
    iframe
    ipureintro; exact ⟨ho.of_same hs1, hfd.of_same hs1, hpo, hpe⟩
  · sl_simp; iexact HΦ

end err

/-! ## The bytecode compiler -/

/-- `cur_filename` and `cur_line`, used only by the compiler. -/
def cpVars : IP := iprop(word8 &cur_filename#64 ∗ ∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w)

/-- The native stack `compile_program` may use (a bound its proof establishes). -/
def cpW : Nat := 2000000

/-- The specification of `compile_program(src, fname)` (`40004208`) (proven as `cp_spec`): given the
NUL-terminated source `bs` (which it may keep), it returns a value it is safe to call (or exits
on a syntax error). -/
def CP : IP := iprop(□ ∀ (x f : Nat → BitVec 64) (Φ : Byte → IP) (pm : Perm) (ob bs fname : List Byte),
  ⌜x 0 = 0 ∧ x 3 = gpAddr ∧ (x 2).toNat % 16 = 0 ∧ 8 * cpW ≤ (x 2).toNat ∧ ob.length = 16 ∧
    ob.getD 14 0 = 0 ∧ bs.length ≤ 2 ^ 30 ∧ fname.length < 2 ^ 38 ∧ x 11 ≠ 0 ∧ 0 < (x 10).toNat ∧
    (x 10).toNat + bs.length < 2 ^ 64⌝ -∗
  □ rtCtx pm -∗ □ Φ 1 -∗ □ bytesQ optA .discard rwPerm ob -∗ □ cstrQ (x 11) .discard rwPerm fname -∗
  bytesAt (x 10) rwPerm (bs ++ [0]) -∗ cpVars -∗ slots (x 2 - BitVec.ofNat 64 (8 * cpW)) cpW -∗
  rtWorld -∗ globalsInv -∗
  (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ □ valOk (objTag ||| x' 10) -∗
    slots (x 2 - BitVec.ofNat 64 (8 * cpW)) cpW -∗ rtWorld -∗ globalsInv -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
  WP (AExpr.run ⟨&compile_program#64, x, f⟩) {{ Φ }})

instance : Persistent (CP (G := G) (HG := HG)) := by unfold CP; infer_instance

omit HG in
/-- Zeroed bytes as free words, the last one split off. -/
theorem zeros_slots_last (p : Addr) {n : Nat} (k : Nat) (h : n = 8 * k + 8) :
    bytesAt p rwPerm (List.replicate n 0) ⊢
      slots p k ∗ ∃ w : BitVec (8 * 8), ptsN (p + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 w := by
  subst h
  iintro HB
  ihave ⟨HB, HL⟩ := (bytesAt_replicate_add p (8 * k) 8).1 $$ HB
  ihave HB := bytes_slots k _ _ (by simp) $$ HB
  ihave HL := bytes_slots 1 _ _ (by simp) $$ HL
  ihave ⟨HL, -⟩ := slots_succ.1 $$ HL
  iframe

omit HG in
/-- Turn the fresh VM stack into what `vm_call` needs: `vm_stack_end` read-only, the stack as
free words, and `vm_stack_end ≤ 2^38`. -/
theorem mt_stack {r : ARegs} {Φ : Byte → IP} {p : Addr} {ob : List Byte}
    (hob : ob.length = 16 ∧ ob.getD 12 0 = 0 ∧ ob.getD 13 0 = 0) :
    ⊢ vmStackIs p -∗ □ bytesQ optA .discard rwPerm ob -∗
      (∀ E : Addr, ⌜p.toNat % 8 = 0 ∧ p.toNat + 0x800000 = E.toNat⌝ -∗ □ vmRo E ob -∗
        ptsN &vm_stack#64 .discard rwPerm 8 p -∗ slots p 0x100000 -∗ WP (AExpr.run r) {{ Φ }}) -∗
      WP (AExpr.run r) {{ Φ }} := by
  unfold vmStackIs mblock
  iintro ⟨Hp, HE, ⟨%hm, -, -, HB⟩⟩ #HO K
  obtain ⟨hal, h16, hlt, -⟩ := hm
  ihave ⟨HB, ⟨%w, HL⟩⟩ := zeros_slots_last p 0xfffff (by omega) $$ HB
  iapply wp_ptsN_user (n := 7) $$ HL
  iintro %hu HL
  have hu' : (p + BitVec.ofNat 64 (8 * 0xfffff)).toNat < 2 ^ 38 := hu.1
  imod ptsN_persist 8 _ _ _ $$ HE with #HE
  imod ptsN_persist 8 _ _ _ $$ Hp with #Hp
  iapply K $$ %(p + 0x800000#64) %_ [] Hp [HB HL]
  · constructor
    · omega
    · rw [BitVec.toNat_add]; simp; omega
  · unfold vmRo; isplitr
    · ipureintro; refine ⟨hob.1, hob.2.1, ?_, ?_, hob.2.2⟩ <;> rw [BitVec.toNat_add] <;>
        simp <;> rw [BitVec.toNat_add] at hu' <;> simp at hu' <;> omega
    isplitl; · iexact HE
    isplitl; · iexact HO
    rw [show p + 0x800000#64 - 0x800000#64 = p by bv_omega]; iexact Hp
  · iapply (slots_split (a := p) (b := p + BitVec.ofNat 64 (8 * 0xfffff)) 0xfffff 1 rfl).2
    iframe HB
    iapply slots_succ.2; isplitl [HL]; · iexists _; iexact HL
    iempintro

omit G in
theorem FileFd.notOut {os : OS} {fd : BitVec 32} (h : FileFd os fd) : ¬ OutFd os fd :=
  fun ⟨_, hs⟩ => h.not_out hs

/-- `rtWorld` at a given OS state. -/
abbrev rtW (os : OS) : IP := iprop(osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗
  bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld)

theorem rtW_close {os : OS} : rtW os ⊢ rtWorld := by
  iintro H; iapply rtWorld_open.2; iexists os; iexact H

/-! ## The tail of `main` -/

/-- The native stack `main` needs below its frame after the option loop. -/
def mtW : Nat := 172 + viW + cpW + vcW 0 0

/-- The return of `main`'s tail into the epilogue (`40000328`). -/
abbrev mtK (sp : Addr) (Φ : Byte → IP) : IP :=
  iprop(∀ (HG' : HeapGS) x' f', ⌜x' 0 = 0 ∧ x' 2 = sp ∧ x' 3 = gpAddr⌝ -∗
    slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW -∗ rtWorld (HG := HG') -∗ WP (AExpr.run ⟨&main+0x1ac#64, x', f'⟩) {{ Φ }})

/-- `opt`'s padding and debugging flags, all zero. -/
def optRest : IP := iprop(bytesAt &opt+0x1#64 rwPerm [0, 0, 0] ∗ bytesAt &opt+0xc#64 rwPerm [0, 0, 0, 0])

/-- The bytes of `opt`. -/
def optOb (b : BitVec (8 * 1)) (thr md : BitVec (8 * 4)) : List Byte :=
  bytesOf 1 b ++ ([0, 0, 0] ++ (bytesOf 4 thr ++ (bytesOf 4 md ++ [0, 0, 0, 0])))

omit G in
theorem optOb_ok (b : BitVec (8 * 1)) (thr md : BitVec (8 * 4)) :
    (optOb b thr md).length = 16 ∧ (optOb b thr md).getD 12 0 = 0 ∧ (optOb b thr md).getD 13 0 = 0 ∧
      (optOb b thr md).getD 14 0 = 0 := by
  simp [optOb, bytesOf]

omit HG in
theorem opt_bytes {b : BitVec (8 * 1)} {thr md : BitVec (8 * 4)} :
    ⊢ ptsN optA (.own 1) rwPerm 1 b -∗ ptsN &opt+0x4#64 (.own 1) rwPerm 4 thr -∗
      ptsN &opt+0x8#64 (.own 1) rwPerm 4 md -∗ optRest -∗ bytesAt optA rwPerm (optOb b thr md) := by
  unfold optRest optOb
  simp only [ptsN_eq_bytes]
  iintro Hb Ht Hm ⟨H1, H2⟩
  iapply (bytesQ_append _ _ _).2; isplitl [Hb]; · iexact Hb
  rw [show optA + BitVec.ofNat 64 (bytesOf 1 b).length = &opt+0x1#64 by simp; rfl]
  iapply (bytesQ_append _ _ _).2; isplitl [H1]; · iexact H1
  rw [show (&opt+0x1#64 : Addr) + BitVec.ofNat 64 [(0 : Byte), 0, 0].length = &opt+0x4#64 by rfl]
  iapply (bytesQ_append _ _ _).2; isplitl [Ht]; · iexact Ht
  rw [show (&opt+0x4#64 : Addr) + BitVec.ofNat 64 (bytesOf 4 thr).length = &opt+0x8#64 by simp]
  iapply (bytesQ_append _ _ _).2; isplitl [Hm]; · iexact Hm
  rw [show (&opt+0x8#64 : Addr) + BitVec.ofNat 64 (bytesOf 4 md).length = &opt+0xc#64 by simp]
  iexact H2

section tail
variable {sp : Addr} {Φ : Byte → IP} (hsp : sp.toNat % 16 = 0) (hsl : 8 * mtW ≤ sp.toNat)

include hsl in
omit HG in
theorem mt_top (k : Nat) (hk : k ≤ mtW) : slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW ⊣⊢
    slots (sp - BitVec.ofNat 64 (8 * mtW)) (mtW - k) ∗ slots (sp - BitVec.ofNat 64 (8 * k)) k :=
  slots_split_top k hk (by bv_omega)

include hsp hsl in
set_option maxHeartbeats 4000000 in
/-- `fflush(stdout)` (`40000320`). -/
theorem mt_fin {x f : Nat → BitVec 64} (hx0 : x 0 = 0) (hx2 : x 2 = sp) (hgp : x 3 = gpAddr) :
    ⊢ textCode -∗ slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW -∗ rtWorld -∗ mtK sp Φ -∗
      WP (AExpr.run ⟨&main+0x1a4#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hs HW K
  ihave ⟨%os, Hos, ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩,
    He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  obtain ⟨ho, he, hpo, hpe⟩ := hout
  have hm : 8 ≤ mtW := by unfold mtW; omega
  ihave ⟨Hs, H8⟩ := (slots_split_top (a := sp - BitVec.ofNat 64 (8 * mtW)) (b := sp - 64) 8 hm
    (by unfold mtW at hsl ⊢; bv_omega)).1 $$ Hs
  sl_step Hc with Hpo
  sl_step Hc
  sl_regs z hz
  have hz2 : z 2 = sp := by rw [← hz]; sl_simp; exact hx2
  iapply fflush_spec (x := z) (by rw [← hz]; sl_simp; try exact hx0) (by rw [hz2]; exact hsp)
    (by rw [← hz]; sl_simp; exact hpo) (fun _ => ho) $$ Hc [H8] Hos [HFo]
  · rw [hz2]; iexact H8
  · rw [← hz]; sl_simp; iexact HFo
  iintro %os1 %x1 %⟨hc1, hs1⟩ H8 Hos HFo
  rw [show z 1 &&& 18446744073709551614#64 = &main+0x1ac#64 by rw [← hz]; sl_simp]
  iapply K $$ %HG %x1 %f %⟨by rw [hc1 0 (by decide), ← hz]; sl_simp; try exact hx0,
    by rw [hc1 2 (by decide), hz2], by rw [hc1 3 (by decide), ← hz]; sl_simp; exact hgp⟩ [Hs H8]
  · iapply (slots_split_top (a := sp - BitVec.ofNat 64 (8 * mtW)) (b := sp - 64) 8 hm
      (by unfold mtW at hsl ⊢; bv_omega)).2
    iframe Hs; rw [hz2]; iexact H8
  iapply rtWorld_open.2; iexists os1; iframe
  iexists po, pe, fo, uo, ao, fe, ue, ae, 0, qe
  iframe
  rw [show z 10 = po by rw [← hz]; sl_simp]; iframe
  ipureintro; exact ⟨ho.of_same hs1, he.of_same hs1, hpo, hpe⟩

include hsp hsl in
set_option maxHeartbeats 4000000 in
/-- `vm_call(script | objTag, vm_stack, 0)` (`40000308`). -/
theorem mt_call {x f : Nat → BitVec 64} {pm : Perm} {p E : Addr} {ob : List Byte}
    (hx0 : x 0 = 0) (hx2 : x 2 = sp) (hgp : x 3 = gpAddr) (hp : p.toNat % 8 = 0)
    (hE : p.toNat + 0x800000 = E.toNat) :
    ⊢ □ VC -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗ □ vmRo E ob -∗ □ valOk (objTag ||| x 10) -∗
      ptsN &vm_stack#64 .discard rwPerm 8 p -∗ slots p 0x100000 -∗
      slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW -∗ vmWorld 0 0 -∗ mtK sp Φ -∗
      WP (AExpr.run ⟨&main+0x18c#64, x, f⟩) {{ Φ }} := by
  iintro #HV #HC #HΦ #HR #Hv Hp Hk Hs HW K
  ihave #Hc := rtCtx_text $$ HC
  have hm : vcW 0 0 ≤ mtW := by unfold mtW; omega
  ihave ⟨Hs, Hv8⟩ := (slots_split_top (a := sp - BitVec.ofNat 64 (8 * mtW))
    (b := sp - BitVec.ofNat 64 (8 * vcW 0 0)) (vcW 0 0) hm (by unfold mtW at hsl ⊢; bv_omega)).1 $$ Hs
  sl_step Hc with Hp
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have hz2 : z 2 = sp := by rw [← hz]; sl_simp; exact hx2
  have hz10 : z 10 = objTag ||| x 10 := by
    rw [← hz]; sl_simp; unfold objTag; rw [BitVec.or_comm]; rfl
  have hz11 : z 11 = p := by rw [← hz]; sl_simp
  unfold VC
  iapply HV $$ %HG %z %f %0 %0 %0x100000 %Φ %pm %E %ob %([] : List (BitVec 64)) %_ HC [] HR [] [] [Hk] [Hv8] HW
  · refine ⟨by rw [← hz]; sl_simp; try exact hx0, by rw [← hz]; sl_simp; exact hgp,
      by rw [hz2]; exact hsp, by rw [hz2]; unfold mtW at hsl; omega, by omega, by omega,
      by rw [← hz]; sl_simp; rfl, by decide, by rw [hz11]; exact hp, by rw [hz11]; simp; omega⟩
  · iexact HΦ
  · rw [hz10]; iexact Hv
  · simp only [vstk]; iempintro
  · rw [hz11]; simp only [List.length_nil, Nat.mul_zero]
    rw [show p + BitVec.ofNat 64 0 = p by simp]; iexact Hk
  · rw [hz2]; iexact Hv8
  unfold vcKR
  iexists p, []
  isplitl []; · ipureintro; exact ⟨hp, by rw [hz11]; simp, by simp⟩
  isplitl []; · simp only [vstk]; iempintro
  unfold vcK
  iintro %HG1 %x1 %f1 %⟨hc1, -⟩ - - - - Hv8 ⟨HW, -, -, -⟩
  rw [show z 1 &&& 18446744073709551614#64 = &main+0x1a4#64 by rw [← hz]; sl_simp]
  iapply mt_fin (HG := HG1) hsp hsl (x := x1) (f := f1) (by rw [hc1 0 (by decide), ← hz]; sl_simp; try exact hx0)
    (by rw [hc1 2 (by decide), hz2]) (by rw [hc1 3 (by decide), ← hz]; sl_simp; exact hgp)
    $$ Hc [Hs Hv8] HW K
  iapply (slots_split_top (a := sp - BitVec.ofNat 64 (8 * mtW))
    (b := sp - BitVec.ofNat 64 (8 * vcW 0 0)) (vcW 0 0) hm (by unfold mtW at hsl ⊢; bv_omega)).2
  iframe Hs; rw [hz2]; iexact Hv8

include hsp hsl in
/-- `mt_big` from the tail's state. -/
theorem mt_bigT {y f : Nat → BitVec 64} {pm : Perm} {fn : List Byte} {os : OS}
    (hy0 : y 0 = 0) (hy2 : y 2 = sp) (hy3 : y 3 = gpAddr) (ha : y 24 ≠ 0) (hfn : fn.length < 2 ^ 38) :
    ⊢ □ rtCtx pm -∗ □ cstrQ (y 24) .discard rwPerm fn -∗ □ Φ 1 -∗
      slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW -∗ rtW os -∗
      WP (AExpr.run ⟨&main+0x290#64, y, f⟩) {{ Φ }} := by
  iintro #HC #HS #HΦ Hs HW
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, #HFm, -, #HI⟩ := rtCtx_open $$ HC
  ihave ⟨-, H172⟩ := (mt_top hsl 172 (by unfold mtW; omega)).1 $$ Hs
  iapply mt_big (a := y 24) hy0 hy3 (by rw [hy2]; exact hsp) (by rw [hy2]; unfold mtW at hsl; omega)
    hpm rfl ha hfn $$ Hc HFm HI HS [H172] [HW] HΦ
  · iapply slots_mv (by rw [hy2]; rfl) $$ H172
  · iapply rtW_close $$ HW

include hsp hsl in
/-- `mt_perr` from the tail's state. -/
theorem mt_perrT {y f : Nat → BitVec 64} {pm : Perm} {fn : List Byte} {os : OS}
    (hy0 : y 0 = 0) (hy2 : y 2 = sp) (hy3 : y 3 = gpAddr) (hfn : fn.length < 2 ^ 38) :
    ⊢ □ rtCtx pm -∗ □ perrRo pm -∗ □ cstrQ (y 24) .discard rwPerm fn -∗ □ Φ 1 -∗
      slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW -∗ rtW os -∗
      WP (AExpr.run ⟨&main+0x2ac#64, y, f⟩) {{ Φ }} := by
  iintro #HC #HE #HS #HΦ Hs HW
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, #HFm, -, -⟩ := rtCtx_open $$ HC
  ihave ⟨-, H172⟩ := (mt_top hsl 172 (by unfold mtW; omega)).1 $$ Hs
  iapply mt_perr (a := y 24) hy0 hy3 (by rw [hy2]; exact hsp) (by rw [hy2]; unfold mtW at hsl; omega)
    hpm rfl hfn $$ Hc HFm HE HS [H172] [HW] HΦ
  · iapply slots_mv (by rw [hy2]; rfl) $$ H172
  · iapply rtW_close $$ HW

include hsp hsl in
set_option maxHeartbeats 16000000 in
/-- Read the script, compile it, and run it (`400002cc`). -/
theorem mt_comp {x f : Nat → BitVec 64} {pm : Perm} {p : Addr} {ob fn : List Byte} {os : OS}
    {fd u af : BitVec 32}
    (hx0 : x 0 = 0) (hx2 : x 2 = sp) (hgp : x 3 = gpAddr) (hn : (x 8).toNat ≤ &__ehdr_start)
    (hfn : fn.length < 2 ^ 38) (ha : x 24 ≠ 0)
    (hob : ob.length = 16 ∧ ob.getD 12 0 = 0 ∧ ob.getD 13 0 = 0 ∧ ob.getD 14 0 = 0)
    (hfd : FileFd os fd) :
    ⊢ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗ □ perrRo pm -∗
      □ cstrQ (x 24) .discard rwPerm fn -∗ □ bytesQ optA .discard rwPerm ob -∗ vmStackIs p -∗
      fileAt (x 9) fd u af 0 -∗ rtW os -∗ globalsInv -∗ cpVars -∗ joinSt 0 -∗ cdIs 0 -∗
      slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW -∗ mtK sp Φ -∗
      WP (AExpr.run ⟨&main+0x150#64, x, f⟩) {{ Φ }} := by
  iintro #HV #HP #HC #HΦ #HE #HS #HO Hvs HF ⟨Hos, HSt, He, HA, HH, Hbn, Hd, Hsd⟩ HG Hcp HJ Hcd Hs K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, #HFm, #HR, -⟩ := rtCtx_open $$ HC
  ihave HΦ1 : □ Φ 1 $$ []
  · imodintro; iapply HΦ
  icases HΦ1 with #HΦ1
  iapply mt_stack ⟨hob.1, hob.2.1, hob.2.2.1⟩ $$ Hvs HO
  iintro %E %⟨hp8, hE⟩ #HVR Hp Hk
  -- xmalloc(n + 1)
  ihave ⟨Hs, H18⟩ := (mt_top hsl 18 (by unfold mtW; omega)).1 $$ Hs
  sl_step Hc; sl_step Hc
  sl_regs z hz
  have hz2 : z 2 = sp := by rw [← hz]; sl_simp; exact hx2
  have hxs : xmSize (z 10) = (x 8).toNat + 1 := by
    have : z 10 = x 8 + 1 := by rw [← hz]; sl_simp; rfl
    rw [this]; unfold xmSize; rw [if_neg (by bv_omega)]; bv_omega
  iapply xmalloc_spec (x := z) (by rw [← hz]; sl_simp; try exact hx0) (by rw [← hz]; sl_simp; exact hgp)
    (by rw [hz2]; exact hsp) hpm $$ Hc HR HΦ1 [H18] Hos HSt He HA
  · iapply slots_mv (by rw [hz2]; rfl) $$ H18
  iintro %x1 %hc1 Hm HA H18 Hos HSt He
  rw [hxs]
  ihave Hs := (mt_top hsl 18 (by unfold mtW; omega)).2 $$ [Hs H18]
  · iframe Hs; iapply slots_mv (by rw [hz2]; rfl) $$ H18
  unfold mblock
  ihave ⟨%hmb, -, -, HB⟩ := Hm
  ihave ⟨HB, H1⟩ := (bytesAt_replicate_add (x1 10) (x 8).toNat 1).1 $$ HB
  rw [show z 1 &&& 18446744073709551614#64 = &main+0x158#64 by rw [← hz]; sl_simp]
  -- fread(buf, 1, n, fp)
  ihave ⟨Hs, H8⟩ := (mt_top hsl 8 (by unfold mtW; omega)).1 $$ Hs
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs y hy
  have hy2 : y 2 = sp := by rw [← hy]; sl_simp; rw [hc1 2 (by decide), hz2]
  have hy0 : y 0 = 0 := by rw [← hy]; sl_simp; rw [hc1 0 (by decide), ← hz]; sl_simp; try exact hx0
  have hy3 : y 3 = gpAddr := by rw [← hy]; sl_simp; rw [hc1 3 (by decide), ← hz]; sl_simp; exact hgp
  have hy13 : y 13 = x 9 := by rw [← hy]; sl_simp; rw [hc1 9 (by decide), ← hz]; sl_simp
  have hy10 : y 10 = x1 10 := by rw [← hy]; sl_simp
  have hy11 : y 11 = 1 := by
    rw [← hy]; sl_simp; rw [hc1 0 (by decide), ← hz]; sl_simp; (try rw [hx0]); rfl
  have hy12 : y 12 = x 8 := by rw [← hy]; sl_simp; rw [hc1 8 (by decide), ← hz]; sl_simp
  iapply fread_spec (x := y) (p := rwPerm) (bs := List.replicate (x 8).toNat 0) hy0 (by rw [hy2]; exact hsp) hy3 rfl
    (by rw [hy11, hy12]; simp) (by rw [hy11, hy12]; simp; omega) hfd $$ Hc [H8] Hos He [HF] [HB]
  · iapply slots_mv (by rw [hy2]; rfl) $$ H8
  · rw [hy13]; iexact HF
  · rw [hy10]; iexact HB
  iintro %os1 %w %bs' %⟨hc2, hsk, hbl⟩ H8 Hos He HF HB
  rw [show y 1 &&& 18446744073709551614#64 = &main+0x16c#64 by rw [← hy]; sl_simp]
  have hw : ∀ j, j ∉ callerSaved → w j = y j := hc2
  ihave HSt := stdStreams_only hsk.1 hfd.notOut $$ HSt
  ihave Hs := (mt_top hsl 8 (by unfold mtW; omega)).2 $$ [Hs H8]
  · iframe Hs; iapply slots_mv (by rw [hy2]; rfl) $$ H8
  sl_step Hc
  have hw2 : w 2 = sp := by rw [hw 2 (by decide), hy2]
  have hw24 : w 24 = x 24 := by
    rw [hw 24 (by decide), ← hy]; sl_simp; rw [hc1 24 (by decide), ← hz]; sl_simp
  sl_cases hne
  · ihave ⟨Hs, H172⟩ := (mt_top hsl 172 (by unfold mtW; omega)).1 $$ Hs
    iapply mt_perr (y := w) (a := x 24) (fn := fn) (by rw [hw 0 (by decide), hy0])
      (by rw [hw 3 (by decide), hy3]) (by rw [hw2]; exact hsp) (by rw [hw2]; unfold mtW at hsl; omega)
      hpm hw24 hfn $$ Hc HFm HE HS [H172] [Hos HSt He HA HH Hbn Hd Hsd] HΦ1
    · iapply slots_mv (by rw [hw2]; rfl) $$ H172
    · iapply (rtW_close (os := os1)); unfold rtW; iframe
  have hw18 : w 18 = x1 10 := by rw [hw 18 (by decide), ← hy]; sl_simp
  have hw8 : w 8 = x 8 := by
    rw [hw 8 (by decide), ← hy]; sl_simp; rw [hc1 8 (by decide), ← hz]; sl_simp
  ihave H1 := (show bytesAt (x1 10 + BitVec.ofNat 64 (x 8).toNat) rwPerm (List.replicate 1 0) ⊢
    (w 18 + w 8) ↦ₘ ⟨rwPerm, 0#8⟩ from by
      rw [hw18, hw8, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact bytesAt_one.1) $$ H1
  sl_step Hc
  sl_step Hc with H1
  sl_step Hc; sl_step Hc
  sl_regs v hv
  have hv2 : v 2 = sp := by rw [← hv]; sl_simp; exact hw2
  have hv0 : v 0 = 0 := by rw [← hv]; sl_simp; rw [hw 0 (by decide), hy0]
  have hv3 : v 3 = gpAddr := by rw [← hv]; sl_simp; rw [hw 3 (by decide), hy3]
  have hv10 : v 10 = y 13 := by
    rw [← hv]; sl_simp; rw [hw 9 (by decide), hy13, ← hy]; sl_simp; rw [hc1 9 (by decide), ← hz]; sl_simp
  ihave ⟨Hs, H8⟩ := (mt_top hsl 8 (by unfold mtW; omega)).1 $$ Hs
  iapply fclose_spec (x := v) hv0 (by rw [hv2]; exact hsp) hv3 $$ Hc [H8] Hos He [HF]
  · iapply slots_mv (by rw [hv2]; rfl) $$ H8
  · rw [hv10]; iexact HF
  iintro %os2 %x3 %⟨hc3, ho2⟩ H8 Hos He -
  ihave HSt := stdStreams_only ho2 hsk.2.notOut $$ HSt
  ihave Hs := (mt_top hsl 8 (by unfold mtW; omega)).2 $$ [Hs H8]
  · iframe Hs; iapply slots_mv (by rw [hv2]; rfl) $$ H8
  rw [show v 1 &&& 18446744073709551614#64 = &main+0x180#64 by rw [← hv]; sl_simp]
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs q hq
  have hq2 : q 2 = sp := by rw [← hq]; sl_simp; rw [hc3 2 (by decide), hv2]
  have hq0 : q 0 = 0 := by rw [← hq]; sl_simp; rw [hc3 0 (by decide), hv0]
  have hq3 : q 3 = gpAddr := by rw [← hq]; sl_simp; rw [hc3 3 (by decide), hv3]
  have hq10 : q 10 = x1 10 := by
    rw [← hq]; sl_simp; rw [hc3 18 (by decide), ← hv]; sl_simp; exact hw18
  have hq11 : q 11 = x 24 := by
    rw [← hq]; sl_simp; rw [hc3 24 (by decide), ← hv]; sl_simp; exact hw24
  ihave ⟨Hs, Hcs⟩ := (mt_top hsl cpW (by unfold mtW; omega)).1 $$ Hs
  unfold CP
  iapply HP $$ %q %f %Φ %pm %ob %bs' %fn %_ HC HΦ1 HO [] [HB H1] Hcp [Hcs]
    [Hos HSt He HA HH Hbn Hd Hsd] HG
  · refine ⟨hq0, hq3, by rw [hq2]; exact hsp, by rw [hq2]; unfold mtW at hsl; omega, hob.1, hob.2.2.2,
      by rw [hbl]; simp; omega, hfn, by rw [hq11]; exact ha, by rw [hq10]; simp only [List.length_replicate] at hmb; omega,
      by rw [hq10, hbl]; simp only [List.length_replicate] at hmb ⊢; omega⟩
  · rw [hq11]; iexact HS
  · rw [hq10, ← hy10]; iapply (bytesQ_append bs' [0] (y 10)).2; iframe HB
    iapply bytesAt_one.2
    rw [hbl, List.length_replicate, BitVec.ofNat_toNat, BitVec.setWidth_eq, hy10, ← hw18, ← hw8]
    rw [show (0 : Byte) = BitVec.extractLsb' 0 8 (w 0) by rw [hw 0 (by decide), hy0]; rfl]
    iexact H1
  · iapply slots_mv (by rw [hq2]) $$ Hcs
  · iapply (rtW_close (os := os2)); unfold rtW; iframe
  iintro %x4 %f4 %⟨hc4, -⟩ #Hv Hcs HW HG
  rw [show q 1 &&& 18446744073709551614#64 = &main+0x18c#64 by rw [← hq]; sl_simp]
  ihave Hs := (mt_top hsl cpW (by unfold mtW; omega)).2 $$ [Hs Hcs]
  · iframe Hs; iapply slots_mv (by rw [hq2]) $$ Hcs
  iapply mt_call hsp hsl (x := x4) (f := f4) (by rw [hc4 0 (by decide), hq0])
    (by rw [hc4 2 (by decide), hq2]) (by rw [hc4 3 (by decide), hq3]) hp8 hE
    $$ HV HC HΦ HVR Hv Hp Hk Hs [HW HG HJ Hcd] K
  unfold vmWorld; iframe

include hsp hsl in
set_option maxHeartbeats 16000000 in
/-- `vm_init()`, then open the script and find its size (`40000278`). -/
theorem mt_open {x f : Nat → BitVec 64} {pm : Perm} {ob fn : List Byte} {fd0 af0 : BitVec 32}
    {pos0 : Nat} (hx0 : x 0 = 0) (hx2 : x 2 = sp) (hgp : x 3 = gpAddr) (ha : x 24 ≠ 0)
    (hfn : fn.length < 2 ^ 38)
    (hob : ob.length = 16 ∧ ob.getD 12 0 = 0 ∧ ob.getD 13 0 = 0 ∧ ob.getD 14 0 = 0) :
    ⊢ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗ □ perrRo pm -∗
      □ cstrQ (x 24) .discard rwPerm fn -∗ □ bytesQ optA .discard rwPerm ob -∗ vmVars -∗
      fileAt fopenSlot fd0 0 af0 pos0 -∗ rtWorld -∗ globalsInv -∗ cpVars -∗ joinSt 0 -∗ cdIs 0 -∗
      slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW -∗ mtK sp Φ -∗
      WP (AExpr.run ⟨&main+0xfc#64, x, f⟩) {{ Φ }} := by
  iintro #HV #HP #HC #HΦ #HE #HS #HO Hvv HF HW HG Hcp HJ Hcd Hs K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, #HFm, #HR, #HI⟩ := rtCtx_open $$ HC
  ihave HΦ1 : □ Φ 1 $$ []
  · imodintro; iapply HΦ
  icases HΦ1 with #HΦ1
  -- vm_init()
  ihave ⟨Hs, Hin⟩ := (mt_top hsl viW (by unfold mtW; omega)).1 $$ Hs
  sl_step Hc
  sl_regs z hz
  have hz2 : z 2 = sp := by rw [← hz]; sl_simp; exact hx2
  iapply vm_init_spec (x := z) (by rw [← hz]; sl_simp; try exact hx0) (by rw [← hz]; sl_simp; exact hgp)
    (by rw [hz2]; exact hsp) (by rw [hz2]; simp only [mtW, viW] at hsl ⊢; omega) $$ HC HΦ1 [Hin] Hvv HG HW
  · iapply slots_mv (by rw [hz2]) $$ Hin
  iintro %x1 %p %hc1 Hin Hvs HG HW
  ihave Hs := (mt_top hsl viW (by unfold mtW; omega)).2 $$ [Hs Hin]
  · iframe Hs; iapply slots_mv (by rw [hz2]) $$ Hin
  rw [show z 1 &&& 18446744073709551614#64 = &main+0x100#64 by rw [← hz]; sl_simp]
  have hx1 : ∀ j, j ∉ callerSaved → j ≠ 1 → x1 j = x j := fun j hj h1 => by
    rw [hc1 j hj, ← hz]; simp [updX, h1]
  -- fopen(path, "rb")
  ihave ⟨%os, Hos, HSt, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave #Hr := ro_cstr (pm := pm) 5332 [114] &"r"#64 rfl (by decide +kernel) (by decide)
    (by decide) $$ HI
  ihave #Hrb := ro_cstr (pm := pm) 2932 [114, 98] &"rb"#64 rfl (by decide +kernel) (by decide)
    (by decide) $$ HI
  ihave ⟨Hs, H6⟩ := (mt_top hsl 6 (by unfold mtW; omega)).1 $$ Hs
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs y hy
  have hy2 : y 2 = sp := by rw [← hy]; sl_simp; rw [hx1 2 (by decide) (by decide), hx2]
  have hy0 : y 0 = 0 := by rw [← hy]; sl_simp; rw [hx1 0 (by decide) (by decide), hx0]
  have hy3 : y 3 = gpAddr := by rw [← hy]; sl_simp; rw [hx1 3 (by decide) (by decide), hgp]
  have hy24 : y 24 = x 24 := by rw [← hy]; sl_simp; rw [hx1 24 (by decide) (by decide)]
  iapply fopen_spec (x := y) (os := os) (fd0 := fd0) (af0 := af0) (pos0 := pos0) (dqp := .discard)
    (dqm := .discard) (pp := rwPerm) (pm := pm) (sp := fn) (sm := [114, 98]) (Φ := Φ) hy0
    (by rw [hy2]; exact hsp) hy3 rfl hpm hpm hpm $$ Hc Hr Hrb [H6] Hos He [] [] HF
  · iapply slots_mv (by rw [hy2]; rfl) $$ H6
  · rw [show y 10 = x 24 by rw [← hy]; sl_simp; rw [hx1 24 (by decide) (by decide)]]; iexact HS
  · rw [show y 11 = &"rb"#64 by rw [← hy]; sl_simp]; iexact Hrb
  iintro %os1 %x2 %hc2 H6 Hos He - - Hres
  ihave Hs := (mt_top hsl 6 (by unfold mtW; omega)).2 $$ [Hs H6]
  · iframe Hs; iapply slots_mv (by rw [hy2]; rfl) $$ H6
  rw [show y 1 &&& 18446744073709551614#64 = &main+0x110#64 by rw [← hy]; sl_simp]
  have hx2' : ∀ j, j ∉ callerSaved → x2 j = y j := hc2
  sl_step Hc
  sl_regs w hw
  have hw0 : w 0 = 0 := by rw [← hw]; sl_simp; rw [hx2' 0 (by decide), hy0]
  have hw2 : w 2 = sp := by rw [← hw]; sl_simp; rw [hx2' 2 (by decide), hy2]
  have hw3 : w 3 = gpAddr := by rw [← hw]; sl_simp; rw [hx2' 3 (by decide), hy3]
  have hw24 : w 24 = x 24 := by rw [← hw]; sl_simp; rw [hx2' 24 (by decide), hy24]
  have hw10 : w 10 = x2 10 := by rw [← hw]; sl_simp
  have hw9 : w 9 = x2 10 := by rw [← hw]; sl_simp
  sl_step Hc
  sl_cases h0
  · icases Hres with (⟨%⟨hv, hos⟩, -⟩ | ⟨%fd, %⟨hv, -⟩, -⟩)
    · subst hos
      iapply mt_perrT hsp hsl (y := w) (fn := fn) (os := os1) hw0 hw2 hw3 hfn $$ HC HE [] HΦ1 Hs
        [Hos HSt He HA HH Hbn Hd Hsd]
      · rw [hw24]; iexact HS
      · unfold rtW; iframe
    · exfalso; rw [hw10, hv] at h0; exact absurd h0 (by decide)
  icases Hres with (⟨%⟨hv, -⟩, -⟩ | ⟨%fd, %⟨hv, hop⟩, HF⟩)
  · exfalso; rw [hw10, hv] at h0; exact h0 rfl
  have hn0 : ¬ OutFd os fd := fun ⟨_, hs⟩ => by rw [hop.2] at hs; cases hs
  ihave HSt := stdStreams_only hop.1.1 hn0 $$ HSt
  -- fseek(fp, 0, SEEK_END)
  ihave ⟨Hs, H10⟩ := (mt_top hsl 10 (by unfold mtW; omega)).1 $$ Hs
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs v hv'
  have hv2 : v 2 = sp := by rw [← hv']; sl_simp; exact hw2
  have hv0 : v 0 = 0 := by rw [← hv']; sl_simp; try exact hw0
  have hv3 : v 3 = gpAddr := by rw [← hv']; sl_simp; exact hw3
  have hv24 : v 24 = x 24 := by rw [← hv']; sl_simp; exact hw24
  have hv9 : v 9 = fopenSlot := by rw [← hv']; sl_simp; rw [hw9, hv]
  have hv10 : v 10 = fopenSlot := by rw [← hv']; sl_simp; rw [hw10, hv]
  iapply fseek_spec (x := v) hv0 (by rw [hv2]; exact hsp) hv3 hop.1.2 $$ Hc [H10] Hos He [HF]
  · iapply slots_mv (by rw [hv2]; rfl) $$ H10
  · rw [hv10]; iexact HF
  iintro %os2 %x3 %⟨hc3, hsk2⟩ H10 Hos He HF
  ihave HSt := stdStreams_only hsk2.1 hop.1.2.notOut $$ HSt
  ihave Hs := (mt_top hsl 10 (by unfold mtW; omega)).2 $$ [Hs H10]
  · iframe Hs; iapply slots_mv (by rw [hv2]; rfl) $$ H10
  rw [show v 1 &&& 18446744073709551614#64 = &main+0x124#64 by rw [← hv']; sl_simp]
  have h30 : x3 0 = 0 := by rw [hc3 0 (by decide), hv0]
  have h32 : x3 2 = sp := by rw [hc3 2 (by decide), hv2]
  have h33 : x3 3 = gpAddr := by rw [hc3 3 (by decide), hv3]
  have h324 : x3 24 = x 24 := by rw [hc3 24 (by decide), hv24]
  have h39 : x3 9 = fopenSlot := by rw [hc3 9 (by decide), hv9]
  sl_step Hc
  sl_cases h1
  · iapply mt_bigT hsp hsl (y := x3) (fn := fn) (os := os2) h30 h32 h33 (by rw [h324]; exact ha) hfn
      $$ HC [] HΦ1 Hs [Hos HSt He HA HH Hbn Hd Hsd]
    · rw [h324]; iexact HS
    · unfold rtW; iframe
  -- ftell(fp)
  ihave ⟨Hs, H2⟩ := (mt_top hsl 2 (by unfold mtW; omega)).1 $$ Hs
  sl_step Hc; sl_step Hc
  sl_regs u hu
  have hu2 : u 2 = sp := by rw [← hu]; sl_simp; exact h32
  have hu0 : u 0 = 0 := by rw [← hu]; sl_simp; try exact h30
  have hu3 : u 3 = gpAddr := by rw [← hu]; sl_simp; exact h33
  have hu24 : u 24 = x 24 := by rw [← hu]; sl_simp; exact h324
  have hu9 : u 9 = fopenSlot := by rw [← hu]; sl_simp; exact h39
  have hu10 : u 10 = fopenSlot := by rw [← hu]; sl_simp; exact h39
  iapply ftell_spec (x := u) hu0 (by rw [hu2]; exact hsp) hu3 hsk2.2 $$ Hc [H2] Hos He [HF]
  · iapply slots_mv (by rw [hu2]; rfl) $$ H2
  · rw [hu10, ← hv10]; iexact HF
  iintro %os3 %x4 %⟨hc4, hsk3⟩ H2 Hos He HF
  ihave HSt := stdStreams_only hsk3.1 hsk2.2.notOut $$ HSt
  ihave Hs := (mt_top hsl 2 (by unfold mtW; omega)).2 $$ [Hs H2]
  · iframe Hs; iapply slots_mv (by rw [hu2]; rfl) $$ H2
  rw [show u 1 &&& 18446744073709551614#64 = &main+0x130#64 by rw [← hu]; sl_simp]
  sl_step Hc; sl_step Hc
  sl_regs t ht
  have ht0 : t 0 = 0 := by rw [← ht]; sl_simp; rw [hc4 0 (by decide), hu0]
  have ht2 : t 2 = sp := by rw [← ht]; sl_simp; rw [hc4 2 (by decide), hu2]
  have ht3 : t 3 = gpAddr := by rw [← ht]; sl_simp; rw [hc4 3 (by decide), hu3]
  have ht24 : t 24 = x 24 := by rw [← ht]; sl_simp; rw [hc4 24 (by decide), hu24]
  have ht9 : t 9 = fopenSlot := by rw [← ht]; sl_simp; rw [hc4 9 (by decide), hu9]
  have ht8 : t 8 = t 10 := by rw [← ht]; sl_simp
  have ht15 : t 15 = &__ehdr_start#64 := by rw [← ht]; sl_simp
  sl_step Hc
  sl_cases h2
  · iapply mt_bigT hsp hsl (y := t) (fn := fn) (os := os3) ht0 ht2 ht3 (by rw [ht24]; exact ha) hfn
      $$ HC [] HΦ1 Hs [Hos HSt He HA HH Hbn Hd Hsd]
    · rw [ht24]; iexact HS
    · unfold rtW; iframe
  have hn : (t 8).toNat ≤ &__ehdr_start := by
    rw [ht8]; rw [ht15] at h2; simp [BitVec.lt_def] at h2; omega
  -- fseek(fp, 0, SEEK_SET)
  ihave ⟨Hs, H10⟩ := (mt_top hsl 10 (by unfold mtW; omega)).1 $$ Hs
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs q hq
  have hq2 : q 2 = sp := by rw [← hq]; sl_simp; exact ht2
  have hq0 : q 0 = 0 := by rw [← hq]; sl_simp; try exact ht0
  have hq3 : q 3 = gpAddr := by rw [← hq]; sl_simp; exact ht3
  have hq24 : q 24 = x 24 := by rw [← hq]; sl_simp; exact ht24
  have hq9 : q 9 = fopenSlot := by rw [← hq]; sl_simp; exact ht9
  have hq10 : q 10 = fopenSlot := by rw [← hq]; sl_simp; exact ht9
  have hq8 : q 8 = t 8 := by rw [← hq]; sl_simp
  iapply fseek_spec (x := q) hq0 (by rw [hq2]; exact hsp) hq3 hsk3.2 $$ Hc [H10] Hos He [HF]
  · iapply slots_mv (by rw [hq2]; rfl) $$ H10
  · rw [hq10, ← hu10]; iexact HF
  iintro %os4 %x5 %⟨hc5, hsk4⟩ H10 Hos He HF
  ihave HSt := stdStreams_only hsk4.1 hsk3.2.notOut $$ HSt
  ihave Hs := (mt_top hsl 10 (by unfold mtW; omega)).2 $$ [Hs H10]
  · iframe Hs; iapply slots_mv (by rw [hq2]; rfl) $$ H10
  rw [show q 1 &&& 18446744073709551614#64 = &main+0x14c#64 by rw [← hq]; sl_simp]
  have h50 : x5 0 = 0 := by rw [hc5 0 (by decide), hq0]
  have h52 : x5 2 = sp := by rw [hc5 2 (by decide), hq2]
  have h53 : x5 3 = gpAddr := by rw [hc5 3 (by decide), hq3]
  have h524 : x5 24 = x 24 := by rw [hc5 24 (by decide), hq24]
  have h59 : x5 9 = fopenSlot := by rw [hc5 9 (by decide), hq9]
  have h58 : x5 8 = t 8 := by rw [hc5 8 (by decide), hq8]
  sl_step Hc
  sl_cases h3
  · iapply mt_bigT hsp hsl (y := x5) (fn := fn) (os := os4) h50 h52 h53 (by rw [h524]; exact ha) hfn
      $$ HC [] HΦ1 Hs [Hos HSt He HA HH Hbn Hd Hsd]
    · rw [h524]; iexact HS
    · unfold rtW; iframe
  iapply mt_comp hsp hsl (x := x5) (os := os4) h50 h52 h53 (by rw [h58]; exact hn) hfn (by rw [h524]; exact ha) hob hsk4.2
    $$ HV HP HC HΦ HE [] HO Hvs [HF] [Hos HSt He HA HH Hbn Hd Hsd] HG Hcp HJ Hcd Hs K
  · rw [h524]; iexact HS
  · rw [h59, ← hq10]; iexact HF
  · unfold rtW; iframe

include hsp hsl in
set_option maxHeartbeats 16000000 in
/-- After the option loop (`40000264`): `usage` without a script, else open it. -/
theorem mt_entry {y f : Nat → BitVec 64} {pm : Perm} {av : Addr} {fd0 af0 : BitVec 32} {pos0 : Nat}
    (hav : av.toNat % 8 = 0) (hst : MLSt sp av y) :
    ⊢ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗ □ perrRo pm -∗ □ argvHd av -∗ □ fileArg (y 24) -∗
      optSt -∗ optRest -∗ vmVars -∗ fileAt fopenSlot fd0 0 af0 pos0 -∗ rtWorld -∗ globalsInv -∗ cpVars -∗
      joinSt 0 -∗ cdIs 0 -∗ slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW -∗ mtK sp Φ -∗
      WP (AExpr.run ⟨&main+0xe8#64, y, f⟩) {{ Φ }} := by
  unfold fileArg
  iintro #HV #HP #HC #HΦ #HE #HH #HF Ho Hr Hvv Hfo HW HG Hcp HJ Hcd Hs K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, #HFm, #HR, #HI⟩ := rtCtx_open $$ HC
  ihave ⟨%b, %thr, %md, Hb, Ht, Hm⟩ := optSt_open $$ Ho
  icases HF with (%h0 | ⟨%fn, %⟨ha, hfn⟩, #HS⟩)
  · ihave HΦ2 : □ Φ 2 $$ []
    · imodintro; iapply HΦ
    icases HΦ2 with #HΦ2
    ihave ⟨%p, %s, #Hp, #H0⟩ := argvHd_open $$ HH
    have h26 := hst.s10
    sl_step Hc
    sl_cases hbr
    · sl_step Hc with Hp
      sl_step Hc
      sl_regs z hz
      have hz2 : z 2 = sp := by rw [← hz]; sl_simp; exact hst.sp
      ihave ⟨-, H168⟩ := (mt_top hsl 168 (by unfold mtW; omega)).1 $$ Hs
      iapply usage_spec (x := z) (s := s) (pa := rwPerm) (by subst hz; sl_simp; exact hst.x0)
        (by subst hz; sl_simp; exact hst.gp) (by rw [hz2]; exact hsp) (by rw [hz2]; unfold mtW at hsl; omega)
        hpm rfl $$ Hc HFm HI [] [H168] Ht Hm HW HΦ2
      · rw [show z 10 = p by subst hz; sl_simp]; iexact H0
      · iapply slots_mv (by rw [hz2]; rfl) $$ H168
    · exfalso; exact hbr (by rw [h0, hst.x0])
  · sl_step Hc
    sl_cases hbr
    · exfalso; exact ha (by rw [hbr, hst.x0])
    sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave Hob := opt_bytes $$ Hb Ht Hm Hr
    imod bytesQ_persist _ _ _ $$ Hob with #Hob
    sl_step Hc
    sl_cases hb
    · sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_cases h1
      · sl_regs w hw
        iapply mt_open hsp hsl (x := w) (fn := fn) (ob := optOb b thr md) (by subst hw; sl_simp; exact hst.x0)
          (by subst hw; sl_simp; exact hst.sp) (by subst hw; sl_simp; exact hst.gp)
          (by subst hw; sl_simp; exact ha) hfn (optOb_ok _ _ _) $$ HV HP HC HΦ HE [] [] Hvv Hfo HW HG Hcp HJ Hcd Hs K
        · rw [show w 24 = y 24 by subst hw; sl_simp]; iexact HS
        · iexact Hob
      · exfalso; apply h1; rw [hst.x0]; decide
    · sl_regs w hw
      iapply mt_open hsp hsl (x := w) (fn := fn) (ob := optOb b thr md) (by subst hw; sl_simp; exact hst.x0)
        (by subst hw; sl_simp; exact hst.sp) (by subst hw; sl_simp; exact hst.gp)
        (by subst hw; sl_simp; exact ha) hfn (optOb_ok _ _ _) $$ HV HP HC HΦ HE [] [] Hvv Hfo HW HG Hcp HJ Hcd Hs K
      · rw [show w 24 = y 24 by subst hw; sl_simp]; iexact HS
      · iexact Hob

end tail

end JuicySteak.Sep
