/-
`main` after the option loop (`40000264`): read the script, compile it and run it.
-/
import JuicySteak.Sep.Main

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
theorem tbF_img : (postText.drop 2748).take (tbF.length + 1) = tbF ++ [0] := by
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
      slots (y 2 - 1376) 172 -∗ rtWorld -∗ Φ 1 -∗ WP (AExpr.run ⟨0x4000040c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HF #HI #HS Hs HW HΦ
  ihave ⟨%os, Hos, ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩,
    -, -, -, Hbn, Hd, -⟩ := rtWorld_open.1 $$ HW
  obtain ⟨ho, he, hpo, hpe⟩ := hout
  ihave ⟨%h0s, HB⟩ := (show cstrQ a .discard rwPerm fn ⊢ ⌜0 ∉ fn⌝ ∗ bytesQ a .discard rwPerm (fn ++ [0])
    from by unfold cstrQ; exact .rfl) $$ HS
  ihave HM := roImg_str (pm := pm) 2748 _ tbF_img (by decide) $$ HI
  ihave ⟨-, Hs⟩ := (slots_split (a := y 2 - 1376) (b := y 2 - 1328) 6 166 (by bv_omega)).1 $$ Hs
  sl_step Hc with Hpe
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs z hz
  have hz2 : z 2 = y 2 := by rw [← hz]; sl_simp
  have hz0 : z 0 = 0 := by rw [← hz]; sl_simp; try exact hx0
  have hz11 : z 11 = 1073802032#64 := by rw [← hz]; sl_simp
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
  rw [show z 1 &&& 18446744073709551614#64 = 0x40000420#64 by rw [← hz]; sl_simp]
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
      slots (y 2 - 1376) 172 -∗ rtWorld -∗ Φ 1 -∗ WP (AExpr.run ⟨0x40000428#64, y, f⟩) {{ Φ }} := by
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
  rw [show z 1 &&& 18446744073709551614#64 = 0x40000430#64 by rw [← hz]; sl_simp]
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
def cpVars : IP := iprop(word8 0x4001e2e8#64 ∗ ∃ w : BitVec 32, ptsN 0x4001e2e0#64 (.own 1) rwPerm 4 w)

/-- The native stack `compile_program` may use (a bound to be established by its proof). -/
def cpW : Nat := 2000000

/-- The specification of `compile_program(src, fname)` (`40004208`), to be proven: given the
NUL-terminated source `bs` (which it may keep), it returns a value it is safe to call (or exits
on a syntax error). -/
def CP : IP := iprop(□ ∀ (x f : Nat → BitVec 64) (Φ : Byte → IP) (pm : Perm) (ob bs fname : List Byte),
  ⌜x 0 = 0 ∧ x 3 = gpAddr ∧ (x 2).toNat % 16 = 0 ∧ 8 * cpW ≤ (x 2).toNat ∧ ob.length = 16 ∧
    ob.getD 14 0 = 0 ∧ bs.length ≤ 2 ^ 30 ∧ fname.length < 2 ^ 38⌝ -∗
  □ rtCtx pm -∗ □ Φ 1 -∗ □ bytesQ optA .discard rwPerm ob -∗ □ cstrQ (x 11) .discard rwPerm fname -∗
  bytesAt (x 10) rwPerm (bs ++ [0]) -∗ cpVars -∗ slots (x 2 - BitVec.ofNat 64 (8 * cpW)) cpW -∗
  rtWorld -∗ globalsInv -∗
  (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ □ valOk (objTag ||| x' 10) -∗
    slots (x 2 - BitVec.ofNat 64 (8 * cpW)) cpW -∗ rtWorld -∗ globalsInv -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
  WP (AExpr.run ⟨0x40004208#64, x, f⟩) {{ Φ }})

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
        ptsN 0x4001e300#64 (.own 1) rwPerm 8 p -∗ slots p 0x100000 -∗ WP (AExpr.run r) {{ Φ }}) -∗
      WP (AExpr.run r) {{ Φ }} := by
  unfold vmStackIs mblock
  iintro ⟨Hp, HE, ⟨%hm, -, -, HB⟩⟩ #HO K
  obtain ⟨hal, h16, hlt, -⟩ := hm
  ihave ⟨HB, ⟨%w, HL⟩⟩ := zeros_slots_last p 0xfffff (by omega) $$ HB
  iapply wp_ptsN_user (n := 7) $$ HL
  iintro %hu HL
  have hu' : (p + BitVec.ofNat 64 (8 * 0xfffff)).toNat < 2 ^ 38 := hu.1
  imod ptsN_persist 8 _ _ _ $$ HE with #HE
  iapply K $$ %(p + 0x800000#64) %_ [] Hp [HB HL]
  · constructor
    · omega
    · rw [BitVec.toNat_add]; simp; omega
  · unfold vmRo; isplitr
    · ipureintro; refine ⟨hob.1, hob.2.1, ?_, ?_, hob.2.2⟩ <;> rw [BitVec.toNat_add] <;>
        simp <;> rw [BitVec.toNat_add] at hu' <;> simp at hu' <;> omega
    isplitl; · iexact HE
    iexact HO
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
def mtW : Nat := 172 + inW + cpW + vcW 0 0

/-- The return of `main`'s tail into the epilogue (`40000328`). -/
abbrev mtK (sp : Addr) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜x' 0 = 0 ∧ x' 2 = sp ∧ x' 3 = gpAddr⌝ -∗
    slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW -∗ rtWorld -∗ WP (AExpr.run ⟨0x40000328#64, x', f'⟩) {{ Φ }})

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
      WP (AExpr.run ⟨0x40000320#64, x, f⟩) {{ Φ }} := by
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
  rw [show z 1 &&& 18446744073709551614#64 = 0x40000328#64 by rw [← hz]; sl_simp]
  iapply K $$ %x1 %f %⟨by rw [hc1 0 (by decide), ← hz]; sl_simp; try exact hx0,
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
      ptsN 0x4001e300#64 (.own 1) rwPerm 8 p -∗ slots p 0x100000 -∗
      slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW -∗ vmWorld 0 0 -∗ mtK sp Φ -∗
      WP (AExpr.run ⟨0x40000308#64, x, f⟩) {{ Φ }} := by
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
  iapply HV $$ %z %f %0 %0 %0x100000 %Φ %pm %E %ob %([] : List (BitVec 64)) %_ HC [] HR [] [] [Hk] [Hv8] HW
  · refine ⟨by rw [← hz]; sl_simp; try exact hx0, by rw [← hz]; sl_simp; exact hgp,
      by rw [hz2]; exact hsp, by rw [hz2]; unfold mtW at hsl; omega, by omega, by omega,
      by rw [← hz]; sl_simp; rfl, by decide, by rw [hz11]; exact hp, by rw [hz11]; simp; omega⟩
  · iexact HΦ
  · rw [hz10]; iexact Hv
  · simp only [vstk]; iempintro
  · rw [hz11]; simp only [List.length_nil, Nat.mul_zero]
    rw [show p + BitVec.ofNat 64 0 = p by simp]; iexact Hk
  · rw [hz2]; iexact Hv8
  iintro %x1 %f1 %⟨hc1, -⟩ - - Hv8 ⟨HW, -, -, -⟩
  rw [show z 1 &&& 18446744073709551614#64 = 0x40000320#64 by rw [← hz]; sl_simp]
  iapply mt_fin hsp hsl (x := x1) (f := f1) (by rw [hc1 0 (by decide), ← hz]; sl_simp; try exact hx0)
    (by rw [hc1 2 (by decide), hz2]) (by rw [hc1 3 (by decide), ← hz]; sl_simp; exact hgp)
    $$ Hc [Hs Hv8] HW K
  iapply (slots_split_top (a := sp - BitVec.ofNat 64 (8 * mtW))
    (b := sp - BitVec.ofNat 64 (8 * vcW 0 0)) (vcW 0 0) hm (by unfold mtW at hsl ⊢; bv_omega)).2
  iframe Hs; rw [hz2]; iexact Hv8

include hsp hsl in
set_option maxHeartbeats 16000000 in
/-- Read the script, compile it, and run it (`400002cc`). -/
theorem mt_comp {x f : Nat → BitVec 64} {pm : Perm} {p : Addr} {ob fn : List Byte} {os : OS}
    {fd u af : BitVec 32}
    (hx0 : x 0 = 0) (hx2 : x 2 = sp) (hgp : x 3 = gpAddr) (hn : (x 8).toNat ≤ 0x40000000)
    (hfn : fn.length < 2 ^ 38)
    (hob : ob.length = 16 ∧ ob.getD 12 0 = 0 ∧ ob.getD 13 0 = 0 ∧ ob.getD 14 0 = 0)
    (hfd : FileFd os fd) :
    ⊢ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗ □ perrRo pm -∗
      □ cstrQ (x 24) .discard rwPerm fn -∗ □ bytesQ optA .discard rwPerm ob -∗ vmStackIs p -∗
      fileAt (x 9) fd u af 0 -∗ rtW os -∗ globalsInv -∗ cpVars -∗ joinSt 0 -∗ cdIs 0 -∗
      slots (sp - BitVec.ofNat 64 (8 * mtW)) mtW -∗ mtK sp Φ -∗
      WP (AExpr.run ⟨0x400002cc#64, x, f⟩) {{ Φ }} := by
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
  rw [show z 1 &&& 18446744073709551614#64 = 0x400002d4#64 by rw [← hz]; sl_simp]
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
  rw [show y 1 &&& 18446744073709551614#64 = 0x400002e8#64 by rw [← hy]; sl_simp]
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
  rw [show v 1 &&& 18446744073709551614#64 = 0x400002fc#64 by rw [← hv]; sl_simp]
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
      by rw [hbl]; simp; omega, hfn⟩
  · rw [hq11]; iexact HS
  · rw [hq10, ← hy10]; iapply (bytesQ_append bs' [0] (y 10)).2; iframe HB
    iapply bytesAt_one.2
    rw [hbl, List.length_replicate, BitVec.ofNat_toNat, BitVec.setWidth_eq, hy10, ← hw18, ← hw8]
    rw [show (0 : Byte) = BitVec.extractLsb' 0 8 (w 0) by rw [hw 0 (by decide), hy0]; rfl]
    iexact H1
  · iapply slots_mv (by rw [hq2]) $$ Hcs
  · iapply (rtW_close (os := os2)); unfold rtW; iframe
  iintro %x4 %f4 %⟨hc4, -⟩ #Hv Hcs HW HG
  rw [show q 1 &&& 18446744073709551614#64 = 0x40000308#64 by rw [← hq]; sl_simp]
  ihave Hs := (mt_top hsl cpW (by unfold mtW; omega)).2 $$ [Hs Hcs]
  · iframe Hs; iapply slots_mv (by rw [hq2]) $$ Hcs
  iapply mt_call hsp hsl (x := x4) (f := f4) (by rw [hc4 0 (by decide), hq0])
    (by rw [hc4 2 (by decide), hq2]) (by rw [hc4 3 (by decide), hq3]) hp8 hE
    $$ HV HC HΦ HVR Hv Hp Hk Hs [HW HG HJ Hcd] K
  unfold vmWorld; iframe

end tail

end JuicySteak.Sep
