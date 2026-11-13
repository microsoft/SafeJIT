import JuicySteak.Sep.BootMem
import JuicySteak.Sep.Memset
import JuicySteak.Sep.CompStmtC

/-! # `statement_inner`: `loop_body` and the `while` statement -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

/-- A `Loop`'s fields at `p` (off the chain). -/
def lpS (p : Addr) (l : Lp) : IP :=
  iprop((∃ nx : Addr, ptsN p (.own 1) rwPerm 8 nx) ∗ ptsN (p + 8#64) (.own 1) rwPerm 4 (ctBv l.ct) ∗
    (∃ w : BitVec 32, ptsN (p + 12#64) (.own 1) rwPerm 4 w) ∗ plAt (p + 16#64) (pl32 l.br) ∗
    plAt (p + 32#64) (pl32 l.co))

section lb
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {n : Nat} {tb : BitVec 8}
  (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
  {y g : Nat → BitVec 64} (hy2 : y 2 = x 2 - 416) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
include hE hn hy2 hy0 hy3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `loop_body(c, loop)` (`40004178`): push the loop, compile the body at nesting `n + 1`, pop
the loop. -/
theorem st_lb {lp : Addr} (hp0 : lp ≠ 0) (hp8 : lp.toNat % 8 = 0) {e1 : Em} {B1 : List (Nat × Nat)} {L1 : List Lp} {ls : List Loc} {ct : Option Nat}
    (hy10 : y 10 = x 10) (hy11 : y 11 = lp)
    (hI : e1.Inv (B1 ++ chOpn L1 e1.sp)) (hC : ChCt e1 (⟨lp, ct, [], []⟩ :: L1)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e1 ls -∗ nestAt (x 10) n -∗
      tlAt s tb -∗ lpAt s L1 -∗ cxX (x 10) -∗ lpS (lp) ⟨lp, ct, [], []⟩ -∗
      (∀ w g' e2 ls' l' L2, ⌜Clobbers y w callerSaved ∧ FKeep g g' ∧
          StE e1 e2 B1 (⟨lp, ct, [], []⟩ :: L1) (l' :: L2) ∧ (l'.ct.isSome → l'.co = [])⌝ -∗
        stLo x n tb -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e2 ls' -∗
        nestAt (x 10) n -∗ tlAt s tb -∗ lpAt s L2 -∗ cxX (x 10) -∗ lpS (lp) l' -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&loop_body#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have hle := stW_le n tb
  have h3 := ppW_ge n
  unfold STI lpS
  iintro #HS #HC #HΦ #Hb Hlo HW HG HV HP HN HTl HLp HX ⟨⟨%nx0, Q0⟩, Q8, Q12, QB, QC⟩ K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%h, HH, HCh⟩ := (lpAt_eq s L1).1 $$ HLp
  have hS : stW (n + 1) tb + 144 ≤ stW n tb := by unfold stW ppW; omega
  have h1' := stW_ge (n + 1) tb
  have h3' := ppW_ge (n + 1)
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) (stW (n + 1) tb + 4) (by omega) hsl).1 $$ Hlo
  ihave ⟨Hs, H4⟩ := (slots_split (a := x 2 - 416 - BitVec.ofNat 64 (8 * (stW (n + 1) tb + 4)))
    (b := x 2 - 448) (stW (n + 1) tb) 4 (by bv_omega)).1 $$ Hs
  simp only [slots]
  ihave ⟨⟨%a0, A0⟩, ⟨%a1, A1⟩, ⟨%a2, A2⟩, ⟨%a3, A3⟩, -⟩ := H4
  sl_step Hc
  all_goals try (rw [hy10]; done)
  sl_step Hc
  sl_step Hc
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc with HN
  all_goals try (rw [hy10]; done)
  sl_step Hc
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc
  all_goals try (rw [hy11]; done)
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try (rw [hy10]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    ihave ⟨Hs, H180⟩ := (slots_split_top (a := x 2 - 416 - BitVec.ofNat 64 (8 * (stW (n + 1) tb + 4)))
      (b := x 2 - 448 - 1440) (k := stW (n + 1) tb) 180 (by omega) (by bv_omega)).1 $$ Hs
    iapply syntax_error_lit (x := w) (pm := pm) (fa := fa) (fn := fn) 496 _
      (by rw [← hw]; sl_simp; try exact hy0) (by rw [← hw]; sl_simp; exact hy3)
      (by rw [← hw]; sl_simp; rw [hy2]; bv_omega) (by rw [← hw]; sl_simp; rw [hy2]; bv_omega)
      (by rw [← hw]; sl_simp; try rfl) nest_img (by unfold postTextLen; omega) (by decide) (by decide) (by decide)
      $$ HC HV [H180] HW HΦ
    rw [← hw]; sl_simp; rw [hy2, show x 2 - 416 + 18446744073709551584#64 - 1440 = x 2 - 448 - 1440 by bv_omega]
    iexact H180
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; exact hb (by decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers y z (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by
    rw [← hz]; eclobu (fun _ _ => rfl : Clobbers y y (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved))
  have z2 : z 2 = x 2 - 448 := by rw [← hz]; sl_simp; rw [hy2]; bv_omega
  have z10 : z 10 = x 10 := by rw [← hz]; sl_simp; exact hy10
  have z8 : z 8 = x 10 := by rw [← hz]; sl_simp; exact hy10
  have z9 : z 9 = lp := by rw [← hz]; sl_simp; exact hy11
  have z18 : z 18 = 24576#64 := by rw [← hz]; sl_simp
  have z1 : z 1 = &loop_body+0x50#64 := by rw [← hz]; sl_simp
  have hEz : pEnv z src bs s (stW (n + 1) tb) :=
    ⟨by rw [zA 0 (by decide)]; exact hy0, by rw [zA 3 (by decide)]; exact hy3,
      by rw [z2]; bv_omega, by rw [z2]; bv_omega, by rw [z10]; exact hal, hals, hbs, hsrc1, hsrc2⟩
  have hI' : e1.Inv (B1 ++ chOpn (⟨lp, ct, [], []⟩ :: L1) e1.sp) := by
    rw [chOpn_cons]; exact hI
  iapply HS $$ %z %g %Φ %pm %fa %fn %src %bs %s %e1 %B1 %(Lp.mk (lp) ct [] [] :: L1) %ls
    %(n + 1) %tb %⟨hEz, by omega, hI', hC⟩ HC HΦ Hb [Hs] HW HG HV [HT Hfs HE Hcs Hlc] [HN] HTl
    [HH Q0 Q8 Q12 QB QC HCh] [HX] [K Hlo A0 A1 A2 A3]
  · rw [z2, show x 2 - 448 - BitVec.ofNat 64 (8 * stW (n + 1) tb) =
      x 2 - 416 - BitVec.ofNat 64 (8 * (stW (n + 1) tb + 4)) by bv_omega]; iexact Hs
  · rw [z10]; iapply pSt_eq.2; iframe; simp only [psRest]; iframe
  · rw [z10]; simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  · iapply (lpAt_eq _ _).2; iexists (lp)
    rw [hy11]; iframe HH
    iapply (lpChain_cons _ _ _).2; isplitr
    · ipureintro; exact ⟨rfl, hp0, hp8, fun _ => rfl⟩
    iexists h; iframe
  · rw [z10]; iexact HX
  iintro %w %g' %e2 %ls' %L' %⟨hc, hg, hok⟩ Hs HW HG HV HP HN HTl HLp HX
  rw [z10, z1, z2, show (&loop_body+0x50#64 : BitVec 64) &&& 18446744073709551614#64 = &loop_body+0x50#64 by rfl]
  obtain ⟨hext, hsp', hInv, hmap⟩ := hok
  cases L' with
  | nil => simp at hmap
  | cons l' L2 =>
  simp only [List.map_cons, List.cons.injEq] at hmap
  obtain ⟨hhd, hmap⟩ := hmap
  have hla : l'.a = lp := congrArg Prod.fst hhd
  have hlc : l'.ct = ct := congrArg Prod.snd hhd
  have w2 : w 2 = x 2 - 448 := by rw [hc 2 (by decide)]; exact z2
  have w8 : w 8 = x 10 := by rw [hc 8 (by decide)]; exact z8
  have w9 : w 9 = lp := by rw [hc 9 (by decide)]; exact z9
  have w18 : w 18 = 24576#64 := by rw [hc 18 (by decide)]; exact z18
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%h', HH, HCh⟩ := (lpAt_eq s _).1 $$ HLp
  ihave ⟨%⟨ha, hne, hal8, hco⟩, %nx, P0, P8, P12, PB, PC, Hr⟩ := (lpChain_cons h' l' L2).1 $$ HCh
  rw [ha, hla]
  sl_step Hc with HN
  all_goals try (rw [w8]; done)
  sl_step Hc
  all_goals try (rw [w8]; done)
  sl_step Hc
  all_goals try (rw [w9]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try (rw [w8]; done)
  sl_step Hc
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc
  sl_step Hc with HH
  all_goals try (rw [w18]; bv_omega)
  sl_step Hc
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have hcl : Clobbers y u callerSaved := by
    intro i hi
    have hne : i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 15 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hi (by decide)
    rw [← hu]; simp only [updX]
    by_cases e2 : i = 2; · subst e2; simp; rw [w2, hy2]; bv_omega
    by_cases e18 : i = 18; · subst e18; simp
    by_cases e9 : i = 9; · subst e9; simp
    by_cases e8 : i = 8; · subst e8; simp
    by_cases e1 : i = 1; · subst e1; simp
    simp [e2, e18, e9, e8, e1, hne]
    rw [hc i hi, zA i (by simp [callerSaved] at hi ⊢; omega)]
  iapply K $$ %u %g' %e2 %ls' %l' %L2
    %⟨hcl, hg, ⟨hext, hsp', hInv, by simp only [List.map_cons, hhd, hmap]⟩, hco⟩
    [Hlo Hs A0 A1 A2 A3] HW HG HV [HT Hfs HE Hcs Hlc] [HN] HTl [HH Hr] HX [P0 P8 P12 PB PC]
  · iapply (st_carve (x := x) (n := n) (tb := tb) (stW (n + 1) tb + 4) (by omega) hsl).2; iframe Hlo
    iapply (slots_split (a := x 2 - 416 - BitVec.ofNat 64 (8 * (stW (n + 1) tb + 4)))
      (b := x 2 - 448) (stW (n + 1) tb) 4 (by bv_omega)).2
    isplitl [Hs]
    · rw [show x 2 - 416 - BitVec.ofNat 64 (8 * (stW (n + 1) tb + 4)) =
        x 2 - 448 - BitVec.ofNat 64 (8 * stW (n + 1) tb) by bv_omega]; iexact Hs
    simp only [slots]
    isplitl [A0]; · iexists _; iexact A0
    isplitl [A1]; · iexists _; iexact A1
    isplitl [A2]; · iexists _; iexact A2
    isplitl [A3]; · iexists _; iexact A3
    iempintro
  · iapply pSt_eq.2; iframe; simp only [psRest]; iframe
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  · iapply (lpAt_eq _ _).2; iexists nx; iframe
  · iframe

end lb


/-! ## Reading a patch list -/

omit G HG in
theorem intsBytes_split (ps : List (BitVec 32)) (i : Nat) (h : i < ps.length) :
    intsBytes ps = intsBytes (ps.take i) ++ bytesOf 4 (ps[i]) ++ intsBytes (ps.drop (i + 1)) := by
  have e := List.take_append_drop i ps
  rw [List.drop_eq_getElem_cons h] at e
  conv => lhs; rw [← e]
  simp only [intsBytes, List.flatMap_append, List.flatMap_cons, List.append_assoc]

omit G HG in
theorem bytesOf4_inj {a b : BitVec 32} (h : bytesOf 4 a = bytesOf 4 b) : a = b := by
  simp only [bytesOf, List.cons.injEq] at h
  obtain ⟨h0, h1, h2, h3, -⟩ := h
  bv_decide

omit HG in
/-- Entry `i` of a growable buffer of `int`s. -/
theorem gbuf_getI {p : Addr} {cap : Nat} {ps : List (BitVec 32)} (i : Nat) (h : i < ps.length)
    (hc : 4 * ps.length ≤ cap) :
    gbuf p cap (intsBytes ps) ⊢ ⌜(p + BitVec.ofNat 64 (4 * i)).toNat = p.toNat + 4 * i ∧ p.toNat % 16 = 0⌝ ∗
      ptsN (p + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 ps[i] ∗
      (ptsN (p + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 ps[i] -∗ gbuf p cap (intsBytes ps)) := by
  have hl : (intsBytes ps).length = 4 * ps.length := intsBytes_length ps
  iintro H
  ihave ⟨%w, %⟨h1, h16, hw⟩, Hw, K⟩ := gbuf_set (4 * i) 4 (by omega) (by omega) (by omega) $$ H
  have hA : (intsBytes (ps.take i)).length = 4 * i := by rw [intsBytes_length]; simp; omega
  have hwi : w = ps[i] := by
    apply bytesOf4_inj
    rw [hw, intsBytes_split ps i h, List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by rw [hA]; exact Nat.le_refl _), List.nil_append,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  subst hwi
  isplitr; · ipureintro; exact ⟨h1, h16⟩
  iframe Hw
  iintro Hw
  ihave Hg := K $$ %_ Hw
  have e : ∀ (l : List Byte) k, l.take k ++ (l.drop k).take 4 ++ l.drop (k + 4) = l := by
    intro l k
    rw [List.append_assoc, show l.drop (k + 4) = (l.drop k).drop 4 by rw [List.drop_drop]; try omega,
      List.take_append_drop, List.take_append_drop]
  rw [hw, e]
  iexact Hg


/-! ## The `break` patching loop of `while` -/

omit G HG in
theorem sh2 {i : Nat} (h : i < 2 ^ 60) : BitVec.ofNat 64 i <<< 2#6 = BitVec.ofNat 64 (4 * i) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G HG in
theorem addw1' {m : Nat} (h : m < 2 ^ 30) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m + 1#64)) = BitVec.ofNat 64 (m + 1) := by
  have k : ∀ b : BitVec 64, b < 1073741824#64 →
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b + 1#64)) = b + 1#64 := by
    intro b; bv_decide
  rw [k _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; try omega

omit G HG in
theorem ofNat_add1 {m : Nat} : BitVec.ofNat 64 m + 1#64 = BitVec.ofNat 64 (m + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400039fc`: patch the `break` jumps `pbs[i..]` to the next instruction. -/
theorem st_39fc {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte} {c s q pb : Addr} {cap : Nat}
    {pbs : List Nat} {R : List (Nat × Nat)}
    (hc : c.toNat % 8 = 0) (hs : s.toNat % 8 = 0) (hq : q.toNat % 8 = 0) (hcap : pbs.length ≤ cap)
    (hcap' : cap < 2 ^ 30) :
    ∀ (k i : Nat) (v g : Nat → BitVec 64) (e : Em), i + k = pbs.length → i < pbs.length →
    v 0 = 0 → v 8 = c → v 2 = q → v 13 = BitVec.ofNat 64 i → v 15 = s → v 16 = 24576#64 →
    v 10 = 1#64 → e.Inv ((pbs.drop i).map (·, e.sp) ++ R) →
    ⊢ □ cCtx pm fa fn -∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      ptsN (q + 272#64) (.own 1) rwPerm 8 pb -∗
      ptsN (q + 280#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pbs.length) -∗
      gbuf pb (4 * cap) (intsBytes (pl32 pbs)) -∗
      (∀ v' e', ⌜Clobbers v v' callerSaved ∧ e.Ext e' ∧ e'.sp = e.sp ∧ e'.Inv R ∧
          e'.nconsts = e.nconsts ∧ e'.nlocals = e.nlocals ∧ e'.nics = e.nics⌝ -∗
        ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e' -∗ ptsN (q + 272#64) (.own 1) rwPerm 8 pb -∗
        ptsN (q + 280#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pbs.length) -∗
        gbuf pb (4 * cap) (intsBytes (pl32 pbs)) -∗
        WP (AExpr.run ⟨&statement_inner+0x530#64, v', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&statement_inner+0x4dc#64, v, g⟩) {{ Φ }} := by
  intro k
  induction k with
  | zero => intro i v g e h1 h2; omega
  | succ k ih =>
  intro i v g e hik hi v0 v8 v2 v13 v15 v16 v10 hI
  have hpl : (pl32 pbs).length = pbs.length := by simp [pl32]
  have hgi : (pl32 pbs)[i]'(by rw [hpl]; exact hi) = BitVec.ofNat 32 pbs[i] := by simp [pl32]
  have hd : pbs.drop i = pbs[i] :: pbs.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hd, List.map_cons, List.cons_append] at hI
  have hkey := hI.key_lt (List.mem_cons_self ..)
  have hlen := hI.2.2.1
  iintro #HC Hfs HE Hpb Hn HB K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%⟨hpi, hp16⟩, Hw, KW⟩ := gbuf_getI (p := pb) i (by rw [hpl]; exact hi) (by rw [hpl]; omega) $$ HB
  rw [hgi]
  unfold emAt bufAt
  icases HE with ⟨%hb, ⟨%pc, %pd, %pt, %cp, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  unfold Em.len at hkey hlen
  ihave ⟨%w, %hw, Hb, KB⟩ := gbuf_setB pbs[i] (by omega) hinv.1 $$ Bc
  sl_step Hc
  all_goals try (rw [v2]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try (rw [v15]; bv_omega)
  sl_step Hc
  sl_step Hc with Hw
  all_goals try (rw [v13, sh2 (by omega)]; done)
  all_goals try bv_omega
  have hb16 : pbs[i] < 2 ^ 16 := by omega
  rw [cs_sext_ofNat (by omega : pbs[i] < 2 ^ 31)]
  sl_step Hc
  all_goals try (rw [v15]; bv_omega)
  sl_step Hc
  sl_step Hc with H6
  all_goals try (rw [v15]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  ihave Bc := KB $$ Hb
  ihave ⟨%w2, %hw2, Hb, KB⟩ := gbuf_setB (pbs[i] + 1) (by simp; omega) (by simp; omega) $$ Bc
  sl_step Hc
  all_goals try (rw [v8]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hb
  all_goals try bv_omega
  ihave Bc := KB $$ Hb
  sl_step Hc
  all_goals try (rw [v8]; done)
  sl_step Hc
  all_goals try (rw [v2]; done)
  sl_step Hc
  all_goals try bv_omega
  ihave HB := KW $$ Hw
  have hl16 : e.code.length < 2 ^ 16 := by omega
  rw [cs_b0 hl16, cs_b1 hl16, cs_ext32, v13] at *
  ihave HE : emAt s (e.patch pbs[i]) $$ [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6]
  · unfold emAt bufAt
    dsimp only [Em.patch, Em.len]
    obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := hb
    isplitr; · ipureintro; exact ⟨b1, b2, b3, b4, b5, b6, by omega⟩
    isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
    · iexists pc, pd, pt, cp
      isplitr; · ipureintro; simp only [List.length_set]; exact hinv
      simp only [List.length_set]
      iframe
    iframe
    iapply ptsN_cong rfl (by rw [v10]; rfl) $$ H3
  obtain ⟨hI', hX⟩ := Em.patch_inv' hI rfl
  sl_step Hc
  rw [addw1' (by omega), cs_sext_ofNat (a := pbs.length) (by omega), cs_slt (by omega) (by omega)]
  sl_cases hlt
  · sl_regs z hz
    have zc : Clobbers v z callerSaved := by
      rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    iapply ih (i + 1) z g (e.patch pbs[i]) (by omega) (by simpa using hlt)
      (by rw [zc 0 (by decide)]; exact v0) (by rw [zc 8 (by decide)]; exact v8)
      (by rw [zc 2 (by decide)]; exact v2) (by rw [← hz]; sl_simp; try rw [ofNat_add1])
      (by rw [← hz]; sl_simp; try exact v15) (by rw [← hz]; sl_simp; try exact v16)
      (by rw [← hz]; sl_simp; try exact v10) (by simpa using hI') $$ HC Hfs HE Hpb Hn HB
    iintro %v' %e' %⟨hc', hx', hsp', hI'', hnc, hnl, hni⟩ Hfs HE Hpb Hn HB
    iapply K $$ %v' %e' %⟨zc.trans hc', hX.trans hx', by simpa using hsp', hI'', by simpa using hnc,
      by simpa using hnl, by simpa using hni⟩ Hfs [HE] Hpb Hn HB
    unfold emAt bufAt; iexact HE
  · sl_regs z hz
    have zc : Clobbers v z callerSaved := by
      rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    have hie : i + 1 = pbs.length := by simp at hlt; omega
    have hdr : pbs.drop (i + 1) = [] := List.drop_of_length_le (by omega)
    rw [hdr] at hI'
    iapply K $$ %z %(e.patch pbs[i]) %⟨zc, hX, rfl, by simpa using hI', rfl, rfl, rfl⟩ Hfs [HE] Hpb Hn HB
    unfold emAt bufAt; iexact HE


/-! ## The `Loop` struct of `while` in the frame -/

omit HG in
theorem plAt_nil (a : Addr) :
    ptsN a (.own 1) rwPerm 8 0 ∗ ptsN (a + 8#64) (.own 1) rwPerm 4 0 ∗ ptsN (a + 12#64) (.own 1) rwPerm 4 0 ⊢
      plAt a [] := by
  unfold plAt gbuf
  iintro ⟨A, B, C⟩
  iexists 0, 0
  isplitr; · ipureintro; exact ⟨Nat.le_refl _, by decide⟩
  iframe A; iframe B; iframe C
  iexists []
  isplitr; · ipureintro; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  ileft; ipureintro; exact ⟨rfl, rfl⟩

omit HG in
/-- The zeroed `Loop` at `p`. -/
theorem lp_zero (p : Addr) :
    bytesAt p rwPerm (List.replicate 48 0) ⊢ ptsN p (.own 1) rwPerm 8 0 ∗
      ptsN (p + 8#64) (.own 1) rwPerm 4 0 ∗ ptsN (p + 12#64) (.own 1) rwPerm 4 0 ∗
      plAt (p + 16#64) [] ∗ plAt (p + 32#64) [] := by
  iintro H
  ihave ⟨H0, H⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p) (b := p + 8#64) 48 8 (by omega) rfl).1 $$ H
  ihave ⟨H1, H⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p + 8#64) (b := p + 12#64) 40 4 (by omega) (by bv_omega)).1 $$ H
  ihave ⟨H2, H⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p + 12#64) (b := p + 16#64) 36 4 (by omega) (by bv_omega)).1 $$ H
  ihave ⟨H3, H⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p + 16#64) (b := p + 24#64) 32 8 (by omega) (by bv_omega)).1 $$ H
  ihave ⟨H4, H⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p + 24#64) (b := p + 28#64) 24 4 (by omega) (by bv_omega)).1 $$ H
  ihave ⟨H5, H⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p + 28#64) (b := p + 32#64) 20 4 (by omega) (by bv_omega)).1 $$ H
  ihave ⟨H6, H⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p + 32#64) (b := p + 40#64) 16 8 (by omega) (by bv_omega)).1 $$ H
  ihave ⟨H7, H8⟩ := (zeros_split (dq := .own 1) (p := rwPerm) (a := p + 40#64) (b := p + 44#64) 8 4 (by omega) (by bv_omega)).1 $$ H
  ihave H0 := zeros_ptsN 8 $$ H0
  ihave H1 := zeros_ptsN 4 $$ H1
  ihave H2 := zeros_ptsN 4 $$ H2
  ihave H3 := zeros_ptsN 8 $$ H3
  ihave H4 := zeros_ptsN 4 $$ H4
  ihave H5 := zeros_ptsN 4 $$ H5
  ihave H6 := zeros_ptsN 8 $$ H6
  ihave H7 := zeros_ptsN 4 $$ H7
  ihave H8 := zeros_ptsN 4 $$ H8
  iframe H0; iframe H1; iframe H2
  isplitl [H3 H4 H5]
  · iapply plAt_nil
    rw [show p + 16#64 + 8#64 = p + 24#64 by bv_omega, show p + 16#64 + 12#64 = p + 28#64 by bv_omega]
    iframe
  · iapply plAt_nil
    rw [show p + 32#64 + 8#64 = p + 40#64 by bv_omega, show p + 32#64 + 12#64 = p + 44#64 by bv_omega]
    iframe

/-- A loop record whose patch lists are gone. -/
abbrev lpRaw (p : Addr) (l : Lp) (p1 p2 : Addr) (n1 c1 n2 c2 : BitVec 32) : IP :=
  iprop((∃ nx : Addr, ptsN p (.own 1) rwPerm 8 nx) ∗ ptsN (p + 8#64) (.own 1) rwPerm 4 (ctBv l.ct) ∗
    (∃ w : BitVec 32, ptsN (p + 12#64) (.own 1) rwPerm 4 w) ∗
    ptsN (p + 16#64) (.own 1) rwPerm 8 p1 ∗ ptsN (p + 16#64 + 8#64) (.own 1) rwPerm 4 n1 ∗
    ptsN (p + 16#64 + 12#64) (.own 1) rwPerm 4 c1 ∗
    ptsN (p + 32#64) (.own 1) rwPerm 8 p2 ∗ ptsN (p + 32#64 + 8#64) (.own 1) rwPerm 4 n2 ∗
    ptsN (p + 32#64 + 12#64) (.own 1) rwPerm 4 c2)

omit HG in
theorem lpRaw_slots (p : Addr) (l : Lp) (p1 p2 : Addr) (n1 c1 n2 c2 : BitVec 32) :
    lpRaw p l p1 p2 n1 c1 n2 c2 ⊢ slots p 6 := by
  iintro ⟨⟨%nx, A⟩, B, ⟨%w, C⟩, D1, D2, D3, E1, E2, E3⟩
  simp only [slots]
  isplitl [A]; · iexists _; iexact A
  isplitl [B C]
  · iexists _; iapply ptsN_4_4
    rw [show p + 8 = p + 8#64 by rfl, show p + 8#64 + 4 = p + 12#64 by bv_omega]; iframe
  isplitl [D1]
  · iexists _; rw [show p + 8 + 8 = p + 16#64 by bv_omega]; iexact D1
  isplitl [D2 D3]
  · iexists _; iapply ptsN_4_4
    rw [show p + 8 + 8 + 8 = p + 16#64 + 8#64 by bv_omega,
      show p + 16#64 + 8#64 + 4 = p + 16#64 + 12#64 by bv_omega]; iframe
  isplitl [E1]
  · iexists _; rw [show p + 8 + 8 + 8 + 8 = p + 32#64 by bv_omega]; iexact E1
  isplitl [E2 E3]
  · iexists _; iapply ptsN_4_4
    rw [show p + 8 + 8 + 8 + 8 + 8 = p + 32#64 + 8#64 by bv_omega,
      show p + 32#64 + 8#64 + 4 = p + 32#64 + 12#64 by bv_omega]; iframe
  iempintro

omit HG in
/-- A `Loop` off the chain back to stack slots. -/
theorem lpS_slots (p : Addr) (l : Lp) : lpS p l ⊢ slots p 6 := by
  unfold lpS plAt
  iintro ⟨A, B, C, ⟨%p1, %c1, -, D1, D2, D3, -⟩, ⟨%p2, %c2, -, E1, E2, E3, -⟩⟩
  iapply lpRaw_slots
  isplitl [A]; · iexact A
  iframe B; isplitl [C]; · iexact C
  iframe D1 D2 D3 E1 E2 E3


omit HG in
theorem slots_46 {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 32 ∗ slots (x 2 - 160) 6 ∗ slots (x 2 - 112) 8 ⊢ slots (x 2 - 416) 46 := by
  iintro ⟨A, B, C⟩
  iapply (slots_split (a := x 2 - 416) (b := x 2 - 160) 32 14 (by bv_omega)).2
  iframe A
  iapply (slots_split (a := x 2 - 160) (b := x 2 - 112) 6 8 (by bv_omega)).2
  iframe

omit HG in
theorem slots_46' {x : Nat → BitVec 64} (hsl : 416 ≤ (x 2).toNat) :
    slots (x 2 - 416) 46 ⊢ slots (x 2 - 416) 32 ∗ slots (x 2 - 160) 6 ∗ slots (x 2 - 112) 8 := by
  iintro H
  ihave ⟨A, H⟩ := (slots_split (a := x 2 - 416) (b := x 2 - 160) 32 14 (by bv_omega)).1 $$ H
  ihave ⟨B, C⟩ := (slots_split (a := x 2 - 160) (b := x 2 - 112) 6 8 (by bv_omega)).1 $$ H
  iframe

omit G HG in
theorem lp_hd_ct {l l' : Lp} {L L' : List Lp} (h : (l' :: L').map Lp.hd = (l :: L).map Lp.hd) :
    l'.ct = l.ct ∧ L'.map Lp.hd = L.map Lp.hd := by
  simp only [List.map_cons, List.cons.injEq] at h
  exact ⟨congrArg Prod.snd h.1, h.2⟩

omit HG in
/-- `fs->barrier = fs->len`. -/
theorem emAt_label {s : Addr} {e : Em} :
    emAt s e ⊢ ⌜e.len < 0x10000⌝ ∗ ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.len) ∗
      (∃ b, ptsN (s + 24688#64) (.own 1) rwPerm 4 b) ∗
      (ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.len) -∗
        ptsN (s + 24688#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.len) -∗ emAt s e.label) := by
  unfold emAt bufAt Em.len
  iintro ⟨%hb, ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  isplitr
  · ipureintro; omega
  isplitl [Hlen]; · iexact Hlen
  isplitl [H6]; · iexists _; iexact H6
  iintro Hlen H6
  dsimp only [Em.label, Em.len]
  isplitr; · ipureintro; exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, by omega⟩
  isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
  · iexists pc, pd, pt, cap; isplitr; · ipureintro; exact hinv
    iframe
  iframe H1 H2 H4 H5 H6
  iapply ptsN_cong rfl (by rfl) $$ H3

omit G HG in
theorem ext32_ofNat (n : Nat) : (BitVec.ofNat 64 n).extractLsb' 0 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp

omit G HG in
@[simp] theorem Em.label_sp (e : Em) : e.label.sp = e.sp := rfl
omit G HG in
@[simp] theorem Em.label_nc (e : Em) : e.label.nconsts = e.nconsts := rfl
omit G HG in
@[simp] theorem Em.label_nl (e : Em) : e.label.nlocals = e.nlocals := rfl
omit G HG in
@[simp] theorem Em.label_ni (e : Em) : e.label.nics = e.nics := rfl

section wh
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40003a60`: restore `s2`–`s4` and return. -/
theorem st_3a60 {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {L' : List Lp}
    (R : SR3 x v) (hF : FKeep f g) (hok : StE e e' B L L') :
    ⊢ □ textCode -∗ stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls' -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x540#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #Hc ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  sl_step Hc with S18
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S19
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S20
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_regs w hw
  have R' : SR x w := by
    refine ⟨?_, by rw [← hw]; sl_simp; exact h2, by rw [← hw]; sl_simp; exact h8⟩
    have hA : Clobbers x w (20 :: 19 :: 18 :: 1 :: 2 :: 8 :: 9 :: callerSaved) := by
      have hR' : Clobbers x v (20 :: 19 :: 18 :: 1 :: 2 :: 8 :: 9 :: callerSaved) :=
        hR.mono fun j hj => by
          simp only [List.mem_cons] at hj ⊢
          rcases hj with h | h | h | h | h | h | h | h <;> simp [h]
      rw [← hw]; eclobu hR'
    refine clob_fix (clob_fix (clob_fix hA ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
  ihave H49 := st3_join (x := x) (by omega) $$ [H46 S20 S19 S18]
  · iframe H46; iframe
  iapply st_ret hE hn (v := w) R' hF hok $$ Hc [Hlo H49 S9 S8 S1 HW HG HV HN HTl HX K] HP HLp
  unfold stB; iframe


set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40003a50`: free the loop's patch lists and return. -/
theorem st_3a50 {v g : Nat → BitVec 64} {e' : Em} {ls : List Loc} {l : Lp} {L' : List Lp}
    (R : SR3 x v) (hF : FKeep f g) (hok : StE e e' B L L') :
    ⊢ □ textCode -∗ stLo x n tb -∗ slots (x 2 - 416) 32 -∗ lpS (x 2 - 160) l -∗
      slots (x 2 - 112) 8 -∗ sv (x 2 - 48) (x 20) -∗ sv (x 2 - 40) (x 19) -∗
      sv (x 2 - 32) (x 18) -∗ sv (x 2 - 24) (x 9) -∗ sv (x 2 - 16) (x 8) -∗
      sv (x 2 - 8) (x 1) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ tlAt s tb -∗
      cxX (x 10) -∗ stK x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e' ls -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x530#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #Hc Hlo H32 Hl H8 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K HP HLp
  unfold lpS
  icases Hl with ⟨Hnx, Hct, Hw, Hbr, Hco⟩
  unfold plAt
  icases Hbr with ⟨%pb, %cap, %hc, D1, D2, D3, D4⟩
  icases Hco with ⟨%pc, %cap', %hc', E1, E2, E3, E4⟩
  ihave D4 := gbuf_old $$ D4
  ihave E4 := gbuf_old $$ E4
  have hv0 : v 0 = 0 := (hR 0 (by decide)).trans hx0
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  iapply free_rt (by sl_simp; try exact hv0) $$ Hc HW [D4]
  · sl_simp; iexact D4
  iintro %w1 %hw1 HW
  sl_simp
  have hw0 : w1 0 = 0 := by rw [hw1 0 (by decide)]; sl_simp; try exact hv0
  have hw2 : w1 2 = v 2 := by rw [hw1 2 (by decide)]; sl_simp
  sl_step Hc
  all_goals try (rw [hw2, h2]; bv_omega)
  sl_step Hc
  iapply free_rt (by sl_simp; try exact hw0) $$ Hc HW [E4]
  · sl_simp; iexact E4
  iintro %z %hz2 HW
  sl_simp
  have hz' : Clobbers v z (1 :: callerSaved) := by
    intro j hj
    simp only [List.mem_cons, not_or] at hj
    have h10 : j ≠ 10 := by rintro rfl; exact hj.2 (by decide)
    rw [hz2 j hj.2]; simp only [updX, hj.1, h10, if_false]
    rw [hw1 j hj.2]; simp [updX, hj.1, h10]
  have R' : SR3 x z := ⟨hR.trans (hz'.mono fun j hj => by
      simp only [List.mem_cons] at hj ⊢; rcases hj with h | h <;> simp [h]),
    (hz' 2 (by decide)).trans h2, (hz' 8 (by decide)).trans h8⟩
  ihave H6 := lpRaw_slots (x 2 - 160) l pb pc _ _ _ _ $$ [Hnx Hct Hw D1 D2 D3 E1 E2 E3]
  · isplitl [Hnx]; · iexact Hnx
    iframe Hct; isplitl [Hw]; · iexact Hw
    iframe D1 D2 D3 E1 E2 E3
  ihave H46 := slots_46 (x := x) (by omega) $$ [H32 H6 H8]
  · iframe
  iapply st_3a60 hE hn (fa := fa) R' hF hok $$ Hc [Hlo H46 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K] HP HLp
  unfold stB3; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `400039e4`: patch the `break`s of the loop at `x 2 - 160`, free its lists, and return. -/
theorem st_39e4 {v g : Nat → BitVec 64} {e6 : Em} {ls : List Loc} {l : Lp} {L' : List Lp}
    (R : SR3 x v) (hF : FKeep f g) (hX : e.Ext e6) (hsp6 : e6.sp = e.sp)
    (hI : e6.Inv (l.br.map (·, e.sp) ++ (B ++ chOpn L' e.sp))) (hL : L'.map Lp.hd = L.map Lp.hd) :
    ⊢ □ cCtx pm fa fn -∗ stLo x n tb -∗ slots (x 2 - 416) 32 -∗ lpS (x 2 - 160) l -∗
      slots (x 2 - 112) 8 -∗ sv (x 2 - 48) (x 20) -∗ sv (x 2 - 40) (x 19) -∗
      sv (x 2 - 32) (x 18) -∗ sv (x 2 - 24) (x 9) -∗ sv (x 2 - 16) (x 8) -∗
      sv (x 2 - 8) (x 1) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ tlAt s tb -∗
      cxX (x 10) -∗ stK x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e6 ls -∗ lpAt s L' -∗
      WP (AExpr.run ⟨&statement_inner+0x4c4#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC Hlo H32 Hl H8 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  unfold lpS
  icases Hl with ⟨Hnx, Hct, Hw, Hbr, Hco⟩
  unfold plAt
  icases Hbr with ⟨%pb, %cap, %⟨hc1, hc2⟩, D1, D2, D3, D4⟩
  have hpl : (pl32 l.br).length = l.br.length := by simp [pl32]
  rw [hpl] at hc1 ⊢
  sl_step Hc
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  rw [cs_sext_ofNat (a := l.br.length) (by omega)]
  have hb : (!BitVec.slt (0 : BitVec 64) (BitVec.ofNat 64 l.br.length)) = decide (l.br.length = 0) := by
    rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, cs_slt (by omega) (by omega)]
    by_cases h : l.br.length = 0 <;> simp [h] <;> omega
  rw [hb]
  sl_cases hz0
  · simp only [decide_eq_true_eq, List.length_eq_zero_iff] at hz0
    rw [hz0, List.map_nil, List.nil_append] at hI
    sl_regs w hw
    have R' : SR3 x w := R.cs (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved))
    iapply st_3a50 hE hn (fa := fa) R' hF ⟨hX, hsp6, hI, hL⟩ $$ Hc Hlo H32
      [Hnx Hct Hw Hco D1 D2 D3 D4] H8 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K HP HLp
    unfold lpS plAt; iframe Hnx Hct Hw Hco
    iexists pb, cap; isplitr; · ipureintro; rw [hpl]; exact ⟨hc1, hc2⟩
    rw [hpl]; iframe
  · simp only [decide_eq_true_eq] at hz0
    unfold pSt
    icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
    sl_step Hc
    all_goals try (rw [h8]; done)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have hwc : Clobbers v w callerSaved := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    iapply st_39fc (c := x 10) (q := x 2 - 416) (pbs := l.br) (R := B ++ chOpn L' e.sp) hal hals
      (by bv_omega) hc1 hc2 l.br.length 0 w g e6 (by omega) (by omega)
      (by rw [hwc 0 (by decide)]; exact hv0) (by rw [hwc 8 (by decide)]; exact h8)
      (by rw [hwc 2 (by decide)]; exact h2) (by rw [← hw]; sl_simp; rfl)
      (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
      (by rw [List.drop_zero, hsp6]; exact hI) $$ HC Hfs HE [D1] [D2] D4
    · iapply ptsN_cong (by bv_omega) rfl $$ D1
    · iapply ptsN_cong (by bv_omega) rfl $$ D2
    iintro %v' %e7 %⟨hc', hx7, hsp7, hI7, hnc, hnl, hni⟩ Hfs HE D1 D2 D4
    have R' : SR3 x v' := R.cs (hwc.trans hc')
    iapply st_3a50 hE hn (fa := fa) R' hF ⟨hX.trans hx7, hsp7.trans hsp6, hI7, hL⟩
      $$ Hc Hlo H32 [Hnx Hct Hw Hco D1 D2 D3 D4] H8
      S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K [HT Hfs HE Hcs Hlc] HLp
    · unfold lpS plAt; iframe Hnx Hct Hw Hco
      iexists pb, cap; isplitr; · ipureintro; rw [hpl]; exact ⟨hc1, hc2⟩
      rw [hpl]; iframe D4
      isplitl [D1]; · iapply ptsN_cong (by bv_omega) rfl $$ D1
      isplitl [D2]; · iapply ptsN_cong (by bv_omega) rfl $$ D2
      iexact D3
    · unfold pSt; iframe HT Hfs HE
      rw [hnc, hnl, hni]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400039bc`: the body, the jump back, and the patch of the exit jump at `p`. -/
theorem st_39bc {v g : Nat → BitVec 64} {e3 : Em} {ls : List Loc} {p : Nat}
    (R : SR3 x v) (h18 : v 18 = BitVec.ofNat 64 e.len) (h10 : v 10 = BitVec.ofNat 64 p)
    (hF : FKeep f g) (hX : e.Ext e3) (hs3 : e3.sp = e.sp)
    (hI : e3.Inv ((p, e.sp) :: B ++ chOpn L e.sp)) (hJ : e3.JT0 e.len e.sp) (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stLo x n tb -∗ slots (x 2 - 416) 32 -∗ lpS (x 2 - 160) ⟨x 2 - 160, some e.len, [], []⟩ -∗
      slots (x 2 - 112) 8 -∗ sv (x 2 - 48) (x 20) -∗ sv (x 2 - 40) (x 19) -∗
      sv (x 2 - 32) (x 18) -∗ sv (x 2 - 24) (x 9) -∗ sv (x 2 - 16) (x 8) -∗
      sv (x 2 - 8) (x 1) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ tlAt s tb -∗
      cxX (x 10) -∗ stK x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e3 ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x49c#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HS #HC #HΦ #Hb Hlo H32 Hl H8 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y9 : y 9 = BitVec.ofNat 64 p := by rw [← hy]; sl_simp; exact h10
  have y18 : y 18 = BitVec.ofNat 64 e.len := by rw [← hy]; sl_simp; exact h18
  have hC3 : ChCt e3 (⟨x 2 - 160, some e.len, [], []⟩ :: L) := by
    intro l hl t ht
    rcases List.mem_cons.1 hl with rfl | hl
    · cases ht; rw [hs3]; exact hJ
    · exact hC.ext hX hs3 rfl l hl t ht
  iapply st_lb hE hn (y := y) Ry.2.1 (Ry.1 0 (by decide) ▸ hx0) (Ry.1 3 (by decide) ▸ hgp)
    (lp := x 2 - 160) (by bv_omega) (by bv_omega) (B1 := (p, e.sp) :: B) (L1 := L) (e1 := e3) (ct := some e.len)
    (by rw [← hy]; sl_simp; exact h8) (by rw [← hy]; sl_simp; rw [h2]; bv_omega)
    (by rw [hs3]; exact hI) hC3 $$ HS HC HΦ Hb Hlo HW HG HV HP HN HTl HLp HX Hl
  iintro %w %g' %e4 %ls4 %l' %L2 %⟨hc, hg, ⟨X4, hs4, I4, hL4⟩, hco⟩ Hlo HW HG HV HP HN HTl HLp HX Hl
  rw [show y 1 &&& 18446744073709551614#64 = &statement_inner+0x4ac#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  obtain ⟨hct', hL2⟩ := lp_hd_ct hL4
  have hco' : l'.co = [] := hco (by rw [hct']; rfl)
  rw [hs3] at hs4 I4
  have hJ4 : e4.JT0 e.len e4.sp := by rw [hs4]; exact X4.2.1 _ _ hJ
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have Ru : SR3 x u := ⟨by rw [← hu]; eclobu Rw.1, by rw [← hu]; sl_simp; exact Rw.2.1,
    by rw [← hu]; sl_simp; exact Rw.2.2⟩
  have u9 : u 9 = BitVec.ofNat 64 p := by rw [← hu]; sl_simp; rw [hc 9 (by decide)]; exact y9
  iapply st_ejb hE hn (y := u) (e1 := e4) (tg := e.len) Ru.2.1 (Ru.1 0 (by decide) ▸ hx0)
    (Ru.1 3 (by decide) ▸ hgp) (by rw [← hu]; sl_simp; exact Rw.2.2)
    (by rw [← hu]; sl_simp; rw [hc 18 (by decide)]; exact y18)
    (by have := hJ4.2; have := I4.2.2.2.2.2.2.1; omega)
    $$ HC HΦ Hlo HW HV Hfs HE
  iintro %w2 %⟨hc2, -⟩ Hlo HW HV Hfs HE
  rw [show u 1 &&& 18446744073709551614#64 = &statement_inner+0x4b8#64 by rw [← hu]; sl_simp]
  have Rw2 := Ru.cs hc2
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  have hj := jb_eq e4 e.len
  have hlen : e4.len + 3 ≤ 65535 := by rw [hj.1] at hok'; omega
  obtain ⟨I5, X5⟩ := e4.jumpBack_inv I4 hJ4 hlen
  have hs5 : (e4.jumpBack e.len).sp = e.sp := by rw [hj.2.1, hs4]
  have hk := I5.key_lt (List.mem_cons_self ..)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u2 hu2
  have Ru2 : SR3 x u2 := ⟨by rw [← hu2]; eclobu Rw2.1, by rw [← hu2]; sl_simp; exact Rw2.2.1,
    by rw [← hu2]; sl_simp; exact Rw2.2.2⟩
  iapply patch_jump_spec (x := u2) (a := p) (Ru2.1 0 (by decide) ▸ hx0)
    (by rw [← hu2]; sl_simp; rw [Rw2.2.2]; exact hal) hals
    (by rw [← hu2]; sl_simp; rw [hc2 9 (by decide), u9]) hk $$ HC [Hfs] HE
  · rw [show u2 10 = x 10 by rw [← hu2]; sl_simp; exact Rw2.2.2]; iexact Hfs
  iintro %u3 %hc3 Hfs HE
  rw [show u2 1 &&& 18446744073709551614#64 = &statement_inner+0x4c4#64 by rw [← hu2]; sl_simp]
  have Ru3 := Ru2.cs hc3
  obtain ⟨I6, X6⟩ := Em.patch_inv' I5 hs5.symm
  have hperm : (B ++ chOpn (l' :: L2) e.sp).Perm (l'.br.map (·, e.sp) ++ (B ++ chOpn L2 e.sp)) := by
    rw [chOpn_cons, hco', List.append_nil]
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := B) (l₂ := l'.br.map (·, e.sp))).append_right (chOpn L2 e.sp)
  iapply st_39e4 hE hn (v := u3) (e6 := (e4.jumpBack e.len).patch p) (l := l') (L' := L2) Ru3
    (hF.trans hg) (hX.trans (X4.trans (X5.trans X6))) (by rw [Em.patch_sp, hs5])
    (I6.perm hperm) hL2 $$ HC Hlo H32 Hl H8 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K
    [HT Hfs HE Hcs Hlc] HLp
  · rw [show u2 10 = x 10 by rw [← hu2]; sl_simp; exact Rw2.2.2] at *
    iapply pSt_eq.2; simp only [psRest, Em.patch_nc, Em.patch_nl, Em.patch_ni, hj.2.2.1, hj.2.2.2, jb_ni]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `4000395c`: `while (cond) stmt`. -/
theorem st_395c {v g : Nat → BitVec 64} {ls : List Loc} (R : SR3 x v)
    (hF : FKeep f g) (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e L) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      stB3 x f Φ fa src bs s e B L n tb -∗ pSt (x 10) src bs s e ls -∗ lpAt s L -∗
      WP (AExpr.run ⟨&statement_inner+0x43c#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have hv0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HS #HC #HΦ #Hb ⟨Hlo, H46, S20, S19, S18, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨H32, H6, H8⟩ := slots_46' (x := x) (by omega) $$ H46
  ihave H6 := slots_any 6 _ $$ H6
  ihave ⟨%bs0, %hl0, Hz⟩ := anyBytes_open _ _ $$ H6
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have y10 : y 10 = x 2 - 160 := by rw [← hy]; sl_simp; rw [h2]; bv_omega
  iapply memset_spec y g rwPerm rfl rfl bs0 (by rw [hl0, ← hy]; sl_simp)
    (by rw [← hy]; sl_simp; try exact hv0) Φ $$ Hc [Hz]
  · rw [y10]; iexact Hz
  iintro Hz %y' %hcl
  rw [show y 1 &&& ~~~1#64 = &statement_inner+0x44c#64 by rw [← hy]; sl_simp,
    show (y 11).extractLsb' 0 8 = 0 by rw [← hy]; sl_simp; first | rfl | (rw [hv0]; rfl), hl0, y10]
  ihave ⟨Q0, Q8, Q12, QB, QC⟩ := lp_zero _ $$ Hz
  have Ry' : SR3 x y' := by
    have Ry : SR3 x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
      by rw [← hy]; sl_simp; exact h8⟩
    exact Ry.cs (hcl.mono fun j hj => by simp at hj; rcases hj with rfl | rfl | rfl <;> decide)
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%hl, Hlen, ⟨%b, Hbar⟩, KE⟩ := emAt_label $$ HE
  sl_step Hc with Hfs
  all_goals try (rw [Ry'.2.2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [cs_sext_ofNat (a := e.len) (by omega)]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with Q8
  all_goals try (rw [Ry'.2.1]; bv_omega)
  sl_step Hc
  rw [ext32_ofNat]
  ihave HE := KE $$ Hlen Hbar
  ihave HPr : psRest (x 10) s e.label ls $$ [Hfs HE Hcs Hlc]
  · simp only [psRest, Em.label_nc, Em.label_nl, Em.label_ni]; iframe
  sl_regs y2 hy2
  have Ry2 : SR3 x y2 := ⟨by rw [← hy2]; eclobu Ry'.1, by rw [← hy2]; sl_simp; exact Ry'.2.1,
    by rw [← hy2]; sl_simp; exact Ry'.2.2⟩
  have y2_18 : y2 18 = BitVec.ofNat 64 e.len := by rw [← hy2]; sl_simp
  iapply st_exp hE hn (y := y2) Ry2.2.1 (Ry2.1 0 (by decide) ▸ hx0) (Ry2.1 3 (by decide) ▸ hgp)
    (by rw [← hy2]; sl_simp; exact Ry'.2.2) 488 (cMsg "(") lparen_img (by unfold postTextLen; omega) (by decide)
    (by decide) (by rw [← hy2]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g1 %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y2 1 &&& 18446744073709551614#64 = &statement_inner+0x474#64 by rw [← hy2]; sl_simp]
  have Rw := Ry2.cs hc
  have w18 : w 18 = BitVec.ofNat 64 e.len := by rw [hc 18 (by decide)]; exact y2_18
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have Ry3 : SR3 x y3 := ⟨by rw [← hy3]; eclobu Rw.1, by rw [← hy3]; sl_simp; exact Rw.2.1,
    by rw [← hy3]; sl_simp; exact Rw.2.2⟩
  have y3_18 : y3 18 = BitVec.ofNat 64 e.len := by rw [← hy3]; sl_simp; exact w18
  have hL := e.label_inv hI
  iapply st_pp hE hn (y := y3) Ry3.2.1 (Ry3.1 0 (by decide) ▸ hx0) (Ry3.1 3 (by decide) ▸ hgp)
    (by rw [← hy3]; sl_simp; exact Rw.2.2) (e1 := e.label) (opn := B ++ chOpn L e.sp) hL.1
    (by rw [← hy3]; sl_simp; simp [Rw.1 0 (by decide), hx0]) $$ HC HΦ Hb Hlo HW HG HV [HT HPr] HN
  · iapply pSt_eq.2; iframe
  iintro %w2 %g2 %e2 %⟨hc2, hg2, hok2⟩ Hlo HW HG HV HP HN
  rw [show y3 1 &&& 18446744073709551614#64 = &statement_inner+0x480#64 by rw [← hy3]; sl_simp]
  have Rw2 := Ry3.cs hc2
  have w2_18 : w2 18 = BitVec.ofNat 64 e.len := by rw [hc2 18 (by decide)]; exact y3_18
  ihave ⟨HT, HPr⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y4 hy4
  have Ry4 : SR3 x y4 := ⟨by rw [← hy4]; eclobu Rw2.1, by rw [← hy4]; sl_simp; exact Rw2.2.1,
    by rw [← hy4]; sl_simp; exact Rw2.2.2⟩
  have y4_18 : y4 18 = BitVec.ofNat 64 e.len := by rw [← hy4]; sl_simp; exact w2_18
  iapply st_exp hE hn (y := y4) Ry4.2.1 (Ry4.1 0 (by decide) ▸ hx0) (Ry4.1 3 (by decide) ▸ hgp)
    (by rw [← hy4]; sl_simp; exact Rw2.2.2) 520 (cMsg ")") rparen_img (by unfold postTextLen; omega) (by decide)
    (by decide) (by rw [← hy4]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w3 %g3 %⟨hc3, hg3⟩ Hlo HW HV HT
  rw [show y4 1 &&& 18446744073709551614#64 = &statement_inner+0x490#64 by rw [← hy4]; sl_simp]
  have Rw3 := Ry4.cs hc3
  have w3_18 : w3 18 = BitVec.ofNat 64 e.len := by rw [hc3 18 (by decide)]; exact y4_18
  icases HPr with ⟨Hfs, HE, Hcs, Hlc⟩
  obtain ⟨X2, I2, hs2, -, -⟩ := hok2
  simp only [Em.label_sp] at hs2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have Ry5 : SR3 x y5 := ⟨by rw [← hy5]; eclobu Rw3.1, by rw [← hy5]; sl_simp; exact Rw3.2.1,
    by rw [← hy5]; sl_simp; exact Rw3.2.2⟩
  have y5_18 : y5 18 = BitVec.ofNat 64 e.len := by rw [← hy5]; sl_simp; exact w3_18
  have hcp : cPops 34 = 1 ∧ cPushes 34 = 0 := by decide
  iapply st_ej hE hn (y := y5) (e1 := e2) (op := 34) Ry5.2.1 (Ry5.1 0 (by decide) ▸ hx0)
    (Ry5.1 3 (by decide) ▸ hgp) (by rw [← hy5]; sl_simp; exact Rw3.2.2)
    (by rw [← hy5]; sl_simp; simp [Rw3.1 0 (by decide), hx0]) (by decide)
    (by rw [hcp.1]; omega) $$ HC HΦ Hlo HW HV Hfs HE
  iintro %w4 %⟨hc4, h10', -⟩ Hlo HW HV Hfs HE
  rw [show y5 1 &&& 18446744073709551614#64 = &statement_inner+0x49c#64 by rw [← hy5]; sl_simp]
  have Rw4 := Ry5.cs hc4
  have w4_18 : w4 18 = BitVec.ofNat 64 e.len := by rw [hc4 18 (by decide)]; exact y5_18
  rw [hcp.1, hcp.2]
  ihave ⟨%hok', HE⟩ := emAt_ok $$ HE
  have hlen : e2.len + 3 ≤ 65535 := by rw [eI_len] at hok'; simp [Em.u16b] at hok'; omega
  obtain ⟨I3, X3⟩ := e2.emitJump_inv I2 (op := 34) (pops := 1) (by decide) (effOf_jif _).1
    (by omega) hlen
  have hs3 : (e2.emitIns 34 1 0 (u16b 65535)).sp = e.sp := by rw [emitIns_sp]; omega
  rw [show e2.sp - 1 = e.sp by omega] at I3
  have hJ : (e2.emitIns 34 1 0 (u16b 65535)).JT0 e.len e.sp := (X2.trans X3).2.1 _ _ hL.2.2
  iapply st_39bc hE hn (v := w4) (e3 := e2.emitIns 34 1 0 (u16b 65535)) (p := e2.len + 1) Rw4
    w4_18 h10' (hF.trans (hg.trans (hg2.trans hg3))) (hL.2.1.trans (X2.trans X3)) hs3 I3 hJ hC
    $$ HS HC HΦ Hb Hlo H32 [Q0 Q8 Q12 QB QC] H8 S20 S19 S18 S9 S8 S1 HW HG HV HN HTl HX K
    [HT Hfs HE Hcs Hlc] HLp
  · unfold lpS
    simp only [ctBv, pl32, List.map_nil]
    iframe Q8 QB QC
    isplitl [Q0]; · iexists _; iexact Q0
    iexists _; iexact Q12
  · iapply pSt_eq.2; simp only [psRest, emitIns_nc, emitIns_nl, emitIns_ni]; iframe

end wh

end JuicySteak.Sep
