import JuicySteak.Sep.CompStmtD
import JuicySteak.Sep.BootMem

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
theorem st_lb {e1 : Em} {B1 : List (Nat × Nat)} {L1 : List Lp} {ls : List Loc} {ct : Option Nat}
    (hy10 : y 10 = x 10) (hy11 : y 11 = x 2 - 160)
    (hI : e1.Inv (B1 ++ chOpn L1 e1.sp)) (hC : ChCt e1 (⟨x 2 - 160, ct, [], []⟩ :: L1)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ stLo x n tb -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e1 ls -∗ nestAt (x 10) n -∗
      tlAt s tb -∗ lpAt s L1 -∗ cxX (x 10) -∗ lpS (x 2 - 160) ⟨x 2 - 160, ct, [], []⟩ -∗
      (∀ w g' e2 ls' l' L2, ⌜Clobbers y w callerSaved ∧ FKeep g g' ∧
          StE e1 e2 B1 (⟨x 2 - 160, ct, [], []⟩ :: L1) (l' :: L2) ∧ (l'.ct.isSome → l'.co = [])⌝ -∗
        stLo x n tb -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs s e2 ls' -∗
        nestAt (x 10) n -∗ tlAt s tb -∗ lpAt s L2 -∗ cxX (x 10) -∗ lpS (x 2 - 160) l' -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004178#64, y, g⟩) {{ Φ }} := by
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
  sl_step Hc with Hfs
  all_goals try (rw [hy10]; done)
  sl_step Hc
  sl_step Hc with A0
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HH
  all_goals try bv_omega
  sl_step Hc with HN
  all_goals try (rw [hy10]; done)
  sl_step Hc with A3
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with A2
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with A1
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with Q0
  all_goals try (rw [hy11]; done)
  sl_step Hc
  sl_step Hc with HH
  all_goals try bv_omega
  sl_step Hc with HN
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
    iapply syntax_error_lit (x := w) (pm := pm) (fa := fa) (fn := fn) 372 _
      (by rw [← hw]; sl_simp; try exact hy0) (by rw [← hw]; sl_simp; exact hy3)
      (by rw [← hw]; sl_simp; rw [hy2]; bv_omega) (by rw [← hw]; sl_simp; rw [hy2]; bv_omega)
      (by rw [← hw]; sl_simp; try rfl) nest_img (by omega) (by decide) (by decide) (by decide)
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
  have z9 : z 9 = x 2 - 160 := by rw [← hz]; sl_simp; exact hy11
  have z18 : z 18 = 24576#64 := by rw [← hz]; sl_simp
  have z1 : z 1 = 0x400041c8#64 := by rw [← hz]; sl_simp
  have hEz : pEnv z src bs s (stW (n + 1) tb) :=
    ⟨by rw [zA 0 (by decide)]; exact hy0, by rw [zA 3 (by decide)]; exact hy3,
      by rw [z2]; bv_omega, by rw [z2]; bv_omega, by rw [z10]; exact hal, hals, hbs, hsrc1, hsrc2⟩
  have hI' : e1.Inv (B1 ++ chOpn (⟨x 2 - 160, ct, [], []⟩ :: L1) e1.sp) := by
    rw [chOpn_cons]; exact hI
  iapply HS $$ %z %g %Φ %pm %fa %fn %src %bs %s %e1 %B1 %(Lp.mk (x 2 - 160) ct [] [] :: L1) %ls
    %(n + 1) %tb %⟨hEz, by omega, hI', hC⟩ HC HΦ Hb [Hs] HW HG HV [HT Hfs HE Hcs Hlc] [HN] HTl
    [HH Q0 Q8 Q12 QB QC HCh] [HX] [K Hlo A0 A1 A2 A3]
  · rw [z2, show x 2 - 448 - BitVec.ofNat 64 (8 * stW (n + 1) tb) =
      x 2 - 416 - BitVec.ofNat 64 (8 * (stW (n + 1) tb + 4)) by bv_omega]; iexact Hs
  · rw [z10]; iapply pSt_eq.2; iframe; simp only [psRest]; iframe
  · rw [z10]; simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  · iapply (lpAt_eq _ _).2; iexists (x 2 - 160)
    rw [hy11]; iframe HH
    iapply (lpChain_cons _ _ _).2; isplitr
    · ipureintro; refine ⟨rfl, by bv_omega, by bv_omega, fun _ => rfl⟩
    iexists h; iframe
  · rw [z10]; iexact HX
  iintro %w %g' %e2 %ls' %L' %⟨hc, hg, hok⟩ Hs HW HG HV HP HN HTl HLp HX
  rw [z10, z1, z2, show (0x400041c8#64 : BitVec 64) &&& 18446744073709551614#64 = 0x400041c8#64 by rfl]
  obtain ⟨hext, hsp', hInv, hmap⟩ := hok
  cases L' with
  | nil => simp at hmap
  | cons l' L2 =>
  simp only [List.map_cons, List.cons.injEq] at hmap
  obtain ⟨hhd, hmap⟩ := hmap
  have hla : l'.a = x 2 - 160 := congrArg Prod.fst hhd
  have hlc : l'.ct = ct := congrArg Prod.snd hhd
  have w2 : w 2 = x 2 - 448 := by rw [hc 2 (by decide)]; exact z2
  have w8 : w 8 = x 10 := by rw [hc 8 (by decide)]; exact z8
  have w9 : w 9 = x 2 - 160 := by rw [hc 9 (by decide)]; exact z9
  have w18 : w 18 = 24576#64 := by rw [hc 18 (by decide)]; exact z18
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%h', HH, HCh⟩ := (lpAt_eq s _).1 $$ HLp
  ihave ⟨%⟨ha, hne, hal8, hco⟩, %nx, P0, P8, P12, PB, PC, Hr⟩ := (lpChain_cons h' l' L2).1 $$ HCh
  rw [ha, hla]
  sl_step Hc with HN
  all_goals try (rw [w8]; done)
  sl_step Hc with Hfs
  all_goals try (rw [w8]; done)
  sl_step Hc with P0
  all_goals try (rw [w9]; bv_omega)
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [w8]; done)
  sl_step Hc with A3
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc with A2
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc
  sl_step Hc with HH
  all_goals try (rw [w18]; bv_omega)
  sl_step Hc with A1
  all_goals try (rw [w2]; bv_omega)
  sl_step Hc with A0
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
          e'.nconsts = e.nconsts ∧ e'.nlocals = e.nlocals⌝ -∗
        ptsN (c + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e' -∗ ptsN (q + 272#64) (.own 1) rwPerm 8 pb -∗
        ptsN (q + 280#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 pbs.length) -∗
        gbuf pb (4 * cap) (intsBytes (pl32 pbs)) -∗
        WP (AExpr.run ⟨0x40003a50#64, v', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x400039fc#64, v, g⟩) {{ Φ }} := by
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
  sl_step Hc with Hpb
  all_goals try (rw [v2]; bv_omega)
  sl_step Hc
  sl_step Hc with Hlen
  all_goals try (rw [v15]; bv_omega)
  sl_step Hc
  sl_step Hc with Hw
  all_goals try (rw [v13, sh2 (by omega)]; done)
  all_goals try bv_omega
  have hb16 : pbs[i] < 2 ^ 16 := by omega
  rw [cs_sext_ofNat (by omega : pbs[i] < 2 ^ 31)]
  sl_step Hc with Hpc
  all_goals try (rw [v15]; bv_omega)
  sl_step Hc
  sl_step Hc with H6
  all_goals try (rw [v15]; bv_omega)
  sl_step Hc
  sl_step Hc with Hb
  all_goals try bv_omega
  ihave Bc := KB $$ Hb
  ihave ⟨%w2, %hw2, Hb, KB⟩ := gbuf_setB (pbs[i] + 1) (by simp; omega) (by simp; omega) $$ Bc
  sl_step Hc with Hfs
  all_goals try (rw [v8]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hpc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hb
  all_goals try bv_omega
  ihave Bc := KB $$ Hb
  sl_step Hc with Hfs
  all_goals try (rw [v8]; done)
  sl_step Hc with Hn
  all_goals try (rw [v2]; done)
  sl_step Hc with H3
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
    iintro %v' %e' %⟨hc', hx', hsp', hI'', hnc, hnl⟩ Hfs HE Hpb Hn HB
    iapply K $$ %v' %e' %⟨zc.trans hc', hX.trans hx', by simpa using hsp', hI'', by simpa using hnc,
      by simpa using hnl⟩ Hfs [HE] Hpb Hn HB
    unfold emAt bufAt; iexact HE
  · sl_regs z hz
    have zc : Clobbers v z callerSaved := by
      rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    have hie : i + 1 = pbs.length := by simp at hlt; omega
    have hdr : pbs.drop (i + 1) = [] := List.drop_of_length_le (by omega)
    rw [hdr] at hI'
    iapply K $$ %z %(e.patch pbs[i]) %⟨zc, hX, rfl, by simpa using hI', rfl, rfl⟩ Hfs [HE] Hpb Hn HB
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

omit HG in
/-- A `Loop` off the chain back to stack slots. -/
theorem lpS_slots (p : Addr) (l : Lp) : lpS p l ⊢ slots p 6 := by
  unfold lpS plAt
  iintro ⟨⟨%nx, A⟩, B, ⟨%w, C⟩, ⟨%p1, %c1, -, D1, D2, D3, -⟩, ⟨%p2, %c2, -, E1, E2, E3, -⟩⟩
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
      WP (AExpr.run ⟨0x40003a60#64, v, g⟩) {{ Φ }} := by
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
      WP (AExpr.run ⟨0x40003a50#64, v, g⟩) {{ Φ }} := by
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
  sl_step Hc with D1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  iapply free_spec $$ Hc
  sl_simp
  sl_step Hc with E1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  iapply free_spec $$ Hc
  sl_simp
  sl_regs z hz
  have hz' : Clobbers v z (1 :: callerSaved) := by
    rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  have R' : SR3 x z := ⟨hR.trans (hz'.mono fun j hj => by
      simp only [List.mem_cons] at hj ⊢; rcases hj with h | h <;> simp [h]),
    (hz' 2 (by decide)).trans h2, (hz' 8 (by decide)).trans h8⟩
  ihave H6 := lpS_slots (x 2 - 160) l $$ [Hnx Hct Hw D1 D2 D3 D4 E1 E2 E3 E4]
  · unfold lpS plAt; iframe Hnx Hct Hw
    isplitl [D1 D2 D3 D4]
    · iexists pb, cap; isplitr; · ipureintro; exact hc
      iframe
    · iexists pc, cap'; isplitr; · ipureintro; exact hc'
      iframe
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
      WP (AExpr.run ⟨0x400039e4#64, v, g⟩) {{ Φ }} := by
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
  sl_step Hc with D2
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
    sl_step Hc with Hfs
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
    iintro %v' %e7 %⟨hc', hx7, hsp7, hI7, hnc, hnl⟩ Hfs HE D1 D2 D4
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
      rw [hnc, hnl]; iframe

end wh

end JuicySteak.Sep
