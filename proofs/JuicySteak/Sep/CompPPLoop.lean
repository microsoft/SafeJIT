/-
`primary_postfix`'s postfix loop (`400017b4`): `.length`, calls and indexing.
-/
import JuicySteak.Sep.CompPPAdv

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

/-! ## Pure facts -/

omit G HG in
theorem ExprOk.trans {e0 e1 e2 : Em} {opn : List (Nat × Nat)} {k k' : Nat} (h1 : ExprOk e0 e1 opn k)
    (h2 : ExprOk e1 e2 opn k') : ExprOk e0 e2 opn (k + k') :=
  ⟨h1.1.trans h2.1, h2.2.1, by rw [h2.2.2.1, h1.2.2.1]; omega, h2.2.2.2.trans h1.2.2.2⟩

omit G HG in
theorem ins_ok {e0 e : Em} {opn : List (Nat × Nat)} {k op po pu : Nat} {args : List (BitVec 8)}
    (h : ExprOk e0 e opn k) (hop : op < Op.COUNT) (hnj : ¬ IsJmp op)
    (hargs : args.length = opArgBytes op) (heff : effOf op args = (po, pu)) (hpo : po ≤ k)
    (hm : (e.emitIns op po pu args).maxSp ≤ 30000) (hL : (e.emitIns op po pu args).len ≤ 65535)
    (hc : op = Op.CONST → u16l args < e.nconsts)
    (hl : op = Op.GET_LOCAL ∨ op = Op.SET_LOCAL → u16l args < e.nlocals)
    (hg : op = Op.GET_GLOBAL ∨ op = Op.SET_GLOBAL → u16l args < 4096) :
    ExprOk e0 (e.emitIns op po pu args) opn (k - po + pu) := by
  obtain ⟨X, I, hs, hn⟩ := h
  obtain ⟨I', X'⟩ := e.emitIns_inv' I hop hnj hargs heff (by omega) hm hL hc hl hg
  exact ⟨X.trans X', I', by rw [emitIns_sp]; omega, by rw [emitIns_nl]; exact hn⟩

/-- The arithmetic side of `LvOk`. -/
def LvC (e : Em) (kd : BitVec 32) (i : Nat) : Prop :=
  i < 2 ^ 16 ∧ (kd = 0#32 ∨ kd = 1#32 ∨ kd = 2#32 ∨ kd = 3#32) ∧ (kd = 1#32 → i < e.nlocals) ∧
    (kd = 2#32 → i < 4096)

omit G HG in
theorem LvOk.c {r : BitVec 64} {e : Em} {kd : BitVec 32} {i : Nat} (h : LvOk r e kd i) : LvC e kd i :=
  h.2.2

omit G HG in
theorem lvLoad_ok {e0 e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i : Nat}
    (h : ExprOk e0 e opn (lvW kd)) (hlv : LvC e kd i)
    (hm : (lvLoad e kd i).maxSp ≤ 30000) (hL : (lvLoad e kd i).len ≤ 65535) :
    ExprOk e0 (lvLoad e kd i) opn 1 := by
  obtain ⟨hi, hk, hl, hg⟩ := hlv
  obtain ⟨u1, u2, -, -⟩ := eff_u16 i
  have hu := u16l_u16b i (by omega)
  rcases hk with k | k | k | k <;> subst k
  · exact h
  · simp only [lvLoad, if_true] at hm hL ⊢
    have := ins_ok (k := 0) h (by decide) (by decide) rfl u1 (Nat.zero_le _) hm hL (by nop)
      (fun _ => by rw [hu]; exact hl rfl) (by nop)
    simpa using this
  · simp only [lvLoad, show ((2#32 : BitVec 32) = 1#32) = False by decide, if_false, if_true] at hm hL ⊢
    have := ins_ok (k := 0) h (by decide) (by decide) rfl u2 (Nat.zero_le _) hm hL (by nop) (by nop)
      (fun _ => by rw [hu]; exact hg rfl)
    simpa using this
  · simp only [lvLoad, show ((3#32 : BitVec 32) = 1#32) = False by decide,
      show ((3#32 : BitVec 32) = 2#32) = False by decide, if_false, if_true] at hm hL ⊢
    have := ins_ok (k := 2) h (by decide) (by decide) rfl (by decide) (by decide) hm hL (by nop) (by nop) (by nop)
    simpa using this

omit G HG in
theorem lvLoad_nl (e : Em) (kd : BitVec 32) (i : Nat) : (lvLoad e kd i).nlocals = e.nlocals := by
  unfold lvLoad; repeat' split
  all_goals simp [emitIns_nl]

omit G HG in
theorem emitIns_nc (e : Em) (op pops pushes : Nat) (args : List (BitVec 8)) :
    (e.emitIns op pops pushes args).nconsts = e.nconsts := by
  simp [emitIns_eq]

omit G HG in
theorem lvLoad_nc (e : Em) (kd : BitVec 32) (i : Nat) : (lvLoad e kd i).nconsts = e.nconsts := by
  unfold lvLoad; repeat' split
  all_goals simp [emitIns_nc]

omit G HG in
theorem lv_pack {e : Em} {kd : BitVec 32} {i : Nat} (h : LvC e kd i) :
    LvOk ((kd.setWidth 64 &&& 0xffffffff#64) ||| BitVec.ofNat 64 i <<< 32) e kd i := by
  refine ⟨?_, ?_, h⟩
  · bv_decide
  · have hi : (BitVec.ofNat 64 i).toNat < 2 ^ 16 := by
      have := h.1; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have : BitVec.ofNat 32 i = (BitVec.ofNat 64 i).setWidth 32 := by
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    rw [this]
    generalize BitVec.ofNat 64 i = w at hi ⊢
    have : w < 65536#64 := by rw [BitVec.lt_def]; simpa using hi
    bv_decide

omit G HG in
theorem ppr_cl {x v w : Nat → BitVec 64} {L : List Nat} (h : PPR x v) (hc : Clobbers v w L)
    (hL : ∀ j ∈ L, j ∈ ppL ∧ j ≠ 2 ∧ j ≠ 8) : PPR x w := by
  obtain ⟨h1, e2, e8⟩ := h
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · rw [hc k (fun hk' => hk (hL k hk').1)]; exact h1 k hk
  · rw [hc 2 (fun h' => (hL 2 h').2.1 rfl)]; exact e2
  · rw [hc 8 (fun h' => (hL 8 h').2.2 rfl)]; exact e8

omit G HG in
theorem cl_ext {v u w : Nat → BitVec 64} {L L' : List Nat} (h1 : Clobbers v u L) (h2 : Clobbers u w L')
    (h : ∀ j ∈ L', j ∈ L) : Clobbers v w L :=
  h1.trans (h2.mono h)

/-! ## The loop -/

/-- The parser state but the tokens. -/
abbrev psRest (c s : Addr) (e : Em) (ls : List Loc) : IP :=
  iprop(ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e ∗
    (∃ cs, ⌜e.nconsts = cs.length⌝ ∗ csAt s cs) ∗ lcAt s ls e.nlocals)

theorem pSt_eq {c src : Addr} {bs : List Byte} {s : Addr} {e : Em} {ls : List Loc} :
    pSt c src bs s e ls ⊣⊢ cTk c src bs ∗ psRest c s e ls := .rfl

/-- The registers at the loop head: the lvalue so far has kind `kd` in `s2` and index `i` in
`s5 >> 32`; `s1 = 1`, `s4 = 1000`, `s6 = 0xffffffff`, `s7 = 0x4000e000`. -/
def LI (x f v g : Nat → BitVec 64) (e e' : Em) (opn : List (Nat × Nat)) (kd : BitVec 32) (i : Nat) :
    Prop :=
  PPR x v ∧ FB f g ∧ v 9 = 1#64 ∧ v 20 = 1000#64 ∧ v 22 = 0xffffffff#64 ∧ v 23 = 0x4000e000#64 ∧
    v 21 = BitVec.ofNat 64 i <<< 32 ∧ v 18 = kd.setWidth 64 ∧ ExprOk e e' opn (lvW kd) ∧ LvC e' kd i

/-- The loop head `400017b4` (the Löb hypothesis). -/
abbrev ppLH (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(∀ v g e' kd i, ⌜LI x f v g e e' opn kd i⌝ -∗ ppBd x f Φ fa src bs s e opn ls n -∗
    pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨0x400017b4#64, v, g⟩) {{ Φ }})

omit G HG in
/-- The string `"length"` at `4000e298`. -/
theorem len_img : (postText.drop 548).take ((cMsg "length").length + 1) = cMsg "length" ++ [0] := by
  decide +kernel

omit G HG in
/-- The message at `4000e2a0`. -/
theorem lenE_img : (postText.drop 556).take ((cMsg "only the .length property is supported").length + 1) =
    cMsg "only the .length property is supported" ++ [0] := by
  decide +kernel

omit G HG in
theorem nest_img : (postText.drop 372).take ((cMsg "nesting too deep").length + 1) =
    cMsg "nesting too deep" ++ [0] := by
  decide +kernel

omit G HG in
theorem rbrk_img : (postText.drop 420).take ((cMsg "]").length + 1) = cMsg "]" ++ [0] := by
  decide +kernel

omit G HG in
theorem rpar_img : (postText.drop 396).take ((cMsg ")").length + 1) = cMsg ")" ++ [0] := by
  decide +kernel

omit G HG in
theorem nest_inc {n : Nat} (h : n < 1000) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 n) + 1#64))) = BitVec.ofNat 32 (n + 1) := by
  have k : ∀ b : BitVec 32, b < 1000#32 → BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 b + 1#64))) = b + 1#32 := by
    intro b; bv_decide
  rw [k _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; try omega

omit G HG in
theorem nest_dec {n : Nat} (h : n < 1000) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 (n + 1)) + 18446744073709551615#64))) = BitVec.ofNat 32 n := by
  have k : ∀ b : BitVec 32, b < 1000#32 → BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (b + 1#32) + 18446744073709551615#64))) = b := by
    intro b; bv_decide
  have e : BitVec.ofNat 32 (n + 1) = BitVec.ofNat 32 n + 1#32 := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  rw [e, k _ (by rw [BitVec.lt_def]; simp; omega)]

omit HG in
/-- The stack below `primary_postfix`'s frame is what `parse_prec_inner` needs one level deeper. -/
theorem ppLo_ppi {x : Nat → BitVec 64} {n : Nat} (hn : n ≤ 1000) :
    ppLo x n ⊣⊢ slots (x 2 - 160 - BitVec.ofNat 64 (8 * ppW (n + 1))) (ppW (n + 1)) := by
  have h := ppW_succ hn
  have h1 := ppW_ge (n + 1)
  have hl := ppW_le n
  unfold ppLo
  rw [show ppW n - 44 = ppW (n + 1) by omega,
    show x 2 - BitVec.ofNat 64 (8 * (ppW n - 24)) = x 2 - 160 - BitVec.ofNat 64 (8 * ppW (n + 1)) by
      rw [show 8 * (ppW n - 24) = 160 + 8 * ppW (n + 1) by omega, BitVec.ofNat_add]; bv_omega]
  exact .rfl

section pp
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * (ppW n - 24) ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length < 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001864`: `.length`. -/
theorem pp_dot {v g : Nat → BitVec 64} {e' : Em} {kd : BitVec 32} {i o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) (hF : FB f g) (h9 : v 9 = 1#64) (h20 : v 20 = 1000#64) (h22 : v 22 = 0xffffffff#64)
    (h23 : v 23 = 0x4000e000#64) (h21 : v 21 = BitVec.ofNat 64 i <<< 32)
    (hok : ExprOk e e' opn (lvW kd)) (hlv : LvOk (v 18) e' kd i) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ ppLH x f Φ fa src bs s e opn ls n -∗
      ppBd x f Φ fa src bs s e opn ls n -∗ lxAt (x 10) src bs o ln -∗ tokW (x 10 + 32#64) -∗
      tokAt (x 10 + 80#64) src bs t2 -∗ psRest (x 10) s e' ls -∗
      WP (AExpr.run ⟨0x40001864#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #IH ⟨Hlo, ⟨H6, HSp, H2, S88, H4, S72, S64, S56, S48, S40, S32, S24, S16, S8⟩, HW, HG,
    HV, HN, K⟩ HL HT HX ⟨Hfs, HE, Hcs, Hlc⟩
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  iapply pp_adv1864 hx0 hgp hsp hsl hal hbs R $$ HC HΦ Hb Hlo H6 HSp HW HV HL HT HX
  iintro %w %g1 %⟨hw, hg1, w10, w11⟩ Hlo H6 HSp HW HV HT
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu hw
  have u2 : u 2 = x 2 - 160 := by rw [uA 2 (by decide)]; exact R.2.1
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp; exact w10
  ihave ⟨Hlo, Hs⟩ := (pp_carve 196 (by omega) hsl).1 $$ Hlo
  iapply load_lv_spec (x := u) (f := g1) (i := i) (kd := kd) (by rw [uA 0 (by decide)]; exact hv0)
    (by rw [uA 3 (by decide)]; exact hv3) (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)
    (by rw [u10]; exact hal) hals (by rw [← hu]; sl_simp; rw [w11]; exact hlv.1)
    (by rw [← hu]; sl_simp; rw [w11]; exact hlv.2.1) hlv.2.2.1
    (fun h => by have := hok.2.2.1; subst h; simp [lvW] at this; omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [u2, show x 2 - 160 - BitVec.ofNat 64 (8 * 196) = x 2 - 160 - 1568 by rfl]; iexact Hs
  · rw [u10]; iexact Hfs
  iintro %z %hz Hs HW HV Hfs HE
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 := lvLoad_ok hok hlv.c hb1.2 hb1.1
  have zA : Clobbers v z (1 :: callerSaved) := cl_ext uA hz (by decide)
  have z2 : z 2 = x 2 - 160 := by rw [zA 2 (by decide)]; exact R.2.1
  have z8 : z 8 = x 10 := by rw [zA 8 (by decide)]; exact R.2.2
  rw [show u 1 &&& 18446744073709551614#64 = 0x400018e8#64 by rw [← hu]; sl_simp, u2, u10]
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 196 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 196) = x 2 - 160 - 1568 by rfl]; iexact Hs
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by rw [← hy]; eclobu zA
  have y2 : y 2 = x 2 - 160 := by rw [yA 2 (by decide)]; exact R.2.1
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact z8
  ihave ⟨Hlo, Hs⟩ := (pp_carve 204 (by omega) hsl).1 $$ Hlo
  iapply expect_ident_spec (x := y) (f := g1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [y2]; bv_omega) (by rw [y2]; bv_omega)
    (by rw [y10]; exact hal) hbs hsrc $$ HC HΦ Hb [-Hs HW HV HT] [Hs] HW HV [HT]
  rotate_left
  · rw [y2, show x 2 - 160 - BitVec.ofNat 64 (8 * 204) = x 2 - 160 - 1632 by rfl]; iexact Hs
  · rw [y10]; iexact HT
  simp only [eiK]
  rw [show y 1 &&& 18446744073709551614#64 = 0x400018f0#64 by rw [← hy]; sl_simp, y2, y10]
  iintro %y' %g2 %nm %⟨hy', hg2, hnm⟩ #Hnm Hs HW HV HT
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 204 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 204) = x 2 - 160 - 1632 by rfl]; iexact Hs
  have y'A : Clobbers v y' (1 :: callerSaved) := cl_ext yA hy' (by decide)
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) 548 _ len_img (by omega) $$ HI
  sl_step Hc
  sl_step Hc
  sl_regs z2 hz2
  have z2A : Clobbers v z2 (1 :: callerSaved) := by rw [← hz2]; eclobu y'A
  iapply strcmp_spec z2 g2 .discard .discard rwPerm pm rfl hpm nm (cMsg "length")
    (by rw [z2A 0 (by decide)]; exact hv0) Φ $$ Hc [] [] [-]
  · rw [show z2 10 = y' 10 by rw [← hz2]; sl_simp]; iexact Hnm
  · rw [show z2 11 = 0x4000e298#64 by rw [← hz2]; sl_simp; rw [y'A 23 (by decide), h23]; rfl]
    unfold cstrQ; isplitr; · ipureintro; decide
    iexact HM
  iintro - - %z3 %hz3
  rw [show z2 1 &&& ~~~1#64 = 0x400018f8#64 by rw [← hz2]; sl_simp]
  have z3A : Clobbers v z3 (1 :: callerSaved) := cl_ext z2A hz3 (by decide)
  sl_step Hc
  sl_cases hne
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w2 hw2
    have w2A : Clobbers v w2 (1 :: callerSaved) := by rw [← hw2]; eclobu z3A
    iapply pp_se_lit hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w2) (g := g2) 556 _
      (by rw [w2A 2 (by decide)]; exact R.2.1) (by rw [w2A 0 (by decide)]; exact hv0)
      (by rw [w2A 3 (by decide)]; exact hv3) (by rw [← hw2]; sl_simp; try rfl) lenE_img (by omega)
      (by decide) (by decide) (by decide) $$ HC HΦ HV Hlo HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w2 hw2
  have w2A : Clobbers v w2 (1 :: callerSaved) := by rw [← hw2]; eclobu z3A
  have w22 : w2 2 = x 2 - 160 := by rw [w2A 2 (by decide)]; exact R.2.1
  have w210 : w2 10 = x 10 := by rw [← hw2]; sl_simp; rw [z3A 8 (by decide)]; exact R.2.2
  ihave ⟨Hlo, Hs⟩ := (pp_carve 190 (by omega) hsl).1 $$ Hlo
  have ok1s := ok1.2.2.1
  iapply emit_op_effect_spec (x := w2) (f := g2) (op := 41) (pops := 1) (pushes := 1)
    (by rw [w2A 0 (by decide)]; exact hv0) (by rw [w2A 3 (by decide)]; exact hv3)
    (by rw [w22]; bv_omega) (by rw [w22]; bv_omega) (by rw [w210]; exact hal) hals
    (by rw [← hw2]; sl_simp; rw [z3A 0 (by decide), hv0]; rfl) (by rw [← hw2]; sl_simp; rw [z3A 0 (by decide), hv0]; rfl) (by rw [← hw2]; sl_simp; rw [z3A 0 (by decide), hv0]; rfl)
    (by decide) (by omega) (by decide) $$ HC HΦ HV [Hs] HW [Hfs] HE [-]
  · rw [w22, show x 2 - 160 - BitVec.ofNat 64 (8 * 190) = x 2 - 160 - 1520 by rfl]; iexact Hs
  · rw [w210]; iexact Hfs
  iintro %- %w3 %hw3 Hs HW HV Hfs HE
  ihave ⟨%hb2, HE⟩ := emAt_ok $$ HE
  rw [show w2 1 &&& 18446744073709551614#64 = 0x40001910#64 by rw [← hw2]; sl_simp, w22, w210]
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 190 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 190) = x 2 - 160 - 1520 by rfl]; iexact Hs
  sl_step Hc
  sl_step Hc
  sl_regs w4 hw4
  have w3A : Clobbers v w3 (1 :: callerSaved) := cl_ext w2A hw3 (by decide)
  have w3A' : Clobbers v w3 (18 :: 1 :: callerSaved) := w3A.mono (by decide)
  have w4A : Clobbers v w4 (18 :: 1 :: callerSaved) := by rw [← hw4]; eclobu w3A'
  have ok2 := ins_ok (op := 41) (po := 1) (pu := 1) (args := []) ok1 (by decide) (by decide) rfl
    (by decide) (by omega) hb2.2 hb2.1 (by nop) (by nop) (by nop)
  have hlv' : LvC ((lvLoad e' kd i).emitIns 41 1 1 []) 0#32 i :=
    ⟨hlv.c.1, .inl rfl, by nop, by nop⟩
  have hLI : LI x f w4 g2 e ((lvLoad e' kd i).emitIns 41 1 1 []) opn 0#32 i := by
    refine ⟨ppr_cl R w4A (by decide), hF.keep (hg1.trans hg2), ?_, ?_, ?_, ?_, ?_, ?_, ok2, hlv'⟩
    · rw [w4A 9 (by decide)]; exact h9
    · rw [w4A 20 (by decide)]; exact h20
    · rw [w4A 22 (by decide)]; exact h22
    · rw [w4A 23 (by decide)]; exact h23
    · rw [w4A 21 (by decide)]; exact h21
    · rw [← hw4]; sl_simp; rw [w3A 0 (by decide), hv0]; rfl
  iapply IH $$ %w4 %g2 %((lvLoad e' kd i).emitIns 41 1 1 []) %0#32 %i %hLI [-HT Hfs HE Hcs Hlc] [-]
  · simp only [ppBd, ppFr]
    iframe Hlo; iframe HW; iframe HG; iframe HV; iframe HN; iframe K
    iframe H6; iframe HSp; iframe H2; iframe S88; iframe H4; iframe S72; iframe S64; iframe S56
    iframe S48; iframe S40; iframe S32; iframe S24; iframe S16; iexact S8
  · iapply pSt_eq.2
    iframe HT
    ihave Hfs : ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s $$ [Hfs]
    · rw [← w210]; iexact Hfs
    simp only [psRest]
    iframe Hfs
    rw [show (Em.emitOpEffect (lvLoad e' kd i) 41 1 1) = (lvLoad e' kd i).emitIns 41 1 1 [] from rfl]
    iframe HE
    rw [emitIns_nc, lvLoad_nc, emitIns_nl, lvLoad_nl]
    iframe Hcs; iexact Hlc


set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `40001c14`: `syntax_error("expected '%s' ...", "]", cur.len, cur.start)`. -/
theorem pp_err1c14 {u g : Nat → BitVec 64} {t1 : Tok} (h2 : u 2 = x 2 - 160) (h8 : u 8 = x 10)
    (hu0 : u 0 = 0) (hu3 : u 3 = gpAddr) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ cpVarsF fa -∗ ppLo x n -∗
      rtWorld -∗ tokAt (x 10 + 32#64) src bs t1 -∗ WP (AExpr.run ⟨0x40001c14#64, u, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb HV Hlo HW HT
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ HT
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc with K1
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with K2a
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply pp_se_ex hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (off := t1.off) 420 (cMsg "]")
    (by rw [← hw]; sl_simp; try exact h2) (by rw [← hw]; sl_simp; try exact hu0)
    (by rw [← hw]; sl_simp; try exact hu3) (by rw [← hw]; sl_simp; try rfl)
    (by rw [← hw]; sl_simp; try rfl) rbrk_img (by omega) (by decide) (by decide)
    (by rw [← hw]; sl_simp) (by omega) $$ HC HΦ Hb HV Hlo HW

set_option maxHeartbeats 4000000 in
/-- `40001e5c`: `syntax_error("nesting too deep")`. -/
theorem pp_err1e5c {u g : Nat → BitVec 64} (h2 : u 2 = x 2 - 160) (hu0 : u 0 = 0) (hu3 : u 3 = gpAddr) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ ppLo x n -∗ rtWorld -∗
      WP (AExpr.run ⟨0x40001e5c#64, u, g⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hlo HW
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  iapply pp_se_lit hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (g := g) 372 _
    (by rw [← hw]; sl_simp; try exact h2) (by rw [← hw]; sl_simp; try exact hu0)
    (by rw [← hw]; sl_simp; try exact hu3) (by rw [← hw]; sl_simp; try rfl) nest_img (by omega)
    (by decide) (by decide) (by decide) $$ HC HΦ HV Hlo HW

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40001b5c`: indexing `[e]`. -/
theorem pp_brk {v g : Nat → BitVec 64} {e' : Em} {kd : BitVec 32} {i o : Nat} {ln : BitVec 32} {t2 : Tok}
    (R : PPR x v) (hF : FB f g) (h9 : v 9 = 1#64) (h20 : v 20 = 1000#64) (h22 : v 22 = 0xffffffff#64)
    (h23 : v 23 = 0x4000e000#64) (h21 : v 21 = BitVec.ofNat 64 i <<< 32)
    (hok : ExprOk e e' opn (lvW kd)) (hlv : LvOk (v 18) e' kd i) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ ppLH x f Φ fa src bs s e opn ls n -∗
      □ PPI -∗ ppBd x f Φ fa src bs s e opn ls n -∗ lxAt (x 10) src bs o ln -∗ tokW (x 10 + 32#64) -∗
      tokAt (x 10 + 80#64) src bs t2 -∗ psRest (x 10) s e' ls -∗
      WP (AExpr.run ⟨0x40001b5c#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  unfold PPI
  iintro #HC #HΦ #Hb #IH #HPI ⟨Hlo, ⟨H6, HSp, H2, S88, H4, S72, S64, S56, S48, S40, S32, S24, S16, S8⟩, HW,
    HG, HV, HN, K⟩ HL HT HX ⟨Hfs, HE, Hcs, Hlc⟩
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  iapply pp_adv1b5c hx0 hgp hsp hsl hal hbs R $$ HC HΦ Hb Hlo H6 HSp HW HV HL HT HX
  iintro %w %g1 %⟨hw, hg1, w10, w11⟩ Hlo H6 HSp HW HV HT
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu hw
  have u2 : u 2 = x 2 - 160 := by rw [uA 2 (by decide)]; exact R.2.1
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp; exact w10
  ihave ⟨Hlo, Hs⟩ := (pp_carve 196 (by omega) hsl).1 $$ Hlo
  iapply load_lv_spec (x := u) (f := g1) (i := i) (kd := kd) (by rw [uA 0 (by decide)]; exact hv0)
    (by rw [uA 3 (by decide)]; exact hv3) (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)
    (by rw [u10]; exact hal) hals (by rw [← hu]; sl_simp; rw [w11]; exact hlv.1)
    (by rw [← hu]; sl_simp; rw [w11]; exact hlv.2.1) hlv.2.2.1
    (fun h => by have := hok.2.2.1; subst h; simp [lvW] at this; omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [u2, show x 2 - 160 - BitVec.ofNat 64 (8 * 196) = x 2 - 160 - 1568 by rfl]; iexact Hs
  · rw [u10]; iexact Hfs
  iintro %z %hz Hs HW HV Hfs HE
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 := lvLoad_ok hok hlv.c hb1.2 hb1.1
  have zA : Clobbers v z (1 :: callerSaved) := cl_ext uA hz (by decide)
  have z2 : z 2 = x 2 - 160 := by rw [zA 2 (by decide)]; exact R.2.1
  have z8 : z 8 = x 10 := by rw [zA 8 (by decide)]; exact R.2.2
  rw [show u 1 &&& 18446744073709551614#64 = 0x40001be0#64 by rw [← hu]; sl_simp, u2, u10]
  ihave Hlo : ppLo x n $$ [Hlo Hs]
  · iapply (pp_carve 196 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 160 - BitVec.ofNat 64 (8 * 196) = x 2 - 160 - 1568 by rfl]; iexact Hs
  sl_step Hc with HN
  all_goals try (rw [z8]; bv_omega)
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [z8]; bv_omega)
  sl_step Hc
  sl_cases hlt
  · sl_regs w2 hw2
    iapply pp_err1e5c hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [← hw2]; sl_simp; exact z2) (by rw [← hw2]; sl_simp; rw [zA 0 (by decide)]; exact hv0)
      (by rw [← hw2]; sl_simp; rw [zA 3 (by decide)]; exact hv3) $$ HC HΦ HV Hlo HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; rw [zA 20 (by decide), h20] at hlt; exact hlt (by decide)
  have yA : Clobbers v y (1 :: callerSaved) := by rw [← hy]; eclobu zA
  have y2 : y 2 = x 2 - 160 := by rw [yA 2 (by decide)]; exact R.2.1
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact z8
  have hW := ppW_succ (n := n) (by omega)
  have hWl := ppW_le n
  have hE : pEnv y src bs s (ppW (n + 1)) :=
    ⟨by rw [yA 0 (by decide)]; exact hv0, by rw [yA 3 (by decide)]; exact hv3,
      by rw [y2]; bv_omega, by rw [y2]; bv_omega, by rw [y10]; exact hal, hals, hbs, hsrc.1, hsrc.2⟩
  iapply HPI $$ %y %g1 %Φ %pm %fa %fn %src %bs %s %(lvLoad e' kd i) %opn %ls %(n + 1) %1
    %⟨hE, by rw [← hy]; sl_simp; rw [zA 0 (by decide), hv0]; rfl, by omega, by omega, ok1.2.1⟩
    HC HΦ Hb [Hlo] HW HG HV [HT Hfs HE Hcs Hlc] [HN] [-]
  · rw [y2]; iapply (ppLo_ppi (by omega)).1; iexact Hlo
  · rw [y10]; iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe Hfs; iframe HE
    rw [lvLoad_nc, lvLoad_nl]; iframe Hcs; iexact Hlc
  · rw [y10]; simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  simp only [ppiK]
  rw [show y 1 &&& 18446744073709551614#64 = 0x40001bfc#64 by rw [← hy]; sl_simp, y2, y10]
  iintro %x' %f' %e3 %⟨hx', hf', ok3⟩ Hs HW HG HV HP HN
  ihave Hlo : ppLo x n $$ [Hs]
  · iapply (ppLo_ppi (by omega)).2; iexact Hs
  have xA : Clobbers v x' (1 :: callerSaved) := cl_ext yA hx' (by decide)
  have x2' : x' 2 = x 2 - 160 := by rw [xA 2 (by decide)]; exact R.2.1
  have x8' : x' 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o', %ln', %t1, %t2', HL, H1, HX⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc with HN
  all_goals try (rw [x8']; bv_omega)
  sl_step Hc with K0a
  all_goals try (rw [x8']; bv_omega)
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [x8']; bv_omega)
  sl_step Hc
  sl_step Hc
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_cases hk
  · ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
    sl_step Hc with K2a
    all_goals try (rw [x8']; bv_omega)
    ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
    · iframe
    sl_step Hc
    sl_cases hl
    · sl_regs w2 hw2
      iapply pp_err1c14 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2) (t1 := t1)
        (by rw [← hw2]; sl_simp; exact x2') (by rw [← hw2]; sl_simp; exact x8')
        (by rw [← hw2]; sl_simp; rw [xA 0 (by decide)]; exact hv0)
        (by rw [← hw2]; sl_simp; rw [xA 3 (by decide)]; exact hv3) $$ HC HΦ Hb HV Hlo HW
        [K0 K1 K2 K3 K4 K5 KD]
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    sl_step Hc with K1
    all_goals try (rw [x8']; bv_omega)
    sl_step Hc
    ihave ⟨%h0b, HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
      iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
    ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) t1.off src (by simp; omega) $$ HS
    sl_step Hc with Hj
    all_goals try bv_omega
    sl_step Hc
    sl_cases hb
    · sl_regs w2 hw2
      iapply pp_err1c14 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2) (t1 := t1)
        (by rw [← hw2]; sl_simp; exact x2') (by rw [← hw2]; sl_simp; exact x8')
        (by rw [← hw2]; sl_simp; rw [xA 0 (by decide)]; exact hv0)
        (by rw [← hw2]; sl_simp; rw [xA 3 (by decide)]; exact hv3) $$ HC HΦ Hb HV Hlo HW
        [K0 K1 K2 K3 K4 K5 KD]
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    sl_regs w2 hw2
    have w2A : Clobbers v w2 (1 :: callerSaved) := by rw [← hw2]; eclobu xA
    iapply pp_adv1c48 hx0 hgp hsp hsl hal hbs (ppr_cl R w2A (by decide)) (o := o') (ln := ln') (t2 := t2')
      $$ HC HΦ Hb Hlo H6 HSp HW HV HL [K0 K1 K2 K3 K4 K5] HX
    · iexists _, _, _, _, _, _; iframe
    iintro %w3 %g3 %⟨hw3, hg3, w318⟩ Hlo H6 HSp HW HV HT
    have w3A : Clobbers v w3 (1 :: 18 :: callerSaved) := cl_ext (w2A.mono (by decide)) hw3 (by decide)
    have hLI : LI x f w3 g3 e e3 opn 3#32 i := by
      refine ⟨ppr_cl R w3A (by decide), hF.keep ((hg1.trans hf').trans hg3), ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ⟨hlv.c.1, .inr (.inr (.inr rfl)), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩⟩
      · rw [w3A 9 (by decide)]; exact h9
      · rw [w3A 20 (by decide)]; exact h20
      · rw [w3A 22 (by decide)]; exact h22
      · rw [w3A 23 (by decide)]; exact h23
      · rw [w3A 21 (by decide)]; exact h21
      · rw [w318]; rfl
      · have := ok1.trans ok3; simpa [lvW] using this
    iapply IH $$ %w3 %g3 %e3 %3#32 %i %hLI [-HT Hfs HE Hcs Hlc] [-]
    · simp only [ppBd, ppFr]
      iframe Hlo; iframe HW; iframe HG; iframe HV; iframe HN; iframe K
      iframe H6; iframe HSp; iframe H2; iframe S88; iframe H4; iframe S72; iframe S64; iframe S56
      iframe S48; iframe S40; iframe S32; iframe S24; iframe S16; iexact S8
    · iapply pSt_eq.2
      iframe HT; simp only [psRest]; iframe Hfs; iframe HE; iframe Hcs; iexact Hlc
  sl_regs w2 hw2
  iapply pp_err1c14 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2) (t1 := t1)
    (by rw [← hw2]; sl_simp; exact x2') (by rw [← hw2]; sl_simp; exact x8')
    (by rw [← hw2]; sl_simp; rw [xA 0 (by decide)]; exact hv0)
    (by rw [← hw2]; sl_simp; rw [xA 3 (by decide)]; exact hv3) $$ HC HΦ Hb HV Hlo HW [K0 K1 K2 K3 K4 K5 KD]
  iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
  iframe

end pp

end JuicySteak.Sep
