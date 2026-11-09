/-
`var_declaration(c, is_var)` (`40002bec`): `name [= expr], ...`, declaring locals or
assigning globals.
-/
import JuicySteak.Sep.CompPPIEntry

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

omit G HG in
theorem nest_slt2 {n : Nat} (h : n < 1000) : (1000#64).slt (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 n) + 1#64))))) =
    false := by
  have k : ∀ b : BitVec 32, b < 1000#32 → (1000#64).slt (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 b + 1#64))))) = false := by
    intro b; bv_decide
  exact k _ (by rw [BitVec.lt_def]; simp; omega)

/-- What a statement leaves: `e'` extends `e`, keeps the invariant and the stack depth. -/
def StOk (e e' : Em) (opn : List (Nat × Nat)) : Prop := e.Ext e' ∧ e'.Inv opn ∧ e'.sp = e.sp

omit G HG in
theorem StOk.refl {e : Em} {opn : List (Nat × Nat)} (h : e.Inv opn) : StOk e e opn :=
  ⟨Em.Ext.refl e, h, rfl⟩

omit G HG in
theorem inv_nl {e : Em} {opn : List (Nat × Nat)} {k : Nat} (h : e.Inv opn) (hk : e.nlocals ≤ k) :
    ({ e with nlocals := k } : Em).Inv opn := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, fun pc hpc hd => ?_, a10, a11, a12, a13⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := a9 pc hpc hd
  exact ⟨b1, b2, b3, b4, b5, b6, b7, fun h => Nat.lt_of_lt_of_le (b8 h) hk, b9⟩

omit G HG in
theorem ext_nl {e : Em} {k : Nat} (hk : e.nlocals ≤ k) : e.Ext { e with nlocals := k } :=
  ⟨Nat.le_refl _, fun _ _ h => h, fun _ _ h => h, Nat.le_refl _, hk, Nat.le_refl _⟩

omit G HG in
/-- Storing the expression's value into a variable (`SET_LOCAL`/`SET_GLOBAL`). -/
theorem set_ok {e e1 : Em} {opn : List (Nat × Nat)} {op i : Nat} (hx : e.Ext e1) (hI : e1.Inv opn)
    (hsp : e1.sp = e.sp + 1) (hop : op = Op.SET_LOCAL ∨ op = Op.SET_GLOBAL)
    (hl : op = Op.SET_LOCAL → i < e1.nlocals) (hg : op = Op.SET_GLOBAL → i < 4096) (hi : i < 65536)
    (hm : (e1.emitIns op 1 0 (Em.u16b i)).maxSp ≤ 30000)
    (hL : (e1.emitIns op 1 0 (Em.u16b i)).len ≤ 65535) :
    StOk e (e1.emitIns op 1 0 (Em.u16b i)) opn := by
  have hu := u16l_u16b i hi
  have he := eff_u16 i
  obtain ⟨I', X'⟩ := e1.emitIns_inv' hI (op := op) (pops := 1) (pushes := 0) (args := Em.u16b i)
    (by rcases hop with rfl | rfl <;> decide) (by rcases hop with rfl | rfl <;> decide)
    (by rcases hop with rfl | rfl <;> rfl) (by rcases hop with rfl | rfl <;> simp [he])
    (by omega) hm hL (fun h => by rcases hop with rfl | rfl <;> exact absurd h (by decide))
    (fun h => by rw [hu]; exact hl (by rcases hop with rfl | rfl <;> simp_all [Op.SET_LOCAL, Op.GET_LOCAL, Op.SET_GLOBAL]))
    (fun h => by rw [hu]; exact hg (by rcases hop with rfl | rfl <;> simp_all [Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL]))
  exact ⟨hx.trans X', I', by rw [emitIns_sp]; omega⟩

omit G HG in
theorem vd_zb0 (i : Nat) : ((BitVec.ofNat 64 i) &&& 255#64).setWidth 8 = BitVec.ofNat 8 i := by
  have k : ∀ b : BitVec 64, BitVec.setWidth 8 (b &&& 255#64) = b.setWidth 8 := by intro b; bv_decide
  rw [k]; apply BitVec.eq_of_toNat_eq; simp

omit G HG in
theorem vd_zb1 {i : Nat} (hi : i < 65536) :
    (BitVec.signExtend 64 ((BitVec.extractLsb' 0 32 (BitVec.ofNat 64 i)).sshiftRight 8) &&& 255#64).setWidth 8 =
      BitVec.ofNat 8 (i / 256) := by
  have k : ∀ b : BitVec 64, b < 65536#64 → BitVec.setWidth 8 (BitVec.signExtend 64
      ((BitVec.extractLsb' 0 32 b).sshiftRight 8) &&& 255#64) = (b >>> 8).setWidth 8 := by
    intro b; bv_decide
  rw [k _ (by rw [BitVec.lt_def]; simp; omega)]; apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow]; omega

theorem lcAt_ok {s : Addr} {ls : List Loc} {nl : Nat} : lcAt s ls nl ⊢ ⌜LocOk ls nl⌝ ∗ lcAt s ls nl := by
  iintro H
  unfold lcAt
  icases H with ⟨%h, H⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · ipureintro; exact h
  iexact H

theorem lcAt_sd {s : Addr} {ls : List Loc} {nl : Nat} : lcAt s ls nl ⊢
    ∃ sd : BitVec 32, ptsN (s + 24664#64) (.own 1) rwPerm 4 sd ∗
      (ptsN (s + 24664#64) (.own 1) rwPerm 4 sd -∗ lcAt s ls nl) := by
  iintro H
  unfold lcAt
  icases H with ⟨%h, A, B, C, D, ⟨%sd, E⟩, #F⟩
  iexists sd
  iframe E
  iintro E
  isplitr
  · ipureintro; exact h
  iframe
  iexact F

/-- `fs->toplevel` of the `FnState` at `s`. -/
abbrev tlAt (s : Addr) (b : BitVec 8) : IP := iprop(ptsN (s + 24668#64) (.own 1) rwPerm 1 b)

/-- The registers `var_declaration` changes. -/
def vdL : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: 25 :: callerSaved

/-- The registers at `var_declaration`'s loop head. -/
def VR (x v : Nat → BitVec 64) : Prop :=
  Clobbers x v vdL ∧ v 2 = x 2 - 144 ∧ v 8 = x 10 ∧ v 18 = 1#64 ∧ v 19 = 0x6000#64 ∧ v 21 = undefV ∧
    v 22 = 1000#64 ∧ v 23 = x 11 ∧ v 24 = 44#64 ∧ v 25 = 61#64

omit G HG in
theorem VR.cl {x v w : Nat → BitVec 64} (h : VR x v) (hc : Clobbers v w callerSaved) : VR x w := by
  obtain ⟨hA, h2, h8, h18, h19, h21, h22, h23, h24, h25⟩ := h
  exact ⟨hA.trans (hc.mono fun j hj => by unfold vdL; simp [hj]),
    (hc 2 (by decide)).trans h2, (hc 8 (by decide)).trans h8, (hc 18 (by decide)).trans h18,
    (hc 19 (by decide)).trans h19, (hc 21 (by decide)).trans h21, (hc 22 (by decide)).trans h22,
    (hc 23 (by decide)).trans h23, (hc 24 (by decide)).trans h24, (hc 25 (by decide)).trans h25⟩

omit G HG in
theorem VR.cl9 {x v w : Nat → BitVec 64} (h : VR x v) (hc : Clobbers v w (9 :: callerSaved)) : VR x w := by
  obtain ⟨hA, h2, h8, h18, h19, h21, h22, h23, h24, h25⟩ := h
  exact ⟨hA.trans (hc.mono fun j hj => by unfold vdL; simp only [List.mem_cons] at *; rcases hj with h | h <;> simp [h]),
    (hc 2 (by decide)).trans h2, (hc 8 (by decide)).trans h8, (hc 18 (by decide)).trans h18,
    (hc 19 (by decide)).trans h19, (hc 21 (by decide)).trans h21, (hc 22 (by decide)).trans h22,
    (hc 23 (by decide)).trans h23, (hc 24 (by decide)).trans h24, (hc 25 (by decide)).trans h25⟩

omit G HG in
theorem VR.mono {x v w : Nat → BitVec 64} {L : List Nat} (h : VR x v) (hc : Clobbers v w L)
    (hL : ∀ j ∈ L, j = 1 ∨ j = 9 ∨ j ∈ callerSaved) : VR x w := by
  obtain ⟨hA, h2, h8, h18, h19, h21, h22, h23, h24, h25⟩ := h
  have k : ∀ j, ¬ (j = 1 ∨ j = 9 ∨ j ∈ callerSaved) → j ∉ L := fun j hj hm => hj (hL j hm)
  exact ⟨hA.trans (hc.mono fun j hj => by
      rcases hL j hj with h | h | h <;> simp [vdL, h]),
    (hc 2 (k 2 (by decide))).trans h2, (hc 8 (k 8 (by decide))).trans h8,
    (hc 18 (k 18 (by decide))).trans h18, (hc 19 (k 19 (by decide))).trans h19,
    (hc 21 (k 21 (by decide))).trans h21, (hc 22 (k 22 (by decide))).trans h22,
    (hc 23 (k 23 (by decide))).trans h23, (hc 24 (k 24 (by decide))).trans h24, (hc 25 (k 25 (by decide))).trans h25⟩

omit G HG in
theorem VR.cs {x v w : Nat → BitVec 64} (h : VR x v) (hc : Clobbers v w callerSaved) : VR x w :=
  h.mono hc fun j hj => Or.inr (Or.inr hj)

omit G HG in
theorem VR.cs1 {x v w : Nat → BitVec 64} (h : VR x v) (hc : Clobbers v w (1 :: callerSaved)) : VR x w :=
  h.mono hc fun j hj => by
    simp only [List.mem_cons] at hj; rcases hj with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- `var_declaration`'s callees' stack. -/
abbrev vdLo (x : Nat → BitVec 64) (n : Nat) : IP :=
  slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n - 18)

/-- `var_declaration`'s frame: the scratch token, a pad word and the saved registers. -/
abbrev vdFr (x : Nat → BitVec 64) : IP :=
  iprop(tokW (x 2 - 144) ∗ (∃ a, sv (x 2 - 96) a) ∗ sv (x 2 - 88) (x 25) ∗ sv (x 2 - 80) (x 24) ∗
    sv (x 2 - 72) (x 23) ∗ sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗
    sv (x 2 - 40) (x 19) ∗ sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗
    sv (x 2 - 8) (x 1))

omit HG in
theorem vd_unframe (s : Addr) : slots (s - 144) 18 ⊢
    tokW (s - 144) ∗ (∃ a, sv (s - 96) a) ∗ (∃ a, sv (s - 88) a) ∗ (∃ a, sv (s - 80) a) ∗
      (∃ a, sv (s - 72) a) ∗ (∃ a, sv (s - 64) a) ∗ (∃ a, sv (s - 56) a) ∗ (∃ a, sv (s - 48) a) ∗
      (∃ a, sv (s - 40) a) ∗ (∃ a, sv (s - 32) a) ∗ (∃ a, sv (s - 24) a) ∗ (∃ a, sv (s - 16) a) ∗
      (∃ a, sv (s - 8) a) := by
  iintro H
  ihave ⟨H6, H⟩ := (slots_split (a := s - 144) (b := s - 96) 6 12 (by bv_omega)).1 $$ H
  ihave H6 := (slots_tokW _).1 $$ H6
  iframe H6
  simp only [slots]
  rw [show s - 96 + 8 = s - 88 by bv_omega, show s - 88 + 8 = s - 80 by bv_omega,
    show s - 80 + 8 = s - 72 by bv_omega, show s - 72 + 8 = s - 64 by bv_omega,
    show s - 64 + 8 = s - 56 by bv_omega, show s - 56 + 8 = s - 48 by bv_omega,
    show s - 48 + 8 = s - 40 by bv_omega, show s - 40 + 8 = s - 32 by bv_omega,
    show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  ihave ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, -⟩ := H
  iframe

omit HG in
theorem vd_frame (s : Addr) : tokW (s - 144) ∗ (∃ a, sv (s - 96) a) ∗ (∃ a, sv (s - 88) a) ∗
      (∃ a, sv (s - 80) a) ∗ (∃ a, sv (s - 72) a) ∗ (∃ a, sv (s - 64) a) ∗ (∃ a, sv (s - 56) a) ∗
      (∃ a, sv (s - 48) a) ∗ (∃ a, sv (s - 40) a) ∗ (∃ a, sv (s - 32) a) ∗ (∃ a, sv (s - 24) a) ∗
      (∃ a, sv (s - 16) a) ∗ (∃ a, sv (s - 8) a) ⊢ slots (s - 144) 18 := by
  iintro ⟨H6, H0, H1, H2, H3, H4, H5, H6', H7, H8, H9, H10, H11⟩
  iapply (slots_split (a := s - 144) (b := s - 96) 6 12 (by bv_omega)).2
  isplitl [H6]; · iapply (slots_tokW _).2; iexact H6
  simp only [slots]
  rw [show s - 96 + 8 = s - 88 by bv_omega, show s - 88 + 8 = s - 80 by bv_omega,
    show s - 80 + 8 = s - 72 by bv_omega, show s - 72 + 8 = s - 64 by bv_omega,
    show s - 64 + 8 = s - 56 by bv_omega, show s - 56 + 8 = s - 48 by bv_omega,
    show s - 48 + 8 = s - 40 by bv_omega, show s - 40 + 8 = s - 32 by bv_omega,
    show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  iframe

/-- The continuation of `var_declaration`. -/
abbrev vdK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(∀ x' f' e' ls', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ StOk e e' opn ∧ ls <+: ls'⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
    pSt (x 10) src bs s e' ls' -∗ nestAt (x 10) n -∗ tlAt s tb -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- `var_declaration`'s resources besides the parser state. -/
abbrev vdB (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(vdLo x n ∗ vdFr x ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗ nestAt (x 10) n ∗ tlAt s tb ∗
    vdK x f Φ fa src bs s e opn ls n tb)

/-- The loop head `40002c44` (the Löb hypothesis). -/
abbrev vdLH (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(∀ v g e' ls', ⌜VR x v ∧ FKeep f g ∧ StOk e e' opn ∧ ls <+: ls'⌝ -∗
    vdB x f Φ fa src bs s e opn ls n tb -∗ pSt (x 10) src bs s e' ls' -∗
    WP (AExpr.run ⟨&var_declaration+0x58#64, v, g⟩) {{ Φ }})

section vd
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  {tb : BitVec 8} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

theorem vd_carve (k : Nat) (hk : k ≤ ppW n - 18) :
    vdLo x n ⊣⊢ slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n - 18 - k) ∗
      slots (x 2 - 144 - BitVec.ofNat 64 (8 * k)) k := by
  have h1 := ppW_ge n
  have h2 := ppW_le n
  exact slots_split_top k hk (by bv_omega)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40002cc4`: the epilogue. -/
theorem vd_exit {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} (R : VR x v) (hF : FKeep f g)
    (hok : StOk e e' opn) (hls : ls <+: ls') :
    ⊢ □ textCode -∗ vdB x f Φ fa src bs s e opn ls n tb -∗ pSt (x 10) src bs s e' ls' -∗
      WP (AExpr.run ⟨&var_declaration+0xd8#64, v, g⟩) {{ Φ }} := by
  obtain ⟨hR, h2, h8, -⟩ := R
  have h1 := ppW_ge n
  iintro #Hc ⟨Hlo, ⟨H6, P, S25, S24, S23, S22, S21, S20, S19, S18, S9, S8, S1⟩, HW, HG, HV, HN, HT, K⟩ HP
  sl_step Hc with S1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S9
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S18
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S19
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S20
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S21
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S22
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S23
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S24
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S25
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hC : Clobbers x w callerSaved := by
    have hA : Clobbers x w vdL := by rw [← hw]; eclobu hR
    refine clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix
      (clob_fix (clob_fix (clob_fix hA ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
    all_goals (rw [h2]; bv_omega)
  iapply K $$ %w %g %e' %ls' %⟨hC, hF, hok, hls⟩ [Hlo H6 P S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV
    [HP] HN HT
  · iapply (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * ppW n)) (b := x 2 - 144) (k := ppW n) 18
      (by omega) (by bv_omega)).2
    iframe Hlo
    iapply vd_frame
    iframe
  · iexact HP

set_option maxHeartbeats 32000000 in
/-- `40002e20`: the inline `advance(c)` past `,`, back to the loop head. -/
theorem vd_adv2e20 {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok} (R : VR x v) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ vdLo x n -∗ tokW (x 2 - 144) -∗
      rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗
      (∀ w g', ⌜Clobbers v w (1 :: callerSaved) ∧ FKeep g g'⌝ -∗ vdLo x n -∗
        tokW (x 2 - 144) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
        WP (AExpr.run ⟨&var_declaration+0x58#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&var_declaration+0x234#64, v, g⟩) {{ Φ }} := by
  obtain ⟨hR, h2, h8, -⟩ := R
  have hv0 : v 0 = 0 := (hR 0 (by decide)).trans hx0
  have hv3 : v 3 = gpAddr := (hR 3 (by decide)).trans hgp
  have h1 := ppW_ge n
  iintro #HC #HΦ #Hb Hlo H6 HW HV HL ⟨%c0, %c1, %c2, %c3, %c4, %c5, C0, C1, C2, C3, C4, C5⟩ HN K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%ht2, N0, N1, N2, N3, N4, N5, ND⟩ := tokAt_eq.1 $$ HN
  sl_step Hc with N0
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N1
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N2
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N3
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N4
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N5
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with C0
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with C1
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with C2
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with C3
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with C4
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with C5
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have u0 : u 0 = 0 := by rw [← hu]; sl_simp; try exact hv0
  have u3 : u 3 = gpAddr := by rw [← hu]; sl_simp; exact hv3
  have u2 : u 2 = x 2 - 144 := by rw [← hu]; sl_simp; exact h2
  have u10 : u 10 = x 2 - 144 := by rw [← hu]; sl_simp; exact h2
  have u11 : u 11 = x 10 := by rw [← hu]; sl_simp; exact h8
  have u8 : u 8 = x 10 := by rw [← hu]; sl_simp; exact h8
  have u1 : u 1 = &var_declaration+0x270#64 := by rw [← hu]; sl_simp
  have uA : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  ihave ⟨Hlo, Hs⟩ := (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 192 (by omega)).1 $$ Hlo
  iapply lex_spec (x := u) (f := g) u0 u3 (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)
    (by rw [u10]; bv_omega) (by rw [u11]; exact hal) hbs (o := o) (ln := ln) $$ HC HΦ Hb
    [K Hlo C0 C1 C2 C3 C4 C5 N0 N1 N2 N3 N4 N5 ND] [Hs] [H6] HV HW [HL]
  rotate_left
  · rw [u2, show x 2 - 144 - 1536 = x 2 - 144 - BitVec.ofNat 64 (8 * 192) by rfl]; iexact Hs
  · rw [u10]; iexact H6
  · rw [u11]; iexact HL
  simp only [lexK]
  rw [u1, u10, u11, u2]
  iintro %x' %f' %o' %ln' %tk %⟨hc', hf', h10'⟩ Hs HW HV HL HT
  have e2 : x' 2 = x 2 - 144 := by rw [hc' 2 (by decide), u2]
  have e8 : x' 8 = x 10 := by rw [hc' 8 (by decide), u8]
  have e3 : x' 3 = gpAddr := by rw [hc' 3 (by decide), u3]
  have e0 : x' 0 = 0 := by rw [hc' 0 (by decide), u0]
  have eA : Clobbers v x' (1 :: callerSaved) :=
    uA.trans (hc'.mono fun j hj => by simp only [List.mem_cons] at hj ⊢; simp [hj])
  rw [show (1073753692#64 &&& 18446744073709551614#64 : BitVec 64) = &var_declaration+0x270#64 by decide]
  ihave ⟨%htk, T0, T1, T2, T3, T4, T5, TD⟩ := tokAt_eq.1 $$ HT
  ihave ⟨Hfa, %wl, Hl⟩ := (show cpVarsF fa ⊢ iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
    ∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) from .rfl) $$ HV
  sl_step Hc with T1
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T2
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T3
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T4
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T5
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T0
  all_goals try (rw [e2]; bv_omega)
  ihave ⟨C2a, C2b⟩ := cs_split8 _ _ $$ C2
  sl_step Hc with C2b
  all_goals try (rw [e8]; bv_omega)
  ihave C2 := ptsN_join8 _ _ $$ [C2a C2b]
  · iframe
  sl_step Hc with N1
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N0
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N2
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N3
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N4
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N5
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with Hl
  all_goals try (rw [e3]; rfl)
  sl_step Hc
  sl_regs w hw
  have hA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu eA
  iapply K $$ %w %f' %⟨hA, hf'⟩ [Hlo Hs] [T0 T1 T2 T3 T4 T5] HW [Hfa Hl]
    [HL C0 C1 C2 C3 C4 C5 N0 N1 N2 N3 N4 N5 ND TD]
  · iapply (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 192 (by omega)).2; iframe Hlo
    rw [show x 2 - 144 - BitVec.ofNat 64 (8 * 192) = x 2 - 144 - 1536 by rfl]; iexact Hs
  · iexists _, _, _, _, _, _; iframe
  · unfold cpVarsF; iframe Hfa; iexists _; iexact Hl
  unfold cTk; iexists o', ln', t2, tk
  iframe HL
  isplitl [C0 C1 C2 C3 C4 C5 ND]
  · iapply tokAt_eq.2; isplitr; · ipureintro; exact ht2
    iframe
  iapply tokAt_eq.2; isplitr; · ipureintro; exact htk
  iframe


set_option maxHeartbeats 32000000 in
/-- `40002d0c`: the inline `advance(c)` past `=` and `c->nesting++`, failing at nesting `1000`. -/
theorem vd_adv2d0c {v g : Nat → BitVec 64} {o : Nat} {ln : BitVec 32} {t2 : Tok} (R : VR x v) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ vdLo x n -∗ tokW (x 2 - 144) -∗
      rtWorld -∗ cpVarsF fa -∗ lxAt (x 10) src bs o ln -∗
      tokW (x 10 + 32#64) -∗ tokAt (x 10 + 80#64) src bs t2 -∗ nestAt (x 10) n -∗
      (∀ w g', ⌜Clobbers v w (1 :: callerSaved) ∧ FKeep g g' ∧ n < 1000⌝ -∗ vdLo x n -∗
        tokW (x 2 - 144) -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗ nestAt (x 10) (n + 1) -∗
        WP (AExpr.run ⟨&var_declaration+0x1a8#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&var_declaration+0x120#64, v, g⟩) {{ Φ }} := by
  obtain ⟨hR, h2, h8, -, -, -, h22, -⟩ := R
  have hv0 : v 0 = 0 := (hR 0 (by decide)).trans hx0
  have hv3 : v 3 = gpAddr := (hR 3 (by decide)).trans hgp
  have h1 := ppW_ge n
  iintro #HC #HΦ #Hb Hlo H6 HW HV HL ⟨%c0, %c1, %c2, %c3, %c4, %c5, C0, C1, C2, C3, C4, C5⟩ HN HX K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%ht2, N0, N1, N2, N3, N4, N5, ND⟩ := tokAt_eq.1 $$ HN
  sl_step Hc with N0
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N1
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N2
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N3
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N4
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N5
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with C0
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with C1
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with C2
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with C3
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with C4
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with C5
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have u0 : u 0 = 0 := by rw [← hu]; sl_simp; try exact hv0
  have u3 : u 3 = gpAddr := by rw [← hu]; sl_simp; exact hv3
  have u2 : u 2 = x 2 - 144 := by rw [← hu]; sl_simp; exact h2
  have u10 : u 10 = x 2 - 144 := by rw [← hu]; sl_simp; exact h2
  have u11 : u 11 = x 10 := by rw [← hu]; sl_simp; exact h8
  have u8 : u 8 = x 10 := by rw [← hu]; sl_simp; exact h8
  have u1 : u 1 = &var_declaration+0x15c#64 := by rw [← hu]; sl_simp
  have uA : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  ihave ⟨Hlo, Hs⟩ := (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 192 (by omega)).1 $$ Hlo
  iapply lex_spec (x := u) (f := g) u0 u3 (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)
    (by rw [u10]; bv_omega) (by rw [u11]; exact hal) hbs (o := o) (ln := ln) $$ HC HΦ Hb
    [K HX Hlo C0 C1 C2 C3 C4 C5 N0 N1 N2 N3 N4 N5 ND] [Hs] [H6] HV HW [HL]
  rotate_left
  · rw [u2, show x 2 - 144 - 1536 = x 2 - 144 - BitVec.ofNat 64 (8 * 192) by rfl]; iexact Hs
  · rw [u10]; iexact H6
  · rw [u11]; iexact HL
  simp only [lexK]
  rw [u1, u10, u11, u2]
  iintro %x' %f' %o' %ln' %tk %⟨hc', hf', h10'⟩ Hs HW HV HL HT
  have e2 : x' 2 = x 2 - 144 := by rw [hc' 2 (by decide), u2]
  have e8 : x' 8 = x 10 := by rw [hc' 8 (by decide), u8]
  have e3 : x' 3 = gpAddr := by rw [hc' 3 (by decide), u3]
  have e0 : x' 0 = 0 := by rw [hc' 0 (by decide), u0]
  have eA : Clobbers v x' (1 :: callerSaved) :=
    uA.trans (hc'.mono fun j hj => by simp only [List.mem_cons] at hj ⊢; simp [hj])
  rw [show (1073753416#64 &&& 18446744073709551614#64 : BitVec 64) = &var_declaration+0x15c#64 by decide]
  ihave ⟨%htk, T0, T1, T2, T3, T4, T5, TD⟩ := tokAt_eq.1 $$ HT
  ihave ⟨Hfa, %wl, Hl⟩ := (show cpVarsF fa ⊢ iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
    ∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) from .rfl) $$ HV
  sl_step Hc with HX
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with T1
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T2
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T3
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T4
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T5
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T0
  all_goals try (rw [e2]; bv_omega)
  ihave ⟨C2a, C2b⟩ := cs_split8 _ _ $$ C2
  sl_step Hc with C2b
  all_goals try (rw [e8]; bv_omega)
  ihave C2 := ptsN_join8 _ _ $$ [C2a C2b]
  · iframe
  sl_step Hc
  sl_step Hc with N0
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with Hl
  all_goals try (rw [e3]; rfl)
  sl_step Hc with N1
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N2
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N3
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N4
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N5
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  sl_step Hc with HX
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  have e22 : x' 22 = 1000#64 := by rw [hc' 22 (by decide)]; rw [← hu]; sl_simp; exact h22
  rw [e22] at *
  sl_cases hb
  · have hn' : n = 1000 := by
      apply Classical.byContradiction; intro hc
      rw [nest_slt2 (by omega)] at hb; exact absurd hb (by decide)
    subst hn'
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have w2 : w 2 = x 2 - 144 := by rw [← hw]; sl_simp; exact e2
    ihave Hlo := (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 192 (by omega)).2 $$ [Hlo Hs]
    · iframe Hlo; rw [show x 2 - 144 - BitVec.ofNat 64 (8 * 192) = x 2 - 144 - 1536 by rfl]; iexact Hs
    ihave ⟨-, Hs⟩ := (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 180 (by omega)).1 $$ Hlo
    iapply syntax_error_lit (x := w) (pm := pm) (fa := fa) (fn := fn) 372 _
      (by rw [← hw]; sl_simp; try exact e0) (by rw [← hw]; sl_simp; exact e3)
      (by rw [w2]; bv_omega) (by rw [w2]; bv_omega)
      (by rw [← hw]; sl_simp; try rfl) nest_img (by omega) (by decide) (by decide) (by decide) $$ HC
      [Hfa Hl] [Hs] HW HΦ
    · unfold cpVarsF; iframe Hfa; iexists _; iexact Hl
    rw [w2]; iexact Hs
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; exact hb (by decide)
  sl_regs w hw
  have hA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu eA
  iapply K $$ %w %f' %⟨hA, hf', hn1⟩ [Hlo Hs] [T0 T1 T2 T3 T4 T5] HW [Hfa Hl]
    [HL C0 C1 C2 C3 C4 C5 N0 N1 N2 N3 N4 N5 ND TD] [HX]
  · iapply (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 192 (by omega)).2; iframe Hlo
    rw [show x 2 - 144 - BitVec.ofNat 64 (8 * 192) = x 2 - 144 - 1536 by rfl]; iexact Hs
  · iexists _, _, _, _, _, _; iframe
  · unfold cpVarsF; iframe Hfa; iexists _; iexact Hl
  · unfold cTk; iexists o', ln', t2, tk
    iframe HL
    isplitl [C0 C1 C2 C3 C4 C5 ND]
    · iapply tokAt_eq.2; isplitr; · ipureintro; exact ht2
      iframe
    iapply tokAt_eq.2; isplitr; · ipureintro; exact htk
    iframe
  simp only [nestAt]; rw [← nest_inc hn1]; iexact HX

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_op_effect(c, op, pops, pushes)` from the body. -/
theorem vd_eoe {y g : Nat → BitVec 64} {e1 : Em} {op pops pushes : Nat}
    (hy2 : y 2 = x 2 - 144) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10)
    (h11 : y 11 = BitVec.ofNat 64 op) (h12 : y 12 = BitVec.ofNat 64 pops)
    (h13 : y 13 = BitVec.ofNat 64 pushes) (hop : op < 256) (hpo : pops ≤ e1.sp) (hpu : pushes ≤ 4) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ vdLo x n -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ e1.sp - pops + pushes ≤ 30000⌝ -∗ vdLo x n -∗ rtWorld -∗
        cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s (e1.emitOpEffect op pops pushes) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_op_effect#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW Hfs HE K
  ihave ⟨Hlo, Hs⟩ := (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 190 (by omega)).1 $$ Hlo
  iapply emit_op_effect_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals h11 h12 h13 hop hpo hpu $$ HC HΦ HV [Hs] HW [Hfs] HE [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %hb %y' %hc Hs HW HV Hfs HE
  iapply K $$ %y' %⟨hc, hb⟩ [Hlo Hs] HW HV [Hfs] HE
  · iapply (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 190 (by omega)).2; iframe Hlo; rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_byte(c->fs, b)` from the body. -/
theorem vd_eb {y g : Nat → BitVec 64} {e1 : Em} {b : BitVec 8}
    (hy2 : y 2 = x 2 - 144) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = s)
    (h11 : (y 11).setWidth 8 = b) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ vdLo x n -∗ rtWorld -∗ emAt s e1 -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ vdLo x n -∗ rtWorld -∗ cpVarsF fa -∗ emAt s (e1.emitByte b) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_byte#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW HE K
  ihave ⟨Hlo, Hs⟩ := (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 184 (by omega)).1 $$ Hlo
  iapply emit_byte_em (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hals) $$ HC HΦ HV [Hs] HW [HE] [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HE
  iintro %y' %hc Hs HW HV HE
  iapply K $$ %y' %hc [Hlo Hs] HW HV [HE]
  · iapply (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 184 (by omega)).2; iframe Hlo; rw [← hy2]; iexact Hs
  · rw [← hy10, ← h11]; iexact HE

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_const(c, val)` from the body. -/
theorem vd_ec {y g : Nat → BitVec 64} {e1 : Em} {cs : List (BitVec 64)} {val : BitVec 64}
    (hy2 : y 2 = x 2 - 144) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10)
    (h11 : y 11 = val) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ valOk val -∗ cpVarsF fa -∗ vdLo x n -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e1 -∗ csAt s cs -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ vdLo x n -∗ rtWorld -∗ cpVarsF fa -∗
        ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ csAt s (addC cs val) -∗
        emAt s ({ e1 with nconsts := (addC cs val).length }.emitIns Op.CONST 0 1 (Em.u16b (cs.idxOf val))) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_const#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ #Hv HV Hlo HW Hfs HE Hcs K
  ihave ⟨Hlo, Hs⟩ := (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 196 (by omega)).1 $$ Hlo
  iapply emit_const_spec (x := y) (f := g) (cs := cs) (val := val) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) hals h11 $$ HC HΦ Hv HV [Hs] HW [Hfs] HE Hcs [K Hlo]
  · rw [hy2, show x 2 - 144 - BitVec.ofNat 64 (8 * 196) = x 2 - 144 - 1568 by rfl]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %y' %hc %- Hs HW HV Hfs Hcs HE
  iapply K $$ %y' %hc [Hlo Hs] HW HV [Hfs] Hcs HE
  · iapply (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 196 (by omega)).2; iframe Hlo
    rw [show x 2 - 144 - BitVec.ofNat 64 (8 * 196) = x 2 - 144 - 1568 by rfl, ← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `declare_local(fs, name)` from the body. -/
theorem vd_dl {y g : Nat → BitVec 64} {ls : List Loc} {nl : Nat} {name : List Byte}
    (hy2 : y 2 = x 2 - 144) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = s)
    (hnm : name.length < 2 ^ 31) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ (y 11) .discard rwPerm name -∗ cpVarsF fa -∗ vdLo x n -∗
      rtWorld -∗ lcAt s ls nl -∗
      (∀ y' d, ⌜Clobbers y y' callerSaved ∧ y' 10 = BitVec.ofNat 64 nl⌝ -∗ vdLo x n -∗ rtWorld -∗
        cpVarsF fa -∗ lcAt s (ls ++ [⟨y 11, name, nl, d⟩]) (nl + 1) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&declare_local#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ #Hn HV Hlo HW Hl K
  ihave ⟨Hlo, Hs⟩ := (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 186 (by omega)).1 $$ Hlo
  iapply declare_local_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    hals hy10 hnm $$ HC HΦ Hn HV [Hs] HW Hl [K Hlo]
  · rw [hy2, show x 2 - 144 - BitVec.ofNat 64 (8 * 186) = x 2 - 144 - 1488 by rfl]; iexact Hs
  iintro %y' %d %hc Hs HW HV Hl
  iapply K $$ %y' %d %hc [Hlo Hs] HW HV Hl
  iapply (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 186 (by omega)).2; iframe Hlo
  rw [show x 2 - 144 - BitVec.ofNat 64 (8 * 186) = x 2 - 144 - 1488 by rfl, ← hy2]; iexact Hs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `global_index(name)` from the body. -/
theorem vd_gi {y g : Nat → BitVec 64} (hy2 : y 2 = x 2 - 144) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ gName (y 10) -∗ vdLo x n -∗ globalsInv -∗ rtWorld -∗
      (∀ y' (i : Nat), ⌜Clobbers y y' callerSaved ∧ y' 10 = BitVec.ofNat 64 i ∧ i < 4096⌝ -∗
        vdLo x n -∗ globalsInv -∗ rtWorld -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&global_index#64, y, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ #Hn Hlo HG HW K
  ihave #HR := cCtx_rt $$ HC
  ihave ⟨Hlo, Hs⟩ := (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 178 (by omega)).1 $$ Hlo
  iapply global_index_spec (x := y) (f := g) (Φ := Φ) (pm := pm) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; unfold giW; bv_omega) $$ HR HΦ Hn [Hs] HG HW [K Hlo]
  · rw [hy2]; unfold giW; iexact Hs
  simp only [giK]
  iintro %y' %i %hc Hs HG HW
  iapply K $$ %y' %i %hc [Hlo Hs] HG HW
  iapply (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 178 (by omega)).2; iframe Hlo
  rw [← hy2]; unfold giW; iexact Hs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40002e0c`: after a declarator, continue past a `,` or return. -/
theorem vd_2e0c {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} (R : VR x v) (hF : FKeep f g)
    (hok : StOk e e' opn) (hls : ls <+: ls') :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ vdLH x f Φ fa src bs s e opn ls n tb -∗
      vdB x f Φ fa src bs s e opn ls n tb -∗ pSt (x 10) src bs s e' ls' -∗
      WP (AExpr.run ⟨&var_declaration+0x220#64, v, g⟩) {{ Φ }} := by
  have h8 := R.2.2.1
  iintro #HC #HΦ #Hb #IH HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o', %ln', %t1, %t2', HL, H1, HX⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc with K2a
  all_goals try (rw [h8]; try bv_omega)
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  sl_step Hc
  sl_cases hl
  · sl_regs w hw
    iapply vd_exit hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w)
      (R.cs (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved))) hF hok hls
      $$ Hc HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  sl_step Hc with K1
  all_goals try (rw [h8]; try bv_omega)
  ihave ⟨%h0b, HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) t1.off src (by simp; omega) $$ HS
  sl_step Hc with Hj
  all_goals try bv_omega
  sl_step Hc
  sl_cases hp
  · sl_regs w hw
    iapply vd_exit hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w)
      (R.cs (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved))) hF hok hls
      $$ Hc HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  sl_regs w hw
  have R1 : VR x w := R.cs (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved))
  icases HB with ⟨Hlo, ⟨H6, HFr⟩, HW, HG, HV, HN, HTl, K⟩
  iapply vd_adv2e20 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (g := g) R1 $$ HC HΦ Hb Hlo H6 HW HV HL
    [K0 K1 K2 K3 K4 K5] HX [HFr HG HN HTl K Hfs HE Hcs Hlc]
  · iexists _, _, _, _, _, _; iframe
  iintro %w' %g' %⟨hA, hg'⟩ Hlo H6 HW HV HT
  iapply IH $$ %w' %g' %e' %ls' %⟨R1.cs1 hA, hF.trans hg', hok, hls⟩ [Hlo H6 HFr HW HG HV HN HTl K]
    [HT Hfs HE Hcs Hlc]
  · simp only [vdB]; iframe; simp only [vdFr]; iframe
  · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40002cb8`: if the current token is punctuation, check for `,`; otherwise return. -/
theorem vd_2cb8 {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} (R : VR x v) (hF : FKeep f g)
    (hok : StOk e e' opn) (hls : ls <+: ls') :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ vdLH x f Φ fa src bs s e opn ls n tb -∗
      vdB x f Φ fa src bs s e opn ls n tb -∗ pSt (x 10) src bs s e' ls' -∗
      WP (AExpr.run ⟨&var_declaration+0xcc#64, v, g⟩) {{ Φ }} := by
  have h8 := R.2.2.1
  iintro #HC #HΦ #Hb #IH HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o', %ln', %t1, %t2', HL, H1, HX⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc with K0a
  all_goals try (rw [h8]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_step Hc
  sl_cases hk
  all_goals sl_regs w hw
  all_goals have R1 : VR x w := R.cs (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved))
  all_goals first
    | iapply vd_2e0c hx0 hgp hsp hsl hal hals hbs hsrc hn R1 hF hok hls
        $$ HC HΦ Hb IH HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    | iapply vd_exit hx0 hgp hsp hsl hal hals hbs hsrc hn R1 hF hok hls
        $$ Hc HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
  all_goals
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40002e00`: if the current token is punctuation, check for `,`; otherwise return. -/
theorem vd_2e00 {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} (R : VR x v) (hF : FKeep f g)
    (hok : StOk e e' opn) (hls : ls <+: ls') :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ vdLH x f Φ fa src bs s e opn ls n tb -∗
      vdB x f Φ fa src bs s e opn ls n tb -∗ pSt (x 10) src bs s e' ls' -∗
      WP (AExpr.run ⟨&var_declaration+0x214#64, v, g⟩) {{ Φ }} := by
  have h8 := R.2.2.1
  iintro #HC #HΦ #Hb #IH HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o', %ln', %t1, %t2', HL, H1, HX⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc with K0a
  all_goals try (rw [h8]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_step Hc
  sl_cases hk
  all_goals sl_regs w hw
  all_goals have R1 : VR x w := R.cs (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved))
  all_goals first
    | iapply vd_2e0c hx0 hgp hsp hsl hal hals hbs hsrc hn R1 hF hok hls
        $$ HC HΦ Hb IH HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    | iapply vd_exit hx0 hgp hsp hsl hal hals hbs hsrc hn R1 hF hok hls
        $$ Hc HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
  all_goals
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002dd0`: `SET_GLOBAL i` (`i` in `s1`), then the kind check. -/
theorem vd_setg {v g : Nat → BitVec 64} {e2 : Em} {ls' : List Loc} {i : Nat} (R : VR x v) (hF : FKeep f g)
    (hx : e.Ext e2) (hI : e2.Inv opn) (hs2 : e2.sp = e.sp + 1) (hls : ls <+: ls')
    (h9 : v 9 = BitVec.ofNat 64 i) (hi : i < 4096) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ vdLH x f Φ fa src bs s e opn ls n tb -∗
      vdB x f Φ fa src bs s e opn ls n tb -∗ pSt (x 10) src bs s e2 ls' -∗
      WP (AExpr.run ⟨&var_declaration+0x1e4#64, v, g⟩) {{ Φ }} := by
  have hv0 : v 0 = 0 := by rw [R.1 0 (by decide)]; exact hx0
  have hv3 : v 3 = gpAddr := by rw [R.1 3 (by decide)]; exact hgp
  have h2 := R.2.1
  have h8 := R.2.2.1
  iintro #HC #HΦ #Hb #IH ⟨Hlo, HFr, HW, HG, HV, HN, HTl, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, ⟨%cs, %hcs, Hcs⟩, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  iapply vd_eoe hx0 hgp hsp hsl hal hals hbs hsrc hn (y := y) (g := g) (e1 := e2) (op := 7) (pops := 1)
    (pushes := 0) (by rw [yA 2 (by decide)]; exact h2) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact h8)
    (by rw [← hy]; sl_simp; try rfl) (by rw [← hy]; sl_simp; try rfl) (by rw [← hy]; sl_simp; try rfl)
    (by decide) (by omega) (by omega) $$ HC HΦ HV Hlo HW Hfs HE [-]
  rw [show y 1 &&& 18446744073709551614#64 = &var_declaration+0x1f8#64 by rw [← hy]; sl_simp]
  iintro %y1 %⟨hy1, -⟩ Hlo HW HV Hfs HE
  have xA : Clobbers v y1 (1 :: callerSaved) := cl_ext yA hy1 (by decide)
  have x8 : y1 8 = x 10 := by rw [xA 8 (by decide)]; exact h8
  sl_step Hc with Hfs
  all_goals try (rw [x8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu xA
  iapply vd_eb hx0 hgp hsp hsl hal hals hbs hsrc hn (y := u) (g := g) (e1 := e2.emitOpEffect 7 1 0)
    (b := BitVec.ofNat 8 i) (by rw [uA 2 (by decide)]; exact h2) (by rw [uA 0 (by decide)]; exact hv0)
    (by rw [uA 3 (by decide)]; exact hv3) (by rw [← hu]; sl_simp)
    (by rw [← hu]; sl_simp; rw [xA 9 (by decide), h9]; exact vd_zb0 i) $$ HC HΦ HV Hlo HW HE [-]
  rw [show u 1 &&& 18446744073709551614#64 = &var_declaration+0x204#64 by rw [← hu]; sl_simp]
  iintro %u1 %hu1 Hlo HW HV HE
  have uB : Clobbers v u1 (1 :: callerSaved) := cl_ext uA hu1 (by decide)
  have u8 : u1 8 = x 10 := by rw [uB 8 (by decide)]; exact h8
  sl_step Hc with Hfs
  all_goals try (rw [u8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu uB
  iapply vd_eb hx0 hgp hsp hsl hal hals hbs hsrc hn (y := z) (g := g)
    (e1 := (e2.emitOpEffect 7 1 0).emitByte (BitVec.ofNat 8 i))
    (b := BitVec.ofNat 8 (i / 256)) (by rw [zA 2 (by decide)]; exact h2) (by rw [zA 0 (by decide)]; exact hv0)
    (by rw [zA 3 (by decide)]; exact hv3) (by rw [← hz]; sl_simp)
    (by rw [← hz]; sl_simp; rw [uB 9 (by decide), h9]; exact vd_zb1 (by omega)) $$ HC HΦ HV Hlo HW HE [-]
  rw [show z 1 &&& 18446744073709551614#64 = &var_declaration+0x214#64 by rw [← hz]; sl_simp]
  iintro %z1 %hz1 Hlo HW HV HE
  rw [show ((e2.emitOpEffect 7 1 0).emitByte (BitVec.ofNat 8 i)).emitByte (BitVec.ofNat 8 (i / 256)) =
    e2.emitIns 7 1 0 (Em.u16b i) from rfl]
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have ok := set_ok (op := 7) hx hI hs2 (by decide) (fun h => absurd h (by decide)) (fun _ => hi)
    (by omega) hbd.2 hbd.1
  have zB : Clobbers v z1 (1 :: callerSaved) := cl_ext zA hz1 (by decide)
  iapply vd_2e00 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z1) (R.cs1 zB) hF ok hls
    $$ HC HΦ Hb IH [Hlo HFr HW HG HV HN HTl K] [HT Hfs HE Hcs Hlc]
  · simp only [vdB]; iframe
  iapply pSt_eq.2; iframe HT
  simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
  · iexists cs; iframe Hcs; ipureintro; rw [emitIns_nc]; exact hcs
  rw [emitIns_nl]; iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002c7c`: `declare_local(fs, name)` (`fs` in `a0`, the name in `s1`), `SET_LOCAL slot`, then
the kind check. -/
theorem vd_setl {v g : Nat → BitVec 64} {e2 : Em} {ls' : List Loc} {nm : List Byte} (R : VR x v)
    (hF : FKeep f g) (hx : e.Ext e2) (hI : e2.Inv opn) (hs2 : e2.sp = e.sp + 1) (hls : ls <+: ls')
    (h10 : v 10 = s) (hnm : nm.length < 2 ^ 31) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ vdLH x f Φ fa src bs s e opn ls n tb -∗
      □ cstrQ (v 9) .discard rwPerm nm -∗
      vdB x f Φ fa src bs s e opn ls n tb -∗ pSt (x 10) src bs s e2 ls' -∗
      WP (AExpr.run ⟨&var_declaration+0x90#64, v, g⟩) {{ Φ }} := by
  have hv0 : v 0 = 0 := by rw [R.1 0 (by decide)]; exact hx0
  have hv3 : v 3 = gpAddr := by rw [R.1 3 (by decide)]; exact hgp
  have h2 := R.2.1
  have h8 := R.2.2.1
  iintro #HC #HΦ #Hb #IH #Hn ⟨Hlo, HFr, HW, HG, HV, HN, HTl, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, ⟨%cs, %hcs, Hcs⟩, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  have y11 : y 11 = v 9 := by rw [← hy]; sl_simp
  have L := vd_dl hx0 hgp hsp hsl hal hals hbs hsrc hn (Φ := Φ) (pm := pm) (fa := fa) (fn := fn)
    (y := y) (g := g) (ls := ls') (nl := e2.nlocals)
    (name := nm) (by rw [yA 2 (by decide)]; exact h2) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact h10) hnm
  rw [y11] at L
  iapply L $$ HC HΦ Hn HV Hlo HW Hlc [-]
  rw [show y 1 &&& 18446744073709551614#64 = &var_declaration+0x98#64 by rw [← hy]; sl_simp]
  iintro %y1 %d %⟨hy1, hy10⟩ Hlo HW HV Hlc
  ihave ⟨%hlo, Hlc⟩ := lcAt_ok $$ Hlc
  have hnl : e2.nlocals < 65536 := by have := hlo.2.1; omega
  have xA : Clobbers v y1 (1 :: callerSaved) := cl_ext yA hy1 (by decide)
  have x8 : y1 8 = x 10 := by rw [xA 8 (by decide)]; exact h8
  have x0 : y1 0 = 0 := by rw [xA 0 (by decide)]; exact hv0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers y1 w (1 :: 9 :: callerSaved) := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers y1 y1 (1 :: 9 :: callerSaved))
  have wB : Clobbers v w (1 :: 9 :: callerSaved) := cl_ext (xA.mono (by decide)) wA (by decide)
  have w9 : w 9 = BitVec.ofNat 64 e2.nlocals := by rw [← hw]; sl_simp; exact hy10
  let e3 : Em := { e2 with nlocals := e2.nlocals + 1 }
  iapply vd_eoe hx0 hgp hsp hsl hal hals hbs hsrc hn (y := w) (g := g) (e1 := e3) (op := 5) (pops := 1)
    (pushes := 0) (by rw [wB 2 (by decide)]; exact h2) (by rw [wB 0 (by decide)]; exact hv0)
    (by rw [wB 3 (by decide)]; exact hv3) (by rw [← hw]; sl_simp; exact x8)
    (by rw [← hw]; sl_simp; try simp [x0]) (by rw [← hw]; sl_simp; try simp [x0])
    (by rw [← hw]; sl_simp; try simp [x0])
    (by decide) (by show 1 ≤ e2.sp; omega) (by omega) $$ HC HΦ HV Hlo HW Hfs [HE] [-]
  · rw [show emAt s e3 = emAt s e2 from rfl]; iexact HE
  rw [show w 1 &&& 18446744073709551614#64 = &var_declaration+0xb0#64 by rw [← hw]; sl_simp]
  iintro %w1 %⟨hw1, -⟩ Hlo HW HV Hfs HE
  have wC : Clobbers v w1 (1 :: 9 :: callerSaved) := cl_ext wB hw1 (by decide)
  have w8 : w1 8 = x 10 := by rw [wC 8 (by decide)]; exact h8
  have w19 : w1 9 = BitVec.ofNat 64 e2.nlocals := by rw [hw1 9 (by decide)]; exact w9
  sl_step Hc with Hfs
  all_goals try (rw [w8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u (1 :: 9 :: callerSaved) := by rw [← hu]; eclobu wC
  iapply vd_eb hx0 hgp hsp hsl hal hals hbs hsrc hn (y := u) (g := g) (e1 := e3.emitOpEffect 5 1 0)
    (b := BitVec.ofNat 8 e2.nlocals) (by rw [uA 2 (by decide)]; exact h2)
    (by rw [uA 0 (by decide)]; exact hv0)
    (by rw [uA 3 (by decide)]; exact hv3) (by rw [← hu]; sl_simp)
    (by rw [← hu]; sl_simp; rw [w19]; exact vd_zb0 _) $$ HC HΦ HV Hlo HW HE [-]
  rw [show u 1 &&& 18446744073709551614#64 = &var_declaration+0xc0#64 by rw [← hu]; sl_simp]
  iintro %u1 %hu1 Hlo HW HV HE
  have uB : Clobbers v u1 (1 :: 9 :: callerSaved) := cl_ext uA hu1 (by decide)
  have u8 : u1 8 = x 10 := by rw [uB 8 (by decide)]; exact h8
  have u9 : u1 9 = u 9 := hu1 9 (by decide)
  sl_step Hc with Hfs
  all_goals try (rw [u8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z (1 :: 9 :: callerSaved) := by rw [← hz]; eclobu uB
  iapply vd_eb hx0 hgp hsp hsl hal hals hbs hsrc hn (y := z) (g := g)
    (e1 := (e3.emitOpEffect 5 1 0).emitByte (BitVec.ofNat 8 e2.nlocals))
    (b := BitVec.ofNat 8 (e2.nlocals / 256)) (by rw [zA 2 (by decide)]; exact h2)
    (by rw [zA 0 (by decide)]; exact hv0)
    (by rw [zA 3 (by decide)]; exact hv3) (by rw [← hz]; sl_simp)
    (by rw [← hz]; sl_simp; rw [u9, ← hu]; sl_simp; rw [w19]; exact vd_zb1 hnl) $$ HC HΦ HV Hlo HW HE [-]
  rw [show z 1 &&& 18446744073709551614#64 = &var_declaration+0xcc#64 by rw [← hz]; sl_simp]
  iintro %z1 %hz1 Hlo HW HV HE
  rw [show ((e3.emitOpEffect 5 1 0).emitByte (BitVec.ofNat 8 e2.nlocals)).emitByte
    (BitVec.ofNat 8 (e2.nlocals / 256)) = e3.emitIns 5 1 0 (Em.u16b e2.nlocals) from rfl]
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have ok := set_ok (op := 5) (e1 := e3) (hx.trans (ext_nl (Nat.le_succ _))) (inv_nl hI (Nat.le_succ _))
    hs2 (by decide) (fun _ => Nat.lt_succ_self _) (fun h => absurd h (by decide))
    (by omega) hbd.2 hbd.1
  have zB : Clobbers v z1 (1 :: 9 :: callerSaved) := cl_ext zA hz1 (by decide)
  iapply vd_2cb8 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z1) (R.mono zB (fun j hj => by
      simp only [List.mem_cons] at hj; rcases hj with h | h | h <;> simp [h])) hF ok
    (hls.trans (List.prefix_append _ _)) $$ HC HΦ Hb IH [Hlo HFr HW HG HV HN HTl K] [HT Hfs HE Hcs Hlc]
  · simp only [vdB]; iframe
  iapply pSt_eq.2; iframe HT
  simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
  · iexists cs; iframe Hcs; ipureintro; rw [emitIns_nc]; exact hcs
  rw [emitIns_nl]; iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002da0`: after the initializer, `c->nesting--`; at the top level outside blocks the variable
is a global, otherwise a local. -/
theorem vd_2da0 {v g : Nat → BitVec 64} {e2 : Em} {ls' : List Loc} {nm : List Byte} (R : VR x v)
    (hF : FKeep f g) (hx : e.Ext e2) (hI : e2.Inv opn) (hs2 : e2.sp = e.sp + 1) (hls : ls <+: ls')
    (hnm : nm.length < 2 ^ 31) (hn1 : n < 1000) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ vdLH x f Φ fa src bs s e opn ls n tb -∗
      □ cstrQ (v 9) .discard rwPerm nm -∗ vdLo x n -∗ vdFr x -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      nestAt (x 10) (n + 1) -∗ tlAt s tb -∗ vdK x f Φ fa src bs s e opn ls n tb -∗
      pSt (x 10) src bs s e2 ls' -∗
      WP (AExpr.run ⟨&var_declaration+0x1b4#64, v, g⟩) {{ Φ }} := by
  have hv0 : v 0 = 0 := by rw [R.1 0 (by decide)]; exact hx0
  have hv3 : v 3 = gpAddr := by rw [R.1 3 (by decide)]; exact hgp
  have h2 := R.2.1
  have h8 := R.2.2.1
  have h19 := R.2.2.2.2.1
  iintro #HC #HΦ #Hb #IH #Hn Hlo HFr HW HG HV HN HTl K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc with Hfs
  all_goals try (rw [h8]; try bv_omega)
  sl_step Hc with HN
  all_goals try (rw [h8]; try bv_omega)
  sl_step Hc
  sl_step Hc with HTl
  all_goals try (rw [h19]; try bv_omega)
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [h8]; try bv_omega)
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_step Hc
  sl_cases ht
  · sl_regs w hw
    have L := vd_setl hx0 hgp hsp hsl hal hals hbs hsrc hn (tb := tb) (Φ := Φ) (fa := fa) (pm := pm) (fn := fn) (v := w) (g := g)
      (R.cs (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved))) hF hx hI hs2 hls
      (by rw [← hw]; sl_simp) hnm
    rw [show w 9 = v 9 by rw [← hw]; sl_simp] at L
    iapply L $$ HC HΦ Hb IH Hn [Hlo HFr HW HG HV HN HTl K] [HT Hfs HE Hcs Hlc]
    · simp only [vdB]; iframe
    · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe
  ihave ⟨%sd, Hsd, Hlk⟩ := lcAt_sd $$ Hlc
  sl_step Hc with Hsd
  all_goals try (rw [h19]; try bv_omega)
  ihave Hlc := Hlk $$ Hsd
  sl_step Hc
  sl_cases hd
  · sl_regs w hw
    have L := vd_setl hx0 hgp hsp hsl hal hals hbs hsrc hn (tb := tb) (Φ := Φ) (fa := fa) (pm := pm) (fn := fn) (v := w) (g := g)
      (R.cs (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved))) hF hx hI hs2 hls
      (by rw [← hw]; sl_simp) hnm
    rw [show w 9 = v 9 by rw [← hw]; sl_simp] at L
    iapply L $$ HC HΦ Hb IH Hn [Hlo HFr HW HG HV HN HTl K] [HT Hfs HE Hcs Hlc]
    · simp only [vdB]; iframe
    · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  iapply vd_gi hx0 hgp hsp hsl hal hals hbs hsrc hn (pm := pm) (fn := fn) (Φ := Φ) (y := y) (g := g)
    (by rw [yA 2 (by decide)]; exact h2) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) $$ HC HΦ [] Hlo HG HW [-]
  · rw [show y 10 = v 9 by rw [← hy]; sl_simp]
    unfold gName; iexists rwPerm, nm
    isplitr; · ipureintro; rfl
    iexact Hn
  rw [show y 1 &&& 18446744073709551614#64 = &var_declaration+0x1e0#64 by rw [← hy]; sl_simp]
  iintro %y1 %i %⟨hy1, h10', hi⟩ Hlo HG HW
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z (1 :: 9 :: callerSaved) := by
    rw [← hz]; eclobu ((cl_ext yA hy1 (by decide)).mono (by decide))
  iapply vd_setg hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z)
    (R.mono zA (fun j hj => by simp only [List.mem_cons] at hj; rcases hj with h | h | h <;> simp [h]))
    hF hx hI hs2 hls (by rw [← hz]; sl_simp; exact h10') hi
    $$ HC HΦ Hb IH [Hlo HFr HW HG HV HN HTl K] [HT Hfs HE Hcs Hlc]
  · simp only [vdB]; iframe
  · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002c6c`: no initializer, a local: `emit_const(c, undefined)`, then declare it. -/
theorem vd_2c6c {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {nm : List Byte} (R : VR x v)
    (hF : FKeep f g) (hok : StOk e e' opn) (hls : ls <+: ls') (hnm : nm.length < 2 ^ 31) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ vdLH x f Φ fa src bs s e opn ls n tb -∗
      □ cstrQ (v 9) .discard rwPerm nm -∗
      vdB x f Φ fa src bs s e opn ls n tb -∗ pSt (x 10) src bs s e' ls' -∗
      WP (AExpr.run ⟨&var_declaration+0x80#64, v, g⟩) {{ Φ }} := by
  have hv0 : v 0 = 0 := by rw [R.1 0 (by decide)]; exact hx0
  have hv3 : v 3 = gpAddr := by rw [R.1 3 (by decide)]; exact hgp
  have h2 := R.2.1
  have h8 := R.2.2.1
  have h21 := R.2.2.2.2.2.1
  iintro #HC #HΦ #Hb #IH #Hn ⟨Hlo, HFr, HW, HG, HV, HN, HTl, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, ⟨%cs, %hcs, Hcs⟩, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%hcl, Hcs⟩ := csAt_len $$ Hcs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  iapply vd_ec hx0 hgp hsp hsl hal hals hbs hsrc hn (y := y) (g := g) (e1 := e') (cs := cs)
    (val := undefV) (by rw [yA 2 (by decide)]; exact h2) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact h8)
    (by rw [← hy]; sl_simp; exact h21) $$ HC HΦ [] HV Hlo HW Hfs HE Hcs [-]
  · unfold valOk; iright; ileft; ipureintro; unfold IsSpecial ptrMask undefV; constructor <;> decide
  rw [show y 1 &&& 18446744073709551614#64 = &var_declaration+0x8c#64 by rw [← hy]; sl_simp]
  iintro %y1 %hy1 Hlo HW HV Hfs Hcs HE
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have ok := const_ok (e0 := e') (e := e') (val := undefV)
    ⟨Em.Ext.refl _, hok.2.1, by simp, rfl, Em.PS.refl _⟩ hcs hcl hbd.2 hbd.1
  have xA : Clobbers v y1 (1 :: callerSaved) := cl_ext yA hy1 (by decide)
  have x8 : y1 8 = x 10 := by rw [xA 8 (by decide)]; exact h8
  sl_step Hc with Hfs
  all_goals try (rw [x8]; try bv_omega)
  sl_regs w hw
  have wA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu xA
  have L := vd_setl hx0 hgp hsp hsl hal hals hbs hsrc hn (tb := tb) (Φ := Φ) (fa := fa) (pm := pm) (fn := fn)
    (v := w) (g := g) (R.cs1 wA) hF (hok.1.trans ok.1) ok.2.1 (by rw [ok.2.2.1, hok.2.2]) hls
    (by rw [← hw]; sl_simp) hnm
  rw [show w 9 = v 9 by rw [← hw]; sl_simp; exact xA 9 (by decide)] at L
  iapply L $$ HC HΦ Hb IH Hn [Hlo HFr HW HG HV HN HTl K] [HT Hfs HE Hcs Hlc]
  · simp only [vdB]; iframe
  iapply pSt_eq.2; iframe HT
  simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
  · iexists (addC cs undefV); iframe Hcs; ipureintro; rw [emitIns_nc]
  rw [emitIns_nl]; iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002eb0`: no initializer, a new global: `emit_const(c, undefined)`, then `SET_GLOBAL`. -/
theorem vd_2eb0 {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {i : Nat} (R : VR x v)
    (hF : FKeep f g) (hok : StOk e e' opn) (hls : ls <+: ls') (h9 : v 9 = BitVec.ofNat 64 i)
    (hi : i < 4096) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ vdLH x f Φ fa src bs s e opn ls n tb -∗
      vdB x f Φ fa src bs s e opn ls n tb -∗ pSt (x 10) src bs s e' ls' -∗
      WP (AExpr.run ⟨&var_declaration+0x2c4#64, v, g⟩) {{ Φ }} := by
  have hv0 : v 0 = 0 := by rw [R.1 0 (by decide)]; exact hx0
  have hv3 : v 3 = gpAddr := by rw [R.1 3 (by decide)]; exact hgp
  have h2 := R.2.1
  have h8 := R.2.2.1
  iintro #HC #HΦ #Hb #IH ⟨Hlo, HFr, HW, HG, HV, HN, HTl, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, ⟨%cs, %hcs, Hcs⟩, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%hcl, Hcs⟩ := csAt_len $$ Hcs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  iapply vd_ec hx0 hgp hsp hsl hal hals hbs hsrc hn (y := y) (g := g) (e1 := e') (cs := cs)
    (val := undefV) (by rw [yA 2 (by decide)]; exact h2) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact h8)
    (by rw [← hy]; sl_simp; first | rfl | decide | (simp [hv0]; rfl)) $$ HC HΦ [] HV Hlo HW Hfs HE Hcs [-]
  · unfold valOk; iright; ileft; ipureintro; unfold IsSpecial ptrMask undefV; constructor <;> decide
  rw [show y 1 &&& 18446744073709551614#64 = &var_declaration+0x2d8#64 by rw [← hy]; sl_simp]
  iintro %y1 %hy1 Hlo HW HV Hfs Hcs HE
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have ok := const_ok (e0 := e') (e := e') (val := undefV)
    ⟨Em.Ext.refl _, hok.2.1, by simp, rfl, Em.PS.refl _⟩ hcs hcl hbd.2 hbd.1
  have xA : Clobbers v y1 (1 :: callerSaved) := cl_ext yA hy1 (by decide)
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu xA
  iapply vd_setg hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (R.cs1 wA) hF (hok.1.trans ok.1) ok.2.1
    (by rw [ok.2.2.1, hok.2.2]) hls (by rw [wA 9 (by decide)]; exact h9) hi
    $$ HC HΦ Hb IH [Hlo HFr HW HG HV HN HTl K] [HT Hfs HE Hcs Hlc]
  · simp only [vdB]; iframe
  iapply pSt_eq.2; iframe HT
  simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
  · iexists (addC cs undefV); iframe Hcs; ipureintro; rw [emitIns_nc]
  rw [emitIns_nl]; iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002c5c`: no initializer. A local gets `undefined`; a global is only (re)set to `undefined`
by `var`. -/
theorem vd_2c5c {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {nm : List Byte} (R : VR x v)
    (hF : FKeep f g) (hok : StOk e e' opn) (hls : ls <+: ls') (hnm : nm.length < 2 ^ 31) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ vdLH x f Φ fa src bs s e opn ls n tb -∗
      □ cstrQ (v 9) .discard rwPerm nm -∗
      vdB x f Φ fa src bs s e opn ls n tb -∗ pSt (x 10) src bs s e' ls' -∗
      WP (AExpr.run ⟨&var_declaration+0x70#64, v, g⟩) {{ Φ }} := by
  have hv0 : v 0 = 0 := by rw [R.1 0 (by decide)]; exact hx0
  have hv3 : v 3 = gpAddr := by rw [R.1 3 (by decide)]; exact hgp
  have h2 := R.2.1
  have h8 := R.2.2.1
  have h19 := R.2.2.2.2.1
  iintro #HC #HΦ #Hb #IH #Hn ⟨Hlo, HFr, HW, HG, HV, HN, HTl, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc with Hfs
  all_goals try (rw [h8]; try bv_omega)
  sl_step Hc
  sl_step Hc with HTl
  all_goals try (rw [h19]; try bv_omega)
  sl_step Hc
  sl_cases ht
  · ihave ⟨%sd, Hsd, Hlk⟩ := lcAt_sd $$ Hlc
    sl_step Hc with Hsd
    all_goals try (rw [h19]; try bv_omega)
    ihave Hlc := Hlk $$ Hsd
    sl_step Hc
    sl_cases hd
    · sl_regs w hw
      have L := vd_2c6c hx0 hgp hsp hsl hal hals hbs hsrc hn (tb := tb) (Φ := Φ) (fa := fa) (pm := pm) (fn := fn)
        (v := w) (g := g) (R.cs (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)))
        hF hok hls hnm
      rw [show w 9 = v 9 by rw [← hw]; sl_simp] at L
      iapply L $$ HC HΦ Hb IH Hn [Hlo HFr HW HG HV HN HTl K] [HT Hfs HE Hcs Hlc]
      · simp only [vdB]; iframe
      · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have yA : Clobbers v y (1 :: callerSaved) := by
      rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
    iapply vd_gi hx0 hgp hsp hsl hal hals hbs hsrc hn (pm := pm) (fn := fn) (Φ := Φ) (y := y) (g := g)
      (by rw [yA 2 (by decide)]; exact h2) (by rw [yA 0 (by decide)]; exact hv0)
      (by rw [yA 3 (by decide)]; exact hv3) $$ HC HΦ [] Hlo HG HW [-]
    · rw [show y 10 = v 9 by rw [← hy]; sl_simp]
      unfold gName; iexists rwPerm, nm
      isplitr; · ipureintro; rfl
      iexact Hn
    rw [show y 1 &&& 18446744073709551614#64 = &var_declaration+0x2bc#64 by rw [← hy]; sl_simp]
    iintro %y1 %i %⟨hy1, h10', hi⟩ Hlo HG HW
    sl_step Hc
    sl_step Hc
    sl_cases hv
    · sl_regs z hz
      have zA : Clobbers v z (1 :: 9 :: callerSaved) := by
        rw [← hz]; eclobu ((cl_ext yA hy1 (by decide)).mono (by decide))
      iapply vd_2cb8 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z)
        (R.mono zA (fun j hj => by simp only [List.mem_cons] at hj; rcases hj with h | h | h <;> simp [h]))
        hF hok hls $$ HC HΦ Hb IH [Hlo HFr HW HG HV HN HTl K] [HT Hfs HE Hcs Hlc]
      · simp only [vdB]; iframe
      · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe
    sl_regs z hz
    have zA : Clobbers v z (1 :: 9 :: callerSaved) := by
      rw [← hz]; eclobu ((cl_ext yA hy1 (by decide)).mono (by decide))
    iapply vd_2eb0 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z)
      (R.mono zA (fun j hj => by simp only [List.mem_cons] at hj; rcases hj with h | h | h <;> simp [h]))
      hF hok hls (by rw [← hz]; sl_simp; exact h10') hi
      $$ HC HΦ Hb IH [Hlo HFr HW HG HV HN HTl K] [HT Hfs HE Hcs Hlc]
    · simp only [vdB]; iframe
    · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe
  sl_regs w hw
  have L := vd_2c6c hx0 hgp hsp hsl hal hals hbs hsrc hn (tb := tb) (Φ := Φ) (fa := fa) (pm := pm) (fn := fn)
    (v := w) (g := g) (R.cs (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)))
    hF hok hls hnm
  rw [show w 9 = v 9 by rw [← hw]; sl_simp] at L
  iapply L $$ HC HΦ Hb IH Hn [Hlo HFr HW HG HV HN HTl K] [HT Hfs HE Hcs Hlc]
  · simp only [vdB]; iframe
  · iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002cf8`: a punctuation token after the name: on `=`, parse the initializer at nesting
`n + 1`; otherwise there is no initializer. -/
theorem vd_2cf8 {v g : Nat → BitVec 64} {e' : Em} {ls' : List Loc} {nm : List Byte} (R : VR x v)
    (hF : FKeep f g) (hok : StOk e e' opn) (hls : ls <+: ls') (hnm : nm.length < 2 ^ 31) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ vdLH x f Φ fa src bs s e opn ls n tb -∗
      □ cstrQ (v 9) .discard rwPerm nm -∗
      vdB x f Φ fa src bs s e opn ls n tb -∗ pSt (x 10) src bs s e' ls' -∗
      WP (AExpr.run ⟨&var_declaration+0x10c#64, v, g⟩) {{ Φ }} := by
  have PI := ppi_spec (G := G) (HG := HG)
  unfold PPI at PI
  have h8 := R.2.2.1
  have h2 := R.2.1
  have h1 := ppW_ge n
  iintro #HC #HΦ #Hb #IH #Hn HB HP
  ihave #HPI := PI
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o', %ln', %t1, %t2', HL, H1, HX⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc with K2a
  all_goals try (rw [h8]; try bv_omega)
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  sl_step Hc
  sl_cases hl
  · sl_regs w hw
    have L := vd_2c5c hx0 hgp hsp hsl hal hals hbs hsrc hn (tb := tb) (Φ := Φ) (fa := fa) (pm := pm) (fn := fn)
      (v := w) (g := g) (R.cs (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)))
      hF hok hls hnm
    rw [show w 9 = v 9 by rw [← hw]; sl_simp] at L
    iapply L $$ HC HΦ Hb IH Hn HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  sl_step Hc with K1
  all_goals try (rw [h8]; try bv_omega)
  ihave ⟨%h0b, HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) t1.off src (by simp; omega) $$ HS
  sl_step Hc with Hj
  all_goals try bv_omega
  sl_step Hc
  sl_cases hp
  · sl_regs w hw
    have L := vd_2c5c hx0 hgp hsp hsl hal hals hbs hsrc hn (tb := tb) (Φ := Φ) (fa := fa) (pm := pm) (fn := fn)
      (v := w) (g := g) (R.cs (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)))
      hF hok hls hnm
    rw [show w 9 = v 9 by rw [← hw]; sl_simp] at L
    iapply L $$ HC HΦ Hb IH Hn HB [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe
  sl_regs w hw
  have wA : Clobbers v w callerSaved := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
  have R1 : VR x w := R.cs wA
  icases HB with ⟨Hlo, ⟨H6, HFr⟩, HW, HG, HV, HN, HTl, K⟩
  iapply vd_adv2d0c hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (g := g) R1 $$ HC HΦ Hb Hlo H6 HW HV HL
    [K0 K1 K2 K3 K4 K5] HX HN [HFr HG HTl K Hfs HE Hcs Hlc]
  · iexists _, _, _, _, _, _; iframe
  iintro %w' %g' %⟨hA, hg', hn1⟩ Hlo H6 HW HV HT HN
  have wB : Clobbers v w' (1 :: callerSaved) := (wA.mono (by decide)).trans hA
  have hv0 : w' 0 = 0 := by rw [wB 0 (by decide), R.1 0 (by decide)]; exact hx0
  have hv3 : w' 3 = gpAddr := by rw [wB 3 (by decide), R.1 3 (by decide)]; exact hgp
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by rw [← hy]; eclobu wB
  have y2 : y 2 = x 2 - 144 := by rw [yA 2 (by decide)]; exact h2
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; rw [wB 8 (by decide)]; exact h8
  have hW := ppW_succ (n := n) (by omega)
  have hE : pEnv y src bs s (ppW (n + 1)) :=
    ⟨by rw [yA 0 (by decide), R.1 0 (by decide)]; exact hx0,
      by rw [yA 3 (by decide), R.1 3 (by decide)]; exact hgp,
      by rw [y2]; bv_omega, by rw [y2]; bv_omega, by rw [y10]; exact hal, hals, hbs, hsrc.1, hsrc.2⟩
  ihave ⟨Hlo, Hs⟩ := (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn (ppW (n + 1)) (by omega)).1 $$ Hlo
  iapply HPI $$ %y %g' %Φ %pm %fa %fn %src %bs %s %e' %opn %ls' %(n + 1) %1
    %⟨hE, by rw [← hy]; sl_simp; try simp [hv0], by omega, by omega, hok.2.1⟩ HC HΦ Hb [Hs] HW HG HV
    [HT Hfs HE Hcs Hlc] [HN] [-]
  · rw [y2]; iexact Hs
  · rw [y10]; iapply pSt_eq.2; iframe HT; simp only [psRest]; iframe
  · rw [y10]; iexact HN
  simp only [ppiK]
  rw [show y 1 &&& 18446744073709551614#64 = &var_declaration+0x1b4#64 by rw [← hy]; sl_simp, y2, y10]
  iintro %y' %f' %e2 %⟨hy', hf', ok2⟩ Hs HW HG HV HP HN
  ihave Hlo := (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn (ppW (n + 1)) (by omega)).2 $$ [Hlo Hs]
  · iframe
  have yB : Clobbers v y' (1 :: callerSaved) := cl_ext yA hy' (by decide)
  have L := vd_2da0 hx0 hgp hsp hsl hal hals hbs hsrc hn (tb := tb) (Φ := Φ) (fa := fa) (pm := pm) (fn := fn)
    (v := y') (g := f') (R.cs1 yB) ((hF.trans hg').trans hf') (hok.1.trans ok2.1) ok2.2.1
    (by rw [ok2.2.2.1, hok.2.2]) hls hnm hn1
  rw [show y' 9 = v 9 from yB 9 (by decide)] at L
  iapply L $$ HC HΦ Hb IH Hn Hlo [H6 HFr] HW HG HV HN HTl K HP
  simp only [vdFr]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002c44`: the declarator loop head (Löb induction over the declarators). -/
theorem vd_loop :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ vdLH x f Φ fa src bs s e opn ls n tb := by
  iintro #HC #HΦ #Hb
  iloeb as IH
  iintro %v %g %e' %ls' %⟨R, hF, hok, hls⟩ HB HP
  have hv0 : v 0 = 0 := by rw [R.1 0 (by decide)]; exact hx0
  have hv3 : v 3 = gpAddr := by rw [R.1 3 (by decide)]; exact hgp
  have h2 := R.2.1
  have h8 := R.2.2.1
  have h1 := ppW_ge n
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  icases HB with ⟨Hlo, HFr, HW, HG, HV, HN, HTl, K⟩
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  have y2 : y 2 = x 2 - 144 := by rw [yA 2 (by decide)]; exact h2
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact h8
  ihave ⟨Hlo, Hs⟩ := (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 204 (by omega)).1 $$ Hlo
  iapply expect_ident_spec (x := y) (f := g) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [y2]; bv_omega) (by rw [y2]; bv_omega)
    (by rw [y10]; exact hal) hbs hsrc $$ HC HΦ Hb [-Hs HW HV HT] [Hs] HW HV [HT]
  rotate_left
  · rw [y2, show x 2 - 144 - BitVec.ofNat 64 (8 * 204) = x 2 - 144 - 1632 by rfl]; iexact Hs
  · rw [y10]; iexact HT
  simp only [eiK]
  rw [show y 1 &&& 18446744073709551614#64 = &var_declaration+0x60#64 by rw [← hy]; sl_simp, y2, y10]
  iintro %y' %g2 %nm %⟨hy', hg2, hnm, -⟩ #Hnm Hs HW HV HT
  ihave Hlo : vdLo x n $$ [Hlo Hs]
  · iapply (vd_carve hx0 hgp hsp hsl hal hals hbs hsrc hn 204 (by omega)).2; iframe Hlo
    rw [show x 2 - 144 - BitVec.ofNat 64 (8 * 204) = x 2 - 144 - 1632 by rfl]; iexact Hs
  have y'A : Clobbers v y' (1 :: callerSaved) := cl_ext yA hy' (by decide)
  have y'8 : y' 8 = x 10 := by rw [y'A 8 (by decide)]; exact h8
  ihave ⟨%o', %ln', %t1, %t2', HL, H1, HX⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc with K0a
  all_goals try (rw [y'8]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hk
  · sl_regs w hw
    have wA : Clobbers v w (1 :: 9 :: callerSaved) := by
      rw [← hw]; eclobu (y'A.mono (by decide))
    have L := vd_2cf8 hx0 hgp hsp hsl hal hals hbs hsrc hn (tb := tb) (Φ := Φ) (fa := fa) (pm := pm) (fn := fn) (v := w) (g := g2)
      (R.mono wA (fun j hj => by simp only [List.mem_cons] at hj; rcases hj with h | h | h <;> simp [h]))
      (hF.trans hg2) hok hls (nm := nm) (by omega)
    rw [show w 9 = y' 10 by rw [← hw]; sl_simp] at L
    iapply L $$ HC HΦ Hb IH Hnm [Hlo HFr HW HG HV HN HTl K] [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
    · simp only [vdB]; iframe
    · iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
      · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
        iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
        iframe
      · simp only [psRest]; iframe
  sl_regs w hw
  have wA : Clobbers v w (1 :: 9 :: callerSaved) := by
    rw [← hw]; eclobu (y'A.mono (by decide))
  have L := vd_2c5c hx0 hgp hsp hsl hal hals hbs hsrc hn (tb := tb) (Φ := Φ) (fa := fa) (pm := pm) (fn := fn) (v := w) (g := g2)
    (R.mono wA (fun j hj => by simp only [List.mem_cons] at hj; rcases hj with h | h | h <;> simp [h]))
    (hF.trans hg2) hok hls (nm := nm) (by omega)
  rw [show w 9 = y' 10 by rw [← hw]; sl_simp] at L
  iapply L $$ HC HΦ Hb IH Hnm [Hlo HFr HW HG HV HN HTl K] [HL K0 K1 K2 K3 K4 K5 KD HX Hfs HE Hcs Hlc]
  · simp only [vdB]; iframe
  · iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
    · iapply cTk_eq.2; iexists _, _, _, _; iframe HL HX
      iapply tokAt_eq.2; isplitr; · ipureintro; exact ht1
      iframe
    · simp only [psRest]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- The specification of `var_declaration(c, is_var)` (`40002bec`) at nesting `n ≤ 1000`: it
parses a comma-separated list of declarators, declaring each name (a local in a function, a
global at top level) and emitting code for the initializers. -/
theorem vd_spec (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ tlAt s tb -∗ vdK x f Φ fa src bs s e opn ls n tb -∗
      WP (AExpr.run ⟨&var_declaration#64, x, f⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have h3 := ppW_le n
  iintro #HC #HΦ #Hb Hs HW HG HV HP HN HTl K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨Hlo, Hfr⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * ppW n)) (b := x 2 - 144)
    (k := ppW n) 18 (by omega) (by bv_omega)).1 $$ Hs
  ihave ⟨H6, P, ⟨%a0, A88⟩, ⟨%a1, A80⟩, ⟨%a2, A72⟩, ⟨%a3, A64⟩, ⟨%a4, A56⟩, ⟨%a5, A48⟩, ⟨%a6, A40⟩,
    ⟨%a7, A32⟩, ⟨%a8, A24⟩, ⟨%a9, A16⟩, ⟨%a10, A8⟩⟩ := vd_unframe (x 2) $$ Hfr
  sl_step Hc
  sl_step Hc with A56
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with A16
  all_goals try bv_omega
  sl_step Hc with A32
  all_goals try bv_omega
  sl_step Hc with A40
  all_goals try bv_omega
  sl_step Hc with A48
  all_goals try bv_omega
  sl_step Hc with A64
  all_goals try bv_omega
  sl_step Hc with A72
  all_goals try bv_omega
  sl_step Hc with A80
  all_goals try bv_omega
  sl_step Hc with A88
  all_goals try bv_omega
  sl_step Hc with A8
  all_goals try bv_omega
  sl_step Hc with A24
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have R : VR x v := by
    refine ⟨by rw [← hv]; eclobu (fun _ _ => rfl : Clobbers x x vdL), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [← hv] <;> sl_simp <;> try bv_omega
    all_goals try rfl
  have L := vd_loop hx0 hgp hsp hsl hal hals hbs hsrc hn (tb := tb) (f := f) (fa := fa) (Φ := Φ) (pm := pm) (fn := fn) (e := e) (opn := opn) (ls := ls)
  ihave #IH := L $$ HC HΦ Hb
  iapply IH $$ %v %f %e %ls %⟨R, FKeep.rfl', StOk.refl hI, List.prefix_refl _⟩
    [Hlo H6 P A88 A80 A72 A64 A56 A48 A40 A32 A24 A16 A8 HW HG HV HN HTl K] HP
  simp only [vdB, vdFr]
  iframe

end vd

end JuicySteak.Sep
