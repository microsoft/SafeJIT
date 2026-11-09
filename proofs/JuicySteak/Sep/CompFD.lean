import JuicySteak.Sep.CompFs

/-! # `function_declaration(c)` (`400031f8`)

Entered by a tail call from `statement_inner` after `function`; `FD` is `STI` at `400031f8`.
The frame is `24848` bytes: `sp + 8` a spill slot, `sp + 16` a token, `sp + 72` the new
`FnState` (`3087` words), and the nine saved registers at the top. -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

omit G HG in
theorem fdtop_img : (postText.drop 756).take
    ((cMsg "functions may only be declared at the top level").length + 1) =
    cMsg "functions may only be declared at the top level" ++ [0] := by
  decide +kernel

/-- The stack below `function_declaration`'s frame. -/
abbrev fdLo (x : Nat → BitVec 64) (n : Nat) (tb : BitVec 8) : IP :=
  slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb - 3106)

/-- The registers `function_declaration` changes. -/
def fdL : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: callerSaved

/-- The registers in the body of `function_declaration`. -/
def FR (x v : Nat → BitVec 64) : Prop := Clobbers x v fdL ∧ v 2 = x 2 - 24848 ∧ v 8 = x 10

omit G HG in
theorem FR.cs {x v w : Nat → BitVec 64} (h : FR x v) (hc : Clobbers v w callerSaved) : FR x w :=
  ⟨h.1.trans (hc.mono fun j hj => by unfold fdL; simp [hj]), (hc 2 (by decide)).trans h.2.1,
    (hc 8 (by decide)).trans h.2.2⟩

omit G HG in
theorem FR.cs1 {x v w : Nat → BitVec 64} (h : FR x v) (hc : Clobbers v w (1 :: callerSaved)) :
    FR x w :=
  ⟨h.1.trans (hc.mono fun j hj => by
    unfold fdL; cases hj with | head => simp | tail _ h => simp [show j ∈ callerSaved from h]),
    (hc 2 (by decide)).trans h.2.1, (hc 8 (by decide)).trans h.2.2⟩

omit G HG in
theorem FR.r0 {x v : Nat → BitVec 64} (h : FR x v) (hx0 : x 0 = 0) : v 0 = 0 := by
  rw [h.1 0 (by decide)]; exact hx0

omit G HG in
theorem FR.r3 {x v : Nat → BitVec 64} (h : FR x v) (hgp : x 3 = gpAddr) : v 3 = gpAddr := by
  rw [h.1 3 (by decide)]; exact hgp

/-- The frame and the outer function's state, untouched until the epilogue. -/
abbrev fdB (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (B : List (Nat × Nat)) (L : List Lp) (n : Nat) (tb : BitVec 8) (ls : List Loc) : IP :=
  iprop(slots (x 2 - 80) 1 ∗ sv (x 2 - 72) (x 23) ∗ sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗
    sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗ sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗
    sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1) ∗ slots (x 2 - 24848) 1 ∗ (∃ a, sv (x 2 - 24840) a) ∗
    slots (x 2 - 24784) 1 ∗ sv (x 2 - 24776) s ∗ emAt s e ∗
    (∃ cs, ⌜e.nconsts = cs.length⌝ ∗ csAt s cs) ∗ lcAt s ls e.nlocals ∗ tlAt s tb ∗ lpAt s L ∗
    stK x f Φ fa src bs s e B L n tb)

/-- What `function_declaration` carries while it sets up the new function. -/
abbrev fdP (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (B : List (Nat × Nat)) (L : List Lp) (n : Nat) (tb : BitVec 8) (ls : List Loc) : IP :=
  iprop(slots (x 2 - 80) 1 ∗ sv (x 2 - 72) (x 23) ∗ sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗
    sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗ sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗
    sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1) ∗ slots (x 2 - 24848) 1 ∗ (∃ a, sv (x 2 - 24840) a) ∗
    slots (x 2 - 24784) 1 ∗ emAt s e ∗
    (∃ cs, ⌜e.nconsts = cs.length⌝ ∗ csAt s cs) ∗ lcAt s ls e.nlocals ∗ tlAt s tb ∗ lpAt s L ∗
    stK x f Φ fa src bs s e B L n tb ∗ tokW (x 2 - 24832) ∗ globalsInv ∗ nestAt (x 10) n ∗ cxX (x 10))

/-- What the body of `function_declaration` carries besides the new function's `pSt`. -/
abbrev fdR (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (B : List (Nat × Nat)) (L : List Lp) (n : Nat) (tb : BitVec 8) (ls : List Loc)
    (p nm : Addr) (np : Nat) : IP :=
  iprop(fdB x f Φ fa src bs s e B L n tb ls ∗ fdLo x n tb ∗ tokW (x 2 - 24832) ∗
    ptsN (x 2 - 24776 + 8#64) (.own 1) rwPerm 8 p ∗ fnFresh p nm np ∗ tlAt (x 2 - 24776) 0#8 ∗
    lpAt (x 2 - 24776) [] ∗ fsPad (x 2 - 24776) ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗
    nestAt (x 10) n ∗ cxX (x 10))

omit HG in
theorem fd_split {x : Nat → BitVec 64} {n : Nat} {tb : BitVec 8} (h : 3106 ≤ stW n tb)
    (hsl : 8 * stW n tb ≤ (x 2).toNat) :
    slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb) ⊣⊢
      fdLo x n tb ∗ slots (x 2 - 24848) 1 ∗ slots (x 2 - 24840) 1 ∗ slots (x 2 - 24832) 6 ∗
        slots (x 2 - 24784) 1 ∗ slots (x 2 - 24776) 3087 ∗ slots (x 2 - 80) 1 ∗ slots (x 2 - 72) 9 := by
  have h2 := stW_le n tb
  refine (slots_split_top (b := x 2 - 24848) 3106 h (by bv_omega)).trans (sep_congr .rfl ?_)
  refine (slots_split (a := x 2 - 24848) (b := x 2 - 24840) 1 3105 (by bv_omega)).trans (sep_congr .rfl ?_)
  refine (slots_split (a := x 2 - 24840) (b := x 2 - 24832) 1 3104 (by bv_omega)).trans (sep_congr .rfl ?_)
  refine (slots_split (a := x 2 - 24832) (b := x 2 - 24784) 6 3098 (by bv_omega)).trans (sep_congr .rfl ?_)
  refine (slots_split (a := x 2 - 24784) (b := x 2 - 24776) 1 3097 (by bv_omega)).trans (sep_congr .rfl ?_)
  refine (slots_split (a := x 2 - 24776) (b := x 2 - 80) 3087 10 (by bv_omega)).trans (sep_congr .rfl ?_)
  exact slots_split (a := x 2 - 80) (b := x 2 - 72) 1 9 (by bv_omega)

omit HG in
theorem fd_carve {x : Nat → BitVec 64} {n : Nat} {tb : BitVec 8} (k : Nat) (hk : k + 3106 ≤ stW n tb)
    (hsl : 8 * stW n tb ≤ (x 2).toNat) :
    fdLo x n tb ⊣⊢ slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb - 3106 - k) ∗
      slots (x 2 - 24848 - BitVec.ofNat 64 (8 * k)) k := by
  have h2 := stW_le n tb
  exact slots_split_top k (by omega) (by bv_omega)

omit HG in
theorem fd_sv9 (a : Addr) : slots a 9 ⊣⊢ (∃ w, sv a w) ∗ (∃ w, sv (a + 8) w) ∗ (∃ w, sv (a + 16) w) ∗
    (∃ w, sv (a + 24) w) ∗ (∃ w, sv (a + 32) w) ∗ (∃ w, sv (a + 40) w) ∗ (∃ w, sv (a + 48) w) ∗
    (∃ w, sv (a + 56) w) ∗ (∃ w, sv (a + 64) w) := by
  simp only [slots]
  rw [show a + 8 + 8 = a + 16 by bv_omega, show a + 16 + 8 = a + 24 by bv_omega,
    show a + 24 + 8 = a + 32 by bv_omega, show a + 32 + 8 = a + 40 by bv_omega,
    show a + 40 + 8 = a + 48 by bv_omega, show a + 48 + 8 = a + 56 by bv_omega,
    show a + 56 + 8 = a + 64 by bv_omega]
  constructor
  · iintro ⟨A, B, C, D, E, F, G, H, I, -⟩; iframe
  · iintro ⟨A, B, C, D, E, F, G, H, I⟩; iframe

omit HG in
theorem fd_s1 {a : Addr} {w : BitVec (8 * 8)} : ptsN a (.own 1) rwPerm 8 w ⊢ slots a 1 := by
  iintro H; iapply slots_succ.2; isplitl [H]
  · iexists _; iexact H
  · iempintro

omit HG in
theorem fd_s1e {a : Addr} : slots a 1 ⊢ ∃ w : BitVec (8 * 8), ptsN a (.own 1) rwPerm 8 w := by
  iintro H; ihave ⟨H, -⟩ := slots_succ.1 $$ H; iexact H

omit G HG in
theorem fd_gaddr {ig : Nat} (h : ig < 4096) :
    1073898288#64 + BitVec.ofNat 64 ig <<< 3#6 = gVals + BitVec.ofNat 64 (8 * ig) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G HG in
theorem fd_tag (p : Addr) : p ||| ((0 : BitVec 64) + 18446744073709551615#64) <<< 50#6 = objTag ||| p := by
  rw [show ((0 : BitVec 64) + 18446744073709551615#64) <<< 50#6 = objTag by unfold objTag; decide,
    BitVec.or_comm]

omit G HG in
theorem fd_stW {n : Nat} {tb : BitVec 8} (htb : tb ≠ 0) (hn1 : n < 1000) :
    stW (n + 1) 0 + 3544 = stW n tb := by
  unfold stW ppW
  have h1 : (if tb = 0#8 then 0 else 3400) = 3400 := if_neg htb
  have h2 : (if (0 : BitVec 8) = 0#8 then 0 else 3400) = 0 := if_pos rfl
  rw [h1, h2]; omega

/-- Bumping a fresh function's parameter count. -/
theorem fnFresh_np (p nm : Addr) (k : Nat) : fnFresh p nm k ⊢
    ⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat⌝ ∗ ptsN (p + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 k) ∗
    (ptsN (p + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (k + 1)) -∗ fnFresh p nm (k + 1)) := by
  unfold fnFresh
  iintro ⟨%h1, H2, H3, H4, H5⟩
  isplitr; · ipureintro; exact h1
  iframe H4
  iintro H4
  isplitr; · ipureintro; exact h1
  iframe

/-- A parameter declared into a fresh emitter. -/
theorem pSt_e0 {c src : Addr} {bs : List Byte} {s : Addr} {k : Nat} {ls : List Loc} :
    cTk c src bs ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s (e0 k) ∗
      (∃ cs, ⌜(e0 k).nconsts = cs.length⌝ ∗ csAt s cs) ∗ lcAt s ls ((e0 k).nlocals + 1) ⊢
    pSt c src bs s (e0 (k + 1)) ls := .rfl

/-- `function_declaration`'s register save area. -/
theorem fd_unframe (s : Addr) : slots (s - 72) 9 ⊢
    (∃ a, sv (s - 72) a) ∗ (∃ a, sv (s - 64) a) ∗ (∃ a, sv (s - 56) a) ∗ (∃ a, sv (s - 48) a) ∗
      (∃ a, sv (s - 40) a) ∗ (∃ a, sv (s - 32) a) ∗ (∃ a, sv (s - 24) a) ∗ (∃ a, sv (s - 16) a) ∗
      (∃ a, sv (s - 8) a) := by
  iintro H
  simp only [slots]
  rw [show s - 72 + 8 = s - 64 by bv_omega, show s - 64 + 8 = s - 56 by bv_omega,
    show s - 56 + 8 = s - 48 by bv_omega,
    show s - 48 + 8 = s - 40 by bv_omega, show s - 40 + 8 = s - 32 by bv_omega,
    show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  ihave ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, -⟩ := H
  iframe

section fd0
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {n : Nat} {tb : BitVec 8}
  (hE : pEnv x src bs s (stW n tb))
include hE

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- The two syntax errors `function_declaration` raises from its own frame. -/
theorem fd_err {y g : Nat → BitVec 64} (pc : BitVec 64) (j : Nat) (str : List Byte)
    (hc : (pc = &function_declaration+0x31c#64 ∧ j = 372 ∧ str = cMsg "nesting too deep") ∨
      (pc = &function_declaration+0x26c#64 ∧ j = 756 ∧ str = cMsg "functions may only be declared at the top level"))
    (hy2 : y 2 = x 2 - 24848) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ fdLo x n tb -∗ rtWorld -∗
      WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨-, Hs⟩ := (fd_carve (x := x) (n := n) (tb := tb) 180 (by omega) hsl).1 $$ Hlo
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w hw
  · iapply syntax_error_lit (x := w) (pm := pm) (fa := fa) (fn := fn) 372 _
      (by rw [← hw]; sl_simp; try exact hy0) (by rw [← hw]; sl_simp; exact hy3)
      (by rw [← hw]; sl_simp; rw [hy2]; bv_omega) (by rw [← hw]; sl_simp; rw [hy2]; bv_omega)
      (by rw [← hw]; sl_simp; try rfl) nest_img (by omega) (by decide) (by decide) (by decide)
      $$ HC HV [Hs] HW HΦ
    rw [← hw]; sl_simp; rw [hy2]; iexact Hs
  · iapply syntax_error_lit (x := w) (pm := pm) (fa := fa) (fn := fn) 756 _
      (by rw [← hw]; sl_simp; try exact hy0) (by rw [← hw]; sl_simp; exact hy3)
      (by rw [← hw]; sl_simp; rw [hy2]; bv_omega) (by rw [← hw]; sl_simp; rw [hy2]; bv_omega)
      (by rw [← hw]; sl_simp; try rfl) fdtop_img (by omega) (by decide) (by decide) (by decide)
      $$ HC HV [Hs] HW HΦ
    rw [← hw]; sl_simp; rw [hy2]; iexact Hs

end fd0

section fd
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} {ls : List Loc} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
  (htb : tb ≠ 0)
include hE hn htb

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400033ec`: after `finish_function`, restore `c->fs`, bind the global and return. -/
theorem fd_33ec {v g : Nat → BitVec 64} {p : Addr} {ig : Nat} {ls' : List Loc} {nl : Nat}
    (R : FR x v) (hF : FKeep f g) (h18 : v 18 = BitVec.ofNat 64 ig) (hig : ig < 4096)
    (h10 : v 10 = p) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ □ textCode -∗ □ valOk (objTag ||| p) -∗ fdB x f Φ fa src bs s e B L n tb ls -∗ fdLo x n tb -∗
      tokW (x 2 - 24832) -∗ cTk (x 10) src bs -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 (x 2 - 24776) -∗
      ptsN (x 2 - 24776 + 8#64) (.own 1) rwPerm 8 p -∗ lcAt (x 2 - 24776) ls' nl -∗
      fsShell (x 2 - 24776) -∗ tlAt (x 2 - 24776) 0#8 -∗ lpAt (x 2 - 24776) [] -∗
      fsPad (x 2 - 24776) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ cxX (x 10) -∗
      WP (AExpr.run ⟨&function_declaration+0x1f4#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  obtain ⟨hR, h2, h8⟩ := R
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #Hc #Hv ⟨P80, S23, S22, S21, S20, S19, S18, S9, S8, S1, P0, ⟨%a8, P8⟩, P64, PS, HE, Hcs,
    Hlc, HTl, HLp, K⟩ Hlo H6 HT Hfs Hp Hl Hsh HTl' HLp' Hpad HW HG HV HN HX
  ihave ⟨%w0, Hg, Hgc⟩ := globalsInv_set ig hig $$ HG
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with PS
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with P8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc with Hfs
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hg
  all_goals try (rw [h18]; exact fd_gaddr hig)
  sl_step Hc
  sl_step Hc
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
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hC : Clobbers x w callerSaved := by
    have hA : Clobbers x w fdL := by rw [← hw]; eclobu hR
    refine clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix
      (clob_fix (clob_fix hA ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
    rw [h2]; bv_omega
  have v0 : v 0 = 0 := by rw [hR 0 (by decide)]; exact hx0
  ihave HG := Hgc $$ %(objTag ||| p) Hv [Hg]
  · rw [← fd_tag p, ← h10, ← v0]; iexact Hg
  ihave HS := fs_fin $$ [PS Hp Hsh Hl HTl' HLp' Hpad]
  · iframe
  ihave P8 := fd_s1 $$ P8
  ihave H6 := (slots_tokW _).2 $$ H6
  ihave H9 := (fd_sv9 (x 2 - 72)).2 $$ [S1 S8 S9 S18 S19 S20 S21 S22 S23]
  · rw [show x 2 - 72 + 8 = x 2 - 64 by bv_omega, show x 2 - 72 + 16 = x 2 - 56 by bv_omega,
      show x 2 - 72 + 24 = x 2 - 48 by bv_omega, show x 2 - 72 + 32 = x 2 - 40 by bv_omega,
      show x 2 - 72 + 40 = x 2 - 32 by bv_omega, show x 2 - 72 + 48 = x 2 - 24 by bv_omega,
      show x 2 - 72 + 56 = x 2 - 16 by bv_omega, show x 2 - 72 + 64 = x 2 - 8 by bv_omega]
    isplitl [S23]; · iexists _; iexact S23
    isplitl [S22]; · iexists _; iexact S22
    isplitl [S21]; · iexists _; iexact S21
    isplitl [S20]; · iexists _; iexact S20
    isplitl [S19]; · iexists _; iexact S19
    isplitl [S18]; · iexists _; iexact S18
    isplitl [S9]; · iexists _; iexact S9
    isplitl [S8]; · iexists _; iexact S8
    iexists _; iexact S1
  ihave Hs := (fd_split (by omega) hsl).2 $$ [Hlo P0 P8 H6 P64 HS P80 H9]
  · iframe
  iapply K $$ %w %g %e %ls %L %⟨hC, hF, StE.refl hI⟩ Hs HW HG HV [HT Hfs HE Hcs Hlc] HN HTl HLp HX
  unfold pSt; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `expect(c, s)` from `function_declaration`'s frame. -/
theorem fd_exp {y g : Nat → BitVec 64} (hy2 : y 2 = x 2 - 24848) (hy0 : y 0 = 0)
    (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10) (j : Nat) (str : List Byte)
    (himg : (postText.drop j).take (str.length + 1) = str ++ [0]) (hj : j ≤ 18560) (h0 : 0 ∉ str)
    (hsl32 : str.length < 2 ^ 32) (h11 : y 11 = &_etext#64 + BitVec.ofNat 64 j) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ fdLo x n tb -∗ rtWorld -∗
      cpVarsF fa -∗ cTk (x 10) src bs -∗
      (∀ w g', ⌜Clobbers y w callerSaved ∧ FKeep g g'⌝ -∗ fdLo x n tb -∗ rtWorld -∗ cpVarsF fa -∗
        cTk (x 10) src bs -∗ WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&expect#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  have h4 := stW_le n tb
  iintro #HC #HΦ #Hb Hlo HW HV HT K
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) j _ himg hj $$ HI
  ihave #HQ : cstrQ (y 11) .discard pm str $$ []
  · rw [h11]; unfold cstrQ; isplitl; · ipureintro; exact h0
    iexact HM
  ihave ⟨Hlo, Hs⟩ := (fd_carve (x := x) (n := n) (tb := tb) 202 (by omega) hsl).1 $$ Hlo
  iapply expect_spec (x := y) (f := g) (p := pm) (s := str) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) hbs hpm
    (by rw [h11]; bv_omega) hsl32 ⟨hsrc1, hsrc2⟩ $$ HC HΦ Hb HQ [K Hlo] [Hs] HW HV [HT]
  · iintro %w %g' %hc Hs HW HV HT
    iapply K $$ %w %g' %hc [Hlo Hs] HW HV [HT]
    · iapply (fd_carve (x := x) (n := n) (tb := tb) 202 (by omega) hsl).2; iframe Hlo
      rw [show x 2 - 24848 - BitVec.ofNat 64 (8 * 202) = x 2 - 24848 - 1616 by rfl, ← hy2]
      iexact Hs
    · rw [← hy10]; iexact HT
  · rw [hy2, show x 2 - 24848 - BitVec.ofNat 64 (8 * 202) = x 2 - 24848 - 1616 by rfl]; iexact Hs
  · rw [hy10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400033d4`: `expect(c, "}")`, then `finish_function(c)`. -/
theorem fd_33d4 {v g : Nat → BitVec 64} {p nm : Addr} {ig np : Nat} {e' : Em} {ls' : List Loc}
    (R : FR x v) (hF : FKeep f g) (h18 : v 18 = BitVec.ofNat 64 ig) (hig : ig < 4096)
    (hI : e.Inv (B ++ chOpn L e.sp)) (hI' : e'.Inv []) (hnp : np ≤ e'.nlocals) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      fdB x f Φ fa src bs s e B L n tb ls -∗ fdLo x n tb -∗
      tokW (x 2 - 24832) -∗ cTk (x 10) src bs -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 (x 2 - 24776) -∗
      ptsN (x 2 - 24776 + 8#64) (.own 1) rwPerm 8 p -∗ emAt (x 2 - 24776) e' -∗
      (∃ cs, ⌜e'.nconsts = cs.length⌝ ∗ csAt (x 2 - 24776) cs) -∗
      lcAt (x 2 - 24776) ls' e'.nlocals -∗ fnFresh p nm np -∗
      tlAt (x 2 - 24776) 0#8 -∗ lpAt (x 2 - 24776) [] -∗
      fsPad (x 2 - 24776) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ cxX (x 10) -∗
      WP (AExpr.run ⟨&function_declaration+0x1dc#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  have h4 := stW_le n tb
  iintro #HC #HΦ #Hb HB Hlo H6 HT Hfs Hp HE ⟨%cs, %hcs, Hcs⟩ Hl Hfn HTl HLp Hpad HW HG HV HN HX
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : FR x y := ⟨by rw [← hy]; eclobu R.1, by rw [← hy]; sl_simp; exact R.2.1,
    by rw [← hy]; sl_simp; exact R.2.2⟩
  have y18 : y 18 = BitVec.ofNat 64 ig := by rw [← hy]; sl_simp; exact h18
  iapply fd_exp hE hn htb (y := y) Ry.2.1 (Ry.r0 hx0) (Ry.r3 hgp)
    (by rw [← hy]; sl_simp; exact R.2.2) 812 (cMsg "}") rbrace_img (by omega) (by decide)
    (by decide) (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &function_declaration+0x1ec#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have w18 : w 18 = BitVec.ofNat 64 ig := by rw [hc 18 (by decide)]; exact y18
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have Ru : FR x u := ⟨by rw [← hu]; eclobu Rw.1, by rw [← hu]; sl_simp; exact Rw.2.1,
    by rw [← hu]; sl_simp; exact Rw.2.2⟩
  have u18 : u 18 = BitVec.ofNat 64 ig := by rw [← hu]; sl_simp; exact w18
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp; exact Rw.2.2
  have u2 : u 2 = x 2 - 24848 := Ru.2.1
  ihave ⟨Hlo, Hs⟩ := (fd_carve (x := x) (n := n) (tb := tb) 200 (by omega) hsl).1 $$ Hlo
  iapply finish_function_spec (x := u) (f := g') (s := x 2 - 24776) (np := np) (Ru.r0 hx0)
    (Ru.r3 hgp) (by rw [u2]; bv_omega) (by rw [u2]; unfold ffW; bv_omega) (by rw [u10]; exact hal)
    (by bv_omega) hI' hcs hnp $$ HC HΦ HV [Hs] HW [Hfs] Hp HE Hcs Hl Hfn
    [HB Hlo H6 HT HTl HLp Hpad HG HN HX]
  · rw [u2]; unfold ffW; iexact Hs
  · rw [u10]; iexact Hfs
  iintro %x' %⟨hc', hx10⟩ #Hv Hs HW HV Hfs Hp Hl Hsh
  rw [show u 1 &&& 18446744073709551614#64 = &function_declaration+0x1f4#64 by rw [← hu]; sl_simp]
  have Rx := Ru.cs hc'
  iapply fd_33ec hE hn htb (v := x') (g := g') Rx (hF.trans (hg.trans FKeep.rfl')) (by
    rw [hc' 18 (by decide)]; exact u18) hig hx10 hI $$ Hc Hv HB [Hlo Hs] H6 HT [Hfs] Hp Hl Hsh
    HTl HLp Hpad HW HG HV HN HX
  · iapply (fd_carve (x := x) (n := n) (tb := tb) 200 (by omega) hsl).2; iframe Hlo
    rw [u2] at *; unfold ffW at *; iexact Hs
  · rw [u10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `statement_inner(c)` in the new function, at nesting `n + 1` and not at the top level. -/
theorem fd_sti {y g : Nat → BitVec 64} {e1 : Em} {ls1 : List Loc} (hy2 : y 2 = x 2 - 24848)
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy10 : y 10 = x 10) (hn1 : n < 1000) (hI : e1.Inv []) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ fdLo x n tb -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pSt (x 10) src bs (x 2 - 24776) e1 ls1 -∗
      nestAt (x 10) (n + 1) -∗ tlAt (x 2 - 24776) 0#8 -∗ lpAt (x 2 - 24776) [] -∗ cxX (x 10) -∗
      (∀ w g' e2 ls2 L2, ⌜Clobbers y w callerSaved ∧ FKeep g g' ∧ StE e1 e2 [] [] L2⌝ -∗
        fdLo x n tb -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
        pSt (x 10) src bs (x 2 - 24776) e2 ls2 -∗ nestAt (x 10) (n + 1) -∗
        tlAt (x 2 - 24776) 0#8 -∗ lpAt (x 2 - 24776) L2 -∗ cxX (x 10) -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&statement_inner#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have hS := fd_stW htb hn1
  have hle := stW_le n tb
  have hEy : pEnv y src bs (x 2 - 24776) (stW (n + 1) 0) :=
    ⟨hy0, hy3, by rw [hy2]; bv_omega, by rw [hy2]; bv_omega, by rw [hy10]; exact hal,
      by bv_omega, hbs, hsrc1, hsrc2⟩
  unfold STI
  iintro #HS #HC #HΦ #Hb Hlo HW HG HV HP HN HTl HLp HX K
  ihave ⟨Hlo, Hs⟩ := (fd_carve (x := x) (n := n) (tb := tb) (stW (n + 1) 0) (by omega) hsl).1 $$ Hlo
  iapply HS $$ %y %g %Φ %pm %fa %fn %src %bs %(x 2 - 24776) %e1 %([] : List (Nat × Nat)) %([] : List Lp) %ls1 %(n + 1) %0#8
    %⟨hEy, by omega, by simpa [chOpn] using hI, fun _ h => nomatch h⟩ HC HΦ Hb [Hs] HW HG HV [HP]
    [HN] HTl HLp [HX] [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HP
  · rw [hy10]; iexact HN
  · rw [hy10]; iexact HX
  iintro %w %g' %e2 %ls' %L2 %hok Hs HW HG HV HP HN HTl HLp HX
  rw [hy10, hy2]
  iapply K $$ %w %g' %e2 %ls' %L2 %hok [Hlo Hs] HW HG HV HP HN HTl HLp HX
  iapply (fd_carve (x := x) (n := n) (tb := tb) (stW (n + 1) 0) (by omega) hsl).2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `400033d4` from the body's resources. -/
theorem fd_out {v g : Nat → BitVec 64} {p nm : Addr} {ig np : Nat} {e' : Em} {ls' : List Loc}
    (R : FR x v) (hF : FKeep f g) (h18 : v 18 = BitVec.ofNat 64 ig) (hig : ig < 4096)
    (hI : e.Inv (B ++ chOpn L e.sp)) (hI' : e'.Inv []) (hnp : np ≤ e'.nlocals) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      fdR x f Φ fa src bs s e B L n tb ls p nm np -∗ pSt (x 10) src bs (x 2 - 24776) e' ls' -∗
      WP (AExpr.run ⟨&function_declaration+0x1dc#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb ⟨HB, Hlo, H6, Hp, Hfn, HTl, HLp, Hpad, HW, HG, HV, HN, HX⟩ HP
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  iapply fd_33d4 hE hn htb R hF h18 hig hI hI' hnp $$ HC HΦ Hb HB Hlo H6 HT Hfs Hp HE Hcs Hlc Hfn
    HTl HLp Hpad HW HG HV HN HX

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `400033b0`: the body's loop test (end of input or `}` ends it). -/
theorem fd_33b0 {v g : Nat → BitVec 64} {p nm : Addr} {ig np : Nat} {e' : Em} {ls' : List Loc}
    (R : FR x v) (hF : FKeep f g) (h18 : v 18 = BitVec.ofNat 64 ig) (hig : ig < 4096)
    (hI : e.Inv (B ++ chOpn L e.sp)) (hI' : e'.Inv []) (hnp : np ≤ e'.nlocals) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      fdR x f Φ fa src bs s e B L n tb ls p nm np -∗ pSt (x 10) src bs (x 2 - 24776) e' ls' -∗
      (∀ w, ⌜Clobbers v w callerSaved⌝ -∗ fdR x f Φ fa src bs s e B L n tb ls p nm np -∗
        pSt (x 10) src bs (x 2 - 24776) e' ls' -∗ WP (AExpr.run ⟨&function_declaration+0x190#64, w, g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&function_declaration+0x1b8#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  iintro #HC #HΦ #Hb HD HP K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%k, %l, %off, %hoff, Kk, Kp, Kl, W⟩ := pSt_tk $$ HP
  sl_step Hc with Kk
  all_goals try (rw [h8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_cases h1
  · sl_step Hc
    sl_cases h2
    · sl_regs w hw
      have hc : Clobbers v w callerSaved := by
        rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
      ihave HP := W $$ Kk Kp Kl
      first
      | iapply fd_out hE hn htb (R.cs hc) hF (by rw [hc 18 (by decide)]; exact h18) hig hI hI' hnp
          $$ HC HΦ Hb HD HP
      | iapply K $$ %w %hc HD HP
    · sl_regs w hw
      have hc : Clobbers v w callerSaved := by
        rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
      ihave HP := W $$ Kk Kp Kl
      first
      | iapply fd_out hE hn htb (R.cs hc) hF (by rw [hc 18 (by decide)]; exact h18) hig hI hI' hnp
          $$ HC HΦ Hb HD HP
      | iapply K $$ %w %hc HD HP
  sl_step Hc with Kl
  all_goals try (rw [h8]; try bv_omega)
  sl_step Hc
  sl_cases h2
  · sl_regs w hw
    have hc : Clobbers v w callerSaved := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    ihave HP := W $$ Kk Kp Kl
    iapply K $$ %w %hc HD HP
  sl_step Hc with Kp
  all_goals try (rw [h8]; try bv_omega)
  all_goals try bv_omega
  ihave ⟨%h0b, HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) off src (by simp; omega) $$ HS
  sl_step Hc
  sl_step Hc with Hj
  all_goals try bv_omega
  sl_step Hc
  sl_cases h3
  · sl_regs w hw
    have hc : Clobbers v w callerSaved := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    ihave HP := W $$ Kk Kp Kl
    iapply K $$ %w %hc HD HP
  sl_regs w hw
  have hc : Clobbers v w callerSaved := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
  ihave HP := W $$ Kk Kp Kl
  iapply fd_out hE hn htb (R.cs hc) hF (by rw [hc 18 (by decide)]; exact h18) hig hI hI' hnp
    $$ HC HΦ Hb HD HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003388`: the body's loop (the Löb hypothesis): one more statement at nesting `n + 1`. -/
theorem fd_loop {p nm : Addr} {ig np : Nat} (hig : ig < 4096) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      ∀ (v g : Nat → BitVec 64) (e' : Em) (ls' : List Loc),
      ⌜FR x v ∧ v 18 = BitVec.ofNat 64 ig ∧ FKeep f g ∧ e'.Inv [] ∧ np ≤ e'.nlocals⌝ -∗
      fdR x f Φ fa src bs s e B L n tb ls p nm np -∗ pSt (x 10) src bs (x 2 - 24776) e' ls' -∗
      WP (AExpr.run ⟨&function_declaration+0x190#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  iintro #HS #HC #HΦ #Hb
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  iloeb as IH
  iintro %v %g %e' %ls' %⟨R, h18, hF, hI', hnp⟩
    ⟨HB, Hlo, H6, Hp, Hfn, HTl, HLp, Hpad, HW, HG, HV, HN, HX⟩ HP
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have hv0 : v 0 = 0 := R.r0 hx0
  sl_step Hc with HN
  all_goals try (rw [h8]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [h8]; done)
  sl_step Hc
  sl_cases hb
  · have hn' : n = 1000 := by
      apply Classical.byContradiction; intro hc
      rw [nest_slt (by omega)] at hb; exact absurd hb (by decide)
    sl_regs w hw
    iapply fd_err hE (y := w) &function_declaration+0x31c#64 372 (cMsg "nesting too deep") (Or.inl ⟨rfl, rfl, rfl⟩)
      (by rw [← hw]; sl_simp; exact h2) (by rw [← hw]; sl_simp; try exact hv0)
      (by rw [← hw]; sl_simp; exact R.r3 hgp) $$ HC HΦ HV Hlo HW
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; exact hb (by decide)
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : FR x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2,
    by rw [← hy]; sl_simp; exact h8⟩
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact h8
  have y18 : y 18 = BitVec.ofNat 64 ig := by rw [← hy]; sl_simp; exact h18
  iapply fd_sti hE hn htb (y := y) Ry.2.1 (Ry.r0 hx0) (Ry.r3 hgp) y10 hn1 hI'
    $$ HS HC HΦ Hb Hlo HW HG HV HP [HN] HTl HLp HX [HB H6 Hp Hfn Hpad]
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  iintro %w %g' %e2 %ls2 %L2 %⟨hc, hg, hok2⟩ Hlo HW HG HV HP HN HTl HLp HX
  rw [show y 1 &&& 18446744073709551614#64 = &function_declaration+0x1ac#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have w18 : w 18 = BitVec.ofNat 64 ig := by rw [hc 18 (by decide)]; exact y18
  have hL2 : L2 = [] := List.map_eq_nil_iff.1 hok2.2.2.2
  subst hL2
  have hI2 : e2.Inv [] := by simpa [chOpn] using hok2.2.2.1
  have hnp2 : np ≤ e2.nlocals := Nat.le_trans hnp hok2.1.2.2.2.2.1
  sl_step Hc with HN
  all_goals try (rw [Rw.2.2]; done)
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [Rw.2.2]; done)
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_regs z hz
  have hcz : Clobbers w z callerSaved := by
    rw [← hz]; eclobu (fun _ _ => rfl : Clobbers w w callerSaved)
  have Rz := Rw.cs hcz
  have z18 : z 18 = BitVec.ofNat 64 ig := by rw [hcz 18 (by decide)]; exact w18
  have hF' := hF.trans hg
  iapply fd_33b0 hE hn htb (ls := ls) (p := p) (nm := nm) Rz hF' z18 hig hI hI2 hnp2 $$ HC HΦ Hb
    [HB Hlo H6 Hp Hfn HTl HLp Hpad HW HG HV HN HX] HP
  · simp only [fdR]; iframe
  iintro %u %hu HD HP
  iapply IH $$ %u %g' %e2 %ls2 %⟨Rz.cs hu, by rw [hu 18 (by decide)]; exact z18, hF', hI2, hnp2⟩
    HD HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003344`: `expect(c, ")")`, `expect(c, "{")`, a new scope, and the body. -/
theorem fd_3344 {v g : Nat → BitVec 64} {p nm : Addr} {ig np : Nat} {e' : Em} {ls' : List Loc}
    (R : FR x v) (hF : FKeep f g) (h18 : v 18 = BitVec.ofNat 64 ig) (hig : ig < 4096)
    (hI : e.Inv (B ++ chOpn L e.sp)) (hI' : e'.Inv []) (hnp : np ≤ e'.nlocals) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      fdR x f Φ fa src bs s e B L n tb ls p nm np -∗ pSt (x 10) src bs (x 2 - 24776) e' ls' -∗
      WP (AExpr.run ⟨&function_declaration+0x14c#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  have h4 := stW_le n tb
  iintro #HS #HC #HΦ #Hb ⟨HB, Hlo, H6, Hp, Hfn, HTl, HLp, Hpad, HW, HG, HV, HN, HX⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : FR x y := ⟨by rw [← hy]; eclobu R.1, by rw [← hy]; sl_simp; exact R.2.1,
    by rw [← hy]; sl_simp; exact R.2.2⟩
  have y18 : y 18 = BitVec.ofNat 64 ig := by rw [← hy]; sl_simp; exact h18
  iapply fd_exp hE hn htb (y := y) Ry.2.1 (Ry.r0 hx0) (Ry.r3 hgp)
    (by rw [← hy]; sl_simp; exact R.2.2) 396 (cMsg ")") rparen_img (by omega) (by decide)
    (by decide) (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &function_declaration+0x15c#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have w18 : w 18 = BitVec.ofNat 64 ig := by rw [hc 18 (by decide)]; exact y18
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have Ru : FR x u := ⟨by rw [← hu]; eclobu Rw.1, by rw [← hu]; sl_simp; exact Rw.2.1,
    by rw [← hu]; sl_simp; exact Rw.2.2⟩
  have u18 : u 18 = BitVec.ofNat 64 ig := by rw [← hu]; sl_simp; exact w18
  iapply fd_exp hE hn htb (y := u) Ru.2.1 (Ru.r0 hx0) (Ru.r3 hgp)
    (by rw [← hu]; sl_simp; exact Rw.2.2) 804 (cMsg "{") lbrace_img (by omega) (by decide)
    (by decide) (by rw [← hu]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w2 %g2 %⟨hc2, hg2⟩ Hlo HW HV HT
  rw [show u 1 &&& 18446744073709551614#64 = &function_declaration+0x16c#64 by rw [← hu]; sl_simp]
  have Rw2 := Ru.cs hc2
  have w218 : w2 18 = BitVec.ofNat 64 ig := by rw [hc2 18 (by decide)]; exact u18
  have h8' := Rw2.2.2
  ihave ⟨%hlk, HA, HF', Hnn, Hns, ⟨%sd, Hsd⟩, #Hnm⟩ := lcAt_eq.1 $$ Hlc
  sl_step Hc with Hfs
  all_goals try (rw [h8']; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hsd
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with Hsd
  all_goals try bv_omega
  sl_step Hc
  ihave Hlc := lcAt_eq.2 $$ [HA HF' Hnn Hns Hsd]
  · isplitr; · ipureintro; exact hlk
    iframe HA HF' Hnn Hns
    isplitl [Hsd]; · iexists _; iexact Hsd
    iexact Hnm
  ihave HP := pSt_eq.2 $$ [HT Hfs HE Hcs Hlc]
  · simp only [psRest]; iframe
  sl_regs z hz
  have Rz : FR x z := ⟨by rw [← hz]; eclobu Rw2.1, by rw [← hz]; sl_simp; exact Rw2.2.1,
    by rw [← hz]; sl_simp; exact Rw2.2.2⟩
  have z18 : z 18 = BitVec.ofNat 64 ig := by rw [← hz]; sl_simp; exact w218
  have hF' := hF.trans (hg.trans hg2)
  iapply fd_33b0 hE hn htb (ls := ls) (p := p) (nm := nm) Rz hF' z18 hig hI hI' hnp $$ HC HΦ Hb
    [HB Hlo H6 Hp Hfn HTl HLp Hpad HW HG HV HN HX] HP
  · simp only [fdR]; iframe
  iintro %u' %hu' HD HP
  iapply fd_loop hE hn htb hig hI $$ HS HC HΦ Hb %u' %g2 %e' %ls'
    %⟨Rz.cs hu', by rw [hu' 18 (by decide)]; exact z18, hF', hI', hnp⟩ HD HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `4000349c`: the parameter loop's `advance(c)` past `,` (the token buffer at `sp + 16`). -/
theorem fd_349c {v g : Nat → BitVec 64} {s' : Addr} {e3 : Em} {ls3 : List Loc} (R : FR x v)
    (h9 : v 9 = x 2 - 24848 + 192#64) (h19 : v 19 = x 2 - 24832) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ fdLo x n tb -∗
      tokW (x 2 - 24832) -∗ rtWorld -∗ cpVarsF fa -∗ pSt (x 10) src bs s' e3 ls3 -∗
      (∀ w g', ⌜Clobbers v w (1 :: callerSaved) ∧ FKeep g g'⌝ -∗ fdLo x n tb -∗
        tokW (x 2 - 24832) -∗ rtWorld -∗ cpVarsF fa -∗ pSt (x 10) src bs s' e3 ls3 -∗
        WP (AExpr.run ⟨&function_declaration+0x110#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&function_declaration+0x2a4#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have hv0 : v 0 = 0 := R.r0 hx0
  have hv3 : v 3 = gpAddr := R.r3 hgp
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  have h4 := stW_le n tb
  iintro #HC #HΦ #Hb Hlo H6 HW HV HP K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HPr⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, HTA, HTB⟩ := cTk_eq.1 $$ HT
  ihave ⟨%hta, C0, C1, C2, C3, C4, C5, -⟩ := tokAt_eq.1 $$ HTA
  ihave ⟨%htb, D0, D1, D2, D3, D4, D5, #DD⟩ := tokAt_eq.1 $$ HTB
  sl_step Hc with D0
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with D1
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with D2
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with D3
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with D4
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with D5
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
  have u2 : u 2 = x 2 - 24848 := by rw [← hu]; sl_simp; exact h2
  have u10 : u 10 = x 2 - 24832 := by rw [← hu]; sl_simp; exact h19
  have u11 : u 11 = x 10 := by rw [← hu]; sl_simp; exact h8
  have u8 : u 8 = x 10 := by rw [← hu]; sl_simp; exact h8
  have u9 : u 9 = x 2 - 24848 + 192#64 := by rw [← hu]; sl_simp; exact h9
  have u1 : u 1 = &function_declaration+0x2e0#64 := by rw [← hu]; sl_simp
  have uA : Clobbers v u (1 :: callerSaved) := by
    rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  ihave ⟨Hlo, Hs⟩ := (fd_carve (x := x) (n := n) (tb := tb) 192 (by omega) hsl).1 $$ Hlo
  iapply lex_spec (x := u) (f := g) u0 u3 (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)
    (by rw [u10]; bv_omega) (by rw [u11]; exact hal) hbs (o := o) (ln := ln) $$ HC HΦ Hb
    [K Hlo HPr C0 C1 C2 C3 C4 C5 D0 D1 D2 D3 D4 D5] [Hs] [H6] HV HW [HL]
  rotate_left
  · rw [u2, show x 2 - 24848 - 1536 = x 2 - 24848 - BitVec.ofNat 64 (8 * 192) by rfl]; iexact Hs
  · rw [u10]; iexact H6
  · rw [u11]; iexact HL
  simp only [lexK]
  rw [u1, u10, u11, u2]
  iintro %x' %f' %o' %ln' %tk %⟨hc', hf', h10'⟩ Hs HW HV HL HT
  have e2 : x' 2 = x 2 - 24848 := by rw [hc' 2 (by decide), u2]
  have e8 : x' 8 = x 10 := by rw [hc' 8 (by decide), u8]
  have e9 : x' 9 = x 2 - 24848 + 192#64 := by rw [hc' 9 (by decide), u9]
  have e3 : x' 3 = gpAddr := by rw [hc' 3 (by decide), u3]
  have eA : Clobbers v x' (1 :: callerSaved) :=
    uA.trans (hc'.mono fun j hj => by simp only [List.mem_cons] at hj ⊢; simp [hj])
  rw [show (&function_declaration+0x2e0#64 &&& 18446744073709551614#64 : BitVec 64) = &function_declaration+0x2e0#64 by decide]
  ihave ⟨%htk, T0, T1, T2, T3, T4, T5, #TD⟩ := tokAt_eq.1 $$ HT
  ihave ⟨Hfa, %wl, Hl⟩ := (show cpVarsF fa ⊢ iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
    ∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) from .rfl) $$ HV
  sl_step Hc with T0
  all_goals try (rw [e9]; bv_omega)
  sl_step Hc with T1
  all_goals try (rw [e9]; bv_omega)
  sl_step Hc with T2
  all_goals try (rw [e9]; bv_omega)
  sl_step Hc with T3
  all_goals try (rw [e9]; bv_omega)
  sl_step Hc with T4
  all_goals try (rw [e9]; bv_omega)
  sl_step Hc with T5
  all_goals try (rw [e9]; bv_omega)
  ihave ⟨C2a, C2b⟩ := cs_split8 _ _ $$ C2
  sl_step Hc with C2b
  all_goals try (rw [e8]; bv_omega)
  ihave C2 := ptsN_join8 _ _ $$ [C2a C2b]
  · iframe
  sl_step Hc with D0
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with D1
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with D2
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with D3
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with D4
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with D5
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with Hl
  all_goals try (rw [e3]; rfl)
  sl_step Hc
  sl_regs w hw
  have hA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu eA
  iapply K $$ %w %f' %⟨hA, hf'⟩ [Hlo Hs] [T0 T1 T2 T3 T4 T5] HW [Hfa Hl]
    [HL C0 C1 C2 C3 C4 C5 D0 D1 D2 D3 D4 D5 HPr]
  · iapply (fd_carve (x := x) (n := n) (tb := tb) 192 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 24848 - BitVec.ofNat 64 (8 * 192) = x 2 - 24848 - 1536 by rfl]; iexact Hs
  · iexists _, _, _, _, _, _; iframe
  · unfold cpVarsF; iframe Hfa; iexists _; iexact Hl
  iapply pSt_eq.2; iframe HPr
  iapply cTk_eq.2; iexists o', ln', t2, tk
  iframe HL
  isplitl [C0 C1 C2 C3 C4 C5]
  · iapply tokAt_eq.2; isplitr; · ipureintro; exact htb
    iframe; iexact DD
  iapply tokAt_eq.2; isplitr; · ipureintro; exact htk
  iframe; iexact TD

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003314`: one parameter: `expect_ident`, `declare_local`, `nparams++`, then `)` (on to
the body) or `,` (`advance`, back to the loop head). -/
theorem fd_3314 {v g : Nat → BitVec 64} {p nm : Addr} {ig k : Nat} {ls' : List Loc}
    (R : FR x v) (hF : FKeep f g) (h18 : v 18 = BitVec.ofNat 64 ig) (hig : ig < 4096)
    (h9 : v 9 = x 2 - 24848 + 192#64) (h19 : v 19 = x 2 - 24832)
    (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      fdR x f Φ fa src bs s e B L n tb ls p nm k -∗ pSt (x 10) src bs (x 2 - 24776) (e0 k) ls' -∗
      (∀ w g' ls'', ⌜FR x w ∧ w 18 = BitVec.ofNat 64 ig ∧ w 9 = x 2 - 24848 + 192#64 ∧
          w 19 = x 2 - 24832 ∧ FKeep f g'⌝ -∗
        fdR x f Φ fa src bs s e B L n tb ls p nm (k + 1) -∗
        pSt (x 10) src bs (x 2 - 24776) (e0 (k + 1)) ls'' -∗
        WP (AExpr.run ⟨&function_declaration+0x110#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&function_declaration+0x11c#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  have h4 := stW_le n tb
  iintro #HS #HC #HΦ #Hb ⟨HB, Hlo, H6, Hp, Hfn, HTl, HLp, Hpad, HW, HG, HV, HN, HX⟩ HP K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  have y2 : y 2 = x 2 - 24848 := by rw [yA 2 (by decide)]; exact h2
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact h8
  ihave ⟨Hlo, Hs⟩ := (fd_carve (x := x) (n := n) (tb := tb) 204 (by omega) hsl).1 $$ Hlo
  iapply expect_ident_spec (x := y) (f := g) (by rw [yA 0 (by decide)]; exact R.r0 hx0)
    (by rw [yA 3 (by decide)]; exact R.r3 hgp) (by rw [y2]; bv_omega) (by rw [y2]; bv_omega)
    (by rw [y10]; exact hal) hbs ⟨hsrc1, hsrc2⟩ $$ HC HΦ Hb [-Hs HW HV HT] [Hs] HW HV [HT]
  rotate_left
  · rw [y2, show x 2 - 24848 - BitVec.ofNat 64 (8 * 204) = x 2 - 24848 - 1632 by rfl]; iexact Hs
  · rw [y10]; iexact HT
  simp only [eiK]
  rw [show y 1 &&& 18446744073709551614#64 = &function_declaration+0x124#64 by rw [← hy]; sl_simp, y2, y10]
  iintro %y' %g2 %nm' %⟨hy', hg2, hnm, -⟩ #Hnm Hs HW HV HT
  ihave Hlo : fdLo x n tb $$ [Hlo Hs]
  · iapply (fd_carve (x := x) (n := n) (tb := tb) 204 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 24848 - BitVec.ofNat 64 (8 * 204) = x 2 - 24848 - 1632 by rfl]; iexact Hs
  have y'A : Clobbers v y' (1 :: callerSaved) := cl_ext yA hy' (by decide)
  have y'8 : y' 8 = x 10 := by rw [y'A 8 (by decide)]; exact h8
  sl_step Hc
  sl_step Hc with Hfs
  all_goals try (rw [y'8]; done)
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu y'A
  have u2 : u 2 = x 2 - 24848 := by rw [uA 2 (by decide)]; exact h2
  have u10 : u 10 = x 2 - 24776 := by rw [← hu]; sl_simp
  have u11 : u 11 = y' 10 := by rw [← hu]; sl_simp
  ihave #Hn : cstrQ (u 11) .discard rwPerm nm' $$ []
  · rw [u11]; iexact Hnm
  ihave ⟨Hlo, Hs⟩ := (fd_carve (x := x) (n := n) (tb := tb) 186 (by omega) hsl).1 $$ Hlo
  iapply declare_local_spec (x := u) (f := g2) (by rw [uA 0 (by decide)]; exact R.r0 hx0)
    (by rw [uA 3 (by decide)]; exact R.r3 hgp) (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)
    (by bv_omega) u10 (by omega) $$ HC HΦ Hn HV [Hs] HW Hlc [-]
  · rw [u2, show x 2 - 24848 - BitVec.ofNat 64 (8 * 186) = x 2 - 24848 - 1488 by rfl]; iexact Hs
  iintro %z %d %⟨hz, -⟩ Hs HW HV Hlc
  ihave Hlo : fdLo x n tb $$ [Hlo Hs]
  · iapply (fd_carve (x := x) (n := n) (tb := tb) 186 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 24848 - BitVec.ofNat 64 (8 * 186) = x 2 - 24848 - 1488 by rfl, ← u2]; iexact Hs
  rw [show u 1 &&& 18446744073709551614#64 = &function_declaration+0x130#64 by rw [← hu]; sl_simp]
  have zA : Clobbers v z (1 :: callerSaved) := cl_ext uA hz (by decide)
  have Rz : FR x z := R.cs1 zA
  have z9 : z 9 = x 2 - 24848 + 192#64 := by rw [zA 9 (by decide)]; exact h9
  have z18 : z 18 = BitVec.ofNat 64 ig := by rw [zA 18 (by decide)]; exact h18
  have z19 : z 19 = x 2 - 24832 := by rw [zA 19 (by decide)]; exact h19
  have hF' : FKeep f g2 := hF.trans hg2
  ihave HP := pSt_e0 (k := k) (ls := ls' ++ [⟨u 11, nm', (e0 k).nlocals, d⟩]) $$ [HT Hfs HE Hcs Hlc]
  · iframe HT Hfs HE Hcs; iexact Hlc
  ihave ⟨%hpa, Hnp, Hfn⟩ := fnFresh_np p nm k $$ Hfn
  ihave ⟨%k0, %l0, %off, %hoff, Kk, Kp, Kl, W⟩ := pSt_tk $$ HP
  sl_step Hc with Hp
  all_goals try (rw [z9]; bv_omega)
  sl_step Hc with Kk
  all_goals try (rw [Rz.2.2]; try bv_omega)
  sl_step Hc with Hnp
  all_goals try (rw [Rz.2.2]; try bv_omega)
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hnp
  all_goals try bv_omega
  ihave Hfn := Hfn $$ [Hnp]
  · rw [← show BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
        (BitVec.signExtend 64 (BitVec.ofNat 32 k) + 1#64))) = BitVec.ofNat 32 (k + 1) by
      rw [lo32_sext_inc]; apply BitVec.eq_of_toNat_eq; simp; try omega]
    iexact Hnp
  sl_step Hc
  sl_cases hb
  · sl_step Hc with Kl
    all_goals try (rw [Rz.2.2]; try bv_omega)
    sl_step Hc
    sl_cases h2
    · sl_regs w hw
      have hc : Clobbers z w callerSaved := by
        rw [← hw]; eclobu (fun _ _ => rfl : Clobbers z z callerSaved)
      ihave HP := W $$ Kk Kp Kl
      iapply fd_3344 hE hn htb (ls := ls) (p := p) (nm := nm) (np := k + 1) (Rz.cs hc) hF'
        (by rw [hc 18 (by decide)]; exact z18) hig hI (e0_inv (k + 1)) (Nat.le_refl _) $$ HS HC HΦ Hb
        [HB Hlo H6 Hp Hfn HTl HLp Hpad HW HG HV HN HX] HP
      simp only [fdR]; iframe
    sl_step Hc with Kp
    all_goals try (rw [Rz.2.2]; try bv_omega)
    all_goals try bv_omega
    ihave ⟨%h0b, HS0⟩ := (show cstrQ src .discard rwPerm bs ⊢
      iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
    ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) off src (by simp; omega) $$ HS0
    sl_step Hc with Hj
    all_goals try bv_omega
    sl_step Hc
    sl_cases h3
    · sl_regs w hw
      have hc : Clobbers z w callerSaved := by
        rw [← hw]; eclobu (fun _ _ => rfl : Clobbers z z callerSaved)
      ihave HP := W $$ Kk Kp Kl
      iapply fd_3344 hE hn htb (ls := ls) (p := p) (nm := nm) (np := k + 1) (Rz.cs hc) hF'
        (by rw [hc 18 (by decide)]; exact z18) hig hI (e0_inv (k + 1)) (Nat.le_refl _) $$ HS HC HΦ Hb
        [HB Hlo H6 Hp Hfn HTl HLp Hpad HW HG HV HN HX] HP
      simp only [fdR]; iframe
    sl_regs w hw
    have hc : Clobbers z w callerSaved := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers z z callerSaved)
    have Rw := Rz.cs hc
    ihave HP := W $$ Kk Kp Kl
    iapply fd_349c hE hn htb Rw (by rw [hc 9 (by decide)]; exact z9) (by rw [hc 19 (by decide)]; exact z19)
      $$ HC HΦ Hb Hlo H6 HW HV HP
    iintro %w' %g' %⟨hc', hg'⟩ Hlo H6 HW HV HP
    iapply K $$ %w' %g' %_ %⟨Rw.cs1 hc', by rw [hc' 18 (by decide), hc 18 (by decide)]; exact z18,
      by rw [hc' 9 (by decide), hc 9 (by decide)]; exact z9,
      by rw [hc' 19 (by decide), hc 19 (by decide)]; exact z19, hF'.trans hg'⟩
      [HB Hlo H6 Hp Hfn HTl HLp Hpad HW HG HV HN HX] HP
    simp only [fdR]; iframe
  sl_regs w hw
  have hc : Clobbers z w callerSaved := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers z z callerSaved)
  ihave HP := W $$ Kk Kp Kl
  iapply fd_3344 hE hn htb (ls := ls) (p := p) (nm := nm) (np := k + 1) (Rz.cs hc) hF'
    (by rw [hc 18 (by decide)]; exact z18) hig hI (e0_inv (k + 1)) (Nat.le_refl _) $$ HS HC HΦ Hb
    [HB Hlo H6 Hp Hfn HTl HLp Hpad HW HG HV HN HX] HP
  simp only [fdR]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `40003308`: the parameter loop (the Löb hypothesis), with `k` parameters so far. -/
theorem fd_ploop {p nm : Addr} {ig : Nat} (hig : ig < 4096) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      ∀ (v g : Nat → BitVec 64) (k : Nat) (ls' : List Loc),
      ⌜FR x v ∧ v 18 = BitVec.ofNat 64 ig ∧ v 9 = x 2 - 24848 + 192#64 ∧ v 19 = x 2 - 24832 ∧
        FKeep f g⌝ -∗
      fdR x f Φ fa src bs s e B L n tb ls p nm k -∗ pSt (x 10) src bs (x 2 - 24776) (e0 k) ls' -∗
      WP (AExpr.run ⟨&function_declaration+0x110#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  iintro #HS #HC #HΦ #Hb
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  iloeb as IH
  iintro %v %g %k %ls' %⟨R, h18, h9, h19, hF⟩ HD HP
  have h8 := R.2.2
  ihave ⟨%k0, %l0, %off, %hoff, Kk, Kp, Kl, W⟩ := pSt_tk $$ HP
  sl_step Hc with Kk
  all_goals try (rw [h8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_cases h1
  · sl_step Hc with Kl
    all_goals try (rw [h8]; try bv_omega)
    sl_step Hc
    sl_cases h2
    · sl_regs w hw
      have hc : Clobbers v w callerSaved := by
        rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
      ihave HP := W $$ Kk Kp Kl
      iapply fd_3314 hE hn htb (ls := ls) (p := p) (nm := nm) (k := k) (R.cs hc) hF
        (by rw [hc 18 (by decide)]; exact h18) hig (by rw [hc 9 (by decide)]; exact h9)
        (by rw [hc 19 (by decide)]; exact h19) hI $$ HS HC HΦ Hb HD HP
      iintro %u %g' %ls'' %hu HD HP
      iapply IH $$ %u %g' %(k + 1) %ls'' %hu HD HP
    sl_step Hc with Kp
    all_goals try (rw [h8]; try bv_omega)
    all_goals try bv_omega
    ihave ⟨%h0b, HS0⟩ := (show cstrQ src .discard rwPerm bs ⊢
      iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
    ihave ⟨#Hj, -⟩ := bytesQ_read (bs ++ [0]) off src (by simp; omega) $$ HS0
    sl_step Hc with Hj
    all_goals try bv_omega
    sl_step Hc
    sl_cases h3
    · sl_regs w hw
      have hc : Clobbers v w callerSaved := by
        rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
      ihave HP := W $$ Kk Kp Kl
      iapply fd_3344 hE hn htb (ls := ls) (p := p) (nm := nm) (np := k) (R.cs hc) hF
        (by rw [hc 18 (by decide)]; exact h18) hig hI (e0_inv k) (Nat.le_refl _) $$ HS HC HΦ Hb HD HP
    sl_step Hc
    sl_regs w hw
    have hc : Clobbers v w callerSaved := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
    ihave HP := W $$ Kk Kp Kl
    iapply fd_3314 hE hn htb (ls := ls) (p := p) (nm := nm) (k := k) (R.cs hc) hF
      (by rw [hc 18 (by decide)]; exact h18) hig (by rw [hc 9 (by decide)]; exact h9)
      (by rw [hc 19 (by decide)]; exact h19) hI $$ HS HC HΦ Hb HD HP
    iintro %u %g' %ls'' %hu HD HP
    iapply IH $$ %u %g' %(k + 1) %ls'' %hu HD HP
  sl_regs w hw
  have hc : Clobbers v w callerSaved := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v callerSaved)
  ihave HP := W $$ Kk Kp Kl
  iapply fd_3314 hE hn htb (ls := ls) (p := p) (nm := nm) (k := k) (R.cs hc) hF
    (by rw [hc 18 (by decide)]; exact h18) hig (by rw [hc 9 (by decide)]; exact h9)
    (by rw [hc 19 (by decide)]; exact h19) hI $$ HS HC HΦ Hb HD HP
  iintro %u %g' %ls'' %hu HD HP
  iapply IH $$ %u %g' %(k + 1) %ls'' %hu HD HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400032dc`: the loop registers, then the parameter loop with no parameters yet. -/
theorem fd_32dc {v g : Nat → BitVec 64} {p nm : Addr} {ig : Nat} (R : FR x v) (hF : FKeep f g)
    (h18 : v 18 = BitVec.ofNat 64 ig) (hig : ig < 4096) (h9 : v 9 = 0x6000#64)
    (h20 : v 20 = 0x6000#64) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      fdR x f Φ fa src bs s e B L n tb ls p nm 0 -∗ pSt (x 10) src bs (x 2 - 24776) (e0 0) [] -∗
      WP (AExpr.run ⟨&function_declaration+0xe4#64, v, g⟩) {{ Φ }} := by
  iintro #HS #HC #HΦ #Hb HD HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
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
  have Rw : FR x w := ⟨by rw [← hw]; eclobu R.1, by rw [← hw]; sl_simp; exact R.2.1,
    by rw [← hw]; sl_simp; exact R.2.2⟩
  iapply fd_ploop hE hn htb hig hI $$ HS HC HΦ Hb %w %g %0 %([] : List Loc)
    %⟨Rw, by rw [← hw]; sl_simp; exact h18, by rw [← hw]; sl_simp; rw [h9, h20, R.2.1]; bv_omega,
      by rw [← hw]; sl_simp; rw [h20, R.2.1]; bv_omega, hF⟩ HD HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40003270`: with the new `FnState` zeroed: link it, `xmalloc` and zero the `Function`, name
it, install the `FnState` and `expect(c, "(")`. -/
theorem fd_3270 {v g : Nat → BitVec 64} {nm : Addr} {sn : List Byte} {ig : Nat}
    (R : FR x v) (hF : FKeep f g) (h18 : v 18 = BitVec.ofNat 64 ig) (hig : ig < 4096)
    (h9 : v 9 = 0x6000#64) (h19 : v 19 = 0x6078#64) (h20 : v 20 = nm)
    (hnm : nm ≠ 0 ∧ sn.length < 2 ^ 32) (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ cstrQ nm .discard rwPerm sn -∗ fdP x f Φ fa src bs s e B L n tb ls -∗ fdLo x n tb -∗
      rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
      bytesAt (x 2 - 24776) rwPerm (List.replicate 24696 0) -∗
      WP (AExpr.run ⟨&function_declaration+0x78#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have R0 := R
  obtain ⟨hR, h2, h8⟩ := R0
  have hv0 : v 0 = 0 := R.r0 hx0
  have hv3 : v 3 = gpAddr := R.r3 hgp
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  have h4 := stW_le n tb
  iintro #HS #HC #HΦ #Hb #Hn ⟨S80, S72, S64, S56, S48, S40, S32, S24, S16, S8, P0, ⟨%a8, P8⟩, P64, HE,
    Hcs, Hlc, HTl, HLp, HK, H6, HG, HN, HX⟩ Hlo HW HV HT Hfs Z
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HRo := rtCtx_rt $$ HR
  ihave ⟨F0, Z⟩ := zcut (a := x 2 - 24776) (b := x 2 - 24776 + 8#64) 8 24688 (by bv_omega) $$ Z
  ihave ⟨F8, Z⟩ := zcut (a := x 2 - 24776 + 8#64) (b := x 2 - 24776 + 16#64) 8 24680 (by bv_omega) $$ Z
  ihave ⟨Z, Z2⟩ := (zeros_split (a := x 2 - 24776 + 16#64) (b := x 2 - 24776 + 24680#64) 24680 24664
    (by omega) (by bv_omega)).1 $$ Z
  ihave ⟨FM, Z2⟩ := zcut (a := x 2 - 24776 + 24680#64) (b := x 2 - 24776 + 24688#64) 8 8
    (by bv_omega) $$ Z2
  sl_step Hc with Hfs
  all_goals try (rw [h8]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc with F0
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_regs w hw
  have w2 : w 2 = x 2 - 24848 := by rw [← hw]; sl_simp; exact h2
  have hxs : xmSize (w 10) = 120 := by
    rw [show w 10 = 120#64 by rw [← hw]; sl_simp; try rw [hv0]]; decide
  ihave ⟨Hlo, Hs⟩ := (fd_carve (x := x) (n := n) (tb := tb) 18 (by omega) hsl).1 $$ Hlo
  ihave ⟨%os, Hos, HSt, He, HA, HW⟩ := rtWorld_open.1 $$ HW
  iapply xmalloc_spec (x := w) (f := g) (os := os) (Φ := Φ) (pm := pm)
    (by rw [← hw]; sl_simp; try exact hv0) (by rw [← hw]; sl_simp; exact hv3) (by rw [w2]; bv_omega)
    hpm $$ Hc HRo HΦ [Hs] Hos HSt He HA
  · rw [w2, show x 2 - 24848 - 144 = x 2 - 24848 - BitVec.ofNat 64 (8 * 18) by rfl]; iexact Hs
  iintro %x1 %hc1 Hm HA Hs Hos HSt He
  ihave HW := rtWorld_open.2 $$ [Hos HSt He HA HW]
  · iexists os; iframe
  ihave Hlo : fdLo x n tb $$ [Hlo Hs]
  · iapply (fd_carve (x := x) (n := n) (tb := tb) 18 (by omega) hsl).2; iframe Hlo
    rw [w2, show x 2 - 24848 - 144 = x 2 - 24848 - BitVec.ofNat 64 (8 * 18) by rfl]; iexact Hs
  rw [show w 1 &&& 18446744073709551614#64 = &function_declaration+0x8c#64 by rw [← hw]; sl_simp, hxs]
  have xA : Clobbers v x1 (1 :: 23 :: callerSaved) := by
    refine cl_ext ?_ hc1 (by decide); rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: 23 :: callerSaved))
  have x2' : x1 2 = x 2 - 24848 := by rw [xA 2 (by decide)]; exact h2
  unfold mblock
  icases Hm with ⟨%hmb, -, -, HB⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc with F8
  all_goals try (rw [x2']; bv_omega)
  sl_step Hc
  sl_regs r hr
  iapply memset_spec r g rwPerm rfl rfl (List.replicate 120 0)
    (by rw [← hr]; sl_simp; rw [xA 0 (by decide), hv0]; rfl)
    (by rw [← hr]; sl_simp; try (rw [xA 0 (by decide)]; exact hv0)) Φ $$ Hc [HB]
  · rw [show r 10 = x1 10 by rw [← hr]; sl_simp]; iexact HB
  iintro HB %r1 %hr1
  rw [show r 1 &&& ~~~1#64 = &function_declaration+0x9c#64 by rw [← hr]; sl_simp,
    show (r 11).extractLsb' 0 8 = 0 by rw [← hr]; sl_simp; rw [xA 0 (by decide), hv0]; rfl, List.length_replicate,
    show r 10 = x1 10 by rw [← hr]; sl_simp]
  ihave ⟨Q8, Q16, QZ⟩ := fn_zero (x1 10) $$ HB
  have rA : Clobbers v r1 (1 :: 11 :: 12 :: 14 :: 15 :: 23 :: callerSaved) := by
    refine cl_ext ?_ hr1 (by decide)
    refine cl_ext (L' := 1 :: 23 :: callerSaved) (xA.mono (by decide)) ?_ (by decide)
    rw [← hr]; eclobu (fun _ _ => rfl : Clobbers x1 x1 (1 :: 23 :: callerSaved))
  have r2 : r1 2 = x 2 - 24848 := by rw [rA 2 (by decide)]; exact h2
  have r8 : r1 8 = x 10 := by rw [rA 8 (by decide)]; exact h8
  have r10 : r1 10 = x1 10 := by rw [hr1 10 (by decide)]; rw [← hr]; sl_simp
  have r19 : r1 19 = 0x6078#64 := by rw [rA 19 (by decide)]; exact h19
  have r20 : r1 20 = nm := by rw [rA 20 (by decide)]; exact h20
  sl_step Hc with F8
  all_goals try (rw [r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Q8
  all_goals try (rw [r10]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hfs
  all_goals try (rw [r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with P8
  all_goals try (rw [r2]; bv_omega)
  sl_step Hc with FM
  all_goals try (rw [r2]; bv_omega)
  sl_step Hc
  have r0 : r1 0 = 0 := by rw [rA 0 (by decide)]; exact hv0
  have hS : 24752#64 + (r1 2 + 16#64) - r1 19 = x 2 - 24776 := by rw [r2, r19]; bv_omega
  rw [hS, r0, show (0 : BitVec 64) + 18446744073709551615#64 = 18446744073709551615#64 by rfl]
  sl_regs y hy
  have yA : Clobbers v y fdL := by
    rw [← hy]; eclobu (rA.mono (by decide) : Clobbers v r1 fdL)
  have y18 : y 18 = BitVec.ofNat 64 ig := by
    rw [← hy]; sl_simp; rw [rA 18 (by decide)]; exact h18
  have y9 : y 9 = 0x6000#64 := by rw [← hy]; sl_simp; rw [rA 9 (by decide)]; exact h9
  have y20 : y 20 = 0x6000#64 := by rw [← hy]; sl_simp
  iapply fd_exp hE hn htb (y := y) (g := g) (by rw [← hy]; sl_simp; try exact r2)
    (by rw [← hy]; sl_simp; try exact r0) (by rw [← hy]; sl_simp; rw [rA 3 (by decide)]; exact hv3)
    (by rw [← hy]; sl_simp; exact r8) 364 (cMsg "(") lparen_img (by omega) (by decide)
    (by decide) (by rw [← hy]; sl_simp <;> first | rfl | decide) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w %g' %⟨hc, hg⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &function_declaration+0xe4#64 by rw [← hy]; sl_simp]
  have Rw : FR x w := ⟨(R.1.trans yA).trans (hc.mono fun j hj => by unfold fdL; simp [hj]),
    by rw [hc 2 (by decide), ← hy]; sl_simp; exact r2, by rw [hc 8 (by decide), ← hy]; sl_simp; exact r8⟩
  rw [r20]
  ihave HF := fn_fresh (p := x1 10) (pn := rwPerm) (sn := sn) (np := 0) ⟨hmb.1, hmb.2.1⟩ ⟨rfl, hnm.1, hnm.2⟩ $$ [Q8 Hn Q16 QZ]
  · iframe Q8 QZ; isplitr; · iexact Hn
    iexact Q16
  ihave ⟨HE0, HC0, HL0, HT0, HP0, HZ0⟩ := fs_init (x 2 - 24776) 0 $$ [Z FM Z2]
  · iframe
  ihave HP : pSt (x 10) src bs (x 2 - 24776) (e0 0) [] $$ [HT Hfs HE0 HC0 HL0]
  · unfold pSt; iframe HT Hfs HE0; isplitl [HC0]
    · iexists []; iframe HC0; ipureintro; rfl
    · iapply (show lcAt (x 2 - 24776) [] 0 ⊢ lcAt (x 2 - 24776) [] (e0 0).nlocals from .rfl)
      iexact HL0
  ihave HD : fdR x f Φ fa src bs s e B L n tb ls (x1 10) nm 0 $$ [S80 S72 S64 S56 S48 S40 S32 S24 S16 S8
      P0 P8 P64 F0 HE Hcs Hlc HTl HLp HK Hlo H6 F8 HF HT0 HP0 HZ0 HW HG HV HN HX]
  · unfold fdR fdB; iframe
  iapply fd_32dc hE hn htb (p := x1 10) (nm := nm) Rw (hF.trans hg)
    (by rw [hc 18 (by decide)]; exact y18) hig (by rw [hc 9 (by decide)]; exact y9)
    (by rw [hc 20 (by decide)]; exact y20) hI $$ HS HC HΦ Hb HD HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40003244`: `expect_ident`, `global_index`, zero the new `FnState`, then the set-up. -/
theorem fd_3244 {v g : Nat → BitVec 64} (hv : Clobbers x v fdL) (hF : FKeep f g)
    (h2 : v 2 = x 2 - 24848) (h10 : v 10 = x 10) (h9 : v 9 = 0x6000#64)
    (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      fdP x f Φ fa src bs s e B L n tb ls -∗ fdLo x n tb -∗
      rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
      slots (x 2 - 24776) 3087 -∗
      WP (AExpr.run ⟨&function_declaration+0x4c#64, v, g⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have hv0 : v 0 = 0 := by rw [hv 0 (by decide)]; exact hx0
  have hv3 : v 3 = gpAddr := by rw [hv 3 (by decide)]; exact hgp
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  have h4 := stW_le n tb
  iintro #HS #HC #HΦ #Hb ⟨S80, S72, S64, S56, S48, S40, S32, S24, S16, S8, P0, P8, P64, HE,
    Hcs, Hlc, HTl, HLp, HK, H6, HG, HN, HX⟩ Hlo HW HV HT Hfs Z
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: 8 :: 19 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: 8 :: 19 :: callerSaved))
  have y2 : y 2 = x 2 - 24848 := by rw [yA 2 (by decide)]; exact h2
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact h10
  ihave ⟨Hlo, Hs⟩ := (fd_carve (x := x) (n := n) (tb := tb) 204 (by omega) hsl).1 $$ Hlo
  iapply expect_ident_spec (x := y) (f := g) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [y2]; bv_omega) (by rw [y2]; bv_omega)
    (by rw [y10]; exact hal) hbs ⟨hsrc1, hsrc2⟩ $$ HC HΦ Hb [-Hs HW HV HT] [Hs] HW HV [HT]
  rotate_left
  · rw [y2, show x 2 - 24848 - BitVec.ofNat 64 (8 * 204) = x 2 - 24848 - 1632 by rfl]; iexact Hs
  · rw [y10]; iexact HT
  simp only [eiK]
  rw [show y 1 &&& 18446744073709551614#64 = &function_declaration+0x58#64 by rw [← hy]; sl_simp, y2, y10]
  iintro %y' %g2 %sn %⟨hy', hg2, hsn, hnz⟩ #Hnm Hs HW HV HT
  ihave Hlo : fdLo x n tb $$ [Hlo Hs]
  · iapply (fd_carve (x := x) (n := n) (tb := tb) 204 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 24848 - BitVec.ofNat 64 (8 * 204) = x 2 - 24848 - 1632 by rfl]; iexact Hs
  have y'A : Clobbers v y' (1 :: 8 :: 19 :: callerSaved) := cl_ext yA hy' (by decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z (1 :: 8 :: 19 :: 20 :: callerSaved) := by
    rw [← hz]; eclobu (y'A.mono (by decide) : Clobbers v y' (1 :: 8 :: 19 :: 20 :: callerSaved))
  have z2 : z 2 = x 2 - 24848 := by rw [zA 2 (by decide)]; exact h2
  have z10 : z 10 = y' 10 := by rw [← hz]; sl_simp
  ihave ⟨Hlo, Hs⟩ := (fd_carve (x := x) (n := n) (tb := tb) 178 (by omega) hsl).1 $$ Hlo
  iapply global_index_spec (x := z) (f := g2) (Φ := Φ) (pm := pm) (by rw [zA 0 (by decide)]; exact hv0)
    (by rw [zA 3 (by decide)]; exact hv3) (by rw [z2]; bv_omega)
    (by rw [z2]; unfold giW; bv_omega) $$ HR HΦ [] [Hs] HG HW [-]
  · rw [z10]; unfold gName; iexists rwPerm, sn
    isplitr; · ipureintro; rfl
    iexact Hnm
  · rw [z2]; unfold giW; iexact Hs
  simp only [giK]
  rw [show z 1 &&& 18446744073709551614#64 = &function_declaration+0x64#64 by rw [← hz]; sl_simp]
  iintro %z' %i %⟨hz', hi10, hi⟩ Hs HG HW
  ihave Hlo : fdLo x n tb $$ [Hlo Hs]
  · iapply (fd_carve (x := x) (n := n) (tb := tb) 178 (by omega) hsl).2; iframe Hlo
    rw [← z2]; unfold giW; iexact Hs
  have z'A : Clobbers v z' (1 :: 8 :: 19 :: 20 :: callerSaved) := cl_ext zA hz' (by decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs r hr
  have y'19 : y' 19 = 0x6000#64 := by rw [hy' 19 (by decide), ← hy]; sl_simp
  have z'0 : z' 0 = 0 := by rw [z'A 0 (by decide)]; exact hv0
  have z'2 : z' 2 = x 2 - 24848 := by rw [hz' 2 (by decide)]; exact z2
  have z'9 : z' 9 = 0x6000#64 := by rw [z'A 9 (by decide)]; exact h9
  have z'19 : z' 19 = 0x6078#64 := by
    rw [hz' 19 (by decide), ← hz]; sl_simp; try (rw [y'19]; rfl)
  have z'8 : z' 8 = x 10 := by
    rw [hz' 8 (by decide), ← hz]; sl_simp; rw [hy' 8 (by decide), ← hy]; sl_simp; try exact h10
  have z'20 : z' 20 = y' 10 := by rw [hz' 20 (by decide), ← hz]; sl_simp
  have r0 : r 0 = 0 := by rw [← hr]; sl_simp; try exact z'0
  have r10 : r 10 = x 2 - 24776 := by rw [← hr]; sl_simp; rw [z'2]; bv_omega
  ihave Z := slots_any 3087 _ $$ Z
  ihave ⟨%bz, %hbz, Z⟩ := anyBytes_open _ _ $$ Z
  iapply memset_spec r g2 rwPerm rfl rfl bz
    (by rw [hbz, ← hr]; sl_simp; rw [z'19]; rfl) r0 Φ $$ Hc [Z]
  · rw [r10]; iexact Z
  iintro Z %r1 %hr1
  rw [show r 1 &&& ~~~1#64 = &function_declaration+0x78#64 by rw [← hr]; sl_simp,
    show (r 11).extractLsb' 0 8 = 0 by rw [← hr]; sl_simp; (try rw [z'0]); rfl, hbz, r10]
  have rA : Clobbers z' r1 [1, 10, 11, 12, 14, 15, 18] := by
    refine cl_ext ?_ hr1 (by decide)
    rw [← hr]; eclobu (fun _ _ => rfl : Clobbers z' z' [1, 10, 11, 12, 14, 15, 18])
  have r1A : Clobbers v r1 fdL :=
    (z'A.mono (by decide) : Clobbers v z' fdL).trans (rA.mono (by decide))
  have R1 : FR x r1 := ⟨hv.trans r1A, by rw [rA 2 (by decide)]; exact z'2,
    by rw [rA 8 (by decide)]; exact z'8⟩
  iapply fd_3270 hE hn htb (v := r1) (g := g2) (nm := y' 10) (sn := sn) (ig := i) (ls := ls) R1 (hF.trans hg2)
    (by rw [hr1 18 (by decide), ← hr]; sl_simp; exact hi10) hi
    (by rw [rA 9 (by decide)]; exact z'9) (by rw [rA 19 (by decide)]; exact z'19)
    (by rw [rA 20 (by decide)]; exact z'20)
    ⟨hnz, by omega⟩ hI $$ HS HC HΦ Hb Hnm [S80 S72 S64 S56 S48 S40 S32 S24 S16 S8 P0 P8 P64 HE
      Hcs Hlc HTl HLp HK H6 HG HN HX] Hlo HW HV HT Hfs Z
  unfold fdP; iframe

end fd

section fd1
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} {ls : List Loc} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `function_declaration(c)` (`400031f8`), tail-called by `statement_inner` with its
precondition. -/
theorem fd_spec (hI : e.Inv (B ++ chOpn L e.sp)) :
    ⊢ STI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb) -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ tlAt s tb -∗ lpAt s L -∗
      cxX (x 10) -∗ stK x f Φ fa src bs s e B L n tb -∗
      WP (AExpr.run ⟨&function_declaration#64, x, f⟩) {{ Φ }} := by
  have hE' := hE
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE'
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  have h4 := stW_le n tb
  iintro #HS #HC #HΦ #Hb Hs HW HG HV HP HN HTl HLp HX HK
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨Hlo, P0, P8, H6, P64, Z, S80, S9⟩ := (fd_split (by omega) hsl).1 $$ Hs
  ihave ⟨⟨%a72, A72⟩, ⟨%a64, A64⟩, ⟨%a56, A56⟩, ⟨%a48, A48⟩, ⟨%a40, A40⟩, ⟨%a32, A32⟩,
    ⟨%a24, A24⟩, ⟨%a16, A16⟩, ⟨%a8, A8⟩⟩ := fd_unframe (x 2) $$ S9
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%hlk, HA, HF', Hnn, Hns, ⟨%sd, Hsd⟩, Hnm⟩ := lcAt_eq.1 $$ Hlc
  sl_step Hc with Hfs
  sl_step Hc
  sl_step Hc with A24
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with HTl
  all_goals try bv_omega
  sl_step Hc with A8
  all_goals try bv_omega
  sl_step Hc with A16
  all_goals try bv_omega
  sl_step Hc with A32
  all_goals try bv_omega
  sl_step Hc with A40
  all_goals try bv_omega
  sl_step Hc with A48
  all_goals try bv_omega
  sl_step Hc with A56
  all_goals try bv_omega
  sl_step Hc with A64
  all_goals try bv_omega
  sl_step Hc with A72
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h0
  · sl_regs w hw
    iapply fd_err hE (pm := pm) (fa := fa) (fn := fn) (Φ := Φ) (y := w) (g := f) &function_declaration+0x26c#64 756 _
      (Or.inr ⟨rfl, rfl, rfl⟩) (by rw [← hw]; sl_simp; bv_omega) (by rw [← hw]; sl_simp; try exact hx0)
      (by rw [← hw]; sl_simp; exact hgp) $$ HC HΦ HV Hlo HW
  have htb : tb ≠ 0 := by intro h; apply h0; rw [h]; rfl
  sl_step Hc with Hsd
  all_goals try bv_omega
  sl_step Hc
  sl_cases h1
  · sl_regs w hw
    iapply fd_err hE (pm := pm) (fa := fa) (fn := fn) (Φ := Φ) (y := w) (g := f) &function_declaration+0x26c#64 756 _
      (Or.inr ⟨rfl, rfl, rfl⟩) (by rw [← hw]; sl_simp; bv_omega) (by rw [← hw]; sl_simp; try exact hx0)
      (by rw [← hw]; sl_simp; exact hgp) $$ HC HΦ HV Hlo HW
  sl_regs w hw
  ihave Hlc := lcAt_eq.2 $$ [HA HF' Hnn Hns Hsd Hnm]
  · isplitr; · ipureintro; exact hlk
    iframe
  ihave H6 := (slots_tokW _).1 $$ H6
  iapply fd_3244 hE hn htb (v := w) (g := f) (by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers x x fdL))
    FKeep.rfl' (by rw [← hw]; sl_simp; bv_omega) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) hI
    $$ HS HC HΦ Hb [S80 A72 A64 A56 A48 A40 A32 A24 A16 A8 P0 P8 P64 HE Hcs Hlc HTl HLp HK H6 HG HN HX]
    Hlo HW HV HT Hfs Z
  simp only [fdP]; iframe
  simp only [slots]; icases P8 with ⟨P8, -⟩; iexact P8

end fd1

end JuicySteak.Sep
