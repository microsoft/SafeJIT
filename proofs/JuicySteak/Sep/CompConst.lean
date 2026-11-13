/-
`emit_const` (`add_const` inlined): the constant table of a `FnState`.
-/
import JuicySteak.Sep.CompPop

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

/-- The constant table of the `FnState` at `s`: `consts`, `nconsts` and `cap_consts`. -/
def csAt0 (s : Addr) (cs : List (BitVec 64)) : IP :=
  iprop(∃ (p : Addr) (cap : Nat), ⌜cs.length ≤ cap ∧ cap < 2 ^ 17 ∧ cs.length ≤ 65535⌝ ∗
    ptsN (s + 64#64) (.own 1) rwPerm 8 p ∗ ptsN (s + 72#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cs.length) ∗
    ptsN (s + 76#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf p (8 * cap) (wordsBytes cs) ∗
    □ ([∗list] c ∈ cs, valOk c))

/-- The bytes of a fresh inline cache for the property `n` (`IC` is `{shape, next, name, slot}`). -/
def icBytes (n : Nat) : List Byte := List.replicate 16 0 ++ bytesOf 4 (BitVec.ofNat 32 n) ++ List.replicate 4 0

/-- The bytes of the inline caches for the properties `ns`. -/
def icsBytes (ns : List Nat) : List Byte := ns.flatMap icBytes

/-- The `FnState`'s inline caches `ics`, `nics` and `cap_ics`. -/
def icTab (s : Addr) (n : Nat) : IP :=
  iprop(∃ (p : Addr) (cap : Nat) (ns : List Nat), ⌜ns.length = n ∧ ns.length ≤ cap ∧ ns.length < 2 ^ 16 ∧ cap < 2 ^ 17⌝ ∗
    ptsN (s + 24696#64) (.own 1) rwPerm 8 p ∗ ptsN (s + 24704#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) ∗
    ptsN (s + 24708#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf p (24 * cap) (icsBytes ns) ∗
    □ [∗list] n ∈ ns, propName n)

/-- The constant table and the inline caches of a `FnState`. -/
def csAt (s : Addr) (cs : List (BitVec 64)) (n : Nat) : IP := iprop(csAt0 s cs ∗ icTab s n)

/-- `add_const(c, v)`: the table after adding `v`. The index of `v` is `cs.idxOf v`. -/
def addC (cs : List (BitVec 64)) (v : BitVec 64) : List (BitVec 64) := if v ∈ cs then cs else cs ++ [v]

omit G HG in
theorem pr_clob19 {x r r' : Nat → BitVec 64}
    (h : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → r k = x k)
    (hc : Clobbers r r' callerSaved) :
    ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → r' k = x k :=
  fun k hk a1 a2 a8 a9 a18 a19 => (hc k hk).trans (h k hk a1 a2 a8 a9 a18 a19)

omit HG in
theorem emAt_nc {s : Addr} {e : Em} (k : Nat) : emAt s e ⊣⊢ emAt s { e with nconsts := k } := .rfl

omit G HG in
theorem bytesOf8_inj {a b : BitVec 64} (h : bytesOf 8 a = bytesOf 8 b) : a = b := by
  simp only [bytesOf, List.cons.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  bv_decide

omit HG in
/-- Word `i` of a growable buffer of words. -/
theorem gbuf_getW {p : Addr} {cap : Nat} {cs : List (BitVec 64)} (i : Nat) (h : i < cs.length)
    (hc : 8 * cs.length ≤ cap) :
    gbuf p cap (wordsBytes cs) ⊢ ⌜(p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i ∧ p.toNat % 16 = 0⌝ ∗
      ptsN (p + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 cs[i] ∗
      (ptsN (p + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 cs[i] -∗ gbuf p cap (wordsBytes cs)) := by
  have hl : (wordsBytes cs).length = 8 * cs.length := wordsBytes_length cs
  iintro H
  ihave ⟨%w, %⟨h1, h16, hw⟩, Hw, K⟩ := gbuf_set (8 * i) 8 (by omega) (by omega) (by omega) $$ H
  have hA : (wordsBytes (cs.take i)).length = 8 * i := by rw [wordsBytes_length]; simp; omega
  have hwi : w = cs[i] := by
    apply bytesOf8_inj
    rw [hw, wordsBytes_split cs i h, List.append_assoc, List.drop_append_of_le_length (by omega), 
      List.drop_of_length_le (by rw [hA]; exact Nat.le_refl _), List.nil_append, List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)]
  subst hwi
  isplitr; · ipureintro; exact ⟨h1, h16⟩
  iframe Hw
  iintro Hw
  ihave Hg := K $$ %_ Hw
  have e : ∀ (l : List Byte) k, l.take k ++ (l.drop k).take 8 ++ l.drop (k + 8) = l := by
    intro l k
    rw [List.append_assoc, show l.drop (k + 8) = (l.drop k).drop 8 by rw [List.drop_drop]; try omega,
      List.take_append_drop, List.take_append_drop]
  rw [hw, e]
  iexact Hg

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- The tail of `emit_const` (`40000fb8`): `CONST idx`, then return. -/
theorem ec_tail {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {w0 : BitVec (8 * 8)} {idx : Nat}
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hcl : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → v k = x k)
    (hv0 : v 0 = 0) (h2 : v 2 = x 2 - 48) (h18 : v 18 = x 10) (h8 : v 8 = BitVec.ofNat 64 idx) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1568) 190 -∗ popFr x w0 (x 19) -∗
      rtWorld -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ⌜e.sp + 1 ≤ 30000⌝ -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗
        cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s (e.emitIns Op.CONST 0 1 (Em.u16b idx)) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_const+0x50#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs ⟨S0, S1, S2, S3, S4, S5⟩ HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have pu : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → u k = x k := by
    rw [← hu]; pr_tac19
  have hu2 : u 2 = x 2 - 48 := by rw [← hu]; sl_simp; exact h2
  iapply emit_op_effect_spec (x := u) (op := 0) (pops := 0) (pushes := 1) (by rw [← hu]; sl_simp; try exact hv0)
    (by rw [pu 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
    (by rw [hu2]; bv_omega) (by rw [hu2]; bv_omega) (by rw [← hu]; sl_simp; rw [h18]; exact hc) hal
    (by rw [← hu]; sl_simp; try rfl) (by rw [← hu]; sl_simp; try rfl) (by rw [← hu]; sl_simp; try rfl) (by decide) (by omega) (by omega)
    $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [hu2, show x 2 - 48 - 1520 = x 2 - 1568 by bv_omega]; iexact Hs
  · rw [show u 10 = x 10 by rw [← hu]; sl_simp; exact h18]; iexact Hfs
  iintro %hp %x1 %hc1 Hs HW HV Hfs HE
  have p1 := pr_clob19 pu hc1
  have e1 : ∀ k, k ∉ callerSaved → x1 k = u k := hc1
  have g18 : x1 18 = x 10 := by rw [e1 18 (by decide), ← hu]; sl_simp; exact h18
  have g8 : x1 8 = BitVec.ofNat 64 idx := by rw [e1 8 (by decide), ← hu]; sl_simp; exact h8
  have g2 : x1 2 = x 2 - 48 := by rw [e1 2 (by decide), hu2]
  have g0 : x1 0 = 0 := by rw [e1 0 (by decide), ← hu]; sl_simp; try exact hv0
  rw [show u 1 &&& 18446744073709551614#64 = &emit_const+0x64#64 by rw [← hu]; sl_simp,
    show u 2 - 1520 = x 2 - 1568 by rw [hu2]; bv_omega, show u 10 = x 10 by rw [← hu]; sl_simp; exact h18]
  sl_step Hc
  all_goals try (rw [g18])
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have py : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → y k = x k := by
    rw [← hy]; pr_tac19
  have hy2 : y 2 = x 2 - 48 := by rw [← hy]; sl_simp; exact g2
  have hy10 : y 10 = s := by rw [← hy]; sl_simp
  ihave ⟨H6, Hs⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 1520) 6 184 (by bv_omega)).1 $$ Hs
  iapply emit_byte_em (x := y) (by rw [← hy]; sl_simp; try exact g0)
    (by rw [py 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
    (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) $$ HC HΦ HV [Hs] HW [HE]
  · rw [hy2, show x 2 - 48 - 1472 = x 2 - 1520 by bv_omega]; iexact Hs
  · rw [hy10]; iexact HE
  iintro %z %hcz Hs HW HV HE
  have pz := pr_clob19 py hcz
  have f8 : z 8 = BitVec.ofNat 64 idx := by rw [hcz 8 (by decide), ← hy]; sl_simp; exact g8
  have f18 : z 18 = x 10 := by rw [hcz 18 (by decide), ← hy]; sl_simp; exact g18
  have f2 : z 2 = x 2 - 48 := by rw [hcz 2 (by decide), hy2]
  rw [show y 1 &&& 18446744073709551614#64 = &emit_const+0x70#64 by rw [← hy]; sl_simp,
    show y 2 - 1472 = x 2 - 1520 by rw [hy2]; bv_omega, hy10,
    show (y 11).setWidth 8 = BitVec.ofNat 8 idx by rw [← hy]; sl_simp; rw [g8]; exact cs_zb0 idx]
  sl_step Hc
  sl_step Hc
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc
  all_goals try (rw [f18])
  sl_step Hc
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hcw : Clobbers x w callerSaved := by
    intro k hk
    rw [← hw]
    by_cases a1 : k = 1
    · subst a1; sl_simp
    by_cases a2 : k = 2
    · subst a2; sl_simp; rw [f2]; bv_omega
    by_cases a8 : k = 8
    · subst a8; sl_simp
    by_cases a9 : k = 9
    · subst a9; sl_simp
    by_cases a18 : k = 18
    · subst a18; sl_simp
    by_cases a19 : k = 19
    · subst a19; sl_simp
    have : k ≠ 10 ∧ k ≠ 11 := by
      refine ⟨?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    simp only [updX, a1, a2, a8, a9, a18, a19, this, _root_.false_and, if_false]
    exact pz k hk a1 a2 a8 a9 a18 a19
  ihave Hs := (slots_split (a := x 2 - 1568) (b := x 2 - 1520) 6 184 (by bv_omega)).2 $$ [H6 Hs]
  · iframe
  ihave Hs := (slots_split (a := x 2 - 1568) (b := x 2 - 48) 190 6 (by bv_omega)).2 $$ [Hs S0 S1 S2 S3 S4 S5]
  · iframe Hs
    iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
    iapply slots_succ.2; isplitl [S1]; · iexists _; iexact S1
    iapply slots_succ.2; isplitl [S2]; · iexists _; iexact S2
    iapply slots_succ.2; isplitl [S3]; · iexists _; iexact S3
    iapply slots_succ.2; isplitl [S4]; · iexists _; iexact S4
    iapply slots_succ.2; isplitl [S5]; · iexists _; iexact S5
    iempintro
  ihave ⟨H12, Hs⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 1472) 12 184 (by bv_omega)).1 $$ Hs
  have hw2 : w 2 = x 2 := by rw [← hw]; sl_simp; rw [f2]; bv_omega
  have hw10 : w 10 = s := by rw [← hw]; sl_simp
  iapply emit_byte_em (x := w) (by rw [hcw 0 (by decide), ← hcl 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hv0)
    (by rw [hcw 3 (by decide)]; exact hgp)
    (by rw [hw2]; exact hsp) (by rw [hw2]; omega) (by rw [hw10]; exact hal) $$ HC HΦ HV [Hs] HW [HE]
  · rw [hw2]; iexact Hs
  · rw [hw10]; iexact HE
  iintro %z2 %hcz2 Hs HW HV HE
  rw [show w 1 &&& 18446744073709551614#64 = x 1 &&& 18446744073709551614#64 by rw [hcw 1 (by decide)],
    hw2, hw10, show (w 11).setWidth 8 = BitVec.ofNat 8 (idx / 256) by rw [← hw]; sl_simp; rw [f8]; exact cs_zb1 idx]
  rw [show e.emitIns Op.CONST 0 1 (Em.u16b idx) =
    ((e.emitOpEffect 0 0 1).emitByte (BitVec.ofNat 8 idx)).emitByte (BitVec.ofNat 8 (idx / 256)) by rfl]
  iapply K $$ %z2 %(fun k hk => (hcz2 k hk).trans (hcw k hk)) %(by omega) [Hs H12] HW HV Hfs HE
  iapply (slots_split (a := x 2 - 1568) (b := x 2 - 1472) 12 184 (by bv_omega)).2
  iframe

/-- The continuation of `emit_const(c, val)` on the constant table `cs` and the emitter `e`. -/
abbrev ecK0 (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (cs : List (BitVec 64)) (val : BitVec 64)
    (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ⌜e.sp + 1 ≤ 30000⌝ -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗
    cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ csAt0 s (addC cs val) -∗
    emAt s ({ e with nconsts := (addC cs val).length }.emitIns Op.CONST 0 1 (Em.u16b (cs.idxOf val))) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `add_const`'s append (`40001014`): `val` is not in the table, which has room for it. -/
theorem ec_store {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s p : Addr} {e : Em} {w0 : BitVec (8 * 8)} {cs : List (BitVec 64)} {val : BitVec 64}
    {cap : Nat}
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hcl : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → v k = x k)
    (hv0 : v 0 = 0) (h2 : v 2 = x 2 - 48) (h18 : v 18 = x 10) (h19 : v 19 = s) (h9 : v 9 = val)
    (h10 : v 10 = p) (h13 : v 13 = BitVec.ofNat 64 cs.length)
    (hnin : val ∉ cs) (hlt : cs.length < cap) (hcap : cap < 2 ^ 17) (hn : cs.length < 65535) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1568) 190 -∗ popFr x w0 (x 19) -∗
      rtWorld -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      ptsN (s + 64#64) (.own 1) rwPerm 8 p -∗ ptsN (s + 72#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
      ptsN (s + 76#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf p (8 * cap) (wordsBytes cs) -∗
      □ ([∗list] c ∈ cs, valOk c) -∗ □ valOk val -∗
      ecK0 x f fa s e cs val Φ -∗
      WP (AExpr.run ⟨&emit_const+0xac#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs HF HW Hfs HE H64 H72 H76 Bg #Hvs #Hv K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  have hl : (wordsBytes cs).length = 8 * cs.length := wordsBytes_length cs
  ihave ⟨%w, %⟨ha, hp16⟩, Hw, KB⟩ := gbuf_push 8 (by omega) (by omega) $$ Bg
  rw [hl] at ha
  ihave Hw := ptsN_mv (b := p + BitVec.ofNat 64 (8 * cs.length)) (by rw [hl]) $$ Hw
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw
  all_goals try (rw [h10, h13, shl3])
  all_goals try (rw [ha]; omega)
  ihave Bg := KB $$ [Hw]
  · iapply ptsN_mv (by rw [hl]) $$ Hw
  sl_step Hc
  sl_step Hc
  all_goals try (rw [h19])
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have pu : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → u k = x k := by
    rw [← hu]; pr_tac19
  ihave HE := (emAt_nc (cs.length + 1)).1 $$ HE
  iapply ec_tail (x := x) (v := u) (e := { e with nconsts := cs.length + 1 }) (idx := cs.length) hgp hsp hsl hc
    hal pu (by rw [← hu]; sl_simp; try exact hv0) (by rw [← hu]; sl_simp; exact h2)
    (by rw [← hu]; sl_simp; exact h18) (by rw [← hu]; sl_simp; exact h13) $$ HC HΦ HV Hs HF HW Hfs HE
  iintro %x' %hcx %hsp' Hs HW HV Hfs HE
  have ea : addC cs val = cs ++ [val] := by simp [addC, hnin]
  iapply K $$ %x' %hcx %hsp' Hs HW HV Hfs [H64 H72 H76 Bg] [HE]
  · rw [ea]; unfold csAt0
    iexists p, cap
    isplitr; · ipureintro; simp; omega
    iframe H64
    isplitl [H72]
    · iapply ptsN_cong rfl ?_ $$ H72
      rw [h13, cs_ext32]; apply BitVec.eq_of_toNat_eq; simp; try omega
    iframe H76
    isplitl [Bg]
    · rw [show wordsBytes (cs ++ [val]) = wordsBytes cs ++ bytesOf 8 (v 9) by simp [wordsBytes, h9]]
      iexact Bg
    imodintro
    iapply BigSepL.bigSepL_snoc.2
    isplit
    · iexact Hvs
    · iexact Hv
  · rw [ea, List.idxOf_eq_length hnin, show (cs ++ [val]).length = cs.length + 1 by simp]
    iexact HE

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `add_const`'s growth (`4000104c`): the full table is reallocated with capacity `nc`. -/
theorem ec_grow {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s p : Addr} {e : Em} {w0 : BitVec (8 * 8)} {cs : List (BitVec 64)} {val : BitVec 64}
    {nc : Nat}
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hcl : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → v k = x k)
    (hv0 : v 0 = 0) (h2 : v 2 = x 2 - 48) (h18 : v 18 = x 10) (h19 : v 19 = s) (h9 : v 9 = val)
    (h10 : v 10 = p) (h14 : v 14 = BitVec.ofNat 64 nc) (h11 : v 11 = BitVec.ofNat 64 (8 * nc))
    (hnin : val ∉ cs) (hlt : cs.length < nc) (hcap : nc < 2 ^ 17) (hn : cs.length < 65535) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1568) 190 -∗ popFr x w0 (x 19) -∗
      rtWorld -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      ptsN (s + 64#64) (.own 1) rwPerm 8 p -∗ ptsN (s + 72#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
      ptsN (s + 76#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
      gbuf p (8 * cs.length) (wordsBytes cs) -∗
      □ ([∗list] c ∈ cs, valOk c) -∗ □ valOk val -∗
      ecK0 x f fa s e cs val Φ -∗
      WP (AExpr.run ⟨&emit_const+0xe4#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs HF HW Hfs HE H64 H72 H76 Bg #Hvs #Hv K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  all_goals try (rw [h19])
  sl_step Hc
  sl_regs u hu
  ihave ⟨Hs, H20⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 208) 170 20 (by bv_omega)).1 $$ Hs
  have hu2 : u 2 = x 2 - 48 := by rw [← hu]; sl_simp; exact h2
  iapply xrealloc_gbuf (x := u) (n := 8 * nc) (bs := wordsBytes cs)
    (by rw [← hu]; sl_simp; try exact hv0)
    (by rw [← hu]; sl_simp; rw [hcl 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
    (by rw [hu2]; bv_omega) (by rw [← hu]; sl_simp; exact h10) (by rw [← hu]; sl_simp; exact h11)
    (by rw [wordsBytes_length]; omega) (by omega) (by omega) $$ HR HΦ [H20] HW Bg
  · rw [hu2, show x 2 - 48 - 160 = x 2 - 208 by bv_omega]; iexact H20
  iintro %y %hcy H20 HW Bg
  have e1 : ∀ k, k ∉ callerSaved → y k = u k := hcy
  have pu : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → u k = x k := by
    rw [← hu]; pr_tac19
  have py := pr_clob19 pu hcy
  have g19 : y 19 = s := by rw [e1 19 (by decide), ← hu]; sl_simp; exact h19
  rw [show u 1 &&& 18446744073709551614#64 = &emit_const+0xec#64 by rw [← hu]; sl_simp]
  sl_step Hc
  all_goals try (rw [g19])
  sl_step Hc
  all_goals try (rw [g19])
  sl_step Hc
  sl_regs z hz
  have pz : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → z k = x k := by
    rw [← hz]; pr_tac19
  iapply ec_store (x := x) (v := z) (p := y 10) (cap := nc) (cs := cs) (val := val) hgp hsp hsl hc hal pz
    (by rw [← hz]; sl_simp; rw [e1 0 (by decide), ← hu]; sl_simp; try exact hv0)
    (by rw [← hz]; sl_simp; rw [e1 2 (by decide), hu2])
    (by rw [← hz]; sl_simp; rw [e1 18 (by decide), ← hu]; sl_simp; exact h18)
    (by rw [← hz]; sl_simp; exact g19)
    (by rw [← hz]; sl_simp; rw [e1 9 (by decide), ← hu]; sl_simp; exact h9)
    (by rw [← hz]; sl_simp) (by rw [← hz]; sl_simp; rw [cs_sext_ofNat (by omega)])
    hnin hlt hcap hn $$ HC HΦ HV [Hs H20] HF HW Hfs HE H64 H72 [H76] Bg Hvs Hv K
  · iapply (slots_split (a := x 2 - 1568) (b := x 2 - 208) 170 20 (by bv_omega)).2
    iframe Hs; rw [hu2, show x 2 - 48 - 160 = x 2 - 208 by bv_omega]; iexact H20
  · iapply ptsN_cong rfl ?_ $$ H76
    rw [h14]; apply BitVec.eq_of_toNat_eq; simp; try omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `add_const` when `val` is not among the `n > 0` constants (`40001000`). -/
theorem ec_nf {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s p : Addr} {e : Em} {w0 : BitVec (8 * 8)} {cs : List (BitVec 64)} {val : BitVec 64}
    {cap : Nat}
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hcl : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → v k = x k)
    (hv0 : v 0 = 0) (h2 : v 2 = x 2 - 48) (h18 : v 18 = x 10) (h19 : v 19 = s) (h9 : v 9 = val)
    (h10 : v 10 = p) (h8 : v 8 = BitVec.ofNat 64 cs.length) (h13 : v 13 = BitVec.ofNat 64 cs.length)
    (hnin : val ∉ cs) (hle : cs.length ≤ cap) (hcap : cap < 2 ^ 17) (hn : cs.length ≤ 65535)
    (hpos : 0 < cs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1568) 190 -∗ popFr x w0 (x 19) -∗
      rtWorld -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      ptsN (s + 64#64) (.own 1) rwPerm 8 p -∗ ptsN (s + 72#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
      ptsN (s + 76#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf p (8 * cap) (wordsBytes cs) -∗
      □ ([∗list] c ∈ cs, valOk c) -∗ □ valOk val -∗
      ecK0 x f fa s e cs val Φ -∗
      WP (AExpr.run ⟨&emit_const+0x98#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs HF HW Hfs HE H64 H72 H76 Bg #Hvs #Hv K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  by_cases hff : cs.length = 65535
  · rw [if_pos (by rw [h8, hff]; try rfl)]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    ihave ⟨H10, Hs⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 1488) 10 180 (by bv_omega)).1 $$ Hs
    iapply syntax_error_lit (x := y) (pm := pm) (fa := fa) (fn := fn) 240 (cMsg "too many constants")
      (by rw [← hy]; sl_simp; try exact hv0)
      (by rw [← hy]; sl_simp; rw [hcl 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
      (by rw [← hy]; sl_simp; rw [h2]; bv_omega) (by rw [← hy]; sl_simp; rw [h2]; bv_omega)
      (by rw [← hy]; sl_simp)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) $$ HC HV [Hs] HW HΦ
    rw [← hy]; sl_simp; rw [h2, show x 2 - 48 - 1440 = x 2 - 1488 by bv_omega]; iexact Hs
  rw [if_neg (by rw [h8]; intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
  sl_step Hc
  all_goals try (rw [h19])
  sl_step Hc
  by_cases hcn : cs.length = cap
  · rw [if_pos (by rw [h13, hcn, cs_sext_ofNat (by omega)])]
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    iapply ec_grow (x := x) (nc := 2 * cap) hgp hsp hsl hc hal (by rw [← hy]; pr_tac19)
      (by rw [← hy]; simp [updX]; exact hv0)
      (by rw [← hy]; simp [updX]; exact h2) (by rw [← hy]; simp [updX]; exact h18)
      (by rw [← hy]; simp [updX]; exact h19) (by rw [← hy]; simp [updX]; exact h9)
      (by rw [← hy]; simp [updX]; exact h10) (by rw [← hy]; sl_simp; rw [cs_slliw (by omega)])
      (by rw [← hy]; sl_simp; rw [cs_slliw (by omega), shl3]) hnin (by omega) (by omega) (by omega)
      $$ HC HΦ HV Hs HF HW Hfs HE H64 H72 [H76] [Bg] Hvs Hv K
    · rw [hcn]; iexact H76
    · rw [hcn]; iexact Bg
  rw [if_neg (by rw [h13, cs_sext_ofNat (by omega)]; intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
  iapply ec_store (x := x) (cap := cap) hgp hsp hsl hc hal (by pr_tac19) (by simp [updX]; exact hv0)
    (by simp [updX]; exact h2) (by simp [updX]; exact h18) (by simp [updX]; exact h19) (by simp [updX]; exact h9)
    (by simp [updX]; exact h10) (by simp [updX]; exact h13) hnin (by omega) hcap (by omega)
    $$ HC HΦ HV Hs HF HW Hfs HE H64 H72 H76 Bg Hvs Hv K

omit G HG in
theorem idxOf_at {l : List (BitVec 64)} {a : BitVec 64} {i : Nat} (hi : i < l.length) (h : a ∉ l.take i)
    (he : l[i] = a) : l.idxOf a = i := by
  have e := List.take_append_drop i l
  rw [List.drop_eq_getElem_cons hi, he] at e
  rw [← e, List.idxOf_append, if_neg h]
  simp [List.idxOf_cons_self]; omega

omit G HG in
theorem notin_take_succ {l : List (BitVec 64)} {a : BitVec 64} {i : Nat} (hi : i < l.length)
    (h : a ∉ l.take i) (he : l[i] ≠ a) : a ∉ l.take (i + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; intro hm
  rcases List.mem_append.1 hm with hm | hm
  · exact h hm
  · simp at hm; exact he hm.symm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `add_const`'s search (`40000fb0`) from index `i`, `val` not among the first `i` constants. -/
theorem ec_loop {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s p : Addr} {e : Em} {w0 : BitVec (8 * 8)} {cs : List (BitVec 64)} {val : BitVec 64}
    {cap : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hle : cs.length ≤ cap) (hcap : cap < 2 ^ 17) (hn : cs.length ≤ 65535) :
    ∀ k i (v : Nat → BitVec 64), cs.length - i = k →
    (∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → v k = x k) →
    v 0 = 0 → v 2 = x 2 - 48 → v 18 = x 10 → v 19 = s → v 9 = val →
    v 10 = p → v 8 = BitVec.ofNat 64 i → v 13 = BitVec.ofNat 64 cs.length →
    v 15 = p + BitVec.ofNat 64 (8 * i) → val ∉ cs.take i → i < cs.length →
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1568) 190 -∗ popFr x w0 (x 19) -∗
      rtWorld -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      ptsN (s + 64#64) (.own 1) rwPerm 8 p -∗ ptsN (s + 72#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cs.length) -∗
      ptsN (s + 76#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf p (8 * cap) (wordsBytes cs) -∗
      □ ([∗list] c ∈ cs, valOk c) -∗ □ valOk val -∗
      ecK0 x f fa s e cs val Φ -∗
      WP (AExpr.run ⟨&emit_const+0x48#64, v, f⟩) {{ Φ }} := by
  intro k
  induction k with
  | zero => intro i v hk; intros; omega
  | succ k ih =>
  intro i v hk hcl hv0 h2 h18 h19 h9 h10 h8 h13 h15 hin hi
  iintro #HC #HΦ HV Hs HF HW Hfs HE H64 H72 H76 Bg #Hvs #Hv K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%⟨ha, hp16⟩, Hw, KB⟩ := gbuf_getW i hi (by omega) $$ Bg
  sl_step Hc
  all_goals try (rw [h15]; bv_omega)
  all_goals try (rw [h15, ha]; omega)
  ihave Bg := KB $$ Hw
  sl_step Hc
  by_cases heq : val = cs[i]
  · rw [if_neg (by rw [h9]; exact Decidable.not_not.mpr heq)]
    ihave HE := (emAt_nc cs.length).1 $$ HE
    iapply ec_tail (x := x) (e := { e with nconsts := cs.length }) (idx := i) hgp hsp hsl hc hal (by pr_tac19)
      (by simp [updX]; exact hv0) (by simp [updX]; exact h2) (by simp [updX]; exact h18)
      (by simp [updX]; exact h8) $$ HC HΦ HV Hs HF HW Hfs HE
    iintro %x' %hcx %hsp' Hs HW HV Hfs HE
    have hm : val ∈ cs := by rw [heq]; exact List.getElem_mem hi
    have ea : addC cs val = cs := by simp [addC, hm]
    iapply K $$ %x' %hcx %hsp' Hs HW HV Hfs [H64 H72 H76 Bg] [HE]
    · rw [ea]; unfold csAt0
      iexists p, cap
      isplitr; · ipureintro; omega
      iframe
      imodintro; iexact Hvs
    · rw [ea, idxOf_at hi hin heq.symm]
      iexact HE
  rw [if_pos (by rw [h9]; exact heq)]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have hin' := notin_take_succ hi hin (fun h => heq h.symm)
  have e1 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 i + 1#64)) = BitVec.ofNat 64 (i + 1) := by
    rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) by
      apply BitVec.eq_of_toNat_eq; simp; try omega]
    exact cs_lw_ofNat (by omega)
  rw [h8, e1]
  by_cases hlast : i + 1 = cs.length
  · rw [if_pos (by rw [h13, hlast])]
    rw [hlast, List.take_length] at hin'
    iapply ec_nf (x := x) hgp hsp hsl hc hal (by pr_tac19) (by simp [updX]; exact hv0)
      (by simp [updX]; exact h2) (by simp [updX]; exact h18) (by simp [updX]; exact h19)
      (by simp [updX]; exact h9) (by simp [updX]; exact h10) (by simp [updX]; rw [hlast])
      (by simp [updX]; exact h13) hin' hle hcap hn (by omega)
      $$ HC HΦ HV Hs HF HW Hfs HE H64 H72 H76 Bg Hvs Hv K
  rw [if_neg (by rw [h13]; intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
  iapply ih (i + 1) _ (by omega) (by pr_tac19) (by simp [updX]; exact hv0)
      (by simp [updX]; exact h2) (by simp [updX]; exact h18) (by simp [updX]; exact h19)
      (by simp [updX]; exact h9) (by simp [updX]; exact h10) (by simp [updX])
      (by simp [updX]; exact h13) (by simp [updX]; rw [h15]; bv_omega) hin' (by omega)
      $$ HC HΦ HV Hs HF HW Hfs HE H64 H72 H76 Bg Hvs Hv K

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_const(c, val)` (`40000f68`): `CONST i` where `i` is the index of `val` in the constant
table, which is added if it is not there yet. -/
theorem emit_const_spec0 {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {cs : List (BitVec 64)} {val : BitVec 64}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0) (h11 : x 11 = val) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ valOk val -∗ cpVarsF fa -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ csAt0 s cs -∗ ecK0 x f fa s e cs val Φ -∗
      WP (AExpr.run ⟨&emit_const#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hv HV Hs HW Hfs HE Hcs K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  unfold csAt0
  icases Hcs with ⟨%p, %cap, %⟨hle, hcap, hn⟩, H64, H72, H76, Bg, #Hvs⟩
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 48) 190 6 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w1, S1⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w2, S2⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w3, S3⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w4, S4⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w5, S5⟩, -⟩ := slots_succ.1 $$ H6
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have hs0 : BitVec.slt (0 : BitVec 64) (BitVec.ofNat 64 cs.length) = decide (0 < cs.length) :=
    cs_slt (a := 0) (by omega) (by omega)
  rw [cs_sext_ofNat (by omega), hs0]
  have hcl : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → x k = x k :=
    fun _ _ _ _ _ _ _ _ => rfl
  by_cases hz : cs.length = 0
  · rw [if_pos (by simp [hz])]
    have hnil : cs = [] := List.eq_nil_of_length_eq_zero hz
    have hnin : val ∉ cs := by rw [hnil]; simp
    sl_step Hc
    sl_step Hc
    by_cases hc0 : cap = 0
    · rw [if_neg (by simp [hz, hc0])]
      sl_step Hc
      sl_step Hc
      sl_step Hc
      rw [if_pos (by simp [hc0])]
      iapply ec_grow (x := x) (nc := 16) (w0 := w0) hgp hsp hsl hc hal (by pr_tac19) (by simp [updX]; exact hx0)
        (by simp [updX]; bv_omega) (by simp [updX]) (by simp [updX]) (by simp [updX]; exact h11)
        (by simp [updX]) (by simp [updX]) (by simp [updX]) hnin (by omega) (by omega) (by omega)
        $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HE H64 H72 [H76] [Bg] Hvs Hv K
      · unfold popFr; iframe
      · rw [hz, ← hc0]; iexact H76
      · rw [hz, ← hc0]; iexact Bg
    rw [if_pos (by rw [cs_sext_ofNat (by omega), hz]; intro h; apply hc0; have := congrArg BitVec.toNat h; simp at this; omega)]
    iapply ec_store (x := x) (cap := cap) (w0 := w0) hgp hsp hsl hc hal (by pr_tac19) (by simp [updX]; exact hx0)
      (by simp [updX]; bv_omega) (by simp [updX]) (by simp [updX]) (by simp [updX]; exact h11)
      (by simp [updX]) (by simp [updX]) hnin (by omega) hcap (by omega)
      $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HE H64 H72 H76 Bg Hvs Hv K
    unfold popFr; iframe
  rw [if_neg (by rw [show decide (0 < cs.length) = true from decide_eq_true (by omega)]; decide)]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply ec_loop (x := x) (cap := cap) (w0 := w0) hx0 hgp hsp hsl hc hal hle hcap hn _ 0 _ rfl (by pr_tac19)
    (by simp [updX]; exact hx0) (by simp [updX]; bv_omega) (by simp [updX]) (by simp [updX]) (by simp [updX]; exact h11)
    (by simp [updX]) (by simp [updX]) (by simp [updX]) (by simp [updX]) (by simp) (by omega)
    $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HE H64 H72 H76 Bg Hvs Hv K
  unfold popFr; iframe

omit G HG in
/-- The index `emit_const` emits is in range of the new table. -/
theorem addC_idx (cs : List (BitVec 64)) (v : BitVec 64) :
    cs.idxOf v < (addC cs v).length ∧ cs.length ≤ (addC cs v).length ∧ (addC cs v).length ≤ cs.length + 1 := by
  unfold addC
  by_cases h : v ∈ cs
  · simp only [h, if_true]; exact ⟨List.idxOf_lt_length_iff.2 h, by omega, by omega⟩
  · simp only [h, if_false, List.length_append, List.length_singleton, List.idxOf_eq_length h]; omega


/-- The continuation of `emit_const`. -/
abbrev ecK (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (cs : List (BitVec 64)) (val : BitVec 64)
    (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ⌜e.sp + 1 ≤ 30000⌝ -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗
    cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ csAt s (addC cs val) e.nics -∗
    emAt s ({ e with nconsts := (addC cs val).length }.emitIns Op.CONST 0 1 (Em.u16b (cs.idxOf val))) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

/-- `emit_const(c, val)` (`40000f68`), framing the inline caches. -/
theorem emit_const_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {cs : List (BitVec 64)} {val : BitVec 64}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0) (h11 : x 11 = val) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ valOk val -∗ cpVarsF fa -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ csAt s cs e.nics -∗ ecK x f fa s e cs val Φ -∗
      WP (AExpr.run ⟨&emit_const#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hv HV Hs HW Hfs HE Hcs K
  unfold csAt; icases Hcs with ⟨Hcs, Hic⟩
  iapply emit_const_spec0 hx0 hgp hsp hsl hc hal h11 $$ HC HΦ Hv HV Hs HW Hfs HE Hcs
  iintro %x' %h1 %h2 Hs HW HV Hfs Hcs HE
  iapply K $$ %x' %h1 %h2 Hs HW HV Hfs [Hcs Hic] HE
  unfold csAt; iframe

end JuicySteak.Sep
