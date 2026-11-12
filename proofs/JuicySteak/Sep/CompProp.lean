/-
`emit_prop` (`40000e54`): a property access with a fresh inline cache.
-/
import JuicySteak.Sep.CompConst

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

/-- The registers `emit_prop` keeps (all callee-saved ones but `ra`, `sp`, `s0`–`s4`). -/
def EpP (x v : Nat → BitVec 64) : Prop :=
  ∀ k, k ∉ callerSaved → k ∉ [1, 2, 8, 9, 18, 19, 20] → v k = x k

omit G HG in
theorem epP_upd {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64} (h : EpP x v)
    (hj : j ∈ [1, 2, 8, 9, 18, 19, 20] ∨ j ∈ callerSaved) : EpP x (updX v j w) := by
  intro k hk hl
  have : k ≠ j := by
    rintro rfl; rcases hj with hj | hj
    · exact hl hj
    · exact hk hj
  simp only [updX, this, _root_.false_and, if_false]
  exact h k hk hl

omit G HG in
theorem epP_clob {x v v' : Nat → BitVec 64} (h : EpP x v) (hc : Clobbers v v' callerSaved) : EpP x v' :=
  fun k hk hl => (hc k hk).trans (h k hk hl)

macro "ep_tac" : tactic => `(tactic| ((repeat (refine epP_upd ?_ (by decide))); first | assumption | exact fun _ _ _ => rfl))

/-- `EpP` while `s5` is in use. -/
def EpQ (x v : Nat → BitVec 64) : Prop :=
  ∀ k, k ∉ callerSaved → k ∉ [1, 2, 8, 9, 18, 19, 20, 21] → v k = x k

omit G HG in
theorem epQ_upd {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64} (h : EpQ x v)
    (hj : j ∈ [1, 2, 8, 9, 18, 19, 20, 21] ∨ j ∈ callerSaved) : EpQ x (updX v j w) := by
  intro k hk hl
  have : k ≠ j := by
    rintro rfl; rcases hj with hj | hj
    · exact hl hj
    · exact hk hj
  simp only [updX, this, _root_.false_and, if_false]
  exact h k hk hl

omit G HG in
theorem epQ_clob {x v v' : Nat → BitVec 64} (h : EpQ x v) (hc : Clobbers v v' callerSaved) : EpQ x v' :=
  fun k hk hl => (hc k hk).trans (h k hk hl)

omit G HG in
theorem epQ_of {x v : Nat → BitVec 64} (h : EpP x v) : EpQ x v :=
  fun k hk hl => h k hk (by simp at hl ⊢; omega)

macro "eq_tac" : tactic => `(tactic| ((repeat (refine epQ_upd ?_ (by decide))); first | assumption | exact epQ_of ‹_›))

/-- The frame of `emit_prop` (`s5`, `s4`, `s3`, `s2`, `s1`, `s0`, `ra` saved at `8`–`56`). -/
abbrev epFr (x : Nat → BitVec 64) (w0 w1 : BitVec (8 * 8)) : IP :=
  iprop(ptsN (x 2 - 64) (.own 1) rwPerm 8 w0 ∗ ptsN (x 2 - 64 + 8) (.own 1) rwPerm 8 w1 ∗
      ptsN (x 2 - 64 + 8 + 8) (.own 1) rwPerm 8 (x 20) ∗ ptsN (x 2 - 64 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 19) ∗
      ptsN (x 2 - 64 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 18) ∗
      ptsN (x 2 - 64 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) ∗
      ptsN (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
      ptsN (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1))

omit G HG in
theorem ep_off (n : Nat) (_h : n < 2 ^ 32) :
    (BitVec.ofNat 64 n <<< 1#6 + BitVec.ofNat 64 n) <<< 3#6 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega

omit HG in
/-- An inline cache entry is a word, a word and two halves. -/
theorem ic_open {a : Addr} (w : BitVec (8 * 24)) :
    ptsN a (.own 1) rwPerm 24 w ⊢ ∃ (w0 w1 : BitVec (8 * 8)) (w2 w3 : BitVec (8 * 4)),
      ptsN a (.own 1) rwPerm 8 w0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 w1 ∗
      ptsN (a + 16) (.own 1) rwPerm 4 w2 ∗ ptsN (a + 20) (.own 1) rwPerm 4 w3 := by
  rw [ptsN_eq_bytes]
  generalize hb : bytesOf 24 w = bs
  have hl : bs.length = 24 := by rw [← hb]; simp
  obtain ⟨b0, hb0⟩ := bytesOf_surj (n := 8) (bs := bs.take 8) (by simp; omega)
  obtain ⟨b1, hb1⟩ := bytesOf_surj (n := 8) (bs := (bs.drop 8).take 8) (by simp; omega)
  obtain ⟨b2, hb2⟩ := bytesOf_surj (n := 4) (bs := (bs.drop 16).take 4) (by simp; omega)
  obtain ⟨b3, hb3⟩ := bytesOf_surj (n := 4) (bs := bs.drop 20) (by simp; omega)
  have e : bs = bytesOf 8 b0 ++ bytesOf 8 b1 ++ bytesOf 4 b2 ++ bytesOf 4 b3 := by
    have e3 : (bs.drop 16).take 4 ++ bs.drop 20 = bs.drop 16 := by
      rw [show bs.drop 20 = (bs.drop 16).drop 4 by simp [List.drop_drop]]; exact List.take_append_drop _ _
    have e2 : (bs.drop 8).take 8 ++ bs.drop 16 = bs.drop 8 := by
      rw [show bs.drop 16 = (bs.drop 8).drop 8 by simp [List.drop_drop]]; exact List.take_append_drop _ _
    rw [hb0, hb1, hb2, hb3]
    simp only [List.append_assoc, e3, e2, List.take_append_drop]
  rw [e]
  iintro H
  iexists b0, b1, b2, b3
  ihave ⟨H, H3⟩ := (bytesQ_append _ _ a).1 $$ H
  ihave ⟨H, H2⟩ := (bytesQ_append _ _ a).1 $$ H
  ihave ⟨H0, H1⟩ := (bytesQ_append _ _ a).1 $$ H
  simp only [List.length_append, bytesOf_length]
  rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes]
  iframe H0
  isplitl [H1]; · iexact H1
  isplitl [H2]
  · iapply bytesQ_mv ?_ $$ H2; bv_omega
  · iapply bytesQ_mv ?_ $$ H3; bv_omega

omit G HG in
theorem icBytes_eq (n : Nat) : icBytes n = bytesOf 8 0 ++ bytesOf 8 0 ++ bytesOf 4 (BitVec.ofNat 32 n) ++
    bytesOf 4 0 := by
  rw [show bytesOf 8 (0 : BitVec (8 * 8)) = List.replicate 8 0 by decide,
    show bytesOf 4 (0 : BitVec (8 * 4)) = List.replicate 4 0 by decide]
  simp only [icBytes, List.append_assoc, List.replicate_append_replicate]

omit HG in
theorem icTab_close {a : Addr} (n : Nat) :
    ptsN a (.own 1) rwPerm 8 0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 0 ∗
      ptsN (a + 16) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) ∗ ptsN (a + 20) (.own 1) rwPerm 4 0 ⊢
    bytesQ a (.own 1) rwPerm (icBytes n) := by
  rw [icBytes_eq, ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes]
  iintro ⟨H0, H1, H2, H3⟩
  iapply (bytesQ_append _ _ a).2
  isplitl [H0 H1 H2]
  · iapply (bytesQ_append _ _ a).2
    isplitl [H0 H1]
    · iapply (bytesQ_append _ _ a).2
      iframe H0; simp only [bytesOf_length]
      iapply bytesQ_mv ?_ $$ H1; bv_omega
    · simp only [List.length_append, bytesOf_length]
      iapply bytesQ_mv ?_ $$ H2; bv_omega
  · simp only [List.length_append, bytesOf_length]
    iapply bytesQ_mv ?_ $$ H3; bv_omega

omit G HG in
theorem icsBytes_length (ns : List Nat) : (icsBytes ns).length = 24 * ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [icsBytes, List.flatMap_cons, icBytes] at ih ⊢; omega

omit G HG in
theorem icsBytes_snoc (ns : List Nat) (n : Nat) : icsBytes (ns ++ [n]) = icsBytes ns ++ icBytes n := by
  simp [icsBytes]

/-- The continuation of `emit_prop(c, op, nm)` on the emitter `e`. -/
abbrev epropK (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (op : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ⌜e.sp - cPops op + cPushes op ≤ 30000⌝ -∗
    slots (x 2 - 1584) 198 -∗ rtWorld -∗ cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
    icTab s (e.nics + 1) -∗
    emAt s ({ e with nics := e.nics + 1 }.emitIns op (cPops op) (cPushes op) (Em.u16b e.nics)) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_prop`'s store (`40000ea4`): the table has room for the new inline cache. -/
theorem ep_store {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s p : Addr} {e : Em} {w0 w1 : BitVec (8 * 8)} {ns : List Nat} {nm op cap : Nat}
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1584 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0) (hcl : EpP x v)
    (hv0 : v 0 = 0) (h2 : v 2 = x 2 - 64) (h8 : v 8 = BitVec.ofNat 64 ns.length) (h9 : v 9 = x 10)
    (h18 : v 18 = s) (h19 : v 19 = BitVec.ofNat 64 op) (h20 : v 20 = BitVec.ofNat 64 nm) (h10 : v 10 = p)
    (hne : ns.length = e.nics) (hlt : ns.length < cap) (hcap : cap < 2 ^ 17) (hn : ns.length < 65535)
    (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1584) 190 -∗ epFr x w0 w1 -∗
      rtWorld -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      ptsN (s + 24696#64) (.own 1) rwPerm 8 p -∗ ptsN (s + 24704#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) -∗
      ptsN (s + 24708#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf p (24 * cap) (icsBytes ns) -∗
      □ ([∗list] n ∈ ns, propName n) -∗ □ propName nm -∗
      epropK x f fa s e op Φ -∗
      WP (AExpr.run ⟨&emit_prop+0x50#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs ⟨S0, S1, S2, S3, S4, S5, S6, S7⟩ HW Hfs HE H0 H8 H12 Bg #Hns #Hnm K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  have hl : (icsBytes ns).length = 24 * ns.length := icsBytes_length ns
  ihave ⟨%w, %⟨ha, hp16⟩, Hw, KB⟩ := gbuf_push 24 (by omega) (by omega) $$ Bg
  rw [hl] at ha
  ihave Hw := ptsN_mv (b := p + BitVec.ofNat 64 (24 * ns.length)) (by rw [hl]) $$ Hw
  ihave ⟨%c0, %c1, %c2, %c3, C0, C1, C2, C3⟩ := ic_open $$ Hw
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have hA : v 10 + (v 8 <<< 1#6 + v 8) <<< 3#6 = p + BitVec.ofNat 64 (24 * ns.length) := by
    rw [h10, h8, ep_off _ (by omega)]
  sl_step Hc with C2
  all_goals try (rw [hA]; try bv_omega)
  sl_step Hc with C0
  all_goals try (rw [hA]; try bv_omega)
  sl_step Hc with C1
  all_goals try (rw [hA]; try bv_omega)
  sl_step Hc with C3
  all_goals try (rw [hA]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H8
  all_goals try (rw [h18]; try bv_omega)
  ihave Hic := icTab_close (a := p + BitVec.ofNat 64 (24 * ns.length)) nm $$ [C0 C1 C2 C3]
  · isplitl [C0]
    · iapply ptsN_cong rfl ?_ $$ C0; sl_simp
    isplitl [C1]
    · iapply ptsN_cong rfl ?_ $$ C1; sl_simp
    isplitl [C2]
    · iapply ptsN_cong rfl ?_ $$ C2; sl_simp; rw [h20]; apply BitVec.eq_of_toNat_eq; simp
    · iapply ptsN_cong rfl ?_ $$ C3; sl_simp; rfl
  obtain ⟨wi, hwi⟩ := bytesOf_surj (n := 24) (bs := icBytes nm) (by simp [icBytes])
  ihave Bg := KB $$ %wi [Hic]
  · rw [ptsN_eq_bytes, hwi]; iapply bytesQ_mv ?_ $$ Hic; rw [hl]
  rw [hwi, ← icsBytes_snoc] at *
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have pu : EpP x u := by rw [← hu]; ep_tac
  have hu2 : u 2 = x 2 - 64 := by rw [← hu]; sl_simp; exact h2
  have hu10 : u 10 = x 10 := by rw [← hu]; sl_simp; exact h9
  iapply emit_op_spec (x := u) (op := op) (by rw [← hu]; sl_simp; try exact hv0)
    (by rw [pu 3 (by decide) (by decide)]; exact hgp)
    (by rw [hu2]; bv_omega) (by rw [hu2]; bv_omega) (by rw [hu10]; exact hc) hal
    (by rw [← hu]; sl_simp; exact h19) hop hpo $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [hu2, show x 2 - 64 - 1520 = x 2 - 1584 by bv_omega]; iexact Hs
  · rw [hu10]; iexact Hfs
  iintro %hp %x1 %hc1 Hs HW HV Hfs HE
  have p1 := epP_clob pu hc1
  have e1 : ∀ k, k ∉ callerSaved → x1 k = u k := hc1
  have g9 : x1 9 = x 10 := by rw [e1 9 (by decide), ← hu]; sl_simp; exact h9
  have g8 : x1 8 = BitVec.ofNat 64 ns.length := by rw [e1 8 (by decide), ← hu]; sl_simp; exact h8
  have g2 : x1 2 = x 2 - 64 := by rw [e1 2 (by decide), hu2]
  have g0 : x1 0 = 0 := by rw [e1 0 (by decide), ← hu]; sl_simp; try exact hv0
  rw [show u 1 &&& 18446744073709551614#64 = &emit_prop+0x8c#64 by rw [← hu]; sl_simp,
    show u 2 - 1520 = x 2 - 1584 by rw [hu2]; bv_omega, hu10]
  sl_step Hc
  all_goals try (rw [g9])
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have py : EpP x y := by rw [← hy]; ep_tac
  have hy2 : y 2 = x 2 - 64 := by rw [← hy]; sl_simp; exact g2
  have hy10 : y 10 = s := by rw [← hy]; sl_simp
  ihave ⟨H6, Hs⟩ := (slots_split (a := x 2 - 1584) (b := x 2 - 1536) 6 184 (by bv_omega)).1 $$ Hs
  iapply emit_byte_em (x := y) (by rw [← hy]; sl_simp; try exact g0)
    (by rw [py 3 (by decide) (by decide)]; exact hgp)
    (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) $$ HC HΦ HV [Hs] HW [HE]
  · rw [hy2, show x 2 - 64 - 1472 = x 2 - 1536 by bv_omega]; iexact Hs
  · rw [hy10]; iexact HE
  iintro %z %hcz Hs HW HV HE
  have pz := epP_clob py hcz
  have f8 : z 8 = BitVec.ofNat 64 ns.length := by rw [hcz 8 (by decide), ← hy]; sl_simp; exact g8
  have f9 : z 9 = x 10 := by rw [hcz 9 (by decide), ← hy]; sl_simp; exact g9
  have f2 : z 2 = x 2 - 64 := by rw [hcz 2 (by decide), hy2]
  rw [show y 1 &&& 18446744073709551614#64 = &emit_prop+0x98#64 by rw [← hy]; sl_simp,
    show y 2 - 1472 = x 2 - 1536 by rw [hy2]; bv_omega, hy10,
    show (y 11).setWidth 8 = BitVec.ofNat 8 ns.length by rw [← hy]; sl_simp; rw [g8]; exact cs_zb0 _]
  sl_step Hc
  sl_step Hc
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc
  all_goals try (rw [f9])
  sl_step Hc
  all_goals try (rw [f2]; bv_omega)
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
    by_cases a20 : k = 20
    · subst a20; sl_simp
    have : k ≠ 10 ∧ k ≠ 11 := by
      refine ⟨?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    simp only [updX, a1, a2, a8, a9, a18, a19, a20, this, _root_.false_and, if_false]
    exact pz k hk (by simp; omega)
  ihave Hs := (slots_split (a := x 2 - 1584) (b := x 2 - 1536) 6 184 (by bv_omega)).2 $$ [H6 Hs]
  · iframe
  ihave Hs := (slots_split (a := x 2 - 1584) (b := x 2 - 64) 190 8 (by bv_omega)).2 $$ [Hs S0 S1 S2 S3 S4 S5 S6 S7]
  · iframe Hs
    iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
    iapply slots_succ.2; isplitl [S1]; · iexists _; iexact S1
    iapply slots_succ.2; isplitl [S2]; · iexists _; iexact S2
    iapply slots_succ.2; isplitl [S3]; · iexists _; iexact S3
    iapply slots_succ.2; isplitl [S4]; · iexists _; iexact S4
    iapply slots_succ.2; isplitl [S5]; · iexists _; iexact S5
    iapply slots_succ.2; isplitl [S6]; · iexists _; iexact S6
    iapply slots_succ.2; isplitl [S7]; · iexists _; iexact S7
    iempintro
  ihave ⟨H14, Hs⟩ := (slots_split (a := x 2 - 1584) (b := x 2 - 1472) 14 184 (by bv_omega)).1 $$ Hs
  have hw2 : w 2 = x 2 := by rw [← hw]; sl_simp; rw [f2]; bv_omega
  have hw10 : w 10 = s := by rw [← hw]; sl_simp
  iapply emit_byte_em (x := w) (by rw [hcw 0 (by decide), ← hcl 0 (by decide) (by decide)]; exact hv0)
    (by rw [hcw 3 (by decide)]; exact hgp)
    (by rw [hw2]; exact hsp) (by rw [hw2]; omega) (by rw [hw10]; exact hal) $$ HC HΦ HV [Hs] HW [HE]
  · rw [hw2]; iexact Hs
  · rw [hw10]; iexact HE
  iintro %z2 %hcz2 Hs HW HV HE
  rw [show w 1 &&& 18446744073709551614#64 = x 1 &&& 18446744073709551614#64 by rw [hcw 1 (by decide)],
    hw2, hw10, show (w 11).setWidth 8 = BitVec.ofNat 8 (ns.length / 256) by rw [← hw]; sl_simp; rw [f8]; exact cs_zb1 _]
  iapply K $$ %z2 %(fun k hk => (hcz2 k hk).trans (hcw k hk)) %(by omega) [Hs H14] HW HV Hfs
    [H0 H8 H12 Bg] [HE]
  · iapply (slots_split (a := x 2 - 1584) (b := x 2 - 1472) 14 184 (by bv_omega)).2
    iframe
  · unfold icTab
    iexists p, cap, ns ++ [nm]
    isplitr; · ipureintro; simp; omega
    iframe H0
    isplitl [H8]
    · iapply ptsN_cong rfl ?_ $$ H8
      sl_simp; rw [h8]
      have e : ∀ u : BitVec 64, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 u)) =
        BitVec.extractLsb' 0 32 u := by intro u; bv_decide
      rw [e]; apply BitVec.eq_of_toNat_eq; simp; try omega
    iframe H12
    isplitl [Bg]
    · iapply (show gbuf p (24 * cap) (icsBytes (ns ++ [nm])) ⊢ gbuf p (24 * cap) (icsBytes (ns ++ [nm])) from .rfl)
      iexact Bg
    imodintro
    iapply BigSepL.bigSepL_snoc.2
    isplit
    · iexact Hns
    · iexact Hnm
  · rw [← hne]
    iapply (show emAt s (((e.emitOpEffect op (cPops op) (cPushes op)).emitByte (BitVec.ofNat 8 ns.length)).emitByte
      (BitVec.ofNat 8 (ns.length / 256))) ⊢ emAt s ({ e with nics := ns.length + 1 }.emitIns op (cPops op)
        (cPushes op) (Em.u16b ns.length)) from .rfl)
    iexact HE

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_prop`'s reallocation (`40000f28`) to the capacity `nc`. -/
theorem ep_realloc {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s p : Addr} {e : Em} {w0 : BitVec (8 * 8)} {ns : List Nat} {nm op nc : Nat}
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1584 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0) (hcl : EpP x v)
    (hv0 : v 0 = 0) (h2 : v 2 = x 2 - 64) (h8 : v 8 = BitVec.ofNat 64 nc) (h9 : v 9 = x 10)
    (h18 : v 18 = s) (h19 : v 19 = BitVec.ofNat 64 op) (h20 : v 20 = BitVec.ofNat 64 nm) (h10 : v 10 = p)
    (h11 : v 11 = BitVec.ofNat 64 (24 * nc))
    (hne : ns.length = e.nics) (hn : ns.length < 65535) (hop : op < 256) (hlt : ns.length < nc)
    (hnc : nc < 2 ^ 17) (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1584) 190 -∗ epFr x w0 (x 21) -∗
      rtWorld -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      ptsN (s + 24696#64) (.own 1) rwPerm 8 p -∗ ptsN (s + 24704#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) -∗
      ptsN (s + 24708#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) -∗
      gbuf p (24 * ns.length) (icsBytes ns) -∗
      □ ([∗list] n ∈ ns, propName n) -∗ □ propName nm -∗
      epropK x f fa s e op Φ -∗
      WP (AExpr.run ⟨&emit_prop+0xd4#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs ⟨S0, S1, S2, S3, S4, S5, S6, S7⟩ HW Hfs HE H0 H8 H12 Bg #Hns #Hnm K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc with H12
  all_goals try (rw [h18]; bv_omega)
  sl_step Hc
  sl_regs u hu
  have pu : EpQ x u := by rw [← hu]; eq_tac
  have hu2 : u 2 = x 2 - 64 := by rw [← hu]; sl_simp; exact h2
  ihave ⟨Hs, H20⟩ := (slots_split (a := x 2 - 1584) (b := x 2 - 224) 170 20 (by bv_omega)).1 $$ Hs
  iapply xrealloc_gbuf (x := u) (n := 24 * nc) (bs := icsBytes ns)
    (by rw [← hu]; sl_simp; try exact hv0)
    (by rw [pu 3 (by decide) (by decide)]; exact hgp)
    (by rw [hu2]; bv_omega) (by rw [← hu]; sl_simp; exact h10) (by rw [← hu]; sl_simp; exact h11)
    (by rw [icsBytes_length]; omega) (by omega) (by omega) $$ HR HΦ [H20] HW Bg
  · rw [hu2, show x 2 - 64 - 160 = x 2 - 224 by bv_omega]; iexact H20
  iintro %y %hcy H20 HW Bg
  have e1 : ∀ k, k ∉ callerSaved → y k = u k := hcy
  have py := epQ_clob pu hcy
  have g21 : y 21 = s + 24576#64 := by rw [e1 21 (by decide), ← hu]; sl_simp; rw [h18]
  have g2 : y 2 = x 2 - 64 := by rw [e1 2 (by decide), hu2]
  rw [show u 1 &&& 18446744073709551614#64 = &emit_prop+0xe4#64 by rw [← hu]; sl_simp]
  sl_step Hc with H0
  all_goals try (rw [g21]; bv_omega)
  sl_step Hc with H8
  all_goals try (rw [g21]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [g2]; bv_omega)
  sl_step Hc
  sl_regs z hz
  have pz : EpQ x z := by rw [← hz]; eq_tac
  have pz' : EpP x z := by
    intro k hk hl
    by_cases a21 : k = 21
    · subst a21; rw [← hz]; sl_simp
    · exact pz k hk (by simp at hl ⊢; omega)
  iapply ep_store (x := x) (v := z) (p := y 10) (cap := nc) (ns := ns) (nm := nm) (w1 := x 21) hgp hsp hsl hc
    hal pz' (by rw [← hz]; sl_simp; rw [e1 0 (by decide), ← hu]; sl_simp; try exact hv0)
    (by rw [← hz]; sl_simp; exact g2)
    (by rw [← hz]; sl_simp; rw [cs_sext_ofNat (by omega)])
    (by rw [← hz]; sl_simp; rw [e1 9 (by decide), ← hu]; sl_simp; exact h9)
    (by rw [← hz]; sl_simp; rw [e1 18 (by decide), ← hu]; sl_simp; exact h18)
    (by rw [← hz]; sl_simp; rw [e1 19 (by decide), ← hu]; sl_simp; exact h19)
    (by rw [← hz]; sl_simp; rw [e1 20 (by decide), ← hu]; sl_simp; exact h20)
    (by rw [← hz]; sl_simp) hne hlt hnc hn hop hpo
    $$ HC HΦ HV [Hs H20] [S0 S1 S2 S3 S4 S5 S6 S7] HW Hfs HE [H0] H8 [H12] Bg Hns Hnm K
  · iapply (slots_split (a := x 2 - 1584) (b := x 2 - 224) 170 20 (by bv_omega)).2
    iframe Hs; rw [hu2, show x 2 - 64 - 160 = x 2 - 224 by bv_omega]; iexact H20
  · unfold epFr; iframe
  · iexact H0
  · iapply ptsN_cong rfl ?_ $$ H12
    rw [h8]; apply BitVec.eq_of_toNat_eq; simp; try omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_prop`'s growth (`40000f18`): the full table is reallocated. -/
theorem ep_grow {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s p : Addr} {e : Em} {w0 w1 : BitVec (8 * 8)} {ns : List Nat} {nm op : Nat}
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1584 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0) (hcl : EpP x v)
    (hv0 : v 0 = 0) (h2 : v 2 = x 2 - 64) (h8 : v 8 = BitVec.ofNat 64 ns.length) (h9 : v 9 = x 10)
    (h18 : v 18 = s) (h19 : v 19 = BitVec.ofNat 64 op) (h20 : v 20 = BitVec.ofNat 64 nm) (h10 : v 10 = p)
    (hne : ns.length = e.nics) (hn : ns.length < 65535) (hop : op < 256)
    (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1584) 190 -∗ epFr x w0 w1 -∗
      rtWorld -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      ptsN (s + 24696#64) (.own 1) rwPerm 8 p -∗ ptsN (s + 24704#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) -∗
      ptsN (s + 24708#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) -∗
      gbuf p (24 * ns.length) (icsBytes ns) -∗
      □ ([∗list] n ∈ ns, propName n) -∗ □ propName nm -∗
      epropK x f fa s e op Φ -∗
      WP (AExpr.run ⟨&emit_prop+0xc4#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs ⟨S0, S1, S2, S3, S4, S5, S6, S7⟩ HW Hfs HE H0 H8 H12 Bg #Hns #Hnm K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with S1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  have h21 : v 21 = x 21 := hcl 21 (by decide) (by decide)
  by_cases hz : ns.length = 0
  · rw [if_neg (by rw [h8, hz]; decide)]
    sl_step Hc
    sl_step Hc
    sl_regs u hu
    iapply ep_realloc (x := x) (v := u) (nc := 8) (ns := ns) (nm := nm) (op := op) (p := p) hgp hsp hsl hc hal
      (by rw [← hu]; ep_tac) (by rw [← hu]; sl_simp; try exact hv0) (by rw [← hu]; sl_simp; exact h2)
      (by rw [← hu]; sl_simp) (by rw [← hu]; sl_simp; exact h9) (by rw [← hu]; sl_simp; exact h18)
      (by rw [← hu]; sl_simp; exact h19) (by rw [← hu]; sl_simp; exact h20) (by rw [← hu]; sl_simp; exact h10)
      (by rw [← hu]; sl_simp) hne hn hop (by omega) (by omega) hpo
      $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5 S6 S7] HW Hfs HE H0 H8 H12 Bg Hns Hnm K
    unfold epFr; iframe
    iapply ptsN_cong ?_ ?_ $$ S1
    · rfl
    · rw [h21]
  · rw [if_pos (by rw [h8]; intro h; apply hz; have := congrArg BitVec.toNat h; simp at this; omega)]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs u hu
    have hs0 : u 8 = BitVec.ofNat 64 (2 * ns.length) := by
      rw [← hu]; sl_simp; rw [h8]
      rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 ns.length) <<< 1#5 = BitVec.ofNat 32 (2 * ns.length) by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega, cs_sext_ofNat (by omega)]
    iapply ep_realloc (x := x) (v := u) (nc := 2 * ns.length) (ns := ns) (nm := nm) (op := op) (p := p) hgp hsp
      hsl hc hal
      (by rw [← hu]; ep_tac) (by rw [← hu]; sl_simp; try exact hv0) (by rw [← hu]; sl_simp; exact h2)
      hs0 (by rw [← hu]; sl_simp; exact h9) (by rw [← hu]; sl_simp; exact h18)
      (by rw [← hu]; sl_simp; exact h19) (by rw [← hu]; sl_simp; exact h20) (by rw [← hu]; sl_simp; exact h10)
      (by rw [← hu]; sl_simp; rw [← hu] at hs0; sl_simp at hs0; rw [hs0, ep_off _ (by omega)]; try (congr 1; omega))
      hne hn hop (by omega) (by omega) hpo
      $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5 S6 S7] HW Hfs HE H0 H8 H12 Bg Hns Hnm K
    unfold epFr; iframe
    iapply ptsN_cong ?_ ?_ $$ S1
    · rfl
    · rw [h21]

omit G HG in
theorem ics_img : (postText.drop 156).take ((cMsg "too many property accesses in one function").length + 1) =
    cMsg "too many property accesses in one function" ++ [0] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_prop(c, op, nm)` (`40000e54`): `op` with a fresh inline cache for the property `nm`; a syntax
error if the function already has `65535` of them. -/
theorem emit_prop_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {nm op : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1584 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 op) (h12 : x 12 = BitVec.ofNat 64 nm) (hop : op < 256)
    (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ propName nm -∗ cpVarsF fa -∗ slots (x 2 - 1584) 198 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ icTab s e.nics -∗ epropK x f fa s e op Φ -∗
      WP (AExpr.run ⟨&emit_prop#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hnm HV Hs HW Hfs HE Hic K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  unfold icTab
  icases Hic with ⟨%p, %cap, %ns, %⟨hne, hle, hn, hcap⟩, H0, H8, H12, Bg, #Hns⟩
  ihave ⟨Hs, H8s⟩ := (slots_split (a := x 2 - 1584) (b := x 2 - 64) 190 8 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H8s⟩ := slots_succ.1 $$ H8s
  ihave ⟨⟨%w1, S1⟩, H8s⟩ := slots_succ.1 $$ H8s
  ihave ⟨⟨%w2, S2⟩, H8s⟩ := slots_succ.1 $$ H8s
  ihave ⟨⟨%w3, S3⟩, H8s⟩ := slots_succ.1 $$ H8s
  ihave ⟨⟨%w4, S4⟩, H8s⟩ := slots_succ.1 $$ H8s
  ihave ⟨⟨%w5, S5⟩, H8s⟩ := slots_succ.1 $$ H8s
  ihave ⟨⟨%w6, S6⟩, H8s⟩ := slots_succ.1 $$ H8s
  ihave ⟨⟨%w7, S7⟩, -⟩ := slots_succ.1 $$ H8s
  sl_step Hc
  sl_step Hc with S4
  all_goals try bv_omega
  sl_step Hc with Hfs
  sl_step Hc
  sl_step Hc with S6
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with H8
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with S7
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with S5
  all_goals try bv_omega
  sl_step Hc with S3
  all_goals try bv_omega
  sl_step Hc with S2
  all_goals try bv_omega
  sl_step Hc
  rw [cs_sext_ofNat (by omega)]
  by_cases h65 : ns.length = 65535
  · rw [if_pos (by rw [h65])]
    sl_step Hc
    sl_step Hc
    sl_step Hc with S1
    all_goals try bv_omega
    sl_step Hc
    sl_regs y hy
    ihave ⟨H10, Hs⟩ := (slots_split (a := x 2 - 1584) (b := x 2 - 1504) 10 180 (by bv_omega)).1 $$ Hs
    iapply syntax_error_lit (x := y) (pm := pm) (fa := fa) (fn := fn) 156 _
      (by rw [← hy]; sl_simp; try exact hx0) (by rw [← hy]; sl_simp; exact hgp)
      (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp; bv_omega)
      (by rw [← hy]; sl_simp; try rfl) ics_img (by unfold postTextLen; omega) (by decide) (by decide) (by decide)
      $$ HC HV [Hs] HW HΦ
    rw [← hy]; sl_simp; rw [show x 2 + 18446744073709551552#64 - 1440 = x 2 - 1504 by bv_omega]; iexact Hs
  rw [if_neg (by intro h; apply h65; have := congrArg BitVec.toNat h; simp at this; omega)]
  sl_step Hc with H12
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with H0
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  rw [cs_sext_ofNat (by omega)]
  have pv : EpP x v := by rw [← hv]; ep_tac
  by_cases hq : ns.length = cap
  · rw [if_pos (by rw [hq])]
    iapply ep_grow (x := x) (v := v) (p := p) (ns := ns) (nm := nm) (op := op) (w0 := w0) (w1 := w1) hgp hsp hsl hc
      hal pv (by rw [← hv]; sl_simp; try exact hx0) (by rw [← hv]; sl_simp; bv_omega)
      (by rw [← hv]; sl_simp; try rw [cs_sext_ofNat (by omega)]) (by rw [← hv]; sl_simp)
      (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp; exact h11) (by rw [← hv]; sl_simp; exact h12)
      (by rw [← hv]; sl_simp) hne (by omega) hop hpo
      $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5 S6 S7] HW Hfs HE H0 H8 [H12] [Bg] Hns Hnm K
    · unfold epFr
      isplitl [S0]; · iapply ptsN_cong (by bv_omega) rfl $$ S0
      isplitl [S1]; · iapply ptsN_cong (by bv_omega) rfl $$ S1
      isplitl [S2]; · iapply ptsN_cong (by bv_omega) (by sl_simp) $$ S2
      isplitl [S3]; · iapply ptsN_cong (by bv_omega) (by sl_simp) $$ S3
      isplitl [S4]; · iapply ptsN_cong (by bv_omega) (by sl_simp) $$ S4
      isplitl [S5]; · iapply ptsN_cong (by bv_omega) (by sl_simp) $$ S5
      isplitl [S6]; · iapply ptsN_cong (by bv_omega) (by sl_simp) $$ S6
      iapply ptsN_cong (by bv_omega) (by sl_simp) $$ S7
    · rw [hq]; iexact H12
    · rw [hq]; iexact Bg
  rw [if_neg (by intro h; apply hq; have := congrArg BitVec.toNat h; simp at this; omega)]
  iapply ep_store (x := x) (v := v) (p := p) (ns := ns) (nm := nm) (op := op) (cap := cap) (w0 := w0) (w1 := w1)
    hgp hsp hsl hc
    hal pv (by rw [← hv]; sl_simp; try exact hx0) (by rw [← hv]; sl_simp; bv_omega)
    (by rw [← hv]; sl_simp; try rw [cs_sext_ofNat (by omega)]) (by rw [← hv]; sl_simp)
    (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp; exact h11) (by rw [← hv]; sl_simp; exact h12)
    (by rw [← hv]; sl_simp) hne (by omega) hcap (by omega) hop hpo
    $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5 S6 S7] HW Hfs HE H0 H8 H12 Bg Hns Hnm K
  · unfold epFr
    isplitl [S0]; · iapply ptsN_cong (by bv_omega) rfl $$ S0
    isplitl [S1]; · iapply ptsN_cong (by bv_omega) rfl $$ S1
    isplitl [S2]; · iapply ptsN_cong (by bv_omega) (by sl_simp) $$ S2
    isplitl [S3]; · iapply ptsN_cong (by bv_omega) (by sl_simp) $$ S3
    isplitl [S4]; · iapply ptsN_cong (by bv_omega) (by sl_simp) $$ S4
    isplitl [S5]; · iapply ptsN_cong (by bv_omega) (by sl_simp) $$ S5
    isplitl [S6]; · iapply ptsN_cong (by bv_omega) (by sl_simp) $$ S6
    iapply ptsN_cong (by bv_omega) (by sl_simp) $$ S7

end JuicySteak.Sep
