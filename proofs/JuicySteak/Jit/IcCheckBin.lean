import JuicySteak.Jit.JcOps

/-! # `gen_ic_check`: the inline-cache shape check

`ic_check_bin`: `gen_ic_check(j, miss)` emits `genIcCheck A0 A1` and stores the
three miss branches' indices in `miss[0..2]`. -/
namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The words `genIcCheck A0 A1` emits. -/
def icW : List W := [0x3055293#32, 0x3a0313#32, 0x629063#32, 0x1051293#32, 0x102d293#32, 0x2e303#32,
  0x400693#32, 0xd31063#32, 0x82b303#32, 0x5b683#32, 0xd31063#32]

theorem exec_genIcCheck (i : JIn) (s : JS) :
    exec (genIcCheck A0 A1) i s = ([s.buf.length + 2, s.buf.length + 7, s.buf.length + 10],
      { s with buf := s.buf ++ icW }) := by
  simp only [genIcCheck, exec_bind, exec_branchFwd, exec_put, SRLI, ADDI, SLLI, LWU, LD, exec_pure]
  simp
  rfl

theorem addiw_m1' {n : Nat} (h : n < 2 ^ 31) (h1 : 1 ≤ n) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 n) + 18446744073709551615#64))) = BitVec.ofNat 32 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sext_ofNat h, addiw_m1 h]; apply BitVec.eq_of_toNat_eq; simp

/-- The registers in `gen_ic_check`'s body: `sp` moved down 32, `s0 = j`, `s1 = miss`. -/
def IcI (x z : Nat → BitVec 64) (m : Addr) : Prop :=
  Clobbers x z (1 :: 2 :: 8 :: 9 :: callerSaved) ∧ z 2 = x 2 - 32 ∧ z 8 = x 10 ∧ z 9 = m

theorem IcI.upd {x z : Nat → BitVec 64} {m : Addr} (g : IcI x z m) {r : Nat} (v : BitVec 64)
    (hr : r ∈ 1 :: callerSaved) : IcI x (updX z r v) m := by
  obtain ⟨h, h2, h8, h9⟩ := g
  have hr' : r ≠ 2 ∧ r ≠ 8 ∧ r ≠ 9 := by simp [callerSaved] at hr; omega
  refine ⟨clob_upd h (by simp only [List.mem_cons] at hr ⊢; rcases hr with h | h; exact .inl h; exact .inr (.inr (.inr (.inr h)))), ?_, ?_, ?_⟩
  · simp [updX, hr'.1.symm, h2]
  · simp [updX, hr'.2.1.symm, h8]
  · simp [updX, hr'.2.2.symm, h9]

theorem IcI.clob {x y z : Nat → BitVec 64} {m : Addr} (g : IcI x y m) (hc : Clobbers y z callerSaved) :
    IcI x z m :=
  ⟨Clobbers.trans g.1 (hc.mono (fun j hj => by simp [hj])), by rw [hc 2 (by decide)]; exact g.2.1,
   by rw [hc 8 (by decide)]; exact g.2.2.1, by rw [hc 9 (by decide)]; exact g.2.2.2⟩

variable [G : JuicyGS]

/-- The `len` field of the code buffer. -/
theorem jBuf_len {j : Addr} {ws : List W} :
    jBuf j ws ⊢ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ws.length) ∗
      (ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ws.length) -∗ jBuf j ws) := by
  unfold jBuf
  iintro ⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩
  iframe Hlen
  iintro Hlen
  iexists b; iexists cap; iexists rest
  isplitr
  · exact BI.pure_intro hinv
  iframe Hbp Hlen Hcap Hold

/-- What `put` needs besides its arguments. -/
def putW (os : OS) (j sp : Addr) (ws : List W) : IP :=
  iprop(slots (sp - 192) 24 ∗ osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ jBuf j ws)

theorem putW_len {os : OS} {j sp : Addr} {ws : List W} :
    putW os j sp ws ⊢ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ws.length) ∗
      (ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ws.length) -∗ putW os j sp ws) := by
  unfold putW
  iintro ⟨Hs, Hos, HS, He, HA, HJ⟩
  ihave ⟨HL, HJ⟩ := jBuf_len $$ HJ
  iframe HL; iintro HL; ihave HJ := HJ $$ HL
  iframe Hs Hos HS He HA HJ

set_option maxHeartbeats 8000000 in
theorem w_put0 {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W}
    {j sp : Addr} {w : W} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (h2 : y 2 = sp) (hsp : sp.toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : (y 11).setWidth 32 = w) (h1 : y 1 = P)
    (hP : P &&& 18446744073709551614#64 = P) (hl : ws.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ putW os j sp ws -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ putW os j sp (ws ++ [w]) -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&put#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  unfold putW
  icases HW with ⟨Hs, Hos, HS, He, HA, HJ⟩
  subst h2
  iapply put_bin (x := y) (ws := ws) hy0 hy3 hsp hpm (by rw [h10]; exact hj) hl
    $$ Hc HR HΦ Hs Hos HS He HA [HJ]
  · rw [h10]; iexact HJ
  iintro %y' %hc Hs Hos HS He HA HJ
  rw [h1, hP]
  iapply K $$ %y' %hc
  rw [h11, h10]
  iframe Hs Hos HS He HA HJ

theorem w_icput {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W}
    {m : Addr} {w : W} {P : Addr} (g : IcI x y m)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (h10 : y 10 = x 10) (h11 : (y 11).setWidth 32 = w) (h1 : y 1 = P)
    (hP : P &&& 18446744073709551614#64 = P) (hl : ws.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ putW os (x 10) (x 2 - 32) ws -∗
      (∀ z, ⌜IcI x z m⌝ -∗ putW os (x 10) (x 2 - 32) (ws ++ [w]) -∗
        WP (AExpr.run ⟨P, z, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&put#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  iapply w_put0 (y := y) (w := w) (by rw [g.1 0 (by decide)]; exact hx0)
    (by rw [g.1 3 (by decide)]; exact hgp) g.2.1 (by bv_omega) hpm hj h10 h11 h1 hP hl $$ Hc HR HΦ HW
  iintro %z %hz HW
  iapply K $$ %z %(g.clob hz) HW

set_option hygiene false in
/-- Peel register updates off an `IcI` goal. -/
macro "ici" : tactic => `(tactic| (repeat (apply IcI.upd <;> try decide)))

set_option hygiene false in
/-- The `jal put` of one `put` of `gen_ic_check`. -/
macro "icjal " w:term : tactic => `(tactic| (
  sl_step Hc
  iapply w_icput (w := $w) (by ici; exact g) hx0 hgp hsp hpm hj (by sl_simp; exact g.2.2.1)
    (by sl_simp <;> rfl) rfl (by sl_simp <;> rfl) (by simp; omega) $$ Hc HR HΦ HW
  clear g; iintro %z %g HW; sl_simp))

set_option hygiene false in
/-- One `put` of `gen_ic_check`: run to the call, then `w_icput`. -/
macro "icput " w:term : tactic => `(tactic| (sl_steps Hc; icjal $w))

set_option maxHeartbeats 8000000 in
/-- `gen_ic_check(j, miss)` (`40005da4`): emit `genIcCheck A0 A1`, storing the three miss branches
in `miss[0..2]`; returns 3. -/
theorem ic_check_bin {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W} {m : Addr}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (h11 : x 11 = m) (hm : m.toNat % 4 = 0) (hl : ws.length + 12 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 224) 28 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ jBuf (x 10) ws -∗ word4 m -∗ word4 (m + 4#64) -∗ word4 (m + 8#64) -∗
      (∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = 3#64⌝ -∗ slots (x 2 - 224) 28 -∗ osIs os -∗
        stdStreams os -∗ errno -∗ allocInv -∗ jBuf (x 10) (ws ++ icW) -∗
        ptsN m (.own 1) rwPerm 4 (BitVec.ofNat 32 (ws.length + 2)) -∗
        ptsN (m + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (ws.length + 7)) -∗
        ptsN (m + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (ws.length + 10)) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_ic_check#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs Hos HS He HA HJ ⟨%u0, M0⟩ ⟨%u1, M1⟩ ⟨%u2, M2⟩ K
  ihave ⟨Hs, H4⟩ := (slots_split (a := x 2 - 224) (b := x 2 - 32) 24 4 (by bv_omega)).1 $$ Hs
  ihave HW : putW os (x 10) (x 2 - 32) ws $$ [Hs Hos HS He HA HJ]
  · unfold putW; iframe Hos HS He HA HJ; iapply slots_mv (by bv_omega) $$ Hs
  sl_steps Hc
  sl_regs y hy
  have g : IcI x y m := by
    subst hy; refine ⟨?_, by sl_simp; bv_omega, by sl_simp, by sl_simp; exact h11⟩
    repeat (first | exact fun _ _ => rfl | refine clob_upd ?_ (by decide))
  sl_step Hc
  iapply w_icput (w := 0x3055293#32) (by ici; exact g) hx0 hgp hsp hpm hj (by rw [← hy]; rfl)
    (by rw [← hy]; rfl) rfl (by sl_simp <;> rfl) (by omega) $$ Hc HR HΦ HW
  clear g hy; iintro %z %g HW; sl_simp
  icput 0x3a0313#32
  icput 0x629063#32
  have ⟨gc, g2, g8, g9⟩ := g
  ihave ⟨HL, HW⟩ := putW_len $$ HW
  sl_steps Hc
  clear gc g2 g8 g9
  ihave HW := HW $$ HL
  rw [addiw_m1' (by simp; omega) (by simp)]
  icjal 0x1051293#32
  icput 0x102d293#32
  icput 0x2e303#32
  icput 0x400693#32
  icput 0xd31063#32
  have ⟨gc, g2, g8, g9⟩ := g
  ihave ⟨HL, HW⟩ := putW_len $$ HW
  sl_steps Hc
  clear gc g2 g8 g9
  ihave HW := HW $$ HL
  rw [addiw_m1' (by simp; omega) (by simp)]
  icjal 0x82b303#32
  icput 0x5b683#32
  icput 0xd31063#32
  have ⟨gc, g2, g8, g9⟩ := g
  ihave ⟨HL, HW⟩ := putW_len $$ HW
  sl_steps Hc
  rw [addiw_m1' (by simp; omega) (by simp)]
  ihave HW := HW $$ HL
  sl_step Hc
  unfold putW
  icases HW with ⟨Hs, Hos, HS, He, HA, HJ⟩
  ihave Hs := slots_mv (b := x 2 - 224) (by bv_omega) $$ Hs
  sl_slots Hs : slots (x 2 - 224) 28
  sl_simp
  rw [show ∀ a b c : W, (ws ++ [a] ++ [b] ++ [c]).length - 1 = ws.length + 2 from by simp,
    show ∀ a b c d e f g h : W, (ws ++ [a] ++ [b] ++ [c] ++ [d] ++ [e] ++ [f] ++ [g] ++ [h]).length - 1
      = ws.length + 7 from by simp,
    show ∀ a b c d e f g h i j k : W,
      (ws ++ [a] ++ [b] ++ [c] ++ [d] ++ [e] ++ [f] ++ [g] ++ [h] ++ [i] ++ [j] ++ [k]).length - 1
      = ws.length + 10 from by simp,
    show ∀ a b c d e f g h i j k : W,
      ws ++ [a] ++ [b] ++ [c] ++ [d] ++ [e] ++ [f] ++ [g] ++ [h] ++ [i] ++ [j] ++ [k]
      = ws ++ [a, b, c, d, e, f, g, h, i, j, k] from by simp]
  unfold icW
  iapply K $$ %_ %⟨?_, ?_⟩ Hs Hos HS He HA HJ M0 M1 M2
  · intro i hi
    by_cases e2 : i = 2
    · subst e2; simp [updX, g2]; bv_omega
    by_cases e9 : i = 9
    · subst e9; simp [updX]
    by_cases e8 : i = 8
    · subst e8; simp [updX]
    by_cases e1 : i = 1
    · subst e1; simp [updX]
    have : i ≠ 10 ∧ i ≠ 15 := by constructor <;> (rintro rfl; exact hi (by decide))
    simp [updX, e1, e2, e8, e9, this.1, this.2]
    exact gc i (by simp [e1, e2, e8, e9, hi])
  · simp [updX, gc 0 (by decide), hx0]


end JuicySteak.Jit
