import JuicySteak.Jit.Put

namespace JuicySteak.Jit

theorem ofNat32_of_lt {rd : Nat} (_h : rd < 32) : BitVec.ofNat 32 rd = (BitVec.ofNat 64 rd).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp

theorem li_small_word (V : BitVec 64) (rd : Nat) (hrd : rd < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 V <<< 20#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 7#5) ||| 19#64))) =
      encI V.toInt ZERO 0 rd 0x13 := by
  unfold encI
  rw [show BitVec.ofInt 12 V.toInt = V.signExtend 12 from rfl, ofNat32_of_lt hrd,
    show ZERO = 0 from rfl]
  have : BitVec.ofNat 64 rd < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 rd = R at this ⊢
  bv_decide

theorem li_small_iff (V : BitVec 64) : V + 2048#64 < 4096#64 ↔ (-2048 ≤ V.toInt ∧ V.toInt < 2048) := by
  rw [BitVec.toInt_eq_toNat_cond]; constructor
  · intro h; have := BitVec.lt_def.1 h; split <;> bv_omega
  · intro h; apply BitVec.lt_def.2; split at h <;> bv_omega

theorem ofInt_sext (n : Nat) (q : Int) (h1 : -2 ^ 63 ≤ q) (h2 : q < 2 ^ 63) :
    BitVec.ofInt n q = (BitVec.ofInt 64 q).signExtend n := by
  show _ = BitVec.ofInt n (BitVec.ofInt 64 q).toInt
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

theorem lo_bv (V : BitVec 64) :
    BitVec.ofInt 64 (lo12 V.toInt) = (V &&& 4095#64 ^^^ 2048#64) + 18446744073709549568#64 := by
  unfold lo12
  rw [show BitVec.ofInt 64 (BitVec.ofInt 12 V.toInt).toInt = (V.signExtend 12).signExtend 64 from rfl]
  bv_decide

theorem li_32_iff (V : BitVec 64) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 V) = V ↔ (-2 ^ 31 ≤ V.toInt ∧ V.toInt < 2 ^ 31) := by
  have e : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 V) = V ↔ V + 0x80000000#64 < 0x100000000#64 := by
    bv_decide
  rw [e, BitVec.toInt_eq_toNat_cond]; constructor
  · intro h; have := BitVec.lt_def.1 h; split <;> bv_omega
  · intro h; apply BitVec.lt_def.2; split at h <;> bv_omega

theorem sshr12 (q : Int) (h1 : -2 ^ 51 ≤ q) (h2 : q < 2 ^ 51) :
    (BitVec.ofInt 64 (q * 4096)).sshiftRight 12 = BitVec.ofInt 64 q := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega),
    Int.shiftRight_eq_div_pow]
  omega

theorem and1_eq0 (q : Int) (h1 : -2 ^ 63 ≤ q) (h2 : q < 2 ^ 63) :
    (BitVec.ofInt 64 q &&& 1#64 = 0#64) ↔ q % 2 = 0 := by
  have e : ∀ x : BitVec 64, (x &&& 1#64 = 0#64) ↔ x.toNat % 2 = 0 := by
    intro x; constructor
    · intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_and, Nat.and_one_is_mod] at this; omega
    · intro h; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and, Nat.and_one_is_mod]; omega
  rw [e, BitVec.toNat_ofInt]; omega

theorem sshr1 (q : Int) (h1 : -2 ^ 62 ≤ q) (h2 : q < 2 ^ 62) :
    (BitVec.ofInt 64 (q * 2)).sshiftRight 1 = BitVec.ofInt 64 q := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega),
    Int.shiftRight_eq_div_pow]
  omega

theorem addiw1 (s : Nat) (h : s + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 s + 1#64)) = BitVec.ofNat 64 (s + 1) := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 s + 1#64) = BitVec.ofNat 32 (s + 1) by
    apply BitVec.eq_of_toNat_eq; simp]
  exact sext_ofNat h

theorem ofInt_trunc20 (q : Int) : BitVec.ofInt 20 q = (BitVec.ofInt 64 q).setWidth 20 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
  omega

theorem lui_word (Q : BitVec 64) (rd : Nat) (hrd : rd < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 Q <<< 12#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 7#5) ||| 55#64))) =
      (Q.setWidth 20).setWidth 32 <<< 12 ||| BitVec.ofNat 32 rd <<< 7 ||| 0x37#32 := by
  rw [ofNat32_of_lt hrd]
  have : BitVec.ofNat 64 rd < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 rd = R at this ⊢
  bv_decide

theorem ofInt_trunc12 (q : Int) : BitVec.ofInt 12 q = (BitVec.ofInt 64 q).setWidth 12 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
  omega

theorem addiw_word (lo : Int) (rd : Nat) (hrd : rd < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 15#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 7#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofInt 64 lo) <<< 20#5) ||| 27#64))) =
      encI lo rd 0 rd 0x1b := by
  unfold encI
  rw [ofInt_trunc12, ofNat32_of_lt hrd]
  have : BitVec.ofNat 64 rd < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 rd = R at this ⊢
  generalize BitVec.ofInt 64 lo = Lo
  bv_decide

theorem slli_word (sh rd : Nat) (hsh : sh < 64) (hrd : rd < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 15#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 7#5))) |||
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 sh) <<< 20#5) ||| 4115#64) =
      encI (sh : Int) rd 1 rd 0x13 := by
  unfold encI
  rw [show BitVec.ofInt 12 (sh : Int) = (BitVec.ofNat 64 sh).setWidth 12 by
    apply BitVec.eq_of_toNat_eq; simp <;> omega, ofNat32_of_lt hrd]
  have : BitVec.ofNat 64 rd < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have h2 : BitVec.ofNat 64 sh < 64#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 rd = R at this ⊢
  generalize BitVec.ofNat 64 sh = S at h2 ⊢
  bv_decide

theorem addi_word (lo : Int) (rd : Nat) (hrd : rd < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
        (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 15#5) |||
          BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 7#5))) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofInt 64 lo) <<< 20#5) ||| 19#64))) =
      encI lo rd 0 rd 0x13 := by
  unfold encI
  rw [ofInt_trunc12, ofNat32_of_lt hrd]
  have : BitVec.ofNat 64 rd < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 rd = R at this ⊢
  generalize BitVec.ofInt 64 lo = Lo
  bv_decide

theorem ofInt_eq0 (q : Int) (h1 : -2 ^ 63 ≤ q) (h2 : q < 2 ^ 63) : BitVec.ofInt 64 q = 0#64 ↔ q = 0 := by
  constructor
  · intro h; have := congrArg BitVec.toInt h
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this; simpa using this
  · intro h; subst h; rfl

open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `m` only appends `L` to the code buffer. -/
def Emits (m : JM Unit) (L : List W) : Prop := ∀ i s, exec m i s = ((), { s with buf := s.buf ++ L })

variable [G : JuicyGS]

/-- The continuation of a code emitter `m` that appends at most `c` words; it uses `n` stack slots. -/
abbrev emK (x f : Nat → BitVec 64) (os : OS) (n c : Nat) (ws : List W) (m : JM Unit) (Φ : Byte → IP) : IP :=
  iprop(∀ x' L, ⌜Clobbers x x' callerSaved ∧ Emits m L ∧ L.length ≤ c⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * n)) n -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
    jBuf (x 10) (ws ++ L) -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

/-- The stack slots `LI` needs at recursion depth `k`. -/
abbrev liN (k : Nat) : Nat := 30 + 6 * k

/-- `LI(j, rd, v)` at recursion depth at most `k`. -/
def LISpec (k : Nat) : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (ws : List W)
  (rd : Nat), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true → (x 10).toNat % 8 = 0 →
  rd < 32 → x 11 = BitVec.ofNat 64 rd → (x 12).toInt.natAbs ≤ 2 ^ (30 + 12 * k) →
  ws.length + 2 + 3 * k < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * liN k)) (liN k) -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jBuf (x 10) ws -∗
    emK x f os (liN k) (2 + 3 * k) ws (LI rd (x 12).toInt) Φ -∗ WP (AExpr.run ⟨0x4000517c#64, x, f⟩) {{ Φ }}

/-- `LI`'s loop at `400051e8`: strip the trailing zeros of the even `hi` into `shift`. -/
theorem li_loop {f : Nat → BitVec 64} {Φ : Byte → IP} (h : Int) (s : Nat) : ∀ (y : Nat → BitVec 64),
    y 0 = 0 → y 12 = BitVec.ofInt 64 h → y 14 = BitVec.ofNat 64 s → h ≠ 0 → h % 2 = 0 → -2 ^ 62 ≤ h → h < 2 ^ 62 →
    s < 64 → (stripEven h s).2 < 64 →
    ⊢ textCode -∗ (∀ y', ⌜(∀ k, k ≠ 12 → k ≠ 13 → k ≠ 14 → y' k = y k) ∧
        y' 12 = BitVec.ofInt 64 (stripEven h s).1 ∧ y' 14 = BitVec.ofNat 64 (stripEven h s).2⌝ -∗
        WP (AExpr.run ⟨0x400051f8#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x400051e8#64, y, f⟩) {{ Φ }} := by
  induction h, s using stripEven.induct with
  | case1 h s hh ih =>
    intro y hy0 h12 h14 _ _ hh1 hh2 hs hs'
    rw [stripEven, dif_pos hh] at hs' ⊢
    iintro #Hc K
    have e2 : h = h / 2 * 2 := by omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases hb
    · sl_regs z hz
      have hz12 : z 12 = BitVec.ofInt 64 (h / 2) := by
        subst hz; sl_simp; rw [h12, e2, sshr1 _ (by omega) (by omega), ← e2]
      have hb' : (h / 2) % 2 = 0 := by
        rw [← and1_eq0 _ (by omega) (by omega)]; rw [h12, e2, sshr1 _ (by omega) (by omega)] at hb
        exact hb
      iapply ih z (by subst hz; sl_simp; try exact hy0) hz12 (by subst hz; sl_simp; rw [h14]; exact addiw1 s (by omega)) (by omega) hb'
        (by omega) (by omega) (by have := (stripEven_spec (h / 2) (s + 1)).1; omega) hs' $$ Hc
      iintro %y' %⟨hy1, hy2, hy3⟩
      iapply K $$ %y'
      ipureintro
      refine ⟨fun k a b c => ?_, hy2, hy3⟩
      rw [hy1 k a b c]; subst hz; simp [updX, a, b, c]
    · sl_regs z hz
      have hb' : ¬(h / 2) % 2 = 0 := by
        rw [← and1_eq0 _ (by omega) (by omega)]; rw [h12, e2, sshr1 _ (by omega) (by omega)] at hb
        exact hb
      rw [stripEven, dif_neg (fun h' => hb' h'.2)]
      iapply K $$ %z
      ipureintro
      refine ⟨fun k a b c => ?_, ?_, ?_⟩
      · subst hz; simp [updX, a, b, c]
      · subst hz; sl_simp; rw [h12, e2, sshr1 _ (by omega) (by omega), ← e2]
      · subst hz; sl_simp; rw [h14]; exact addiw1 s (by omega)
  | case2 h s hh =>
    intro y _ _ _ h0 he
    exact absurd ⟨h0, he⟩ hh


/-- `LI`'s saved registers at `sp - 48` (`s4, s3, s2, s1, s0, ra`). -/
abbrev liFrame (x : Nat → BitVec 64) (w4 : BitVec 64) : IP :=
  iprop(ptsN (x 2 - 48) (DFrac.own 1) rwPerm 8 (x 20) ∗ ptsN (x 2 - 48 + 8) (DFrac.own 1) rwPerm 8 (x 19) ∗
    ptsN (x 2 - 48 + 8 + 8) (DFrac.own 1) rwPerm 8 (x 18) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8) (DFrac.own 1) rwPerm 8 (x 9) ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (DFrac.own 1) rwPerm 8 w4 ∗
    ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (DFrac.own 1) rwPerm 8 (x 1))

theorem liFrame_close {x : Nat → BitVec 64} {w4 : BitVec 64} {a : Addr} {N : Nat}
    (hb : x 2 - 48 = a + BitVec.ofNat 64 (8 * N)) :
    slots a N ∗ liFrame x w4 ⊢ slots a (N + 6) := by
  iintro ⟨Hs, S0, S1, S2, S3, S4, S5⟩
  iapply (slots_split (b := x 2 - 48) N 6 hb).2
  iframe Hs
  iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
  iapply slots_succ.2; isplitl [S1]; · iexists _; iexact S1
  iapply slots_succ.2; isplitl [S2]; · iexists _; iexact S2
  iapply slots_succ.2; isplitl [S3]; · iexists _; iexact S3
  iapply slots_succ.2; isplitl [S4]; · iexists _; iexact S4
  iapply slots_succ.2; isplitl [S5]; · iexists _; iexact S5
  simp only [slots]; iempintro

set_option maxHeartbeats 8000000 in
/-- `LI`'s epilogue at `40005230`: restore the saved registers and return. -/
theorem li_ret {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {N c : Nat} {ws L : List W}
    {m : JM Unit} {w4 : BitVec 64} (_hN : N < 1000) (hsp : (x 2).toNat % 16 = 0) (hy2 : y 2 = x 2 - 48)
    (hyk : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 9 → k ≠ 18 → k ≠ 19 → k ≠ 20 → y k = x k)
    (hm : Emits m L) (hc : L.length ≤ c) :
    ⊢ textCode -∗ slots (x 2 - BitVec.ofNat 64 (8 * (N + 6))) N -∗ liFrame x w4 -∗ osIs os -∗
      stdStreams os -∗ errno -∗ allocInv -∗ jBuf (x 10) (ws ++ L) -∗ emK x f os (N + 6) c ws m Φ -∗
      WP (AExpr.run ⟨0x40005230#64, y, f⟩) {{ Φ }} := by
  iintro #Hc Hs ⟨S0, S1, S2, S3, S4, S5⟩ Hos HS He HA HJ K
  sl_step Hc with S5
  all_goals try bv_omega
  sl_step Hc with S3
  all_goals try bv_omega
  sl_step Hc with S2
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc with S0
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hcz : Clobbers x z callerSaved := by
    intro j hj; subst hz
    by_cases j1 : j = 1; · subst j1; simp [updX]
    by_cases j2 : j = 2; · subst j2; simp [updX, hy2]; bv_omega
    by_cases j9 : j = 9; · subst j9; simp [updX]
    by_cases j18 : j = 18; · subst j18; simp [updX]
    by_cases j19 : j = 19; · subst j19; simp [updX]
    by_cases j20 : j = 20; · subst j20; simp [updX]
    simp [updX, j1, j2, j9, j18, j19, j20]; exact hyk j hj j1 j2 j9 j18 j19 j20
  have hK : Clobbers x z callerSaved ∧ Emits m L ∧ L.length ≤ c := ⟨hcz, hm, hc⟩
  iapply K $$ %z %L %hK [Hs S0 S1 S2 S3 S4 S5] Hos HS He HA HJ
  iapply liFrame_close (x := x) (w4 := w4) (by bv_omega)
  isplitl [Hs]; · iexact Hs
  isplitl [S0]; · iexact S0
  isplitl [S1]; · iexact S1
  isplitl [S2]; · iexact S2
  isplitl [S3]; · iexact S3
  isplitl [S4]; · iexact S4
  iexact S5

set_option maxHeartbeats 8000000 in
/-- `LI`'s exit at `40005264`: restore the saved registers and tail-call `put(j, a1)`. -/
theorem li_tput {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {N c : Nat}
    {ws L : List W} {m : JM Unit} {w4 : BitVec 64} (hN : 18 ≤ N) (hN' : N < 1000) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hy2 : y 2 = x 2 - 48)
    (hy10 : y 10 = x 10)
    (hyk : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 9 → k ≠ 18 → k ≠ 19 → k ≠ 20 → y k = x k)
    (hm : Emits m (L ++ [(y 11).setWidth 32])) (hc : L.length + 1 ≤ c)
    (hl : ws.length + L.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * (N + 6))) N -∗ liFrame x w4 -∗
      osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ jBuf (x 10) (ws ++ L) -∗
      emK x f os (N + 6) c ws m Φ -∗ WP (AExpr.run ⟨0x40005264#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs ⟨S0, S1, S2, S3, S4, S5⟩ Hos HS He HA HJ K
  ihave Hs := (show slots (x 2 - BitVec.ofNat 64 (8 * (N + 6))) N ⊣⊢
    slots (x 2 - BitVec.ofNat 64 (8 * (N + 6))) ((N - 18) + 18) by
      rw [Nat.sub_add_cancel hN]; exact .rfl).1 $$ Hs
  ihave ⟨Hs, Hs18⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * (N + 6))) (b := x 2 - 192) (N - 18) 18
    (by bv_omega)).1 $$ Hs
  sl_step Hc with S3
  all_goals try bv_omega
  sl_step Hc with S2
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc with S5
  all_goals try bv_omega
  sl_step Hc with S0
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hcz : Clobbers x z callerSaved := by
    intro j hj; subst hz
    by_cases j1 : j = 1; · subst j1; simp [updX]
    by_cases j2 : j = 2; · subst j2; simp [updX, hy2]; bv_omega
    by_cases j9 : j = 9; · subst j9; simp [updX]
    by_cases j18 : j = 18; · subst j18; simp [updX]
    by_cases j19 : j = 19; · subst j19; simp [updX]
    by_cases j20 : j = 20; · subst j20; simp [updX]
    simp [updX, j1, j2, j9, j18, j19, j20]; exact hyk j hj j1 j2 j9 j18 j19 j20
  have ez1 : z 1 = x 1 := by subst hz; simp [updX]
  have ez2 : z 2 = x 2 := by subst hz; simp [updX, hy2]; bv_omega
  have ez10 : z 10 = x 10 := by subst hz; simp [updX, hy10]
  have ez11 : z 11 = y 11 := by subst hz; simp [updX]
  have ez0 : z 0 = 0 := by rw [hcz 0 (by decide)]; exact hx0
  iapply put_bin (x := z) (ws := ws ++ L) ez0 (by rw [hcz 3 (by decide)]; exact hgp) (by rw [ez2]; exact hsp)
    hpm (by rw [ez10]; exact hj) (by simp; omega) $$ Hc HR HΦ [Hs18 S0 S1 S2 S3 S4 S5] Hos HS He HA [HJ]
  · rw [ez2]
    iapply liFrame_close (x := x) (w4 := w4) (a := x 2 - 192) (N := 18) (by bv_omega)
    isplitl [Hs18]; · iexact Hs18
    isplitl [S0]; · iexact S0
    isplitl [S1]; · iexact S1
    isplitl [S2]; · iexact S2
    isplitl [S3]; · iexact S3
    isplitl [S4]; · iexact S4
    iexact S5
  · rw [ez10]; iexact HJ
  iintro %x' %hc' Hsl Hos HS He HA HJ
  rw [ez1]
  have hK : Clobbers x x' callerSaved ∧ Emits m (L ++ [(y 11).setWidth 32]) ∧
      (L ++ [(y 11).setWidth 32]).length ≤ c := ⟨Clobbers.trans hcz hc', hm, by simp; omega⟩
  iapply K $$ %x' %(L ++ [(y 11).setWidth 32]) %hK [Hs Hsl] Hos HS He HA [HJ]
  · rw [ez2]
    rw [show N + 6 = (N - 18) + 24 by omega]
    iapply (slots_split (b := x 2 - 192) (N - 18) 24 (by bv_omega)).2
    iframe Hs; iexact Hsl
  · rw [ez10, ez11, List.append_assoc]; iexact HJ

set_option maxHeartbeats 8000000 in
/-- `LI`'s 32-bit path at `400052a0`: `LUI` and, if `lo ≠ 0`, `ADDIW`. -/
theorem li_w32 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {N c : Nat}
    {ws : List W} {rd : Nat} {w4 : BitVec 64} (hN : 24 ≤ N) (hN' : N < 1000) (hc : 2 ≤ c)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (hrd : rd < 32)
    (hsm : ¬(-2048 ≤ (x 12).toInt ∧ (x 12).toInt < 2048))
    (h32 : -2 ^ 31 ≤ (x 12).toInt ∧ (x 12).toInt < 2 ^ 31)
    (hy2 : y 2 = x 2 - 48) (hy9 : y 9 = x 10) (hy10 : y 10 = x 10)
    (hy12 : y 12 = BitVec.ofInt 64 (((x 12).toInt - lo12 (x 12).toInt) / 4096))
    (hy18 : y 18 = BitVec.ofInt 64 (lo12 (x 12).toInt)) (hy19 : y 19 = BitVec.ofNat 64 rd)
    (hy20 : y 20 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 7#5))
    (hyk : ∀ k, k ∉ callerSaved → k ≠ 2 → k ≠ 9 → k ≠ 18 → k ≠ 19 → k ≠ 20 → y k = x k)
    (hl : ws.length + 2 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * (N + 6))) N -∗ liFrame x w4 -∗
      osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ jBuf (x 10) ws -∗
      emK x f os (N + 6) c ws (LI rd (x 12).toInt) Φ -∗ WP (AExpr.run ⟨0x400052a0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HF Hos HS He HA HJ K
  ihave Hs := (show slots (x 2 - BitVec.ofNat 64 (8 * (N + 6))) N ⊣⊢
    slots (x 2 - BitVec.ofNat 64 (8 * (N + 6))) ((N - 24) + 24) by
      rw [Nat.sub_add_cancel hN]; exact .rfl).1 $$ Hs
  ihave ⟨Hs, Hs24⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * (N + 6))) (b := x 2 - 240) (N - 24) 24
    (by bv_omega)).1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hv := lo12_bound (x 12).toInt
  have hq := lo12_mod (x 12).toInt
  have hxv := (x 12).toInt_lt; have hxv' := (x 12).le_toInt
  have ez : ∀ k, k ∉ callerSaved → k ≠ 1 → z k = y k := by
    intro k hk h1; subst hz; simp [updX, h1, show k ≠ 11 from fun h => hk (by subst h; decide)]
  have ez1 : z 1 = 0x400052b4#64 := by subst hz; simp [updX]
  have ez2 : z 2 = x 2 - 48 := by rw [ez 2 (by decide) (by decide), hy2]
  have ez10 : z 10 = x 10 := by subst hz; simp [updX, hy10]
  have hw : (z 11).setWidth 32 = encU (((x 12).toInt - lo12 (x 12).toInt) / 4096) rd := by
    subst hz; sl_simp; rw [hy12, hy20, lui_word _ _ hrd, encU, ofInt_trunc20]
  iapply put_bin (x := z) (ws := ws) (by rw [ez 0 (by decide) (by decide), hyk 0 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact hx0)
    (by rw [ez 3 (by decide) (by decide), hyk 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact hgp)
    (by rw [ez2]; bv_omega) hpm (by rw [ez10]; exact hj) (by omega) $$ Hc HR HΦ [Hs24] Hos HS He HA [HJ]
  · rw [ez2]; iapply slots_mv (by bv_omega) $$ Hs24
  · rw [ez10]; iexact HJ
  iintro %x1 %hc1 Hsl Hos HS He HA HJ
  rw [ez1, show (0x400052b4#64 &&& 18446744073709551614#64) = 0x400052b4#64 from rfl]
  ihave Hs := (show slots (x 2 - BitVec.ofNat 64 (8 * (N + 6))) ((N - 24) + 24) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * (N + 6))) N by rw [Nat.sub_add_cancel hN]) $$
    [Hs Hsl]
  · iapply (slots_split (b := x 2 - 240) (N - 24) 24 (by bv_omega)).2
    iframe Hs; rw [ez2]; iapply slots_mv (by bv_omega) $$ Hsl
  have e1 : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 9 → k ≠ 18 → k ≠ 19 → k ≠ 20 → x1 k = x k := by
    intro k hk a1 a2 a9 a18 a19 a20
    rw [hc1 k hk, ez k hk a1, hyk k hk a2 a9 a18 a19 a20]
  have e18 : x1 18 = BitVec.ofInt 64 (lo12 (x 12).toInt) := by
    rw [hc1 18 (by decide), ez 18 (by decide) (by decide), hy18]
  have e2 : x1 2 = x 2 - 48 := by rw [hc1 2 (by decide), ez2]
  have e9 : x1 9 = x 10 := by rw [hc1 9 (by decide), ez 9 (by decide) (by decide), hy9]
  have e19 : x1 19 = BitVec.ofNat 64 rd := by rw [hc1 19 (by decide), ez 19 (by decide) (by decide), hy19]
  have e20 : x1 20 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 7#5) := by
    rw [hc1 20 (by decide), ez 20 (by decide) (by decide), hy20]
  have e0 : x1 0 = 0 := by
    rw [e1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0
  rw [ez10, hw]
  sl_step Hc
  sl_cases hlo
  · have hlo := (ofInt_eq0 _ (by omega) (by omega)).1 (e18 ▸ hlo)
    have hem : Emits (LI rd (x 12).toInt) [encU (((x 12).toInt - lo12 (x 12).toInt) / 4096) rd] := by
      intro i s; rw [LI, if_neg hsm, if_pos h32]; simp [LUI, put, hlo]
    iapply li_ret (by omega) hsp e2 e1 hem (by simp; omega) $$ Hc Hs HF Hos HS He HA HJ K
  · have hlo : lo12 (x 12).toInt ≠ 0 := fun h => hlo (e18 ▸ (ofInt_eq0 _ (by omega) (by omega)).2 h)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w hw'
    have hw2 : (w 11).setWidth 32 = encI (lo12 (x 12).toInt) rd 0 rd 0x1b := by
      subst hw'; sl_simp; rw [e18, e19, e20]; exact addiw_word _ rd hrd
    have hem : Emits (LI rd (x 12).toInt)
        ([encU (((x 12).toInt - lo12 (x 12).toInt) / 4096) rd] ++ [(w 11).setWidth 32]) := by
      rw [hw2]; intro i s; rw [LI, if_neg hsm, if_pos h32]; simp [exec_bind, LUI, ADDIW, put, hlo]
    iapply li_tput (N := N) (by omega) hN' hx0 hgp hsp hpm hj (by subst hw'; simp [updX, e2])
      (by subst hw'; simp [updX, e9])
      (fun k hk a1 a2 a9 a18 a19 a20 => by
        subst hw'; simp [updX, a18, show k ≠ 10 from fun h => hk (by subst h; decide),
          show k ≠ 11 from fun h => hk (by subst h; decide)]
        exact e1 k hk a1 a2 a9 a18 a19 a20) hem (by simp; omega) (by simp; omega)
      $$ Hc HR HΦ Hs HF Hos HS He HA HJ K

set_option maxHeartbeats 8000000 in
/-- `LI`'s 64-bit path at `400051fc`: `LI(hi)` recursively, then `SLLI` and, if `lo ≠ 0`, `ADDI`. -/
theorem li_recT {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W} {rd : Nat}
    (k' : Nat) (hk' : k' ≤ 2) (ih : LISpec k')
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (hrd : rd < 32)
    (hsm : ¬(-2048 ≤ (x 12).toInt ∧ (x 12).toInt < 2048))
    (h32 : ¬(-2 ^ 31 ≤ (x 12).toInt ∧ (x 12).toInt < 2 ^ 31))
    (hv1 : (x 12).toInt.natAbs ≤ 2 ^ (30 + 12 * (k' + 1)))
    (hy2 : y 2 = x 2 - 48) (hy9 : y 9 = x 10) (hy11 : y 11 = BitVec.ofNat 64 rd)
    (hy12 : y 12 = BitVec.ofInt 64 (stripEven (liHi (x 12).toInt) 12).1)
    (hy8 : y 8 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.ofNat 64 (stripEven (liHi (x 12).toInt) 12).2) <<< 20#5))
    (hy18 : y 18 = BitVec.ofInt 64 (lo12 (x 12).toInt)) (hy19 : y 19 = BitVec.ofNat 64 rd)
    (hy20 : y 20 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 7#5))
    (hyk : ∀ k, k ∉ callerSaved → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → k ≠ 20 → y k = x k)
    (hl : ws.length + 2 + 3 * (k' + 1) < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * (30 + 6 * k' + 6))) (30 + 6 * k') -∗
      liFrame x (x 8) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ jBuf (x 10) ws -∗
      emK x f os (30 + 6 * k' + 6) (2 + 3 * (k' + 1)) ws (LI rd (x 12).toInt) Φ -∗
      WP (AExpr.run ⟨0x400051fc#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HF Hos HS He HA HJ K
  have hb := lo12_bound (x 12).toInt
  have hm := lo12_mod (x 12).toInt
  have hx1 := BitVec.le_toInt (x 12)
  have hx2 := BitVec.toInt_lt (x := x 12)
  simp only [Nat.add_one_sub_one] at hx1 hx2
  obtain ⟨r1, r2, r3, r4⟩ := li_rec (x 12).toInt (by omega) (by omega) h32 _ rfl
  have hq : (liHi (x 12).toInt).natAbs ≤ 2 ^ (30 + 12 * k') := by
    rw [show 30 + 12 * (k' + 1) = (30 + 12 * k') + 12 by omega, Nat.pow_add] at hv1
    have := Nat.two_pow_pos (30 + 12 * k')
    have := liHi_le (x 12).toInt
    omega
  have hh := stripEven_le (liHi (x 12).toInt) 12
  generalize hr : stripEven (liHi (x 12).toInt) 12 = r at hy12 hy8 hh r1 r2 r3 r4
  have hp : 2 ^ (30 + 12 * k') ≤ 2 ^ 54 := Nat.pow_le_pow_right (by omega) (by omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have ez : ∀ k, k ≠ 1 → k ≠ 10 → k ≠ 19 → z k = y k := by intro k a b c; subst hz; simp [updX, a, b, c]
  have ez1 : z 1 = 0x40005208#64 := by subst hz; simp [updX]
  have ez2 : z 2 = x 2 - 48 := by rw [ez 2 (by decide) (by decide) (by decide), hy2]
  have ez10 : z 10 = x 10 := by subst hz; simp [updX, hy9]
  have ez19 : z 19 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 15#5) := by
    subst hz; simp [updX, hy19]
  have hzt : (z 12).toInt = r.1 := by
    rw [ez 12 (by decide) (by decide) (by decide), hy12, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  iapply ih z f os Φ pm ws rd
    (by rw [ez 0 (by decide) (by decide) (by decide), hyk 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact hx0)
    (by rw [ez 3 (by decide) (by decide) (by decide), hyk 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact hgp)
    (by rw [ez2]; bv_omega) hpm (by rw [ez10]; exact hj) hrd
    (by rw [ez 11 (by decide) (by decide) (by decide)]; exact hy11) (by rw [hzt]; omega)
    (by omega) $$ Hc HR HΦ [Hs] Hos HS He HA [HJ]
  · rw [ez2]; iapply slots_mv (by simp only [liN]; bv_omega) $$ Hs
  · rw [ez10]; iexact HJ
  iintro %x2 %L1 %⟨hc2, hE1, hL1⟩ Hs Hos HS He HA HJ
  rw [ez1, show (0x40005208#64 &&& 18446744073709551614#64) = 0x40005208#64 from rfl]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have f19 : x2 19 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 15#5) := by
    rw [hc2 19 (by decide), ez19]
  have f20 : x2 20 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 7#5) := by
    rw [hc2 20 (by decide), ez 20 (by decide) (by decide) (by decide), hy20]
  have f8 : x2 8 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 r.2) <<< 20#5) := by
    rw [hc2 8 (by decide), ez 8 (by decide) (by decide) (by decide), hy8]
  have f2 : x2 2 = x 2 - 48 := by rw [hc2 2 (by decide), ez2]
  have f9 : x2 9 = x 10 := by rw [hc2 9 (by decide), ez 9 (by decide) (by decide) (by decide), hy9]
  have f18 : x2 18 = BitVec.ofInt 64 (lo12 (x 12).toInt) := by
    rw [hc2 18 (by decide), ez 18 (by decide) (by decide) (by decide), hy18]
  have fk : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → k ≠ 20 → x2 k = x k := by
    intro k hk a1 a2 a8 a9 a18 a19 a20
    rw [hc2 k hk, ez k a1 (fun h => hk (by subst h; decide)) a19, hyk k hk a2 a8 a9 a18 a19 a20]
  have ue : ∀ k, k ≠ 1 → k ≠ 8 → k ≠ 10 → k ≠ 11 → k ≠ 19 → u k = x2 k := by
    intro k a b c d e; subst hu; simp [updX, a, b, c, d, e]
  have u1 : u 1 = 0x40005228#64 := by subst hu; simp [updX]
  have u2 : u 2 = x 2 - 48 := by rw [ue 2 (by decide) (by decide) (by decide) (by decide) (by decide), f2]
  have u10 : u 10 = x 10 := by subst hu; simp [updX, f9]
  have hw : (u 11).setWidth 32 = encI (r.2 : Int) rd 1 rd 0x13 := by
    subst hu; sl_simp; rw [f19, f20, f8]; exact slli_word _ _ r3 hrd
  ihave Hs := slots_mvk (b := x 2 - BitVec.ofNat 64 (8 * (30 + 6 * k' + 6))) (k' := (6 + 6 * k') + 24)
    (by rw [ez2]; simp only [liN]; bv_omega) (by simp only [liN]; omega) $$ Hs
  ihave ⟨Hs, Hs24⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * (30 + 6 * k' + 6))) (b := x 2 - 240)
    (6 + 6 * k') 24 (by bv_omega)).1 $$ Hs
  iapply put_bin (x := u) (ws := ws ++ L1)
    (by rw [ue 0 (by decide) (by decide) (by decide) (by decide) (by decide), fk 0 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0)
    (by rw [ue 3 (by decide) (by decide) (by decide) (by decide) (by decide), fk 3 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
    (by rw [u2]; bv_omega) hpm (by rw [u10]; exact hj) (by simp; omega) $$ Hc HR HΦ [Hs24] Hos HS He HA [HJ]
  · rw [u2]; iapply slots_mv (by bv_omega) $$ Hs24
  · rw [u10, ez10]; iexact HJ
  iintro %x3 %hc3 Hsl Hos HS He HA HJ
  rw [u1, show (0x40005228#64 &&& 18446744073709551614#64) = 0x40005228#64 from rfl]
  have g18 : x3 18 = BitVec.ofInt 64 (lo12 (x 12).toInt) := by
    rw [hc3 18 (by decide), ue 18 (by decide) (by decide) (by decide) (by decide) (by decide), f18]
  have g0 : x3 0 = 0 := by
    rw [hc3 0 (by decide), ue 0 (by decide) (by decide) (by decide) (by decide) (by decide), fk 0 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0
  ihave Hsl := slots_mv (b := x 2 - 240) (by rw [u2]; bv_omega) $$ Hsl
  ihave Hs := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * (30 + 6 * k' + 6))) (b := x 2 - 240)
    (6 + 6 * k') 24 (by bv_omega)).2 $$ [Hs Hsl]
  · iframe Hs; iexact Hsl
  ihave Hs := slots_mvk (b := x 2 - BitVec.ofNat 64 (8 * (30 + 6 * k' + 6))) (k' := 30 + 6 * k') rfl
    (by omega) $$ Hs
  icases HF with ⟨S0, S1, S2, S3, S4, S5⟩
  have g19 : x3 19 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x2 19 ||| x2 20)) := by
    rw [hc3 19 (by decide)]; subst hu; sl_simp
  have gk : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → k ≠ 20 → x3 k = x k := by
    intro k hk a1 a2 a8 a9 a18 a19 a20
    rw [hc3 k hk, ue k a1 a8 (fun h => hk (by subst h; decide)) (fun h => hk (by subst h; decide)) a19,
      fk k hk a1 a2 a8 a9 a18 a19 a20]
  have g2 : x3 2 = x 2 - 48 := by rw [hc3 2 (by decide), u2]
  have g9 : x3 9 = x 10 := by
    rw [hc3 9 (by decide), ue 9 (by decide) (by decide) (by decide) (by decide) (by decide), f9]
  have hE : ∀ L2 : List W, (lo12 (x 12).toInt ≠ 0 → L2 = [encI (lo12 (x 12).toInt) rd 0 rd 0x13]) →
      (lo12 (x 12).toInt = 0 → L2 = []) →
      Emits (LI rd (x 12).toInt) (L1 ++ [encI (r.2 : Int) rd 1 rd 0x13] ++ L2) := by
    intro L2 h1 h2 i s
    rw [hzt] at hE1
    rw [LI, if_neg hsm, if_neg h32, hr]
    simp only [exec_bind, hE1 i s]
    by_cases hlo : lo12 (x 12).toInt = 0
    · rw [h2 hlo]; simp [SLLI, put, hlo]
    · rw [h1 hlo]; simp [SLLI, ADDI, put, hlo]
  rw [u10, hw]
  sl_step Hc
  sl_cases hlo
  · have hlo : lo12 (x 12).toInt ≠ 0 := fun h => hlo (by rw [g18]; exact (ofInt_eq0 _ (by omega) (by omega)).2 h)
    sl_step Hc
    sl_step Hc
    sl_step Hc with S4
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs w hw'
    have hw2 : (w 11).setWidth 32 = encI (lo12 (x 12).toInt) rd 0 rd 0x13 := by
      subst hw'; sl_simp; rw [g19, f19, f20, g18]; exact addi_word _ rd hrd
    iapply li_tput (N := 30 + 6 * k') (y := w) (L := L1 ++ [encI (r.2 : Int) rd 1 rd 0x13]) (by omega) (by omega)
      hx0 hgp hsp hpm hj (by subst hw'; simp [updX, g2]) (by subst hw'; simp [updX, g9])
      (fun k hk a1 a2 a9 a18 a19 a20 => by
        by_cases a8 : k = 8
        · subst a8 hw'; simp [updX]
        subst hw'; simp [updX, a8, a18, show k ≠ 10 from fun h => hk (by subst h; decide),
          show k ≠ 11 from fun h => hk (by subst h; decide)]
        exact gk k hk a1 a2 a8 a9 a18 a19 a20)
      (by rw [hw2]; exact hE _ (fun _ => rfl) (fun h => absurd h hlo)) (by simp; omega) (by simp; omega)
      $$ Hc HR HΦ Hs [S0 S1 S2 S3 S4 S5] Hos HS He HA [HJ] K
    · isplitl [S0]; · iexact S0
      isplitl [S1]; · iexact S1
      isplitl [S2]; · iexact S2
      isplitl [S3]; · iexact S3
      isplitl [S4]; · iexact S4
      iexact S5
    · rw [List.append_assoc]; iexact HJ
  · have hlo : lo12 (x 12).toInt = 0 := by
      apply (ofInt_eq0 _ (by omega) (by omega)).1; rw [← g18]; exact Classical.not_not.1 hlo
    sl_step Hc with S4
    all_goals try bv_omega
    sl_regs w hw'
    iapply li_ret (N := 30 + 6 * k') (y := w) (L := L1 ++ [encI (r.2 : Int) rd 1 rd 0x13]) (by omega) hsp
      (by subst hw'; simp [updX, g2])
      (fun k hk a1 a2 a9 a18 a19 a20 => by
        by_cases a8 : k = 8
        · subst a8 hw'; simp [updX]
        subst hw'; simp [updX, a8]
        exact gk k hk a1 a2 a8 a9 a18 a19 a20)
      (by have := hE [] (fun h => absurd hlo h) (fun _ => rfl); simpa using this) (by simp; omega)
      $$ Hc Hs [S0 S1 S2 S3 S4 S5] Hos HS He HA [HJ] K
    · isplitl [S0]; · iexact S0
      isplitl [S1]; · iexact S1
      isplitl [S2]; · iexact S2
      isplitl [S3]; · iexact S3
      isplitl [S4]; · iexact S4
      iexact S5
    · rw [List.append_assoc]; iexact HJ


omit G in
theorem ofInt_sub64 (a b : Int) : BitVec.ofInt 64 (a - b) = BitVec.ofInt 64 a - BitVec.ofInt 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_sub]
  omega

omit G in
theorem hi_bv (V : BitVec 64) :
    (V - ((V &&& 4095#64 ^^^ 2048#64) + 18446744073709549568#64)).sshiftRight 12 =
      BitVec.ofInt 64 (liHi V.toInt) := by
  have hm := lo12_mod V.toInt
  have hb := lo12_bound V.toInt
  have h1 := Int.le_bmod (x := V.toInt - lo12 V.toInt) (m := 2 ^ 64) (by decide)
  have h2 := Int.bmod_lt (x := V.toInt - lo12 V.toInt) (m := 2 ^ 64) (by decide)
  have h4 : Int.bmod (V.toInt - lo12 V.toInt) (2 ^ 64) % 4096 = 0 := by
    unfold Int.bmod; simp only [show ((2 : Int) ^ 64) = 18446744073709551616 from rfl]; split <;> omega
  have e1 : V - ((V &&& 4095#64 ^^^ 2048#64) + 18446744073709549568#64) =
      BitVec.ofInt 64 (liHi V.toInt * 4096) := by
    rw [← lo_bv]; apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt,
      Int.bmod_eq_of_le (n := lo12 V.toInt) (by simp; omega) (by simp; omega)]
    unfold liHi
    rw [show Int.bmod (V.toInt - lo12 V.toInt) (2 ^ 64) / 4096 * 4096 = Int.bmod (V.toInt - lo12 V.toInt) (2 ^ 64) by
      omega, Int.bmod_bmod]
    try simp
  rw [e1, sshr12 _ (liHi_range _).1 (liHi_range _).2]


set_option maxHeartbeats 8000000 in
theorem li_body (k : Nat) (hk : k ≤ 3) (ih : ∀ k', k' + 1 = k → LISpec k') : LISpec k := by
  intro x f os Φ pm ws rd hx0 hgp hsp hpm hj hrd h11 hv1 hl
  iintro #Hc #HR #HΦ Hs Hos HS He HA HJ K
  have hN : liN k = 24 + 6 * k + 6 := by simp only [liN]; omega
  rw [hN]
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * (24 + 6 * k + 6))) (b := x 2 - 48) (24 + 6 * k) 6
    (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w1, S1⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w2, S2⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w3, S3⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w4, S4⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w5, S5⟩, -⟩ := slots_succ.1 $$ H6
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with S0
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with S5
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hsm
  · have hsm' := (li_small_iff (x 12)).1 hsm
    sl_step Hc
    sl_step Hc with S5
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc with S0
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have ey : ∀ k, k ≠ 11 → k ≠ 12 → k ≠ 13 → k ≠ 14 → k ≠ 15 → y k = x k := by
      intro k a b c d e; subst hy; by_cases k2 : k = 2
      · subst k2; sl_simp; bv_omega
      by_cases k20 : k = 20
      · subst k20; simp [updX]
      by_cases k1 : k = 1
      · subst k1; simp [updX]
      simp [updX, a, b, c, d, e, k2, k20, k1]
    ihave Hs := (show slots (x 2 - BitVec.ofNat 64 (8 * (24 + 6 * k + 6))) (24 + 6 * k) ⊣⊢
      slots (x 2 - BitVec.ofNat 64 (8 * (24 + 6 * k + 6))) (6 + 6 * k + 18) by
        rw [show 24 + 6 * k = 6 + 6 * k + 18 by omega]; exact .rfl).1 $$ Hs
    ihave ⟨Hs, Hs18⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * (24 + 6 * k + 6))) (b := x 2 - 192) (6 + 6 * k) 18
      (by bv_omega)).1 $$ Hs
    iapply put_bin (x := y) (ws := ws) (by rw [ey 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0)
      (by rw [ey 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
      (by rw [ey 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hsp) hpm
      (by rw [ey 10 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hj) (by omega)
      $$ Hc HR HΦ [Hs18 S0 S1 S2 S3 S4 S5] Hos HS He HA [HJ]
    · have e2 : y 2 = x 2 := ey 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [e2]
      iapply (slots_split (a := x 2 - 192) (b := x 2 - 48) 18 6 (by bv_omega)).2
      iframe Hs18
      iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
      iapply slots_succ.2; isplitl [S1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S1
      iapply slots_succ.2; isplitl [S2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S2
      iapply slots_succ.2; isplitl [S3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S3
      iapply slots_succ.2; isplitl [S4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S4
      iapply slots_succ.2; isplitl [S5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S5
      simp only [slots]; iempintro
    · rw [ey 10 (by decide) (by decide) (by decide) (by decide) (by decide)]; iexact HJ
    iintro %x' %hc Hsl Hos HS He HA HJ
    have e1 : y 1 = x 1 := ey 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e2 : y 2 = x 2 := ey 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have e10 : y 10 = x 10 := ey 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [e1]
    have hcx : Clobbers x x' callerSaved := Clobbers.trans
      (fun k hk => ey k (fun h => hk (by subst h; decide)) (fun h => hk (by subst h; decide))
        (fun h => hk (by subst h; decide)) (fun h => hk (by subst h; decide)) (fun h => hk (by subst h; decide))) hc
    have hw : (y 11).setWidth 32 = encI (x 12).toInt ZERO 0 rd 0x13 := by
      subst hy; sl_simp; rw [h11]; exact li_small_word _ _ hrd
    have hem : Emits (LI rd (x 12).toInt) [encI (x 12).toInt ZERO 0 rd 0x13] := by
      intro i s; rw [LI, if_pos hsm']; rfl
    have hK : Clobbers x x' callerSaved ∧ Emits (LI rd (x 12).toInt) [encI (x 12).toInt ZERO 0 rd 0x13] ∧
      [encI (x 12).toInt ZERO 0 rd 0x13].length ≤ 2 + 3 * k := ⟨hcx, hem, by simp; omega⟩
    iapply K $$ %x' %([encI (x 12).toInt ZERO 0 rd 0x13] : List W) %hK [Hs Hsl] Hos HS He HA [HJ]
    · rw [e2]
      ihave ⟨Hsl, H6⟩ := (slots_split (a := x 2 - 192) (b := x 2 - 48) 18 6 (by bv_omega)).1 $$ Hsl
      rw [show 24 + 6 * k + 6 = (6 + 6 * k + 18) + 6 by omega]
      iapply (slots_split (b := x 2 - 48) (6 + 6 * k + 18) 6 (by bv_omega)).2
      iframe H6
      iapply (slots_split (b := x 2 - 192) (6 + 6 * k) 18 (by bv_omega)).2
      iframe Hs; iexact Hsl
    rw [e10, ← hw]; iexact HJ
  · sl_step Hc with S2
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with S3
    all_goals try bv_omega
    sl_step Hc with S1
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases h32
    · sl_regs y hy
      have hsm' : ¬(-2048 ≤ (x 12).toInt ∧ (x 12).toInt < 2048) := fun h => hsm ((li_small_iff _).2 h)
      have h32' := (li_32_iff _).1 h32
      iapply li_w32 (N := 24 + 6 * k) (y := y) (by omega) (by omega) (by omega) hx0 hgp hsp hpm hj hrd hsm' h32'
        (by subst hy; sl_simp <;> bv_omega) (by subst hy; sl_simp) (by subst hy; sl_simp)
        (by have := lo12_bound (x 12).toInt; subst hy; sl_simp; rw [hi_bv, liHi_eq _ (by omega) (by omega)])
        (by subst hy; sl_simp; exact (lo_bv _).symm)
        (by subst hy; sl_simp; rw [h11, show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) = BitVec.ofNat 32 rd by
          apply BitVec.eq_of_toNat_eq; simp <;> omega]; exact sext_ofNat (by omega))
        (by subst hy; sl_simp; rw [h11])
        (fun j hj a2 a9 a18 a19 a20 => by
          subst hy; simp [updX, a2, a9, a18, a19, a20,
            show j ≠ 12 from fun h => hj (by subst h; decide), show j ≠ 13 from fun h => hj (by subst h; decide),
            show j ≠ 14 from fun h => hj (by subst h; decide), show j ≠ 15 from fun h => hj (by subst h; decide)])
        (by omega) $$ Hc HR HΦ Hs [S0 S1 S2 S3 S4 S5] Hos HS He HA HJ K
      isplitl [S0]; · iexact S0
      isplitl [S1]; · iexact S1
      isplitl [S2]; · iexact S2
      isplitl [S3]; · iexact S3
      isplitl [S4]; · iexact S4
      iexact S5
    · sl_regs y hy
      have hsm' : ¬(-2048 ≤ (x 12).toInt ∧ (x 12).toInt < 2048) := fun h => hsm ((li_small_iff _).2 h)
      have h32' : ¬(-2 ^ 31 ≤ (x 12).toInt ∧ (x 12).toInt < 2 ^ 31) := fun h => h32 ((li_32_iff _).2 h)
      have hb := lo12_bound (x 12).toInt
      have hm := lo12_mod (x 12).toInt
      have hx1 := BitVec.le_toInt (x 12)
      have hx2 := BitVec.toInt_lt (x := x 12)
      simp only [Nat.add_one_sub_one] at hx1 hx2
      obtain ⟨r1, r2, r3, r4⟩ := li_rec (x 12).toInt (by omega) (by omega) h32' _ rfl
      have hk0 : k ≠ 0 := by intro h; subst h; simp at hv1; omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hyx : ∀ j, j ∉ callerSaved → j ≠ 2 → j ≠ 9 → j ≠ 18 → j ≠ 19 → j ≠ 20 → y j = x j :=
        fun j hj a2 a9 a18 a19 a20 => by
          subst hy; simp [updX, a2, a9, a18, a19, a20,
            show j ≠ 12 from fun h => hj (by subst h; decide), show j ≠ 13 from fun h => hj (by subst h; decide),
            show j ≠ 14 from fun h => hj (by subst h; decide), show j ≠ 15 from fun h => hj (by subst h; decide)]
      have y0 : y 0 = 0 := by rw [hyx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0
      have y2 : y 2 = x 2 - 48 := by subst hy; sl_simp <;> bv_omega
      have y8 : y 8 = x 8 := hyx 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have y9 : y 9 = x 10 := by subst hy; sl_simp
      have y11 : y 11 = BitVec.ofNat 64 rd := by subst hy; sl_simp; exact h11
      have y12 : y 12 = BitVec.ofInt 64 (liHi (x 12).toInt) := by subst hy; sl_simp; exact hi_bv _
      have y18 : y 18 = BitVec.ofInt 64 (lo12 (x 12).toInt) := by subst hy; sl_simp; exact (lo_bv _).symm
      have y19 : y 19 = BitVec.ofNat 64 rd := by
        subst hy; sl_simp; rw [h11, show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) = BitVec.ofNat 32 rd by
          apply BitVec.eq_of_toNat_eq; simp <;> omega]; exact sext_ofNat (by omega)
      have y20 : y 20 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 7#5) := by
        subst hy; sl_simp; rw [h11]
      have hq0 : (liHi (x 12).toInt) ≠ 0 := liHi_ne _ (by omega) (by omega) h32'
      have hqb : (liHi (x 12).toInt).natAbs < 2 ^ 60 := by have := liHi_lt (x 12).toInt; omega
      rw [show 24 + 6 * (k' + 1) = 30 + 6 * k' by omega]
      sl_step Hc with S4
      all_goals try bv_omega
      sl_step Hc
      sl_step Hc
      sl_cases hodd
      · have hodd' : ¬(liHi (x 12).toInt) % 2 = 0 := fun h => hodd (by
          first
          | (rw [y12]; exact (and1_eq0 _ (by omega) (by omega)).2 h)
          | exact (and1_eq0 _ (by omega) (by omega)).2 h)
        sl_step Hc
        sl_step Hc
        sl_regs z hz
        have zk : ∀ j, j ≠ 8 → j ≠ 15 → z j = y j := by intro j a b; subst hz; simp [updX, a, b]
        have hse : stripEven (liHi (x 12).toInt) 12 = ((liHi (x 12).toInt), 12) := by rw [stripEven, dif_neg (fun h => hodd' h.2)]
        iapply li_recT (y := z) k' (by omega) (ih k' rfl) hx0 hgp hsp hpm hj hrd hsm' h32' hv1
          (by rw [zk 2 (by decide) (by decide), y2]) (by rw [zk 9 (by decide) (by decide), y9])
          (by rw [zk 11 (by decide) (by decide), y11])
          (by rw [hse, zk 12 (by decide) (by decide), y12])
          (by rw [hse]; subst hz; simp [updX]; try rfl)
          (by rw [zk 18 (by decide) (by decide), y18]) (by rw [zk 19 (by decide) (by decide), y19])
          (by rw [zk 20 (by decide) (by decide), y20])
          (fun j hj a2 a8 a9 a18 a19 a20 => by
            rw [zk j a8 (fun h => hj (by subst h; decide)), hyx j hj a2 a9 a18 a19 a20])
          (by omega) $$ Hc HR HΦ Hs [S0 S1 S2 S3 S4 S5] Hos HS He HA HJ K
        isplitl [S0]; · iexact S0
        isplitl [S1]; · iexact S1
        isplitl [S2]; · iexact S2
        isplitl [S3]; · iexact S3
        isplitl [S4]; · rw [← y8]; iexact S4
        iexact S5
      · have hev : (liHi (x 12).toInt) % 2 = 0 := (and1_eq0 _ (by omega) (by omega)).1 (by
          first
          | (rw [← y12]; exact Classical.not_not.1 hodd)
          | exact Classical.not_not.1 hodd)
        sl_step Hc
        sl_regs z hz
        have zk : ∀ j, j ≠ 14 → j ≠ 15 → z j = y j := by intro j a b; subst hz; simp [updX, a, b]
        iapply li_loop (liHi (x 12).toInt) 12 z (by rw [zk 0 (by decide) (by decide), y0])
          (by rw [zk 12 (by decide) (by decide), y12]) (by subst hz; simp [updX]) hq0 hev (by omega) (by omega)
          (by omega) r3 $$ Hc
        iintro %z' %⟨hz1, hz2, hz3⟩
        sl_step Hc
        sl_regs u hu
        have uk : ∀ j, j ≠ 8 → j ≠ 12 → j ≠ 13 → j ≠ 14 → j ≠ 15 → u j = y j := by
          intro j a b c d e; subst hu; simp [updX, a]; rw [hz1 j b c d, zk j d e]
        iapply li_recT (y := u) k' (by omega) (ih k' rfl) hx0 hgp hsp hpm hj hrd hsm' h32' hv1
          (by rw [uk 2 (by decide) (by decide) (by decide) (by decide) (by decide), y2])
          (by rw [uk 9 (by decide) (by decide) (by decide) (by decide) (by decide), y9])
          (by rw [uk 11 (by decide) (by decide) (by decide) (by decide) (by decide), y11])
          (by subst hu; simp only [updX]; simp; exact hz2)
          (by subst hu; sl_simp; rw [hz3])
          (by rw [uk 18 (by decide) (by decide) (by decide) (by decide) (by decide), y18])
          (by rw [uk 19 (by decide) (by decide) (by decide) (by decide) (by decide), y19])
          (by rw [uk 20 (by decide) (by decide) (by decide) (by decide) (by decide), y20])
          (fun j hj a2 a8 a9 a18 a19 a20 => by
            rw [uk j a8 (fun h => hj (by subst h; decide)) (fun h => hj (by subst h; decide))
              (fun h => hj (by subst h; decide)) (fun h => hj (by subst h; decide)), hyx j hj a2 a9 a18 a19 a20])
          (by omega) $$ Hc HR HΦ Hs [S0 S1 S2 S3 S4 S5] Hos HS He HA HJ K
        isplitl [S0]; · iexact S0
        isplitl [S1]; · iexact S1
        isplitl [S2]; · iexact S2
        isplitl [S3]; · iexact S3
        isplitl [S4]; · rw [← y8]; iexact S4
        iexact S5


/-- The LI emitter binary refines the model for every recursion depth it reaches. -/
theorem li_bin : ∀ k, k ≤ 3 → LISpec k := by
  intro k
  induction k with
  | zero => intro hk; exact li_body 0 hk (fun k' h => by omega)
  | succ n ih => intro hk; exact li_body (n+1) hk (fun k' h => by
      obtain rfl : k' = n := by omega
      exact ih (by omega))

end JuicySteak.Jit
