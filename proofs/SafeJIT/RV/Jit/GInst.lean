import SafeJIT.RV.Jit.GFix
import SafeJIT.RV.Jit.Intf.JcDbg

/-! # `install_code`: copying the code to executable memory and building the `JitCode` -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The `pc_map` entry `install_code` stores for the model offset `v`. -/
def icOff (v : Int) : BitVec 32 := BitVec.ofInt 32 (if 0 ≤ v then 4 * v else -1)

/-- The first `k` entries of the `pc_map` of the `JitCode`. -/
def icOffs (P : List Int) (k : Nat) : List W := (List.range k).map fun t => icOff (P.getD t (-1))

theorem icOffs_succ (P : List Int) (k : Nat) : icOffs P (k + 1) = icOffs P k ++ [icOff (P.getD k (-1))] := by
  simp [icOffs, List.range_succ]

theorem icOffs_length (P : List Int) (k : Nat) : (icOffs P k).length = k := by simp [icOffs]

theorem icOffs_getD (P : List Int) {k t : Nat} (h : t < k) : (icOffs P k).getD t 0 = icOff (P.getD t (-1)) := by
  simp [icOffs, List.getD_eq_getElem?_getD, h]

theorem ic_pg {n : Nat} (h : n < 2 ^ 28) :
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 n)) <<< 2#5)) + 4095#32) &&& 18446744073709547520#64) =
      BitVec.ofNat 64 (pageUp (4 * n)) := by
  have hw : BitVec.ofNat 32 n < 0x10000000#32 := by
    rw [BitVec.lt_def]; simp; omega
  have e : (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 n)) <<< 2#5)) + 4095#32) &&& 18446744073709547520#64) =
      ((BitVec.setWidth 64 (BitVec.ofNat 32 n) <<< 2) + 4095#64) >>> 12 <<< 12 := by
    generalize BitVec.ofNat 32 n = w at *; bv_decide
  rw [e]; apply BitVec.eq_of_toNat_eq
  simp [pageUp, pageSize, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem ic_sl4 {n : Nat} (h : n < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 n)) <<< 2#5) =
      BitVec.ofNat 64 (4 * n) := by
  have hw : BitVec.ofNat 32 n < 0x10000000#32 := by
    rw [BitVec.lt_def]; simp; omega
  have e : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 n)) <<< 2#5) =
      BitVec.setWidth 64 (BitVec.ofNat 32 n) <<< 2 := by
    generalize BitVec.ofNat 32 n = w at *; bv_decide
  rw [e]; apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]
  omega

theorem ic_sext_ofInt {v : Int} (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 v) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    Int.bmod_eq_of_le_mul_two (by omega) (by omega), Int.bmod_eq_of_le_mul_two (by omega) (by omega)]

variable [G : EngineGS] [GDeps]

theorem ic_xm_sz {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 31) :
    xmSize (BitVec.signExtend 64 (BitVec.ofNat 32 n) <<< 2#6) = 4 * n := by
  rw [sext_ofNat h2]
  have : BitVec.ofNat 64 n <<< 2#6 = BitVec.ofNat 64 (4 * n) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
  rw [this]; unfold xmSize
  rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; omega

theorem ic_zpts (a : Addr) (n : Nat) :
    bytesAt a rwPerm (List.replicate n 0) ⊢ ∃ w : BitVec (8 * n), ptsN a (.own 1) rwPerm n w := by
  obtain ⟨w, hw⟩ := bytesOf_surj (n := n) (bs := List.replicate n 0) (by simp)
  iintro H; iexists w; rw [ptsN_eq_bytes, hw]; iexact H

theorem ic_code_ptsQ {p : Perm} : ∀ (ws : List W) (b : Addr),
    bytesQ b .discard p (codeBytes ws) ⊢
      □ ∀ k, ⌜k < ws.length⌝ → ptsN (b + BitVec.ofNat 64 (4 * k)) .discard p 4 (ws.getD k 0)
  | [], _ => by
    iintro _; imodintro; iintro %k %h; simp at h
  | w :: ws, b => by
    rw [show codeBytes (w :: ws) = bytesOf 4 w ++ codeBytes ws by simp [codeBytes]]
    iintro H
    ihave ⟨#H1, #H2⟩ := (bytesQ_append _ _ b).1 $$ H
    rw [bytesOf_length]
    ihave #IH := ic_code_ptsQ ws _ $$ H2
    imodintro; iintro %k %h
    cases k with
    | zero => rw [ptsN_eq_bytes, show b + BitVec.ofNat 64 (4 * 0) = b by simp, List.getD_cons_zero]; iexact H1
    | succ k =>
      rw [show b + BitVec.ofNat 64 (4 * (k + 1)) = b + BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * k) by
        apply BitVec.eq_of_toNat_eq; simp; omega]
      simp only [List.getD_cons_succ]
      iapply IH; ipureintro; simp at h; omega

theorem ic_code_instrs {p : Perm} (hx : p.x = true) : ∀ (C : List W) (B : Addr),
    bytesQ B .discard p (codeBytes C) ∗ cleanN B (codeBytes C).length ⊢
      □ ∀ n w, ⌜C[n]? = some w⌝ → instrAt (ipc B n) w
  | [], _ => by
    iintro _; imodintro; iintro %n %w %h; simp at h
  | w :: C, B => by
    rw [show codeBytes (w :: C) = bytesOf 4 w ++ codeBytes C by simp [codeBytes]]
    iintro ⟨H, #Hk⟩
    ihave ⟨#H1, #H2⟩ := (bytesQ_append _ _ B).1 $$ H
    rw [List.length_append, bytesOf_length]
    ihave ⟨#K1, #K2⟩ := cleanN_add 4 B _ $$ Hk
    ihave #IH := ic_code_instrs hx C _ $$ [H2 K2]
    · iframe H2 K2
    imodintro; iintro %n %w' %h
    cases n with
    | zero =>
      simp at h; subst h
      unfold instrAt; iexists p
      isplitr; · ipureintro; exact hx
      rw [show ipc B 0 = B by simp]
      isplitr
      · rw [ptsN_eq_bytes]; iexact H1
      · iexact K1
    | succ n =>
      rw [show ipc B (n + 1) = ipc (B + BitVec.ofNat 64 4) n by
        simp only [ipc]; apply BitVec.eq_of_toNat_eq; simp; omega]
      iapply IH; ipureintro; simpa using h
/-- Executable bytes (in user memory away from the CLINT) holding `C`, coherent with the
instruction cache, are JIT code. -/
theorem ic_codeAt_intro {p : Perm} {B : Addr} (hx : p.x = true) (C : List W) (rest : List Byte)
    (hB : B.toNat % 4 = 0) (hr : B.toNat + 4 * C.length ≤ 2 ^ 47)
    (hcl : B.toNat + 4 * C.length ≤ 0x2000000 ∨ 0x20C0000 ≤ B.toNat) :
    bytesQ B .discard p (codeBytes C ++ rest) ∗ cleanN B (codeBytes C ++ rest).length ⊢ codeAt B C := by
  iintro ⟨H, #Hk⟩
  ihave ⟨#H, -⟩ := (bytesQ_append _ _ B).1 $$ H
  rw [List.length_append]
  ihave ⟨#Hk, -⟩ := cleanN_add _ B _ $$ Hk
  ihave #Hi := ic_code_instrs hx C B $$ [H Hk]
  · iframe H Hk
  unfold codeAt
  isplit
  · ipureintro; intro n hn
    simp only [ipc, TextPC, DataAddr]
    have h4 : (B + BitVec.ofNat 64 (4 * n)).toNat = B.toNat + 4 * n := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod, h4]; simp; omega, ?_⟩
    rcases hcl with h | h
    · left; constructor <;> bv_omega
    · right; constructor <;> bv_omega
  · iexact Hi

omit G in
theorem ic_off_pos {v : Int} (h : 0 ≤ v) (h2 : v < 2 ^ 28) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.ofInt 64 v) <<< 2#5)))) = icOff v := by
  unfold icOff; rw [if_pos h]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [show (4 : Int) * (m : Int) = ((4 * m : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast,
    BitVec.ofInt_natCast]
  have e2 : ∀ w : BitVec 64, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 w <<< 2#5)))) = BitVec.extractLsb' 0 32 w <<< 2 := by
    intro w; bv_decide
  rw [e2]; apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; omega

/-- The registers the `pc_map` loop writes. -/
def icL : List Nat := [9, 11, 12, 13, 14, 15]

set_option maxHeartbeats 16000000 in
/-- `install_code+0xec`: the loop filling the `pc_map` of the `JitCode`. -/
theorem ic_offs {f : Nat → BitVec 64} {Φ : Byte → IP} {fp pm tab : Addr} {P : List Int} {n : Nat}
    (hP : P.length = n) (hn : n < 2 ^ 28) (hv : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28)
    (hpm : pm.toNat % 4 = 0) (htab : tab.toNat % 4 = 0) (hfp : fp.toNat % 4 = 0) :
    ∀ (k : Nat) (x : Nat → BitVec 64), k < n → x 0 = 0 → x 10 = fp →
      x 14 = pm + BitVec.ofNat 64 (4 * k) → x 9 = BitVec.ofNat 64 k → x 15 = tab + BitVec.ofNat 64 (4 * k) →
      ⊢ textCode -∗ □ ptsN (fp + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 n) -∗
        bytesAt pm rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        bytesAt tab rwPerm (codeBytes (icOffs P k) ++ List.replicate (4 * (n - k)) 0) -∗
        (∀ x', ⌜Clobbers x x' icL⌝ -∗ bytesAt pm rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
          bytesAt tab rwPerm (codeBytes (icOffs P n)) -∗ WP (AExpr.run ⟨&install_code+0x118#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&install_code+0xec#64, x, f⟩) {{ Φ }}
  | k, x, hk, x0, xfp, x14, xk, x15 => by
    iintro #Hc #Hn Hpm Htab K
    have hkP : k < P.length := by omega
    have hg : P.getD k (-1) = P[k] := by simp [List.getD_eq_getElem?_getD, hkP]
    have hvk : -2 ^ 31 ≤ P.getD k (-1) ∧ P.getD k (-1) < 2 ^ 28 := by rw [hg]; exact hv _ (List.getElem_mem hkP)
    ihave ⟨Hw, Hpb⟩ := gf_code_rd0 (P.map (BitVec.ofInt 32)) pm k (BitVec.ofInt 32 (P.getD k (-1)))
      (by simp [List.getD_eq_getElem?_getD, hkP]) $$ Hpm
    ihave ⟨⟨%v0, Ho⟩, Htb⟩ := code_ext (icOffs P k) (List.replicate (4 * (n - k)) 0) tab (by simp; omega) $$ Htab
    rinit x
    sl_step Hc
    all_goals try (rw [x14]; done)
    rw [ic_sext_ofInt (by omega) (by omega)]
    sl_steps Hc
    sl_step Hc
    have hs : (BitVec.ofInt 64 (P.getD k (-1))).slt 0 = decide (P.getD k (-1) < 0) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact gf_slt_ofInt0 hvk.1 (by omega)
    rw [hs]
    by_cases hneg : P.getD k (-1) < 0
    · rw [if_pos (decide_eq_true hneg)]
      sl_step Hc with Ho
      all_goals try (simp [updX, x15, icOffs_length]; done)
      ihave Hn1 := Hn
      sl_step Hc with Hn1
      all_goals try (simp [updX, xfp]; done)
      all_goals try (simp [updX, xfp]; bv_omega)
      sl_steps Hc
      sl_step Hc
      rw [xk, addiw1 k (by omega), sext_ofNat (show n < 2 ^ 31 by omega), slt_ofNat64 (a := k + 1) (b := n) (by omega) (by omega)]
      ihave Htab := Htb $$ Ho
      ihave Hpm := Hpb $$ Hw
      rw [show (4294967295#32 : BitVec 32) = icOff (P.getD k (-1)) by
          unfold icOff; rw [if_neg (by omega)]; decide,
        ← icOffs_succ, show List.drop 4 (List.replicate (4 * (n - k)) 0) = List.replicate (4 * (n - (k + 1))) (0 : Byte)
          by simp; omega]
      sl_regs z hz
      rcarry hz
      have hcz : Clobbers x z icL := Clobbers.mono hclT (by decide)
      by_cases hk1 : k + 1 < n
      · rw [if_pos (by simp [hk1])]
        iapply ic_offs (f := f) (Φ := Φ) hP hn hv hpm htab hfp (k + 1) z hk1 x0 xfp (by rw [x14]; bv_omega) (by rw [xk])
          (by rw [x15]; bv_omega) $$ Hc Hn Hpm Htab
        iintro %y' %hc'
        iapply K $$ %y' %(Clobbers.trans hcz hc')
      · rw [if_neg (by simp [hk1])]
        iapply K $$ %z %hcz Hpm
        rw [show k + 1 = n by omega]; simp; iexact Htab
    · rw [if_neg (by simpa using hneg)]
      sl_step Hc
      sl_step Hc with Ho
      all_goals try (simp [updX, x15, icOffs_length]; done)
      ihave Hn1 := Hn
      sl_step Hc with Hn1
      all_goals try (simp [updX, xfp]; done)
      all_goals try (simp [updX, xfp]; bv_omega)
      sl_steps Hc
      sl_step Hc
      rw [xk, addiw1 k (by omega), sext_ofNat (show n < 2 ^ 31 by omega), slt_ofNat64 (a := k + 1) (b := n) (by omega) (by omega)]
      ihave Htab := Htb $$ Ho
      ihave Hpm := Hpb $$ Hw
      rw [ic_off_pos (by omega) hvk.2,
        ← icOffs_succ, show List.drop 4 (List.replicate (4 * (n - k)) 0) = List.replicate (4 * (n - (k + 1))) (0 : Byte)
          by simp; omega]
      sl_regs z hz
      rcarry hz
      have hcz : Clobbers x z icL := Clobbers.mono hclT (by decide)
      by_cases hk1 : k + 1 < n
      · rw [if_pos (by simp [hk1])]
        iapply ic_offs (f := f) (Φ := Φ) hP hn hv hpm htab hfp (k + 1) z hk1 x0 xfp (by rw [x14]; bv_omega) (by rw [xk])
          (by rw [x15]; bv_omega) $$ Hc Hn Hpm Htab
        iintro %y' %hc'
        iapply K $$ %y' %(Clobbers.trans hcz hc')
      · rw [if_neg (by simp [hk1])]
        iapply K $$ %z %hcz Hpm
        rw [show k + 1 = n by omega]; simp; iexact Htab
  termination_by k _ _ _ _ _ _ _ => n - k

theorem ic_slots {s : Addr} {w0 w1 w2 w3 w4 w5 : BitVec (8 * 8)} :
    slots (s - 192#64) 18 ∗ ptsN (s - 48#64) (.own 1) rwPerm 8 w0 ∗ ptsN (s - 48#64 + 8) (.own 1) rwPerm 8 w1 ∗
      ptsN (s - 48#64 + 8 + 8) (.own 1) rwPerm 8 w2 ∗ ptsN (s - 48#64 + 8 + 8 + 8) (.own 1) rwPerm 8 w3 ∗
      ptsN (s - 48#64 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w4 ∗
      ptsN (s - 48#64 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w5 ⊢ slots (s - 192#64) 24 := by
  iintro ⟨Hs, F0, F1, F2, F3, F4, F5⟩
  iapply (slots_split (a := s - 192#64) (b := s - 48#64) 18 6 (by bv_omega)).2
  isplitl [Hs]; · iexact Hs
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iexact F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iexact F3
  iapply slots_succ.2; isplitl [F4]; · iexists _; iexact F4
  iapply slots_succ.2; isplitl [F5]; · iexists _; iexact F5
  simp only [slots]; iempintro

theorem ic_codeRd (C : List W) (rest : List Byte) (B : Addr) :
    bytesQ B .discard (Perm.ofProt 5#64) (codeBytes C ++ rest) ⊢ codeRd B C := by
  iintro H
  ihave ⟨#H, -⟩ := (bytesQ_append _ _ B).1 $$ H
  ihave #Hp := ic_code_ptsQ C B $$ H
  unfold codeRd
  iexact Hp

/-- What `install_code` returns: `NULL`, or a `JitCode` with the code `C` and the `pc_map` of `P`. -/
def icRes (r : Addr) (C : List W) (P : List Int) (n : Nat) : IP :=
  iprop(⌜r = 0⌝ ∨ ∃ mem tab : Addr, ⌜r.toNat % 8 = 0 ∧ tab.toNat % 4 = 0 ∧ mem.toNat % 4 = 0⌝ ∗
    ptsN r .discard rwPerm 8 mem ∗ ptsN (r + 16#64) .discard rwPerm 8 tab ∗ codeAt mem C ∗ codeRd mem C ∗
    □ (∀ pc, ⌜pc < n⌝ → ptsN (tab + BitVec.ofNat 64 (4 * pc)) .discard rwPerm 4 (icOff (P.getD pc (-1)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem w_installCode {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pr : Perm} {j fp b pmA : Addr}
    {C : List W} {rest : List Byte} {P : List Int} {n : Nat}
    (hx0 : y 0 = 0) (hgp : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hsp' : 192 ≤ (y 2).toNat)
    (h10 : y 10 = j) (hj : j.toNat % 8 = 0) (hpr : pr.r = true) (hfp : fp.toNat % 4 = 0) (hpm : pmA.toNat % 4 = 0)
    (hC : 0 < C.length) (hC2 : C.length < 2 ^ 28)
    (hP : P.length = n) (h1 : 1 ≤ n) (hn : n < 2 ^ 28) (hv : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pr -∗ □ Φ 1 -∗ □ ptsN (fp + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 n) -∗
      slots (y 2 - 192#64) 24 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      ptsN j (.own 1) rwPerm 8 fp -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗ ptsN (j + 24#64) (.own 1) rwPerm 8 pmA -∗
      bytesAt b rwPerm (codeBytes C ++ rest) -∗ bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ icRes (y' 10) C P n -∗
        slots (y 2 - 192#64) 24 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
        ptsN j (.own 1) rwPerm 8 fp -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗ ptsN (j + 24#64) (.own 1) rwPerm 8 pmA -∗
        bytesAt b rwPerm (codeBytes C ++ rest) -∗ bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗
        WP (AExpr.run ⟨y 1 &&& ~~~1#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&install_code#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hn Hs Hos HS He HA J0 J8 J16 J24 Hb Hpm K
  ihave ⟨Hs, Hf⟩ := (slots_split (a := y 2 - 192#64) (b := y 2 - 48#64) 18 6 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z1 hz1
  rcarry hz1
  rw [ic_pg hC2] at r11 r8
  have hpg : 4096 ≤ pageUp (4 * C.length) ∧ 4 * C.length ≤ pageUp (4 * C.length) ∧
      pageUp (4 * C.length) < 2 ^ 31 ∧ pageUp (4 * C.length) % 4096 = 0 := by
    simp only [pageUp, pageSize]; omega
  iapply mmap_spec z1 f os hx0 hgp h10 (by rw [r11]; simp; omega) (by rw [r13]; rfl) r14 r15 Φ $$ Hc Hos He
  iintro %v %L %z2 %⟨hcl2, h2v, hv⟩ Hm Hos He
  rw [r11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    pageUp_of_aligned (by simp only [pageSize]; exact hpg.2.2.2)] at hv
  rw [r12, ofProt_rw]
  rcarry hcl2
  have s9 : z2 9 = y 9 := hclT 9 (by decide)
  have s18 : z2 18 = y 18 := hclT 18 (by decide)
  simp only [BitVec.reduceNot, BitVec.reduceAnd]
  sl_step Hc
  sl_step Hc
  rcases hv with ⟨rfl, rfl⟩ | ⟨hok, hL⟩
  · rw [if_pos (by rw [h2v]; rfl)]
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z3 hz3
    rcarry hz3
    have hret : Clobbers y z3 callerSaved := by rret
    iclear Hm
    iapply K $$ %z3 %hret [] [Hs F0 F1 F2 F3 F4 F5] Hos HS He HA J0 J8 J16 J24 Hb Hpm
    · unfold icRes; ileft; ipureintro; rfacts
    · iapply ic_slots; iframe
  have hvL : v.toNat % 4096 = 0 ∧ v.toNat + L ≤ 2 ^ 47 ∧
      (v.toNat + L ≤ 0x2000000 ∨ 0x20C0000 ≤ v.toNat) := by
    obtain ⟨h1, h2, h3⟩ := hok
    simp [Sys.pageAligned, pageSize, Sys.userTop, Mem.clintBase, Mem.clintSize] at h1 h2 h3
    exact ⟨h1, h2, by omega⟩
  subst hL
  rw [if_neg (by rw [h2v]; intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
  ihave ⟨Hm1, Hm2⟩ := bytesAt_zeros_split v (m := 4 * C.length) (n := pageUp (4 * C.length)) (by omega) $$ Hm
  ihave ⟨Hb1, Hb2⟩ := (bytesQ_append (codeBytes C) rest b).1 $$ Hb
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z3 hz3
  rcarry hz3
  rw [ic_sl4 hC2] at r12
  have e3 : z3 10 = v ∧ z3 11 = b := ⟨by rfacts, by rfacts⟩
  ihave Hb1 := bytesAt_mv (b := z3 11) e3.2.symm $$ Hb1
  ihave Hm1 := bytesAt_mv (b := z3 10) e3.1.symm $$ Hm1
  iapply memcpy_spec z3 f (.own 1) rwPerm rwPerm rfl rfl rfl (codeBytes C) _ (by simp [codeBytes_length])
    (by rw [codeBytes_length]; omega) (by rw [r12, codeBytes_length]) hx0 Φ $$ Hc Hb1 Hm1
  iintro Hb1 Hm1 %z4 %hcl4
  rw [e3.1, e3.2]
  rcarry hcl4
  simp only [BitVec.reduceNot, BitVec.reduceAnd]
  ihave Hm := (bytesQ_append (codeBytes C) (List.replicate (pageUp (4 * C.length) - 4 * C.length) 0) v).2
    $$ [Hm1 Hm2]
  · rw [codeBytes_length]; iframe Hm1 Hm2
  ihave Hb := (bytesQ_append (codeBytes C) rest b).2 $$ [Hb1 Hb2]
  · iframe Hb1 Hb2
  sl_steps Hc
  sl_step Hc
  sl_regs z5 hz5
  rcarry hz5
  ihave Hm := bytesAt_mv (b := z5 10) h2v.symm $$ Hm
  have hlen5 : (codeBytes C ++ List.replicate (pageUp (4 * C.length) - 4 * C.length) 0).length = (z5 11).toNat := by
    rw [r11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp [codeBytes_length]; omega
  iapply mprotect_spec z5 f os rwPerm _ hx0 hgp
    (by rw [h2v]; simp [Sys.pageAligned, pageSize]; exact hvL.1) hlen5
    (by simp [codeBytes_length, pageSize]; rw [show 4 * C.length + (pageUp (4 * C.length) - 4 * C.length) =
      pageUp (4 * C.length) by omega]; exact hpg.2.2.2)
    Φ $$ Hc Hos He Hm
  iintro %p' %z6 %⟨hcl6, h6⟩ Hm Hos He
  rw [h2v]; rw [r12] at h6
  rcarry hcl6
  simp only [BitVec.reduceNot, BitVec.reduceAnd]
  sl_step Hc
  rcases h6 with ⟨h6, rfl⟩ | ⟨h6, rfl⟩
  · rw [if_pos (by rw [h6]; decide)]
    sl_steps Hc
    sl_step Hc
    sl_regs z7 hz7
    rcarry hz7
    ihave Hm := bytesAt_mv (b := z7 10) h6.symm $$ Hm
    have hlen7 : (codeBytes C ++ List.replicate (pageUp (4 * C.length) - 4 * C.length) 0).length = (z7 11).toNat := by
      rw [r11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp [codeBytes_length]; omega
    iapply munmap_spec z7 f os rwPerm _ hx0 hgp
      (by rw [h6]; simp [Sys.pageAligned, pageSize]; exact hvL.1) hlen7
      (by simp [codeBytes_length, pageSize]; rw [show 4 * C.length + (pageUp (4 * C.length) - 4 * C.length) =
        pageUp (4 * C.length) by omega]; exact hpg.2.2.2) Φ $$ Hc Hos He Hm
    iintro %bs' %z8 %⟨hcl8, -⟩ - Hos He
    rcarry hcl8
    simp only [BitVec.reduceNot, BitVec.reduceAnd]
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z9 hz9
    rcarry hz9
    have hret : Clobbers y z9 callerSaved := by rret
    iapply K $$ %z9 %hret [] [Hs F0 F1 F2 F3 F4 F5] Hos HS He HA J0 J8 J16 J24 Hb Hpm
    · unfold icRes; ileft; ipureintro; rfacts
    · iapply ic_slots; iframe
  rw [if_neg (by rw [h6]; decide)]
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z7 hz7
  rcarry hz7
  iapply flush_icache_spec z7 f os hx0 hgp (by decide) Φ $$ Hc Hos He Hm
  iintro %z8 %hcl8 Hr Hos He
  rcarry hcl8
  simp only [BitVec.reduceNot, BitVec.reduceAnd]
  sl_step Hc
  sl_step Hc
  icases Hr with (⟨%h8, Hm⟩ | ⟨%h8, #Hm, #Hk⟩)
  · -- the kernel did not flush the instruction cache: give the code up
    rw [if_pos (by rfacts <;> (try rw [h8]) <;> decide)]
    sl_steps Hc
    sl_step Hc
    sl_regs z9 hz9
    rcarry hz9
    have e9 : z9 10 = v := by rfacts
    ihave Hm := bytesAt_mv (b := z9 10) e9.symm $$ Hm
    have hlen9 : (codeBytes C ++ List.replicate (pageUp (4 * C.length) - 4 * C.length) 0).length = (z9 11).toNat := by
      rw [r11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp [codeBytes_length]; omega
    iapply munmap_spec z9 f os _ _ hx0 hgp
      (by rw [e9]; simp [Sys.pageAligned, pageSize]; exact hvL.1) hlen9
      (by simp [codeBytes_length, pageSize]; rw [show 4 * C.length + (pageUp (4 * C.length) - 4 * C.length) =
        pageUp (4 * C.length) by omega]; exact hpg.2.2.2) Φ $$ Hc Hos He Hm
    iintro %bs' %z10 %⟨hcl10, -⟩ - Hos He
    rcarry hcl10
    simp only [BitVec.reduceNot, BitVec.reduceAnd]
    sl_steps Hc
    all_goals try bv_omega
    sl_step Hc
    sl_regs z11 hz11
    rcarry hz11
    have hret : Clobbers y z11 callerSaved := by rret
    iapply K $$ %z11 %hret [] [Hs F0 F1 F2 F3 F4 F5] Hos HS He HA J0 J8 J16 J24 Hb Hpm
    · unfold icRes; ileft; ipureintro; rfacts
    · iapply ic_slots; iframe
  rw [if_neg (by rfacts <;> (try rw [h8]) <;> decide)]
  ihave #Hcode := ic_codeAt_intro (p := Perm.ofProt 5#64) (B := v) (by decide) C
    (List.replicate (pageUp (4 * C.length) - 4 * C.length) 0) (by omega) (by omega) (by omega) $$ [Hm Hk]
  · iframe Hm Hk
  ihave #Hrd := ic_codeRd C _ v $$ Hm
  sl_step Hc
  sl_step Hc
  sl_regs z9 hz9
  rcarry hz9
  iapply xmalloc_spec (x := z9) (f := f) (os := os) (Φ := Φ) (pm := pr) hx0 hgp
    (by rw [r2]; bv_omega) hpr $$ Hc HR HΦ [Hs] Hos HS He HA
  · iapply slots_mv (by rw [r2]; try bv_omega) $$ Hs
  unfold xmK
  iintro %z10 %hc10 Hj HA Hs Hos HS He
  have e10 : xmSize (z9 10) = 32 := by rfacts; rfl
  rw [e10]
  rcarry hc10
  ihave ⟨%hm, -, -, Hj⟩ := mblock_eq.1 $$ Hj
  ihave ⟨Hj0, Hj⟩ := bytesAt_zeros_split (z10 10) (m := 8) (n := 32) (by omega) $$ Hj
  ihave ⟨Hj8, Hj⟩ := bytesAt_zeros_split _ (m := 8) (n := 32 - 8) (by omega) $$ Hj
  ihave ⟨Hj16, Hj⟩ := bytesAt_zeros_split _ (m := 8) (n := 32 - 8 - 8) (by omega) $$ Hj
  ihave ⟨Hj24, -⟩ := bytesAt_zeros_split _ (m := 4) (n := 32 - 8 - 8 - 8) (by omega) $$ Hj
  ihave ⟨%w0, Hj0⟩ := ic_zpts _ _ $$ Hj0
  ihave ⟨%w8, Hj8⟩ := ic_zpts _ _ $$ Hj8
  ihave ⟨%w16, Hj16⟩ := ic_zpts _ _ $$ Hj16
  ihave ⟨%w24, Hj24⟩ := ic_zpts _ _ $$ Hj24
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave Hn1 := Hn
  sl_step Hc with Hn1
  all_goals try (rfacts; done)
  all_goals try (rfacts; bv_omega)
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z11 hz11
  rcarry hz11
  iapply xmalloc_spec (x := z11) (f := f) (os := os) (Φ := Φ) (pm := pr) hx0 hgp
    (by rw [r2]; bv_omega) hpr $$ Hc HR HΦ [Hs] Hos HS He HA
  · iapply slots_mv (by rw [r2]; try bv_omega) $$ Hs
  unfold xmK
  iintro %z12 %hc12 Ht HA Hs Hos HS He
  have e12 : xmSize (z11 10) = 4 * n := by rw [r10]; exact ic_xm_sz h1 (by omega)
  rw [e12]
  rcarry hc12
  ihave ⟨%hm2, -, -, Ht⟩ := mblock_eq.1 $$ Ht
  iclear Hn1
  sl_step Hc
  sl_step Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  ihave Hn2 := Hn
  sl_step Hc with Hn2
  all_goals try (rfacts; done)
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  rw [sext_ofNat (show n < 2 ^ 31 by omega), show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    slt_ofNat64 (a := 0) (b := n) (by omega) (by omega), if_neg (by simp; omega)]
  sl_steps Hc
  sl_regs z13 hz13
  rcarry hz13
  iapply ic_offs (f := f) (Φ := Φ) (tab := z12 10) hP hn hv hpm (by omega) hfp 0 z13 (by omega) (by rfacts)
    (by rfacts) (by rfacts <;> simp) (by rfacts <;> rfl) (by rfacts <;> simp) $$ Hc Hn Hpm [Ht]
  · simp [icOffs, codeBytes]; iexact Ht
  iintro %z14 %hcl14 Hpm Ht
  rcarry hcl14
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z15 hz15
  rcarry hz15
  have hret : Clobbers y z15 callerSaved := by rret
  have e18 : z10 18 = v := by rfacts
  rw [e18]
  imod ptsN_persist _ _ _ _ $$ Hj0 with #Hj0
  imod ptsN_persist _ _ _ _ $$ Hj16 with #Hj16
  imod bytesQ_persist _ _ _ $$ Ht with #Ht
  ihave #Hpc := ic_code_ptsQ _ _ $$ Ht
  iapply K $$ %z15 %hret [] [Hs F0 F1 F2 F3 F4 F5] Hos HS He HA J0 J8 J16 J24 Hb Hpm
  · unfold icRes; iright; iexists v, z12 10; rw [r10]
    isplitr; · ipureintro; omega
    isplitr; · iexact Hj0
    isplitr; · iapply ptsN_mv (by bv_omega) $$ Hj16
    isplitr; · iexact Hcode
    isplitr; · iexact Hrd
    imodintro; iintro %pc %hpc
    ihave H := Hpc $$ %pc %(by rw [icOffs_length]; omega)
    rw [icOffs_getD P hpc]; iexact H
  · iapply ic_slots; iframe
    iapply slots_mv (by bv_omega) $$ Hs

end SafeJIT.Jit
