import SafeJIT.Jit.GStep

/-! # `gen_prologue`: the entry point, deopt exit and epilogue -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The `saved` table of `gen_prologue` (the registers it saves). -/
def gSvTbl (k : Nat) : BitVec 32 := BitVec.ofNat 32 (savedRegs.getD k 0)

theorem gSvTbl_img : (postText.drop 10632).take (tblB gSvTbl 13).length = tblB gSvTbl 13 := by
  decide +kernel

/-- The first `k` words of `saveCode 0 savedRegs`. -/
def gSvW (k : Nat) : List W := (List.range k).map fun k => wSD (savedRegs.getD k 0) SP (k * 8)
/-- The first `k` words of `restoreCode 0 savedRegs`. -/
def gRsW (k : Nat) : List W := (List.range k).map fun k => wLD (savedRegs.getD k 0) SP (k * 8)

theorem gSvW_13 : gSvW 13 = saveCode 0 savedRegs := by decide
theorem gRsW_13 : gRsW 13 = restoreCode 0 savedRegs := by decide

theorem gSvW_succ (k : Nat) : gSvW (k + 1) = gSvW k ++ [wSD (savedRegs.getD k 0) SP (k * 8)] := by
  simp [gSvW, List.range_succ]
theorem gRsW_succ (k : Nat) : gRsW (k + 1) = gRsW k ++ [wLD (savedRegs.getD k 0) SP (k * 8)] := by
  simp [gRsW, List.range_succ]

/-- The state after `genPrologue`. -/
def gProState (i : JIn) (s : JS) : JS :=
  { s with buf := s.buf ++ (proCode i ++ deoptCode i ++ epiCode), deoptExit := s.buf.length + (proCode i).length,
           epilogue := s.buf.length + (proCode i).length + (nlr i + 3) }

theorem genPrologue_exec (i : JIn) (s : JS) : exec genPrologue i s = ((), gProState i s) := by
  have hs : ∀ r ∈ savedRegs, r < 32 := by decide
  have r1 := toInt_range INT_BOX; have r2 := toInt_range V_FALSE
  have r3 := toInt_range i.helpers; have r4 := toInt_range i.globals
  simp only [genPrologue, exec_bind, exec_read, exec_len, exec_modify,
    ADDI_eq _ (show SP < 32 by decide) (show SP < 32 by decide),
    ADDI_eq _ (show S5 < 32 by decide) (show A0 < 32 by decide),
    ADDI_eq _ (show A0 < 32 by decide) (show ZERO < 32 by decide),
    ADDI_eq _ (show SP < 32 by decide) (show SP < 32 by decide),
    LD_eq _ (show S1 < 32 by decide) (show A0 < 32 by decide),
    SW_eq _ (show T0 < 32 by decide) (show S5 < 32 by decide),
    SW_eq _ (show T1 < 32 by decide) (show S5 < 32 by decide),
    JALR_eq _ (show ZERO < 32 by decide) (show A1 < 32 by decide),
    JALR_eq _ (show ZERO < 32 by decide) (show RA < 32 by decide),
    exec_put, exec_fillLocals, exec_spillLocals, exec_saveRegs _ _ hs, exec_restoreRegs _ _ hs,
    exec_LI (show S2 < 32 by decide) _ r1.1 r1.2, exec_LI (show S3 < 32 by decide) _ r2.1 r2.2,
    exec_LI (show S4 < 32 by decide) TAG_INT (by decide) (by decide),
    exec_LI (show S6 < 32 by decide) _ r3.1 r3.2, exec_LI (show S7 < 32 by decide) _ r4.1 r4.2]
  simp [gProState, proCode, proCode0, deoptCode, epiCode]
  exact ⟨by decide, by omega⟩

theorem gSv_word : ∀ k, k < 13 → BitVec.setWidth 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32
        (BitVec.signExtend 64
                (BitVec.extractLsb' 0 32
                    (BitVec.signExtend 64 ((BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (8 * k))).sshiftRight 5)) <<<
                  25#5) |||
              BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (gSvTbl k)) <<< 20#5) |||
            BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (8 * k)) <<< 7#5) &&& 3968#64 |||
          77859#64))) = wSD (savedRegs.getD k 0) SP (k * 8) := by decide +kernel

theorem gSv_cnt : ∀ k, k < 13 → BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (8 * k) + 8#64)) =
    BitVec.ofNat 64 (8 * (k + 1)) := by decide +kernel

/-- The registers the prologue loops may change. -/
def proT : List Nat := [1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23, 28, 29, 30, 31]
def proS : List Nat := [1, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 23, 28, 29, 30, 31]

variable [G : EngineGS] [GDeps]

/-- `deopt_exit` (`k = 48`) or `epilogue` (`k = 52`) of `struct J`, next to the buffer length. -/
theorem gW_setDe {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      ptsN (e.j + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.deoptExit) ∗
      (∀ v, ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        ptsN (e.j + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 v) -∗ gW e n sp { s with deoptExit := v }) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore jDE
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, ⟨HD, HE⟩, HB, %hTL⟩
  ihave ⟨Hlen, HJk⟩ := jBuf_len e.j _ $$ HJ
  iframe Hlen HD
  iintro %v Hlen HD
  ihave HJ := HJk $$ Hlen
  iapply gW_close
  unfold gR jCore jDE
  iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HE HB

theorem gW_setEp {e : GEnv} {n : Nat} {sp : Addr} {s : JS} :
    gW e n sp s ⊢ ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      ptsN (e.j + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.epilogue) ∗
      (∀ v, ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        ptsN (e.j + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 v) -∗ gW e n sp { s with epilogue := v }) := by
  iintro HW
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore jDE
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, ⟨HD, HE⟩, HB, %hTL⟩
  ihave ⟨Hlen, HJk⟩ := jBuf_len e.j _ $$ HJ
  iframe Hlen HE
  iintro %v Hlen HE
  ihave HJ := HJk $$ Hlen
  iapply gW_close
  unfold gR jCore jDE
  iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HE HB

set_option maxHeartbeats 16000000 in
/-- An iteration of the loop at `gen_prologue+0x60`, emitting `sd r, 8k(sp)`. -/
theorem pro_save1 {e : GEnv} {Φ : Byte → IP} {N : Nat} {f x : Nat → BitVec 64} {s : JS} {k : Nat}
    (hk : k < 13) (hN : 24 ≤ N) (hN' : N < 2 ^ 60)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (x18 : x 18 = e.j)
    (x8 : x 8 = BitVec.ofNat 64 (8 * k)) (x23 : x 23 = &saved#64 + BitVec.ofNat 64 (4 * k))
    (x20 : x 20 = 0xf80#64) (x19 : x 19 = 0x13023#64) (x21 : x 21 = 104#64)
    (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e N (x 2) s -∗
      (∀ x', ⌜Clobbers x x' proS ∧ x' 8 = BitVec.ofNat 64 (8 * (k + 1)) ∧
          x' 23 = &saved#64 + BitVec.ofNat 64 (4 * (k + 1))⌝ -∗
        gW e N (x 2) { s with buf := s.buf ++ [wSD (savedRegs.getD k 0) SP (k * 8)] } -∗
        WP (AExpr.run ⟨if k + 1 < 13 then &gen_prologue+0x60#64 else &gen_prologue+0x9c#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_prologue+0x60#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave HI := gRo_img $$ Hfi
  ihave HT := roImg_bytes (pm := e.pm) 10632 _ gSvTbl_img (by decide) $$ HI
  have hpmr := e.hpm
  ihave ⟨#Ht, -⟩ := tbl_rd _ 13 k hk (&_etext#64 + BitVec.ofNat 64 10632)
    (&saved#64 + BitVec.ofNat 64 (4 * k)) (by bv_omega) $$ HT
  rinit x
  sl_step Hc with Ht
  all_goals try (rfacts <;> bv_omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hw : (z 11).setWidth 32 = wSD (savedRegs.getD k 0) SP (k * 8) := by rw [r11]; exact gSv_word k hk
  have hz2 : z 2 = x 2 := hclT 2 (by decide)
  have hp := w_put (e := e) (Φ := Φ) (n := N) (y := z) (f := f) (s := s) hN hN'
    ⟨x0, x3, by rw [hz2]; exact hsp, r10⟩ hl
  unfold GSpec gP at hp
  rw [hw, hz2] at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iexact HW
  iintro %y1 %⟨hcl, -⟩ HW
  clear hp
  rcarry hcl
  have e8 : y1 8 = BitVec.ofNat 64 (8 * (k + 1)) := by rw [x8]; exact gSv_cnt k hk
  sl_step Hc
  sl_step Hc
  have eif : (if ¬y1 8 = y1 21 then (&gen_prologue+0x60#64 : BitVec 64) else &gen_prologue+0x9c#64) =
      (if k + 1 < 13 then &gen_prologue+0x60#64 else &gen_prologue+0x9c#64) := by
    rw [e8, x21]
    by_cases hk1 : k + 1 < 13
    · rw [if_pos hk1, if_pos (by bv_omega)]
    · rw [if_neg hk1, if_neg (by simp only [Decidable.not_not]; bv_omega)]
  rw [eif]
  sl_regs z2 hz2
  rcarry hz2
  iapply K $$ %z2 %⟨by unfold proS; rret, by rfacts; exact gSv_cnt k hk, by rfacts; bv_omega⟩
  rw [exec_put]
  iexact HW

set_option maxHeartbeats 8000000 in
/-- The loop at `gen_prologue+0x60` from register `k`. -/
theorem pro_save {e : GEnv} {Φ : Byte → IP} {N : Nat} {f : Nat → BitVec 64} {s0 : JS}
    (hN : 24 ≤ N) (hN' : N < 2 ^ 60) (hl : s0.buf.length + 13 < 2 ^ 28) :
    ∀ (m k : Nat) (x : Nat → BitVec 64), k + m = 13 → 0 < m →
    x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → x 18 = e.j →
    x 8 = BitVec.ofNat 64 (8 * k) → x 23 = &saved#64 + BitVec.ofNat 64 (4 * k) →
    x 20 = 0xf80#64 → x 19 = 0x13023#64 → x 21 = 104#64 →
    ⊢ gP e Φ -∗ gW e N (x 2) { s0 with buf := s0.buf ++ gSvW k } -∗
      (∀ x', ⌜Clobbers x x' proS⌝ -∗ gW e N (x 2) { s0 with buf := s0.buf ++ gSvW 13 } -∗
        WP (AExpr.run ⟨&gen_prologue+0x9c#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_prologue+0x60#64, x, f⟩) {{ Φ }} := by
  intro m
  induction m with
  | zero => intro k x _ h; omega
  | succ m ih =>
  intro k x hk _ x0 x3 hsp x18 x8 x23 x20 x19 x21
  iintro #HP HW K
  iapply pro_save1 (k := k) (by omega) hN hN' x0 x3 hsp x18 x8 x23 x20 x19 x21
    (by simp [gSvW]; omega) $$ HP HW
  iintro %x' %⟨hc, h8, h23⟩ HW
  have hs' : { { s0 with buf := s0.buf ++ gSvW k } with buf := s0.buf ++ gSvW k ++ [wSD (savedRegs.getD k 0) SP (k * 8)] } =
      { s0 with buf := s0.buf ++ gSvW (k + 1) } := by simp [gSvW_succ]
  rw [hs']
  have e2 : x' 2 = x 2 := hc 2 (by decide)
  by_cases hk1 : k + 1 < 13
  · rw [if_pos hk1]
    iapply ih (k + 1) x' (by omega) (by omega) (by rw [hc 0 (by decide)]; exact x0)
      (by rw [hc 3 (by decide)]; exact x3) (by rw [e2]; exact hsp) (by rw [hc 18 (by decide)]; exact x18) h8 h23
      (by rw [hc 20 (by decide)]; exact x20) (by rw [hc 19 (by decide)]; exact x19)
      (by rw [hc 21 (by decide)]; exact x21) $$ HP [HW]
    · rw [e2]; iexact HW
    iintro %x'' %hc' HW
    rw [e2]
    iapply K $$ %x'' %(fun r hr => (hc' r hr).trans (hc r hr)) HW
  · rw [if_neg hk1, show k + 1 = 13 by omega]
    iapply K $$ %x' %hc HW

theorem gRs_word : ∀ k, k < 13 → BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.ofNat 64 (k * 8388608) ||| BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (gSvTbl k)) <<< 7#5) ||| 77827#64))) = wLD (savedRegs.getD k 0) SP (k * 8) := by
  decide +kernel

theorem gRs_cnt : ∀ k, k < 13 → BitVec.signExtend 64 (8388608#32 +
    BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (k * 8388608))) = BitVec.ofNat 64 ((k + 1) * 8388608) := by
  decide +kernel

set_option maxHeartbeats 16000000 in
/-- An iteration of the loop at `gen_prologue+0x190`, emitting `ld r, 8k(sp)`. -/
theorem pro_rest1 {e : GEnv} {Φ : Byte → IP} {N : Nat} {f x : Nat → BitVec 64} {s : JS} {k : Nat}
    (hk : k < 13) (hN : 24 ≤ N) (hN' : N < 2 ^ 60)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (x18 : x 18 = e.j)
    (x9 : x 9 = &saved#64 + BitVec.ofNat 64 (4 * k)) (x8 : x 8 = BitVec.ofNat 64 (k * 0x800000))
    (x19 : x 19 = 0x13003#64) (x20 : x 20 = 0x800000#64) (x21 : x 21 = &saved#64 + 52#64)
    (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e N (x 2) s -∗
      (∀ x', ⌜Clobbers x x' proT ∧ x' 8 = BitVec.ofNat 64 ((k + 1) * 0x800000) ∧
          x' 9 = &saved#64 + BitVec.ofNat 64 (4 * (k + 1))⌝ -∗
        gW e N (x 2) { s with buf := s.buf ++ [wLD (savedRegs.getD k 0) SP (k * 8)] } -∗
        WP (AExpr.run ⟨if k + 1 < 13 then &gen_prologue+0x190#64 else &gen_prologue+0x1b8#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_prologue+0x190#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  ihave HI := gRo_img $$ Hfi
  ihave HT := roImg_bytes (pm := e.pm) 10632 _ gSvTbl_img (by decide) $$ HI
  have hpmr := e.hpm
  ihave ⟨#Ht, -⟩ := tbl_rd _ 13 k hk (&_etext#64 + BitVec.ofNat 64 10632)
    (&saved#64 + BitVec.ofNat 64 (4 * k)) (by bv_omega) $$ HT
  rinit x
  sl_step Hc with Ht
  all_goals try (rfacts <;> bv_omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hw : (z 11).setWidth 32 = wLD (savedRegs.getD k 0) SP (k * 8) := by rw [r11]; exact gRs_word k hk
  have hz2 : z 2 = x 2 := hclT 2 (by decide)
  have hp := w_put (e := e) (Φ := Φ) (n := N) (y := z) (f := f) (s := s) hN hN'
    ⟨x0, x3, by rw [hz2]; exact hsp, r10⟩ hl
  unfold GSpec gP at hp
  rw [hw, hz2] at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iexact HW
  iintro %y1 %⟨hcl, -⟩ HW
  clear hp
  rcarry hcl
  sl_step Hc
  sl_regs z1 hz1
  rcarry hz1
  sl_step Hc
  have eif : (if ¬z1 21 = z1 9 then (&gen_prologue+0x190#64 : BitVec 64) else &gen_prologue+0x1b8#64) =
      (if k + 1 < 13 then &gen_prologue+0x190#64 else &gen_prologue+0x1b8#64) := by
    rfacts
    by_cases hk1 : k + 1 < 13
    · rw [if_pos hk1, if_pos (by bv_omega)]
    · rw [if_neg hk1, if_neg (by simp only [Decidable.not_not]; bv_omega)]
  rw [eif]
  sl_regs z2 hz2
  rcarry hz2
  iapply K $$ %z2 %⟨by unfold proT; rret, by rfacts; exact gRs_cnt k hk, by rfacts; bv_omega⟩
  rw [exec_put]
  iexact HW

set_option maxHeartbeats 8000000 in
/-- The loop at `gen_prologue+0x190` from register `k`. -/
theorem pro_rest {e : GEnv} {Φ : Byte → IP} {N : Nat} {f : Nat → BitVec 64} {s0 : JS}
    (hN : 24 ≤ N) (hN' : N < 2 ^ 60) (hl : s0.buf.length + 13 < 2 ^ 28) :
    ∀ (m k : Nat) (x : Nat → BitVec 64), k + m = 13 → 0 < m →
    x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → x 18 = e.j →
    x 9 = &saved#64 + BitVec.ofNat 64 (4 * k) → x 8 = BitVec.ofNat 64 (k * 0x800000) →
    x 19 = 0x13003#64 → x 20 = 0x800000#64 → x 21 = &saved#64 + 52#64 →
    ⊢ gP e Φ -∗ gW e N (x 2) { s0 with buf := s0.buf ++ gRsW k } -∗
      (∀ x', ⌜Clobbers x x' proT⌝ -∗ gW e N (x 2) { s0 with buf := s0.buf ++ gRsW 13 } -∗
        WP (AExpr.run ⟨&gen_prologue+0x1b8#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_prologue+0x190#64, x, f⟩) {{ Φ }} := by
  intro m
  induction m with
  | zero => intro k x _ h; omega
  | succ m ih =>
  intro k x hk _ x0 x3 hsp x18 x9 x8 x19 x20 x21
  iintro #HP HW K
  iapply pro_rest1 (k := k) (by omega) hN hN' x0 x3 hsp x18 x9 x8 x19 x20 x21
    (by simp [gRsW]; omega) $$ HP HW
  iintro %x' %⟨hc, h8, h9⟩ HW
  have hs' : { { s0 with buf := s0.buf ++ gRsW k } with buf := s0.buf ++ gRsW k ++ [wLD (savedRegs.getD k 0) SP (k * 8)] } =
      { s0 with buf := s0.buf ++ gRsW (k + 1) } := by simp [gRsW_succ]
  rw [hs']
  have e2 : x' 2 = x 2 := hc 2 (by decide)
  by_cases hk1 : k + 1 < 13
  · rw [if_pos hk1]
    iapply ih (k + 1) x' (by omega) (by omega) (by rw [hc 0 (by decide)]; exact x0)
      (by rw [hc 3 (by decide)]; exact x3) (by rw [e2]; exact hsp) (by rw [hc 18 (by decide)]; exact x18) h9 h8
      (by rw [hc 19 (by decide)]; exact x19) (by rw [hc 20 (by decide)]; exact x20)
      (by rw [hc 21 (by decide)]; exact x21) $$ HP [HW]
    · rw [e2]; iexact HW
    iintro %x'' %hc' HW
    rw [e2]
    iapply K $$ %x'' %(fun r hr => (hc' r hr).trans (hc r hr)) HW
  · rw [if_neg hk1, show k + 1 = 13 by omega]
    iapply K $$ %x' %hc HW

theorem g_put {e : GEnv} {Φ : Byte → IP} {N : Nat} {z f : Nat → BitVec 64} {s : JS} {sp : Addr} {w : W}
    (hN : 24 ≤ N) (hN' : N < 2 ^ 60) (hc : GC e z) (hsp : z 2 = sp) (hw : (z 11).setWidth 32 = w) :
    ⊢ gW e N sp s -∗ ⌜s.buf.length + 1 < 2 ^ 28⌝ -∗ gP e Φ -∗
      (∀ y', ⌜Clobbers z y' callerSaved⌝ -∗ gW e N sp { s with buf := s.buf ++ [w] } -∗
        WP (AExpr.run ⟨z 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&put#64, z, f⟩) {{ Φ }} := by
  have hp := w_put (e := e) (Φ := Φ) (n := N) (y := z) (f := f) (s := s) hN hN' hc
  iintro HW %hl #HP K
  specialize hp hl
  unfold GSpec at hp
  rw [hw, hsp, exec_put] at hp
  iapply hp $$ HP HW
  iintro %y' %⟨hcl, -⟩ HW
  iapply K $$ %y' %hcl HW

theorem g_li {e : GEnv} {Φ : Byte → IP} {N : Nat} {z f : Nat → BitVec 64} {s : JS} {sp : Addr} {rd : Nat}
    {v : BitVec 64} (hN : 48 ≤ N) (hN' : N < 2 ^ 60) (hc : GC e z) (hsp : z 2 = sp)
    (h11 : z 11 = BitVec.ofNat 64 rd) (hrd : rd < 32) (h12 : z 12 = v) :
    ⊢ gW e N sp s -∗ ⌜s.buf.length + 11 < 2 ^ 28⌝ -∗ gP e Φ -∗
      (∀ y', ⌜Clobbers z y' callerSaved⌝ -∗ gW e N sp { s with buf := s.buf ++ liCode rd v.toInt } -∗
        WP (AExpr.run ⟨z 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&LI#64, z, f⟩) {{ Φ }} := by
  have hp := w_liAny (e := e) (Φ := Φ) (n := N) (y := z) (f := f) (s := s) hN hN' hc h11 hrd
  have hr := toInt_range v
  iintro HW %hl #HP K
  specialize hp hl
  unfold GSpec at hp
  rw [h12, hsp, exec_LI hrd _ hr.1 hr.2] at hp
  iapply hp $$ HP HW
  iintro %y' %⟨hcl, -⟩ HW
  iapply K $$ %y' %hcl HW

theorem g_fill {e : GEnv} {Φ : Byte → IP} {N : Nat} {z f : Nat → BitVec 64} {s : JS} {sp : Addr}
    (hN : 30 ≤ N) (hN' : N < 2 ^ 60) (hc : GC e z) (hsp : z 2 = sp) :
    ⊢ gW e N sp s -∗ ⌜s.buf.length + 5 < 2 ^ 28⌝ -∗ gP e Φ -∗
      (∀ y', ⌜Clobbers z y' callerSaved⌝ -∗ gW e N sp { s with buf := s.buf ++ fillCode 0 (nlr e.i) } -∗
        WP (AExpr.run ⟨z 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&fill_locals#64, z, f⟩) {{ Φ }} := by
  have hp := w_fillLocals (e := e) (Φ := Φ) (n := N) (y := z) (f := f) (s := s) hN hN' hc
  iintro HW %hl #HP K
  specialize hp hl
  unfold GSpec at hp
  rw [hsp, exec_fillLocals] at hp
  iapply hp $$ HP HW
  iintro %y' %⟨hcl, -⟩ HW
  iapply K $$ %y' %hcl HW

theorem g_spill {e : GEnv} {Φ : Byte → IP} {N : Nat} {z f : Nat → BitVec 64} {s : JS} {sp : Addr}
    (hN : 32 ≤ N) (hN' : N < 2 ^ 60) (hc : GC e z) (hsp : z 2 = sp) :
    ⊢ gW e N sp s -∗ ⌜s.buf.length + 5 < 2 ^ 28⌝ -∗ gP e Φ -∗
      (∀ y', ⌜Clobbers z y' callerSaved⌝ -∗ gW e N sp { s with buf := s.buf ++ spillCode 0 (nlr e.i) } -∗
        WP (AExpr.run ⟨z 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&spill_locals#64, z, f⟩) {{ Φ }} := by
  have hp := w_spillLocals (e := e) (Φ := Φ) (n := N) (y := z) (f := f) (s := s) hN hN' hc
  iintro HW %hl #HP K
  specialize hp hl
  unfold GSpec at hp
  rw [hsp, exec_spillLocals] at hp
  iapply hp $$ HP HW
  iintro %y' %⟨hcl, -⟩ HW
  iapply K $$ %y' %hcl HW

theorem gpw_1 : wADDI S5 A0 0 = 0x50a93#32 := by decide
theorem gpw_2 : wLD S1 A0 F_SLOTS = 0x853483#32 := by decide
theorem gpw_3 : wJALR ZERO A1 0 = 0x58067#32 := by decide
theorem gpw_4 : wSW T0 S5 F_PC = 0x5aa823#32 := by decide
theorem gpw_5 : wSW T1 S5 F_SP = 0x6aaa23#32 := by decide
theorem gpw_6 : wADDI A0 ZERO 1 = 0x100513#32 := by decide
theorem gpw_0 : wADDI SP SP (-112) = 0xf9010113#32 := by decide
theorem gpw_7 : wADDI SP SP 112 = 0x7010113#32 := by decide
theorem gpw_8 : wJALR ZERO RA 0 = 0x8067#32 := by decide

/-- The code between the two loops, before the deopt exit. -/
def gMidCode (i : JIn) : List W :=
  [wADDI S5 A0 0, wLD S1 A0 F_SLOTS] ++
    liCode S2 INT_BOX.toInt ++ liCode S3 V_FALSE.toInt ++ liCode S4 TAG_INT ++
    liCode S6 i.helpers.toInt ++ liCode S7 i.globals.toInt ++ fillCode 0 (nlr i) ++ [wJALR ZERO A1 0]

def gMidState (i : JIn) (s : JS) : JS :=
  { s with buf := s.buf ++ gMidCode i ++ deoptCode i, deoptExit := s.buf.length + (gMidCode i).length,
           epilogue := s.buf.length + (gMidCode i).length + (nlr i + 3) }

def proM : List Nat := [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31, 1, 8, 19, 20, 21]

set_option hygiene false in
local macro "pput " w:term ", " pw:term : tactic => `(tactic| (
  iapply g_put (w := $w) (by omega) (by omega) ⟨by assumption, by assumption, by rw [hclT 2 (by decide)]; exact hsp,
      by assumption⟩ (hclT 2 (by decide)) (by rw [r11, $pw:term]; rfl)
    $$ HW %(by (try simp only [List.length_append, List.length_cons, List.length_nil]); omega) []
  · unfold gP; iframe Hc HR HΦ Hfi))

set_option hygiene false in
local macro "pli " rd:term ", " v:term ", " pv:term : tactic => `(tactic| (
  iapply g_li (rd := $rd) (v := $v) (by omega) (by omega) ⟨by assumption, by assumption, by rw [hclT 2 (by decide)]; exact hsp,
      by assumption⟩ (hclT 2 (by decide)) (by rw [r11]; rfl) (by decide) $pv
    $$ HW %(by (try simp only [List.length_append, List.length_cons, List.length_nil]); omega) []
  · unfold gP; iframe Hc HR HΦ Hfi))

theorem ptsN_val {a : Addr} {dq : DFrac} {p : Perm} {n : Nat} {w w' : BitVec (8 * n)} (h : w = w') :
    ptsN a dq p n w ⊢ ptsN a dq p n w' := h ▸ .rfl

set_option maxHeartbeats 16000000 in
/-- The deopt exit and the setup of the restore loop, from `gen_prologue+0x134`. -/
theorem pro_de {e : GEnv} {Φ : Byte → IP} {N : Nat} {f x : Nat → BitVec 64} {t : JS} {sp : Addr}
    (hN : 48 ≤ N) (hN' : N < 2 ^ 60)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (x18 : x 18 = e.j)
    (x9 : x 9 = &saved#64) (hspe : x 2 = sp) :
    ⊢ gW e N sp t -∗ ⌜t.buf.length + 8 < 2 ^ 28⌝ -∗ gP e Φ -∗
      (∀ x', ⌜Clobbers x x' proM ∧ x' 8 = 0 ∧ x' 19 = 0x13003#64 ∧ x' 20 = 0x800000#64 ∧
          x' 21 = &saved#64 + 52#64⌝ -∗
        gW e N sp { t with buf := t.buf ++ deoptCode e.i, deoptExit := t.buf.length, epilogue := t.buf.length + (nlr e.i + 3) } -∗
        WP (AExpr.run ⟨&gen_prologue+0x190#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_prologue+0x134#64, x, f⟩) {{ Φ }} := by
  subst hspe
  iintro HW %hl #HP K
  unfold gP
  icases HP with ⟨#Hc, #HR, #HΦ, #Hfi⟩
  have hpmr := e.hpm
  have hj := e.hj
  have hnlr : nlr e.i ≤ 5 := nlr_le e.i
  rinit x
  ihave ⟨H16, H48, Hb⟩ := gW_setDe $$ HW
  sl_step Hc with H16
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with H48
  all_goals try ((try rfacts); bv_omega)
  ihave H48 := (ptsN_val (ex_sext32 _)) $$ H48
  ihave HW := Hb $$ %t.buf.length H16 H48
  sl_step Hc
  sl_regs z0 hz0
  rcarry hz0
  iapply g_spill (by omega) (by omega) ⟨by assumption, by assumption, by rw [hclT 2 (by decide)]; exact hsp,
      by assumption⟩ (hclT 2 (by decide)) $$ HW %(by dsimp only; omega) []
  · unfold gP; iframe Hc HR HΦ Hfi
  iintro %y0 %hcl HW
  rcarry hcl
  have := spillCode_length 0 (nlr e.i)
  sl_steps Hc
  sl_step Hc
  sl_regs z1 hz1
  rcarry hz1
  pput wSW T0 S5 F_PC, gpw_4
  iintro %y1 %hcl HW
  rcarry hcl
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  pput wSW T1 S5 F_SP, gpw_5
  iintro %y2 %hcl HW
  rcarry hcl
  sl_steps Hc
  sl_step Hc
  sl_regs z3 hz3
  rcarry hz3
  pput wADDI A0 ZERO 1, gpw_6
  iintro %y3 %hcl HW
  rcarry hcl
  ihave ⟨H16, H52, Hb⟩ := gW_setEp $$ HW
  sl_step Hc with H16
  all_goals try ((try rfacts); bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with H52
  all_goals try ((try rfacts); bv_omega)
  ihave H52 := (ptsN_val (ex_sext32 _)) $$ H52
  ihave HW := Hb $$ %_ H16 H52
  sl_steps Hc
  sl_regs z4 hz4
  rcarry hz4
  iapply K $$ %z4 %⟨by unfold proM; rret, by rfacts, by rfacts, by rfacts, by rfacts⟩
  iapply gW_congr (by rfl) (by simp [deoptCode]; try omega) $$ HW

set_option maxHeartbeats 32000000 in
/-- From `gen_prologue+0x9c` to the restore loop. -/
theorem pro_mid {e : GEnv} {Φ : Byte → IP} {N : Nat} {f x : Nat → BitVec 64} {s : JS}
    (hN : 48 ≤ N) (hN' : N < 2 ^ 60)
    (x0 : x 0 = 0) (x3 : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (x18 : x 18 = e.j)
    (x22 : x 22 = &loc_regs#64) (x9 : x 9 = &saved#64)
    (hh : e.i.helpers = helpersAddr) (hg : e.i.globals = globalsAddr)
    (hl : s.buf.length + 80 < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e N (x 2) s -∗
      (∀ x', ⌜Clobbers x x' proM ∧ x' 8 = 0 ∧ x' 19 = 0x13003#64 ∧ x' 20 = 0x800000#64 ∧
          x' 21 = &saved#64 + 52#64⌝ -∗
        gW e N (x 2) (gMidState e.i s) -∗
        WP (AExpr.run ⟨&gen_prologue+0x190#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_prologue+0x9c#64, x, f⟩) {{ Φ }} := by
  iintro #HP HW K
  unfold gP
  icases HP with ⟨#Hc, #HR, #HΦ, #Hfi⟩
  have hnlr : nlr e.i ≤ 5 := nlr_le e.i
  rinit x
  sl_steps Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have l1 := liCode_le64 S2 (by decide) INT_BOX e.i s
  have l2 := liCode_le64 S3 (by decide) V_FALSE e.i s
  have l3 := liCode_le64 S4 (by decide) 0xfff9#64 e.i s
  have l4 := liCode_le64 S6 (by decide) e.i.helpers e.i s
  have l5 := liCode_le64 S7 (by decide) e.i.globals e.i s
  pput wADDI S5 A0 0, gpw_1
  iintro %y1 %hcl HW
  rcarry hcl
  sl_steps Hc
  sl_step Hc
  sl_regs z1 hz1
  rcarry hz1
  pput wLD S1 A0 F_SLOTS, gpw_2
  iintro %y2 %hcl HW
  rcarry hcl
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  pli S2, INT_BOX, (by rw [r12]; try decide)
  iintro %y3 %hcl HW
  rcarry hcl
  sl_steps Hc
  sl_step Hc
  sl_regs z3 hz3
  rcarry hz3
  pli S3, V_FALSE, (by rw [r12]; try decide)
  iintro %y4 %hcl HW
  rcarry hcl
  sl_steps Hc
  sl_step Hc
  sl_regs z4 hz4
  rcarry hz4
  pli S4, 0xfff9#64, (by rw [r12]; try decide)
  iintro %y5 %hcl HW
  rcarry hcl
  sl_steps Hc
  sl_step Hc
  sl_regs z5 hz5
  rcarry hz5
  pli S6, e.i.helpers, (by rw [r12, hh]; rfl)
  iintro %y6 %hcl HW
  rcarry hcl
  sl_steps Hc
  sl_step Hc
  sl_regs z6 hz6
  rcarry hz6
  pli S7, e.i.globals, (by rw [r12, hg]; rfl)
  iintro %y7 %hcl HW
  rcarry hcl
  sl_steps Hc
  sl_step Hc
  sl_regs z7 hz7
  rcarry hz7
  iapply g_fill (by omega) (by omega) ⟨by assumption, by assumption, by rw [hclT 2 (by decide)]; exact hsp,
      by assumption⟩ (hclT 2 (by decide))
    $$ HW %(by simp only [List.length_append, List.length_cons, List.length_nil]; omega) []
  · unfold gP; iframe Hc HR HΦ Hfi
  iintro %y8 %hcl HW
  rcarry hcl
  sl_steps Hc
  sl_step Hc
  sl_regs z8 hz8
  rcarry hz8
  have := fillCode_length 0 (nlr e.i)
  pput wJALR ZERO A1 0, gpw_3
  iintro %y9 %hcl HW
  rcarry hcl
  ihave Hd := pro_de (f := f) hN hN' (by assumption) (by assumption) (by rw [hclT 2 (by decide)]; exact hsp)
    (by assumption) (by assumption) (hclT 2 (by decide)) $$ HW
  iapply Hd $$ %(by simp only [List.length_append, List.length_cons, List.length_nil, fillCode_length]; omega) []
  · unfold gP; iframe Hc HR HΦ Hfi
  iintro %x' %⟨hc, h8, h19, h20, h21⟩ HW
  have htag : (65529#64 : BitVec 64).toInt = TAG_INT := by decide
  have hcl' : Clobbers x x' proM := fun r hr => (hc r hr).trans ((hclT.mono (rs' := proM) (by decide)) r hr)
  iapply K $$ %x' %⟨hcl', h8, h19, h20, h21⟩
  iapply gW_congr rfl (by simp [gMidState, gMidCode, htag]; try omega) $$ HW

set_option maxHeartbeats 64000000 in
set_option hygiene false in
local macro "qput " w:term ", " pw:term : tactic => `(tactic| (
  iapply g_put (w := $w) (sp := y 2 - 80#64) (by omega) (by omega) hc (by rfacts; bv_omega)
    (by rw [r11, $pw:term]; rfl) $$ HW
    %(by (try simp only [List.length_append, List.length_cons, List.length_nil]); omega) []
  · unfold gP; iframe Hc HR HΦ Hfi))

theorem slots10_close {a : Addr} {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : BitVec 64} :
    ptsN a (.own 1) rwPerm 8 w0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 w1 ∗ ptsN (a + 8 + 8) (.own 1) rwPerm 8 w2 ∗
      ptsN (a + 8 + 8 + 8) (.own 1) rwPerm 8 w3 ∗ ptsN (a + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w4 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w5 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w6 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w7 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w8 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w9 ⊢ slots a 10 := by
  iintro ⟨F0, F1, F2, F3, F4, F5, F6, F7, F8, F9⟩
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iexact F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iexact F3
  iapply slots_succ.2; isplitl [F4]; · iexists _; iexact F4
  iapply slots_succ.2; isplitl [F5]; · iexists _; iexact F5
  iapply slots_succ.2; isplitl [F6]; · iexists _; iexact F6
  iapply slots_succ.2; isplitl [F7]; · iexists _; iexact F7
  iapply slots_succ.2; isplitl [F8]; · iexists _; iexact F8
  iapply slots_succ.2; isplitl [F9]; · iexists _; iexact F9
  simp only [slots]; iempintro

set_option maxHeartbeats 64000000 in
theorem w_prologue {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS}
    (hn : 58 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y)
    (hh : e.i.helpers = helpersAddr) (hg : e.i.globals = globalsAddr)
    (hl : s.buf.length + 130 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_prologue#64 y f s genPrologue noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  rw [genPrologue_exec]
  ihave ⟨Hf, HW⟩ := (gW_push 10 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 10) = 80#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, F6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, F7⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w8, F8⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w9, F9⟩, -⟩ := slots_succ.1 $$ Hf
  have hsp0 := hc.sp
  have hr0 := hc.r0
  have hr3 := hc.r3
  have hr10 := hc.r10
  rinit y
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  qput wADDI SP SP (-112), gpw_0
  iintro %y1 %hcl HW
  rcarry hcl
  sl_steps Hc
  sl_regs z1 hz1
  rcarry hz1
  have hsp1 : (z1 2).toNat % 16 = 0 := by rw [r2]; bv_omega
  iapply pro_save (e := e) (Φ := Φ) (N := n - 10) (f := f) (s0 := { s with buf := s.buf ++ [wADDI SP SP (-112)] })
    (by omega) (by omega) (by simp; omega) 13 0 z1 rfl (by omega) hr0 hr3 hsp1 r18 (by rw [r8]; rfl)
    (by rw [r23]; rfl) r20 r19 r21 $$ [] [HW]
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) (by simp [gSvW]) $$ HW
  iintro %x2 %hc2 HW
  rcarry hc2
  have hsp2 : (x2 2).toNat % 16 = 0 := by rw [r2]; bv_omega
  iapply pro_mid (N := n - 10) (s := { s with buf := s.buf ++ [wADDI SP SP (-112)] ++ gSvW 13 }) (by omega) (by omega) hr0 hr3 hsp2 r18 (by rw [r22]; try rfl) (by rw [r9]; try rfl) hh hg
    (by simp [gSvW]; omega) $$ [] [HW]
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; try bv_omega) rfl $$ HW
  iintro %x3 %⟨hc3, h8, h19, h20, h21⟩ HW
  rcarry hc3
  have hsp3 : (x3 2).toNat % 16 = 0 := by rw [r2]; bv_omega
  have hMl : (gMidState e.i { s with buf := s.buf ++ [wADDI SP SP (-112)] ++ gSvW 13 }).buf.length + 20 < 2 ^ 28 := by
    have h4 : (0xfff9#64 : BitVec 64).toInt = TAG_INT := by decide
    have := liCode_le64 S2 (by decide) INT_BOX e.i s
    have := liCode_le64 S3 (by decide) V_FALSE e.i s; have h5 := liCode_le64 S4 (by decide) 0xfff9#64 e.i s
    have := liCode_le64 S6 (by decide) e.i.helpers e.i s; have := liCode_le64 S7 (by decide) e.i.globals e.i s
    rw [h4] at h5
    have : nlr e.i ≤ 5 := nlr_le e.i
    simp [gMidState, gMidCode, gSvW, deoptCode]; omega
  iapply pro_rest (N := n - 10) (s0 := gMidState e.i { s with buf := s.buf ++ [wADDI SP SP (-112)] ++ gSvW 13 })
    (by omega) (by omega)
    (by omega)
    13 0 x3 rfl (by omega) hr0 hr3 hsp3 r18 (by rw [r9]; rfl) (by rw [h8]; rfl) h19 h20 h21 $$ [] [HW]
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; try bv_omega) (by simp [gRsW]) $$ HW
  iintro %x4 %hc4 HW
  rcarry hc4
  have hR8 : (gRsW 13).length = 13 := by decide
  generalize hM : gMidState e.i { s with buf := s.buf ++ [wADDI SP SP (-112)] ++ gSvW 13 } = M at hMl ⊢
  sl_steps Hc
  sl_step Hc
  sl_regs z5 hz5
  rcarry hz5
  have hc : GC e z5 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  ihave HW := gW_congr (sp' := y 2 - 80#64) (by bv_omega) rfl $$ HW
  qput wADDI SP SP 112, gpw_7
  iintro %y5 %hcl HW
  rcarry hcl
  sl_step Hc with F8
  all_goals try bv_omega
  sl_step Hc with F9
  all_goals try bv_omega
  sl_step Hc with F7
  all_goals try bv_omega
  sl_step Hc with F5
  all_goals try bv_omega
  sl_step Hc with F4
  all_goals try bv_omega
  sl_step Hc with F3
  all_goals try bv_omega
  sl_step Hc with F2
  all_goals try bv_omega
  sl_step Hc with F1
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with F6
  all_goals try bv_omega
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z6 hz6
  rcarry hz6
  have hc6 : GC e z6 := ⟨by assumption, by assumption, by rw [r2]; bv_omega, by assumption⟩
  have hret : Clobbers y z6 callerSaved := by rret
  iapply g_put (w := wJALR ZERO RA 0) (sp := y 2) (N := n)
    (s := { M with buf := M.buf ++ gRsW 13 ++ [wADDI SP SP 112] }) (by omega) hn' hc6
    (by rw [r2]; bv_omega) (by rw [r11, gpw_8]; rfl) $$ [HW F0 F1 F2 F3 F4 F5 F6 F7 F8 F9]
  · iapply (gW_push 10 (by omega) hn').2
    rw [show BitVec.ofNat 64 (8 * 10) = 80#64 from rfl]
    isplitl [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9]
    · iapply slots10_close (a := y 2 - 80#64)
      iframe F0 F1 F2 F3 F4 F5 F6 F7 F8 F9
    · iapply gW_congr rfl rfl $$ HW
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · unfold gP; iframe Hc HR HΦ Hfi
  iintro %y6 %hcl6 HW
  rw [r1]
  iapply K $$ %y6 %⟨hret.trans hcl6, trivial⟩
  subst hM
  iapply gW_congr rfl (by
    simp [gProState, proCode, proCode0, gMidState, gMidCode, epiCode, deoptCode, gSvW_13, gRsW_13]; try omega) $$ HW

end SafeJIT.Jit
