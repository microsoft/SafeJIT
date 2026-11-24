import SafeJIT.RV.Jit.GVirt
import SafeJIT.RV.Jit.GHelp
import SafeJIT.RV.Jit.GUnop
import SafeJIT.RV.Jit.Facts

/-! # `check_facts`: the checks of the loop facts at a loop head -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem tyInv_lset {st : List Nat} {ss : List Int} {lt : List Nat} {l t : Nat} (h : tyInv st ss lt)
    (ht : t < 256) : tyInv st ss (lt.set l t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, by simp [h3], by simp [h4], h5, ?_, by simpa using h7⟩
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | hx
  · exact h6 x hx
  · omega

variable [G : EngineGS]

/-- `ltype[l] = t`. -/
theorem ty_lstore (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} (l t : Nat) (hl : l < lt.length)
    (ht : t < 256) :
    jTypes j st ss lt ⊢ ∃ pl : Addr, ∃ b0 : Byte, ptsN (j + 336#64) (.own 1) rwPerm 8 pl ∗
      (pl + BitVec.ofNat 64 l) ↦ₘ{.own 1} ⟨rwPerm, b0⟩ ∗
      (ptsN (j + 336#64) (.own 1) rwPerm 8 pl -∗ (pl + BitVec.ofNat 64 l) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 t⟩ -∗
        jTypes j st ss (lt.set l t)) := by
  unfold jTypes
  iintro ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  have hinv' := tyInv_lset (l := l) hinv ht
  unfold mblock
  icases Ml with ⟨%hm, M1, M2, Hb⟩
  ihave ⟨Hk, Hw⟩ := bytesQ_write _ l pl (by simp; omega) $$ Hb
  iexists pl; iexists _
  iframe Hpl Hk
  iintro Hpl Hk
  iexists ps; iexists pq; iexists pl
  iframe Hps Hpq Hpl Ms Mq
  isplitr; · ipureintro; exact hinv'
  isplitr; · ipureintro; simpa using hm
  simp only [List.length_set]; iframe M1 M2
  rw [← map8_set]; iapply Hw $$ Hk

variable [GDeps]

/-- The registers of `check_facts` that stay the same through its loop. -/
structure CfR (e : GEnv) (fv : BitVec 64) (sp : Addr) (x : Nat → BitVec 64) : Prop where
  r0 : x 0 = 0
  r2 : x 2 = sp
  r3 : x 3 = gpAddr
  r9 : x 9 = e.j
  r18 : x 18 = fv
  r19 : x 19 = 4#64
  r20 : x 20 = 50680467#64
  r21 : x 21 = 17126675#64
  r22 : x 22 = 17110291#64
  r23 : x 23 = 3801875#64
  r24 : x 24 = 1#64
  r25 : x 25 = 2#64
  r26 : x 26 = 3#64

omit G [GDeps] in
theorem sext32_ofNat64 {a : Nat} (ha : a < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a)) = BitVec.ofNat 64 a := by
  rw [ex32]; exact sext_ofNat ha

-- The loop comparison `l + 1 < B` at `+0x150`, where `B = nfact`.
set_option hygiene false in
local macro "cf_cmp " B:term : tactic => `(tactic| (
    sl_step Hc
    rw [sext32_ofNat64 (show l + 1 < 2 ^ 31 by omega)]
    sl_step Hc
    sl_cases hb
    · rw [slt_ofNat64 (by omega) (by omega)] at hb
      have hb' : l + 1 < $B := by simpa using hb
      rw [if_pos (show l + 1 < nfact e.i by simp only [nfact, NFACT, hfc]; omega)]
      sl_regs q hq
      rcarry hq
      iapply K
      ipureintro
      exact ⟨by rret, by rfacts⟩
    · rw [slt_ofNat64 (by omega) (by omega)] at hb
      have hb' : ¬ l + 1 < $B := by simpa using hb
      rw [if_neg (show ¬ l + 1 < nfact e.i by simp only [nfact, NFACT, hfc]; omega)]
      sl_regs q hq
      rcarry hq
      iapply K
      ipureintro
      exact ⟨by rret, by rfacts⟩))

set_option maxHeartbeats 8000000 in
/-- The loop condition of `check_facts` (`+0x138`): the next local, while `l < min(nlocals, 16)`. -/
theorem cf_tail {e : GEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {l : Nat}
    (r0 : x 0 = 0) (r12 : x 12 = e.fp) (r27 : x 27 = BitVec.ofNat 64 l) (hl : l < nfact e.i) :
    ⊢ textCode -∗ □ gRo e -∗
      (∀ x', ⌜Clobbers x x' [13, 14, 15, 27] ∧ x' 27 = BitVec.ofNat 64 (l + 1)⌝ -∗
        WP (AExpr.run ⟨if l + 1 < nfact e.i then &check_facts+0x80#64 else &check_facts+0x158#64, x', f⟩)
          {{ Φ }}) -∗
      WP (AExpr.run ⟨&check_facts+0x138#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #Hfi K
  ihave #Hnl := gRo_nl $$ Hfi
  have hfp := e.hfp
  have hnl := e.hnl
  have hfc := e.hfc
  have hl' : l < 16 := by unfold nfact NFACT at hl; omega
  rinit x
  sl_step Hc with Hnl
  all_goals try (rfacts; bv_omega)
  rw [sext_ofNat (show e.fi.fc.nlocals < 2 ^ 31 by omega)]
  sl_steps Hc
  sl_step Hc
  have e15 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 e.fi.fc.nlocals)) =
      BitVec.ofNat 64 e.fi.fc.nlocals := sext32_ofNat64 (by omega)
  have e27 : x 27 + 1#64 = BitVec.ofNat 64 (l + 1) := by rw [r27]; apply BitVec.eq_of_toNat_eq; simp; try omega
  rw [e15, e27]
  sl_cases h16
  · have h16' : e.fi.fc.nlocals ≤ 16 := by
      rw [slt_ofNat64 (by omega) (by omega)] at h16; simpa using h16
    cf_cmp e.fi.fc.nlocals
  · have h16' : 16 < e.fi.fc.nlocals := by
      rw [slt_ofNat64 (by omega) (by omega)] at h16; simpa using h16
    sl_step Hc
    cf_cmp 16

set_option hygiene false in
local macro "cf_len" : tactic => `(tactic| (
    (try simp only [exec_put, SRLI, SLLI, ADDI, LWU, XOR, SLTIU, List.length_append, List.length_singleton] at *)
    omega))

set_option hygiene false in
local macro "cf_put " T:term "," I:term : tactic => `(tactic| (
    (try sl_steps Hc)
    sl_step Hc
    sl_regs q hq
    rcarry hq
    have hp := w_put (e := e) (Φ := Φ) (n := N) (y := q) (f := f) (s := $T)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by cf_len)
    unfold GSpec gP at hp
    have hE : exec (put ((q 11).setWidth 32)) e.i $T = exec $I e.i $T := by
      rw [r11]; (try simp only [SRLI, SLLI, ADDI, LWU, XOR, SLTIU]); exact congrArg (fun w => exec (put w) e.i _) (by decide)
    rw [hE] at hp
    clear hE
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts) rfl $$ HW
    iintro %q' %⟨hcl, -⟩ HW
    clear hp
    rcarry hcl))

set_option hygiene false in
local macro "cf_deopt " T:term "," f3:term "," a:term "," b:term : tactic => `(tactic| (
    (try sl_steps Hc)
    sl_step Hc
    sl_regs q hq
    rcarry hq
    have hp := w_deopt (e := e) (Φ := Φ) (n := N) (y := q) (f := f) (s := $T) (f3 := $f3) (rs1 := $a) (rs2 := $b)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by rw [r11] <;> rfl) (by rw [r12] <;> rfl) (by rw [r13] <;> rfl) (by decide) (by decide) (by decide) (by cf_len)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts) rfl $$ HW
    iintro %q' %⟨hcl, -⟩ HW
    clear hp
    rcarry hcl
    have ⟨hDt, hDl⟩ := dl_facts $f3 $a $b e.i $T))

set_option hygiene false in
local macro "cf_bt " R:ident : tactic => `(tactic| (
    sl_step Hc
    rw [if_pos (by rw [r8, $R:ident]; try decide)]))

set_option hygiene false in
local macro "cf_bf " R:ident : tactic => `(tactic| (
    sl_step Hc
    rw [if_neg (by rw [r8, $R:ident]; decide)]))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- The check of local `l` against fact `t` (`+0x94` → `+0x128`): load it and check its tag (and
for arrays the object kind). -/
theorem cf_body {e : GEnv} {Φ : Byte → IP} {N : Nat} {x f : Nat → BitVec 64} {S : JS} {fv : BitVec 64}
    {sp : Addr} {l t : Nat}
    (hN : 40 ≤ N) (hN' : N < 2 ^ 60) (hsp : sp.toNat % 16 = 0) (hR : CfR e fv sp x)
    (r8 : x 8 = BitVec.ofNat 64 t) (r27 : x 27 = BitVec.ofNat 64 l) (ht1 : 1 ≤ t) (ht4 : t ≤ 4)
    (hl : l < 2 ^ 16) (hb : S.buf.length + 30 < 2 ^ 28) :
    ⊢ gP e Φ -∗ gW e N sp S -∗
      (∀ x', ⌜Clobbers x x' (1 :: callerSaved)⌝ -∗
        gW e N sp (exec (ckT t) e.i (exec (loadLocal A0 l) e.i S).2).2 -∗
        WP (AExpr.run ⟨&check_facts+0x128#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&check_facts+0x94#64, x, f⟩) {{ Φ }} := by
  obtain ⟨r0, r2, r3, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26⟩ := hR
  iintro #HP HW K
  unfold gP
  icases HP with ⟨Hc, HR, HΦ, Hfi⟩
  rinit x
  sl_steps Hc
  sl_step Hc
  sl_regs q hq
  rcarry hq
  have hp := w_loadLocal (e := e) (Φ := Φ) (n := N) (y := q) (f := f) (s := S) (rd := A0) (l := l)
    hN hN' ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by rw [r11]; rfl)
    (by rw [r12]; exact sext32_ofNat64 (by omega)) (by decide) hl (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW
  iintro %q1 %⟨hcl, -⟩ HW
  clear hp
  rcarry hcl
  have hLL := (loadLocal_grows A0 (l : Int) (by omega)).le e.i S (by rw [e.hfc]; exact e.hnl)
  generalize (exec (loadLocal A0 (l : Int)) e.i S).2 = S1 at *
  cf_put S1, SRLI T0 A0 48
  generalize hS2 : (exec (SRLI T0 A0 48) e.i S1).2 = S2
  have hS2l : S2.buf.length = S1.buf.length + 1 := by rw [← hS2]; simp [SRLI, exec_put]
  obtain rfl | rfl | rfl | rfl : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  · have hk : (exec (ckT 1) e.i S1).2 = (exec (deoptIf BNE T0 S4) e.i S2).2 := by
      rw [← hS2]; rfl
    rw [hk]
    cf_bt r24
    cf_deopt S2, BNE, T0, S4
    sl_step Hc
    iapply K $$ %q' %(by rret) HW
  · have hk : (exec (ckT 2) e.i S1).2 = (exec (deoptIf BGEU T0 S4) e.i S2).2 := by
      rw [← hS2]; rfl
    rw [hk]
    cf_bf r24
    cf_bt r25
    cf_deopt S2, BGEU, T0, S4
    sl_step Hc
    iapply K $$ %q' %(by rret) HW
  · have hk : (exec (ckT 3) e.i S1).2 = (exec (deoptIf BEQ T0 ZERO) e.i
        (exec (SLTIU T0 T0 2) e.i (exec (XOR T0 A0 S3) e.i S2).2).2).2 := by
      rw [← hS2]; rfl
    rw [hk]
    cf_bf r24
    cf_bf r25
    cf_bt r26
    cf_put S2, XOR T0 A0 S3
    generalize hSc : (exec (XOR T0 A0 S3) e.i S2).2 = Sc
    have hScl : Sc.buf.length = S2.buf.length + 1 := by rw [← hSc]; simp [XOR, exec_put]
    cf_put Sc, SLTIU T0 T0 2
    generalize hSd : (exec (SLTIU T0 T0 2) e.i Sc).2 = Sd
    have hSdl : Sd.buf.length = Sc.buf.length + 1 := by rw [← hSd]; simp [SLTIU, exec_put]
    cf_deopt Sd, BEQ, T0, ZERO
    sl_step Hc
    iapply K $$ %q' %(by rret) HW
  · have hk : (exec (ckT 4) e.i S1).2 = (exec (deoptIf BNE T0 T1) e.i (exec (ADDI T1 ZERO OBJ_ARRAY) e.i
        (exec (LWU T0 A0 AR_TYPE) e.i (exec (SRLI A0 A0 16) e.i (exec (SLLI A0 A0 16) e.i
        (exec (deoptIf BNE T0 T1) e.i (exec (ADDI T1 S4 (TAG_OBJ - TAG_INT)) e.i S2).2).2).2).2).2).2).2 := by
      rw [← hS2]; rfl
    rw [hk]
    cf_bf r24
    cf_bf r25
    cf_bf r26
    cf_put S2, ADDI T1 S4 (TAG_OBJ - TAG_INT)
    generalize hSc : (exec (ADDI T1 S4 (TAG_OBJ - TAG_INT)) e.i S2).2 = Sc
    have hScl : Sc.buf.length = S2.buf.length + 1 := by rw [← hSc]; simp [ADDI, exec_put]
    cf_deopt Sc, BNE, T0, T1
    generalize hSd : (exec (deoptIf BNE T0 T1) e.i Sc).2 = Sd
    have hSdl : Sd.buf.length ≤ Sc.buf.length + 1 := by rw [← hSd]; exact hDl
    cf_put Sd, SLLI A0 A0 16
    generalize hSe : (exec (SLLI A0 A0 16) e.i Sd).2 = Se
    have hSel : Se.buf.length = Sd.buf.length + 1 := by rw [← hSe]; simp [SLLI, exec_put]
    cf_put Se, SRLI A0 A0 16
    generalize hSf : (exec (SRLI A0 A0 16) e.i Se).2 = Sf
    have hSfl : Sf.buf.length = Se.buf.length + 1 := by rw [← hSf]; simp [SRLI, exec_put]
    cf_put Sf, LWU T0 A0 AR_TYPE
    generalize hSg : (exec (LWU T0 A0 AR_TYPE) e.i Sf).2 = Sg
    have hSgl : Sg.buf.length = Sf.buf.length + 1 := by rw [← hSg]; simp [LWU, exec_put]
    cf_put Sg, ADDI T1 ZERO OBJ_ARRAY
    generalize hSh : (exec (ADDI T1 ZERO OBJ_ARRAY) e.i Sg).2 = Sh
    have hShl : Sh.buf.length = Sg.buf.length + 1 := by rw [← hSh]; simp [ADDI, exec_put]
    cf_deopt Sh, BNE, T0, T1
    iapply K $$ %q' %(by rret) HW

/-- The registers the loop of `check_facts` changes. -/
abbrev cfL : List Nat := [1, 8, 27, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

-- From `+0x138` with the state `St` after local `l`: the next local, or the end of the loop.
set_option hygiene false in
local macro "cf_fin " St:term:max : tactic => `(tactic| (
  (try (sl_regs zf hzf; rcarry hzf))
  iapply cf_tail (e := e) (Φ := Φ) (f := f) (l := l) (by assumption) (by assumption) (by assumption) (by omega)
    $$ Hc Hfi
  iintro %z' %⟨hcl, h27⟩
  rcarry hcl
  by_cases hlt' : l + 1 < nfact e.i
  · rw [if_pos hlt']
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hL := cf_loop (e := e) (Φ := Φ) (f := f) (fv := fv) hN hN' hsp (m' + 1) (l + 1) z' $St (by omega)
      (by omega) ⟨r0, r2, r3, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26⟩ (by assumption) h27 (by cf_len)
    unfold gP at hL
    iapply hL $$ [] HW
    · iframe Hc HR HΦ Hfi
    iintro %y' %hy HW
    iapply K $$ %y' %(Clobbers.trans (hclT.mono (by decide)) (hy.mono (by decide))) HW
  · rw [if_neg hlt']
    have hm0 : m = 0 := by omega
    subst hm0
    iapply K $$ %z' %(hclT.mono (by decide))
    simp only [checkN, exec_pure]
    iexact HW))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- The loop of `check_facts` (`+0x80`): check the facts `fv` of the `m` locals from `l`. -/
theorem cf_loop {e : GEnv} {Φ : Byte → IP} {N : Nat} {f : Nat → BitVec 64} {fv : BitVec 64} {sp : Addr}
    (hN : 40 ≤ N) (hN' : N < 2 ^ 60) (hsp : sp.toNat % 16 = 0) :
    ∀ (m l : Nat) (x : Nat → BitVec 64) (S : JS), l + m = nfact e.i → 0 < m → CfR e fv sp x →
      x 12 = e.fp → x 27 = BitVec.ofNat 64 l → S.buf.length + 30 * m < 2 ^ 28 →
      ⊢ gP e Φ -∗ gW e N sp S -∗
        (∀ x', ⌜Clobbers x x' cfL⌝ -∗ gW e N sp (exec (checkN fv l m) e.i S).2 -∗
          WP (AExpr.run ⟨&check_facts+0x158#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&check_facts+0x80#64, x, f⟩) {{ Φ }}
  | 0, _, _, _, _, hm, _, _, _, _ => absurd hm (by omega)
  | m + 1, l, x, S, hm, _, hR, r12, r27, hb => by
    have hR' := hR
    obtain ⟨r0, r2, r3, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26⟩ := hR'
    have hl16 : l < 16 := by unfold nfact NFACT at hm; omega
    have hfl := fact_lt fv l
    iintro #HP HW K
    unfold gP
    icases HP with ⟨Hc, HR, HΦ, Hfi⟩
    rw [checkN]
    rinit x
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [r18, r27, fact_eq fv hl16]
    generalize ht : factOf fv l = t
    have ht16 : t < 16 := ht ▸ hfl
    sl_step Hc
    sl_cases h0
    · have ht0 : t = 0 := by have := congrArg BitVec.toNat h0; simp at this; omega
      rw [if_pos (show t = AT_UNKNOWN ∨ AT_ARRAY < t by left; exact ht0)]
      cf_fin S
    sl_step Hc
    sl_cases h4
    · rw [r19, slt_ofNat64 (by omega) (by omega)] at h4
      rw [if_pos (show t = AT_UNKNOWN ∨ AT_ARRAY < t by right; simp at h4; simp only [AT_ARRAY]; omega)]
      cf_fin S
    rw [r19, slt_ofNat64 (by omega) (by omega)] at h4
    have ht0 : t ≠ 0 := by intro h; subst h; exact h0 rfl
    have ht4 : t ≤ 4 := by simp at h4; omega
    rw [if_neg (show ¬(t = AT_UNKNOWN ∨ AT_ARRAY < t) by simp only [AT_UNKNOWN, AT_ARRAY]; omega), exec_bind]
    have hgr := (checkOne_grows l t (by omega)).le e.i S (by rw [e.hfc]; exact e.hnl)
    generalize hSt : (exec (checkOne l t) e.i S).2 = St at hgr
    rw [exec_checkOne] at hSt
    sl_regs q hq
    rcarry hq
    have hB := cf_body (e := e) (Φ := Φ) (N := N) (f := f) (S := S) (fv := fv) (sp := sp) (l := l) (t := t)
      hN hN' hsp ⟨r0, r2, r3, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26⟩ r8 r27 (by omega) ht4
      (by omega) (by omega)
    unfold gP at hB
    iapply hB $$ [] HW
    · iframe Hc HR HΦ Hfi
    iintro %q' %hcl HW
    clear hB
    rcarry hcl
    generalize hS' : (exec (ckT t) e.i (exec (loadLocal A0 l) e.i S).2).2 = S' at hSt
    ihave ⟨Hs, HG⟩ := gW_open $$ HW
    unfold gR jCore
    icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
    have hll : l < S'.ltype.length := by
      rw [hTL.2.2.1]; have := e.hfc; unfold nfact NFACT at hm; omega
    ihave ⟨%pl, %b0, Hpl, Hk, Hcl⟩ := ty_lstore e.j l t hll (by omega) $$ HT
    sl_step Hc with Hpl
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    sl_steps Hc
    sl_step Hc with Hk
    all_goals try (rfacts; done)
    rw [r8, ext8_ofNat (show t < 256 by omega)]
    sl_step Hc with HX
    all_goals try (have := e.hj; (try rfacts); bv_omega)
    ihave HT := Hcl $$ Hpl Hk
    ihave HW : gW e N sp St $$ [Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB]
    · iapply gW_close
      rw [← hSt]
      unfold gR jCore
      dsimp only
      iframe Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB Hs
      ipureintro; unfold TL at hTL ⊢; simp only [List.length_set]; exact hTL
    cf_fin St

end SafeJIT.Jit
