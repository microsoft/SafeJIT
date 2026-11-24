import SafeJIT.X86.Sep.ToStrArr9

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s array case: the depth check (`0x406ab0`) and the cycle scan over the
`joining` stack (`0x4066a5`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The depth error's message. -/
def tsjDepthMsg : List Byte :=
  "RangeError: Maximum call stack size exceeded".toList.map fun ch => BitVec.ofNat 8 ch.toNat

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

omit G in
private theorem tsj_ne {n : Nat} (h : n < 1000) :
    BitVec.ofBool (BitVec.ofNat 32 n - 1000#32 == 0) = 0#1 := by
  have : BitVec.ofNat 32 n - 1000#32 ≠ 0 := by bv_omega
  rw [show (BitVec.ofNat 32 n - 1000#32 == 0) = false by simpa using this]; rfl

private theorem tsj_msg {pm : Perm} : rtCtx pm ⊢ bytesQ 0x418810#64 .discard pm (tsjDepthMsg ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
  [SafeJIT.Holds str_new_spec.Stmt] [SafeJIT.Holds free_spec.Stmt]
  [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]
  [SafeJIT.Holds js_error_lit.Stmt]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `0x406ab0`: not a cycle; at depth 1000 a `RangeError`, otherwise the join's setup. -/
theorem tsj_ab0 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {p : Addr}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406ab0#64) (h4 : (f .GPR)[4]! = sp - 216)
    (h3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nj)
    (h15 : (f .GPR)[15]! = p) (hnj : nj ≤ 1000)
    (HD : nj < 1000 → tsaHdAt E Φ sp ra dq' pm' pm Gr nj p 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt p .arr -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #Ha HB
  ihave #Ht := (rtCtx_text (pm := pm)) $$ HC
  ihave %hpm := (rtCtx_pm (pm := pm)) $$ HC
  ihave #Hc := ts_code $$ Ht
  have t3 : gpr32 f 3 = BitVec.ofNat 32 nj := by simp only [gpr32, hG]; exact h3
  xstep Hc
  xstep Hc
  rw [t3] at hrip
  have k4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  by_cases h1k : nj = 1000
  · subst h1k
    first | rw [if_pos (by decide)] at hrip | rw [if_neg (by decide)] at hrip
    xstep Hc
    xstep Hc
    have hs8 : (f .GPR)[4]! - 8 = sp - 224 := by tsrfact [k4]
    have h7c : (f .GPR)[7]! = 0x418810#64 := by tsrfact []
    clear hgpr
    generalize hG4 : f .GPR = G4 at *
    icases HB with ⟨Hs, Hr, -, -, -, HW, -, -⟩
    ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
    rw [ptsN_eq_bytes 8 (sp - 224) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406ac8#64 := ⟨_, rfl⟩
    xstep Hc with Hr writes (bytesOf 8 ra1)
    all_goals try (rw [hs8])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 224 := by tsrfact [hs8]
    have h7' : (f .GPR)[7]! = 0x418810#64 := by tsrfact [h7c]
    ihave ⟨-, Hs⟩ := (slots_split (a := sp - 1808) (b := sp - 1792) 2 196 (by bv_omega)).1 $$ Hs
    ihave #Hmsg := tsj_msg $$ HC
    unfold rtWorld
    icases HW with ⟨%os, Hos, HS, -, -, -, Hbn, Hd, -⟩
    have hW := tsWx_ge 1000
    have M := js_error_lit' (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (os := os) (pf := pm) (dqf := .discard) (fs := tsjDepthMsg) hcfg hrip rfl
      (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) hpm
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [h4c, h7', show sp - 224 - 1568 = sp - 1792 by bv_omega] at M
    iapply M $$ HC Hs Hos HS Hmsg Hbn Hd HΦ Hr
  · rw [if_pos (tsj_ne (by omega))] at hrip
    iapply (tsj_init hpr' hsl hal hcfg hrip k4 (by tsrfact [h3]) (by tsrfact [h6]) (by tsrfact [h15])
      (by omega) (HD (by omega))) $$ HC HΦ Ha HB

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `0x4066a5`: the scan of `joining[k..nj)` for the array `p`. -/
theorem tsj_scan {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {p : Addr}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hnj : nj ≤ 1000)
    (HD : nj < 1000 → tsaHdAt E Φ sp ra dq' pm' pm Gr nj p 0) :
    ∀ n k, nj - k = n → k < nj → ∀ {f : Regs}, Cfg f → f .RIP = 0x4066a5#64 →
      (f .GPR)[4]! = sp - 216 → (f .GPR)[0]! = 0x445380#64 + BitVec.ofNat 64 (8 * k) →
      (f .GPR)[2]! = 0x445380#64 + BitVec.ofNat 64 (8 * nj) →
      (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj → (f .GPR)[6]! = BitVec.ofNat 64 nj →
      (f .GPR)[15]! = p →
      ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt p .arr -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro n
  induction n with
  | zero => intro k hk hlt; omega
  | succ n IH =>
  intro k hk hlt f hcfg hrip h4 h0 h2 h3 h6 h15
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #Ha ⟨Hs, Hr, H12, H8, H1, HW, HJ, Fr⟩
  ihave #Ht := (rtCtx_text (pm := pm)) $$ HC
  ihave #Hc := ts_code $$ Ht
  unfold joinSt
  icases HJ with ⟨%hle, Hn, Hjs⟩
  ihave ⟨Hj1, ⟨%w, Hw⟩, Hj2⟩ := (slots_pick (b := &joining#64 + BitVec.ofNat 64 (8 * k))
    (c := &joining#64 + BitVec.ofNat 64 (8 * k) + 8) k (999 - k) (by omega) rfl rfl) $$ Hjs
  rw [ptsN_eq_bytes 8 (&joining#64 + BitVec.ofNat 64 (8 * k))]
  xstep Hc with Hw (v := w)
  all_goals try (simp (disch := decide) only [h0])
  all_goals try mside
  xstep Hc
  rw [h15] at hrip
  ihave Hw := ptsN_of_bytes $$ Hw
  ihave Hw := slots_of_ptsN $$ Hw
  ihave Hjs := slots_cat k 1 rfl $$ Hj1 Hw
  ihave Hjs := slots_cat (k + 1) (999 - k) (by bv_omega) $$ Hjs Hj2
  rw [show k + 1 + (999 - k) = 1000 by omega]
  have q4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  by_cases hw : w = p
  · subst hw
    rw [if_neg (by simp)] at hrip
    iapply (tsj_cyc hpr' hsl hal hcfg hrip q4) $$ HC HΦ [Hs Hr H12 H8 H1 HW Hn Hjs Fr]
    simp only [tsB]; iframe; unfold joinSt; iframe; ipureintro; exact hle
  have hne : w - p ≠ 0 := fun e => hw (by bv_omega)
  rw [if_pos (by rw [show (w - p == 0) = false by simpa using hne]; rfl)] at hrip
  xstep Hc
  have c0 : (f .GPR)[0]! = 0x445380#64 + BitVec.ofNat 64 (8 * (k + 1)) := by tsrfact [h0]
  have c2 : (f .GPR)[2]! = 0x445380#64 + BitVec.ofNat 64 (8 * nj) := by tsrfact [h2]
  have c3 : (f .GPR)[3]!.setWidth 32 = BitVec.ofNat 32 nj := by tsrfact [h3]
  have c4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have c6 : (f .GPR)[6]! = BitVec.ofNat 64 nj := by tsrfact [h6]
  have c15 : (f .GPR)[15]! = p := by tsrfact [h15]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  rw [c0, c2] at hrip
  by_cases hkn : k + 1 = nj
  · rw [if_pos (by rw [show (0x445380#64 + BitVec.ofNat 64 (8 * (k + 1)) - (0x445380#64 + BitVec.ofNat 64 (8 * nj)) == 0) = true by simp; bv_omega]; rfl)] at hrip
    iapply (tsj_ab0 hpr' hsl hal hcfg hrip (by tsrfact [c4]) (by tsrfact [c3])
      (by tsrfact [c6]) (by tsrfact [c15]) hnj HD) $$ HC HΦ Ha [Hs Hr H12 H8 H1 HW Hn Hjs Fr]
    simp only [tsB]; iframe; unfold joinSt; iframe; ipureintro; exact hle
  · rw [if_neg (by rw [show (0x445380#64 + BitVec.ofNat 64 (8 * (k + 1)) - (0x445380#64 + BitVec.ofNat 64 (8 * nj)) == 0) = false by simp; bv_omega]; decide)] at hrip
    iapply (IH (k + 1) (by omega) (by omega) hcfg hrip (by tsrfact [c4]) (by tsrfact [c0])
      (by tsrfact [c2]) (by tsrfact [c3]) (by tsrfact [c6]) (by tsrfact [c15]))
      $$ HC HΦ Ha [Hs Hr H12 H8 H1 HW Hn Hjs Fr]
    simp only [tsB]; iframe; unfold joinSt; iframe; ipureintro; exact hle

end heap

end SafeJIT.X86.Sep
