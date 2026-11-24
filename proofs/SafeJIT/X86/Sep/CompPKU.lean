/-
`parse_prec_inner` (`0x402e50`): the prologue, the prefix operators `!`, `~`, `+`, `-`
(`accept` calls), the kind check, and `ppi_spec` by Löb induction.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.CompPKR
import SafeJIT.X86.Sep.CompPKJ

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_op_effect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_em.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_const_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.mk_number_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.store_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.accept_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.increment_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.pp_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402eb5`: a `++`/`--` token (kind 3 or 4) goes to `0x40352f`, anything else to the
operand at `0x402ec4`. -/
theorem pku_kind (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402eb5#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!) :
    ⊢ pkB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hG : f .GPR = Gr at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64)]
  xstep Hc with K1 (v := t1.kind)
  all_goals try rw [h5]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  ihave K1 := ptsN_of_bytes $$ K1
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by pkgr h4
  have c5 : (f .GPR)[5]! = G0[7]! := by pkgr h5
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pkr_pre hpr' hal hn hsl hbs hsrc hinv hcfg hrip (by pkgr c4) (by pkgr c5))
      $$ HP HF Lo HW HGl HV HPs HN
  iapply (pkq_pp hpr' hal hn hsl hbs hsrc hinv hcfg hrip (by pkgr c4) (by pkgr c5))
    $$ HP HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402ea8`: `accept(c, "-")`. -/
theorem pku_a4 (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402ea8#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h7 : (f .GPR)[7]! = G0[7]!) (h6 : (f .GPR)[6]! = 0x41822d#64) :
    ⊢ pkB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := ol_lit (pm := pm) (fa := fa) (fn := fn) pk_minus_ro (by decide) $$ HC
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  have M := pk_accept (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs)
    (p := pm) (w := [45]) hpm hal hn hsl hbs (a := 0x402ea8#64) (by decide) hcfg hrip h4 h7
  rw [h6] at M
  iapply M $$ Hc HC HΦ Hsrc Hw Lo HV HW HT
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Lo HV HW HT
  have g5 : (f2 .GPR)[5]! = G0[7]! := by rw [hk2 5 (by decide)]; exact h5
  clear hk2
  have hcfg := hcfg2
  have hrip : f2 .RIP = 0x402ead#64 := by rw [hrip2]; rfl
  clear hrip2 hcfg2
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pkj_minus hal hn hsl hbs hsrc hinv hcfg hrip (by pkgr h42) (by pkgr g5)) $$ HP HF Lo HW HGl HV HPs HN
  have d4 : (f2 .GPR)[4]! = G0[4]! - 120 := by pkgr h42
  have d5 : (f2 .GPR)[5]! = G0[7]! := by pkgr g5
  iapply (pku_kind hpr' hal hn hsl hbs hsrc hinv hcfg hrip d4 d5)
    $$ HP HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402e93`: `accept(c, "+")`. -/
theorem pku_a3 (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402e93#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h7 : (f .GPR)[7]! = G0[7]!) (h6 : (f .GPR)[6]! = 0x41822a#64) :
    ⊢ pkB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := ol_lit (pm := pm) (fa := fa) (fn := fn) pk_plus_ro (by decide) $$ HC
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  have M := pk_accept (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs)
    (p := pm) (w := [43]) hpm hal hn hsl hbs (a := 0x402e93#64) (by decide) hcfg hrip h4 h7
  rw [h6] at M
  iapply M $$ Hc HC HΦ Hsrc Hw Lo HV HW HT
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Lo HV HW HT
  have g5 : (f2 .GPR)[5]! = G0[7]! := by rw [hk2 5 (by decide)]; exact h5
  clear hk2
  have hcfg := hcfg2
  have hrip : f2 .RIP = 0x402e98#64 := by rw [hrip2]; rfl
  clear hrip2 hcfg2
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pki_un hal hn hsl hbs hsrc hinv (a := 0x4034af#64) (op := 30) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hcfg hrip (by pkgr h42) (by pkgr g5)) $$ HP HF Lo HW HGl HV HPs HN
  have d4 : (f2 .GPR)[4]! = G0[4]! - 120 := by pkgr h42
  have d5 : (f2 .GPR)[5]! = G0[7]! := by pkgr g5
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  xstep Hc
  iapply (pku_a4 hpr' hal hn hsl hbs hsrc hinv hcfg hrip (by pkgr d4) (by pkgr d5) (by pkgr d5)
    (by pkgr rfl)) $$ HP HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402e7e`: `accept(c, "~")`. -/
theorem pku_a2 (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402e7e#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h7 : (f .GPR)[7]! = G0[7]!) (h6 : (f .GPR)[6]! = 0x41814f#64) :
    ⊢ pkB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := ol_lit (pm := pm) (fa := fa) (fn := fn) pk_tilde_ro (by decide) $$ HC
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  have M := pk_accept (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs)
    (p := pm) (w := [126]) hpm hal hn hsl hbs (a := 0x402e7e#64) (by decide) hcfg hrip h4 h7
  rw [h6] at M
  iapply M $$ Hc HC HΦ Hsrc Hw Lo HV HW HT
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Lo HV HW HT
  have g5 : (f2 .GPR)[5]! = G0[7]! := by rw [hk2 5 (by decide)]; exact h5
  clear hk2
  have hcfg := hcfg2
  have hrip : f2 .RIP = 0x402e83#64 := by rw [hrip2]; rfl
  clear hrip2 hcfg2
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pki_un hal hn hsl hbs hsrc hinv (a := 0x40303c#64) (op := 29) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hcfg hrip (by pkgr h42) (by pkgr g5)) $$ HP HF Lo HW HGl HV HPs HN
  have d4 : (f2 .GPR)[4]! = G0[4]! - 120 := by pkgr h42
  have d5 : (f2 .GPR)[5]! = G0[7]! := by pkgr g5
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  xstep Hc
  iapply (pku_a3 hpr' hal hn hsl hbs hsrc hinv hcfg hrip (by pkgr d4) (by pkgr d5) (by pkgr d5)
    (by pkgr rfl)) $$ HP HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402e69`: `accept(c, "!")`. -/
theorem pku_a1 (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402e69#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!)
    (h7 : (f .GPR)[7]! = G0[7]!) (h6 : (f .GPR)[6]! = 0x41814d#64) :
    ⊢ pkB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  ihave #Hw := ol_lit (pm := pm) (fa := fa) (fn := fn) pk_bang_ro (by decide) $$ HC
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  have M := pk_accept (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs)
    (p := pm) (w := [33]) hpm hal hn hsl hbs (a := 0x402e69#64) (by decide) hcfg hrip h4 h7
  rw [h6] at M
  iapply M $$ Hc HC HΦ Hsrc Hw Lo HV HW HT
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Lo HV HW HT
  have g5 : (f2 .GPR)[5]! = G0[7]! := by rw [hk2 5 (by decide)]; exact h5
  clear hk2
  have hcfg := hcfg2
  have hrip : f2 .RIP = 0x402e6e#64 := by rw [hrip2]; rfl
  clear hrip2 hcfg2
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pki_un hal hn hsl hbs hsrc hinv (a := 0x4030c7#64) (op := 28) (Or.inl ⟨rfl, rfl⟩) hcfg hrip (by pkgr h42) (by pkgr g5)) $$ HP HF Lo HW HGl HV HPs HN
  have d4 : (f2 .GPR)[4]! = G0[4]! - 120 := by pkgr h42
  have d5 : (f2 .GPR)[5]! = G0[7]! := by pkgr g5
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  xstep Hc
  iapply (pku_a2 hpr' hal hn hsl hbs hsrc hinv hcfg hrip (by pkgr d4) (by pkgr d5) (by pkgr d5)
    (by pkgr rfl)) $$ HP HF Lo HW HGl HV HPs HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- One unfolding of `PPIX`: the prologue, then the body with the recursive calls justified by
`▷ PPIX`. -/
theorem pku_step : (▷ PPIX : IP) ⊢ PPIX := by
  conv => rhs; unfold PPIX
  iintro #IH
  imodintro
  iintro %E %Φ %ra %dq' %pm' %f %pm %fa %fn %src %bs %s %e %opn %ls %n %prec
    %⟨hcfg, hrip, hpr', hal, hsl, -, -, hn, hinv, hbs, hsrc0, hsrc1⟩ #HC #HΦ #Hsrc Hs HW HGl HV
    HP HN Hra K
  have hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64 := ⟨hsrc0, hsrc1⟩
  replace hrip : f .RIP = 0x402e50#64 := hrip
  generalize hG : f .GPR = G0 at *
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hc := pk_code $$ Ht
  have hp1 := ppS_le n
  have hp0 := ppS_ge n
  ihave Hs := (show slots (G0[4]! - BitVec.ofNat 64 (8 * ppS n)) (ppS n) ⊢
      slots (G0[4]! - BitVec.ofNat 64 (8 * ppS n)) (ppS n - 15 + 9 + 1 + 1 + 1 + 1 + 1 + 1) by
    rw [show ppS n - 15 + 9 + 1 + 1 + 1 + 1 + 1 + 1 = ppS n by omega]; try exact .rfl) $$ Hs
  ihave ⟨Hs, H15⟩ := (slots_split (b := G0[4]! - 8) (ppS n - 15 + 9 + 1 + 1 + 1 + 1 + 1) 1
    (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H14⟩ := (slots_split (b := G0[4]! - 16) (ppS n - 15 + 9 + 1 + 1 + 1 + 1) 1
    (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H13⟩ := (slots_split (b := G0[4]! - 24) (ppS n - 15 + 9 + 1 + 1 + 1) 1
    (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H12⟩ := (slots_split (b := G0[4]! - 32) (ppS n - 15 + 9 + 1 + 1) 1
    (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H5⟩ := (slots_split (b := G0[4]! - 40) (ppS n - 15 + 9 + 1) 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, H3⟩ := (slots_split (b := G0[4]! - 48) (ppS n - 15 + 9) 1 (by bv_omega)).1 $$ Hs
  ihave ⟨Lo, Hsl⟩ := (slots_split (b := G0[4]! - 120) (ppS n - 15) 9 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w15, H15⟩, -⟩ := slots_succ.1 $$ H15
  ihave ⟨⟨%w14, H14⟩, -⟩ := slots_succ.1 $$ H14
  ihave ⟨⟨%w13, H13⟩, -⟩ := slots_succ.1 $$ H13
  ihave ⟨⟨%w12, H12⟩, -⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ H5
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ H3
  rw [ptsN_eq_bytes 8 (G0[4]! - 8) w15, ptsN_eq_bytes 8 (G0[4]! - 16) w14,
    ptsN_eq_bytes 8 (G0[4]! - 24) w13, ptsN_eq_bytes 8 (G0[4]! - 32) w12,
    ptsN_eq_bytes 8 (G0[4]! - 40) w5, ptsN_eq_bytes 8 (G0[4]! - 48) w3]
  have hs0 : G0[4]! = G0[4]! - 0 := by bv_omega
  xstep Hc with H15 writes (bytesOf 8 G0[15]!)
  all_goals try pside hs0
  have hs8 : (f .GPR)[4]! = G0[4]! - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_omega
  xstep Hc with H14 writes (bytesOf 8 G0[14]!)
  all_goals try pside hs8
  xstep Hc
  xstep Hc
  have hs16 : (f .GPR)[4]! = G0[4]! - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_omega
  xstep Hc with H13 writes (bytesOf 8 G0[13]!)
  all_goals try pside hs16
  have hs24 : (f .GPR)[4]! = G0[4]! - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_omega
  xstep Hc with H12 writes (bytesOf 8 G0[12]!)
  all_goals try pside hs24
  have hs32 : (f .GPR)[4]! = G0[4]! - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_omega
  xstep Hc with H5 writes (bytesOf 8 G0[5]!)
  all_goals try pside hs32
  xstep Hc
  have hs40 : (f .GPR)[4]! = G0[4]! - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_omega
  xstep Hc with H3 writes (bytesOf 8 G0[3]!)
  all_goals try pside hs40
  xstep Hc
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_omega
  have c5 : (f .GPR)[5]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have c6 : (f .GPR)[6]! = 0x41814d#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  ihave HF : pkFr E Φ ra dq' pm' fa src bs s e opn ls n G0 $$ [H15 H14 H13 H12 H5 H3 Hsl Hra K]
  · unfold pkFr; iframe
  ihave #HH := pkh_loop (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e0 := e) (opn := opn) (ls := ls)
    (n := n) (G0 := G0) hpr' hal hn hsl hbs hsrc $$ Hc IH HC HΦ Hsrc
  ihave #HPP := pkP_mk (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (s := s) (e0 := e) (opn := opn) (ls := ls)
    (n := n) (G0 := G0) $$ Hc IH HC HΦ Hsrc HH
  iapply (pku_a1 (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm) (fa := fa)
    (fn := fn) (src := src) (bs := bs) (s := s) (e0 := e) (opn := opn) (ls := ls) (n := n)
    (G0 := G0) hpr' hal hn hsl hbs hsrc hinv hcfg hrip c4 c5 c7 c6) $$ HPP HF Lo HW HGl HV HP HN

spec_holds ppi_spec := by
  iloeb as IH
  iapply pku_step
  iexact IH

end

end SafeJIT.X86.Sep
