/-
`parse_prec_inner` (`0x402e50`): the operand `primary_postfix(c)` (`0x402ec4`) and the prefix
`++`/`--` (`0x40352f`).
-/
import SafeJIT.X86.Sep.CompPKP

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
  [SafeJIT.Holds SafeJIT.X86.Sep.store_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.load_lv_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.increment_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.pp_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402ec4`: the operand `primary_postfix(c)`, saved at `RSP`; then a postfix `++`/`--` if
`cur` is punctuation, else on at `0x402edf`. -/
theorem pkq_pp (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8) (hn : n ≤ 1000)
    (hsl : 8 * ppS n + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hinv : e0.Inv opn)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402ec4#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h5 : (f .GPR)[5]! = G0[7]!) :
    ⊢ pkB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 e0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hG : f .GPR = Gr at *
  xstep Hc
  iapply (pk_pp (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hal hn hsl hbs hsrc
    (a := 0x402ec7#64) (by decide) hcfg hrip (by pkgr h4) (by pkgr h5) hinv)
    $$ Hc HPI HC HΦ Hsrc Lo HW HGl HV HPs HN
  iintro %f2 %e %kd %i %⟨⟨hcfg2, hrip2, h24, hk2⟩, hok, hlv⟩ #Hpn Lo HW HGl HV HPs HN
  have g5 : (f2 .GPR)[5]! = G0[7]! := by rw [hk2 5 (by decide)]; pkgr h5
  replace hrip2 : f2 .RIP = 0x402ecc#64 := by rw [hrip2]; rfl
  obtain ⟨W, hW⟩ : ∃ W, (f2 .GPR)[0]! = W := ⟨_, rfl⟩
  rw [hW] at hlv
  clear hk2 hgpr hcfg hrip
  generalize hG2 : f2 .GPR = G2 at *
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTkX_eq.1 $$ HT
  ihave ⟨%hb1, K1, P1, X1, N1, L1, M1, St1, Q1, P12, #D1⟩ := tokAtX_eq.1 $$ T1
  rw [ptsN_eq_bytes 4 (G0[7]! + 32#64)]
  xstep Hc with K1 (v := t1.kind)
  all_goals try rw [g5]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  ihave K1 := ptsN_of_bytes $$ K1
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 L1 M1 St1 Q1 P12 D1
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HPs : pStX G0[7]! src bs s e ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  have c4 : (f2 .GPR)[4]! = G0[4]! - 120 := by pkgr h24
  have c5 : (f2 .GPR)[5]! = G0[7]! := by pkgr g5
  have c0 : (f2 .GPR)[0]! = W := by pkgr hW
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Fsl, Fra, Fk⟩
  ihave ⟨⟨%u, Sa⟩, Sl⟩ := slots_succ.1 $$ Fsl
  rw [show G0[4]! - (120 : Addr) + (8 : Addr) = G0[4]! - 112 by bv_omega]
  rw [ptsN_eq_bytes 8 (G0[4]! - 120) u]
  xstep Hc with Sa writes (bytesOf 8 W)
  all_goals try (rw [c0])
  all_goals try pside c4
  all_goals try (pside)
  ihave Sa := ptsN_of_bytes $$ Sa
  ihave HF : pkFL E Φ ra dq' pm' fa src bs s e0 opn ls n G0 W $$
      [F15 F14 F13 F12 F5 F3 Sa Sl Fra Fk]
  · unfold pkFL; iframe
  have d4 : (f2 .GPR)[4]! = G0[4]! - 120 := by pkgr c4
  have d5 : (f2 .GPR)[5]! = G0[7]! := by pkgr c5
  clear hgpr
  generalize hG4 : f2 .GPR = G4 at *
  xstep Hc
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (pkp_post hpr' hal hn hsl hbs hsrc hok hlv.c ⟨hlv.1, hlv.2.1⟩ hcfg hrip
      (by pkgr d4) (by pkgr d5)) $$ HP Hpn HF Lo HW HGl HV HPs HN
  iapply (pkp_kd hpr' hal hn hsl hbs hsrc hok hlv.c ⟨hlv.1, hlv.2.1⟩ hcfg hrip
    (by pkgr d4) (by pkgr d5)) $$ HP Hpn HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
