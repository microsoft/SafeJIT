/-
`function_declaration` (`0x403df0`): `expect(c, "(")` (`0x403ecc`) with the new function and
its `FnState` in place, and on to the parameter loop.
-/
import SafeJIT.X86.Sep.CompFDQ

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
  {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `function_declaration`'s frame above its locals: the saved registers, the padding, the
return address and the continuation. -/
abbrev xfdF (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e : Em) (B : List (Nat × Nat)) (L : List Lp)
    (n : Nat) (tb : BitVec 8) (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (G0[4]! - 8) rwPerm (bytesOf 8 G0[13]!) ∗
    bytesAt (G0[4]! - 16) rwPerm (bytesOf 8 G0[12]!) ∗
    bytesAt (G0[4]! - 24) rwPerm (bytesOf 8 G0[5]!) ∗
    bytesAt (G0[4]! - 32) rwPerm (bytesOf 8 G0[3]!) ∗ slots (G0[4]! - 48) 2 ∗
    bytesQ G0[4]! dq' pm' (qword ra) ∗
    retK E Φ G0[4]! ra dq' pm' G0 (xfdPost fa src bs s e B L n tb G0))

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_ident_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.declare_local_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403ecc`: `expect(c, "(")`, then the parameter loop with no parameters. -/
theorem xfd_lpar (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * stS n tb + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hI : e.Inv (B ++ chOpn L e.sp))
    (htb : tb ≠ 0) (hn : n ≤ 1000) {p nm : Addr} {sn : List Byte} {ig : Nat} (hig : ig < 4096)
    (hnm : nm ≠ 0 ∧ sn.length ≤ bs.length) (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403ecc#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24808) (hG : FdG G0 (f .GPR) ig nm)
    (h7 : (f .GPR)[7]! = G0[7]!) (h6 : (f .GPR)[6]! = 0x418104#64) :
    ⊢ codeAt 0x403df0#64 xfdCode -∗ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ □ cstrQ nm .discard rwPerm sn -∗
      xfdF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xfdLo G0 n tb -∗
      slots (G0[4]! - 24808) 6 -∗ ptsN (xfdS G0) (.own 1) rwPerm 8 s -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ cTkX G0[7]! src bs -∗
      emAt s e -∗ lvCs s e -∗ lcAt s ls e.nlocals -∗
      nestAt G0[7]! n -∗ tlAt s tb -∗ lpAt s L -∗ cxX G0[7]! -∗
      ptsN (xfdS G0 + 8#64) (.own 1) rwPerm 8 p -∗ ptsN (p + 16#64) (.own 1) rwPerm 4 0 -∗
      fnZ p -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 nm -∗
      ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 (xfdS G0) -∗
      bytesAt (xfdS G0 + 16#64) rwPerm (List.replicate 24664 0) -∗
      ptsN (xfdS G0 + 24680#64) (.own 1) rwPerm 8 18446744073709551615#64 -∗
      bytesAt (xfdS G0 + 24688#64) rwPerm (List.replicate 24 0) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HS #HC #HΦ #Hsrc #Hnm HF Lo S6 HS0 HW HGl HV HT HE Hcs Hlc HN HTl HLp HX HS8 F16 Fz
    F8 Hfs ZA ZM ZB
  have := stS_ge n tb
  have := stS_le n tb
  have hst : 247 ≤ stS n tb - 3101 := by
    have h0 : ¬ tb = 0#8 := htb
    unfold stS; rw [if_neg h0]; omega
  ihave %hpm := lx_pm' $$ HC
  ihave #Hlp := ol_lit xfd_lpar_ro (by decide) $$ HC
  generalize hG0 : f .GPR = Gr at *
  ihave ⟨Hb, Hsp, S1⟩ := xfd_lo_open 246 (by omega) hsl (a := G0[4]! - 24816 - 1968)
    (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24816) w0]
  have hs8 : Gr[4]! - (8 : BitVec 64) = G0[4]! - 24816 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403ed1#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : FdG G0 (f .GPR) ig nm := by xfdg
  have c4 : (f .GPR)[4]! = G0[4]! - 24816 := by xfdreg; exact hs8
  have c7 : (f .GPR)[7]! = G0[7]! := by xfdreg; exact h7
  have c6 : (f .GPR)[6]! = 0x418104#64 := by xfdreg; exact h6
  have M := expect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (p := pm) (s := [40]) hcfg hrip rfl hpm
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs (by rw [c6]; decide) (by decide) hsrc
  rw [c4, c7, c6] at M
  iapply M $$ HC HΦ Hsrc Hlp Hsp HW HV HT S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hsp, HW, HV, HT⟩ S0
  subst hra1
  clear M
  have hG2 : FdG G0 (f2 .GPR) ig nm := hG1.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 24808 := by rw [h42]; bv_omega
  clear hk2 hgpr h42 c4 c6 c7 hG1 hG hcfg hrip h4 h6 h7 hs8
  generalize hG2' : f2 .GPR = G2 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xfd_lo_close 246 (by omega) hsl (a := G0[4]! - 24816 - 1968) (by bv_omega)
    $$ Hb Hsp S0
  xstep Hc
  have hG3 : FdG G0 (f2 .GPR) ig nm := by first | exact hG2 | (rw [hgpr]; exact hG2) | xfdg
  have k4 : (f2 .GPR)[4]! = G0[4]! - 24808 := by
    first | exact g4 | (rw [hgpr]; exact g4) | (xfdreg; exact g4)
  ihave ⟨HE0, HC0, HL0, HT0, HP0, Hpad⟩ := fs_init (xfdS G0) 0 $$ [ZA ZM ZB]
  · iframe
  ihave Hfn := fn_fresh (np := 0) (pn := rwPerm) (sn := sn) hp ⟨rfl, hnm.1, by omega⟩
    $$ [F8 Hnm F16 Fz]
  · iframe; imodintro; iexact Hnm
  ihave HP : pStX G0[7]! src bs (xfdS G0) (e0 0) [] $$ [HT Hfs HE0 HC0 HL0]
  · unfold pStX lvCs
    rw [show (e0 0).nlocals = 0 from rfl, show (e0 0).nics = 0 from rfl]
    iframe HT Hfs HE0 HL0
    iexists []; isplitr
    · ipureintro; rfl
    iexact HC0
  ihave H6 := (slots_tokW _).1 $$ S6
  ihave HB : xfdB E Φ ra dq' pm' fa src bs s e B L ls n tb G0 $$ [HF HS0 HE Hcs Hlc HTl HLp]
  · unfold xfdF xfdB; icases HF with ⟨F1, F2, F3, F4, F5, F6, F7⟩; iframe
  ihave #IH := xfd_ploop (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (s := s) (ls := ls) (p := p)
    (nm := nm) hpr' hal hsl hbs hsrc hI htb hn hig $$ Hc HS HC HΦ Hsrc
  iapply IH $$ %f2 %0 %([] : List Loc) %⟨hcfg, hrip, k4, hG3⟩ [HB Lo H6 HS8 Hfn HT0 HP0 Hpad HW HGl HV HN HX] HP
  unfold xfdR; iframe

end

end SafeJIT.X86.Sep
