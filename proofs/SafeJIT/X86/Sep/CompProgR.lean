/-
`compile_program` (`0x404c90`): from the first `lex` call (`0x404d87`) to the end.
-/
import SafeJIT.X86.Sep.CompProgE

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
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr}
  {bs : List Byte} {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404d87`: prime the tokens, compile the statements, finish the function. -/
theorem xcp_run (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * cpW ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) {p : Addr} {e : Em} {ls : List Loc}
    (hI : e.Inv []) {o : Nat} {ln : BitVec 32} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x404d87#64) (h4 : (f .GPR)[4]! = G0[4]! - 24936)
    (h7 : (f .GPR)[7]! = G0[4]! - 24936) (h6 : (f .GPR)[6]! = xcpC G0) (hG : XcpG G0 (f .GPR)) :
    ⊢ codeAt 0x404c90#64 xcpCode -∗ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xcpR E Φ ra dq' pm' fa G0 p -∗
      lxAt (xcpC G0) src bs o ln -∗ tokW (xcpC G0 + 32#64) -∗ tokW (xcpC G0 + 80#64) -∗
      ptsN (xcpC G0 + 128#64) (.own 1) rwPerm 8 (xcpS G0) -∗ emAt (xcpS G0) e -∗
      lvCs (xcpS G0) e -∗ lcAt (xcpS G0) ls e.nlocals -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HS #HC #HΦ #Hsrc HR HL T1 T2 Hcs HE HCs Hlc
  ihave IH := xcp_loop hpr' hal hsl hbs hsrc (E := E) (ra := ra) (dq' := dq') (p := p) $$ Hc HS
    HC HΦ Hsrc
  icases HR with ⟨HB, Lo, H6, W28, W140, Hs0, Hp, Hfn, HTl, HLp, Hpad, HW, HGl, HV, HN, HX⟩
  iapply xcp_lex hsl hal hbs (Or.inl ⟨rfl, rfl⟩) hcfg hrip h4 h7 h6 hG $$ Hc HC HΦ Hsrc Lo H6
    HV HW HL
  iintro %f1 %o1 %ln1 %tk %⟨hcfg1, hrip1, h41, hG1⟩ Lo HT HV HW HL
  iapply xcp_cp1 hal hsl hcfg1 hrip1 h41 hG1 $$ Hc HT T1 T2
  iintro %f2 %⟨hcfg2, hrip2, h42, h72, h62, hG2⟩ H6 T1 T2
  iapply xcp_lex hsl hal hbs (Or.inr ⟨rfl, rfl⟩) hcfg2 hrip2 h42 h72 h62 hG2 $$ Hc HC HΦ Hsrc
    Lo H6 HV HW HL
  iintro %f3 %o3 %ln3 %tk2 %⟨hcfg3, hrip3, h43, hG3⟩ Lo HT HV HW HL
  iapply xcp_cp2 hal hsl hcfg3 hrip3 h43 hG3 $$ Hc HT T1 T2 HV HN
  iintro %f4 %⟨hcfg4, hrip4, h44, h04, hG4⟩ H6 T1 T2 HV HN
  ihave HT := cTkX_intro $$ HL T1 T2
  ihave HP : pStX (xcpC G0) src bs (xcpS G0) e ls $$ [HT Hcs HE HCs Hlc]
  · unfold pStX; iframe
  ihave HR : xcpR E Φ ra dq' pm' fa G0 p $$ [HB Lo H6 W28 W140 Hs0 Hp Hfn HTl HLp Hpad HW HGl HV
    HN HX]
  · unfold xcpR; iframe
  rcases hrip4 with h | h
  · iapply IH $$ %f4 %e %ls %⟨hcfg4, h, h44, h04, hG4, hI⟩ HR HP
  · iapply xcp_tail hpr' hal hsl hI hcfg4 h h44 hG4 $$ Hc HC HΦ HR HP

end

end SafeJIT.X86.Sep
