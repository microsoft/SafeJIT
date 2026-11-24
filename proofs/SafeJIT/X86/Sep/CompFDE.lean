/-
`function_declaration` (`0x403df0`): after `xmalloc` (`0x403e78`): zero the new `Function`,
store its name, install the new `FnState`, `expect(c, "(")`, and the parameter loop.
-/
import SafeJIT.X86.Sep.CompFDD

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

variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_ident_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.declare_local_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403e78` (RAX = the new `Function` `p`, zeroed): set up the function and its state. -/
theorem xfd_init (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * stS n tb + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hI : e.Inv (B ++ chOpn L e.sp))
    (htb : tb ≠ 0) (hn : n ≤ 1000) {p nm : Addr} {sn : List Byte} {ig : Nat} (hig : ig < 4096)
    (hnm : nm ≠ 0 ∧ sn.length ≤ bs.length)
    (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + 136 < 2 ^ 64)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403e78#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24808) (hG : FdG G0 (f .GPR) ig nm) (h0 : (f .GPR)[0]! = p) :
    ⊢ codeAt 0x403df0#64 xfdCode -∗ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ □ cstrQ nm .discard rwPerm sn -∗
      xfdF E Φ ra dq' pm' fa src bs s e B L n tb G0 -∗ xfdLo G0 n tb -∗
      slots (G0[4]! - 24808) 6 -∗ ptsN (xfdS G0) (.own 1) rwPerm 8 s -∗
      bytesAt (xfdS G0 + 8#64) rwPerm (List.replicate 24704 0) -∗
      bytesAt p rwPerm (List.replicate 136 0) -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ cTkX G0[7]! src bs -∗
      ptsN (G0[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗ lcAt s ls e.nlocals -∗
      nestAt G0[7]! n -∗ tlAt s tb -∗ lpAt s L -∗ cxX G0[7]! -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HS #HC #HΦ #Hsrc #Hnm HF Lo S6 HS0 Z Hblk HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX
  have := stS_ge n tb
  have := stS_le n tb
  have hst : 247 ≤ stS n tb - 3101 := by
    have h0 : ¬ tb = 0#8 := htb
    unfold stS; rw [if_neg h0]; omega
  generalize hG0 : f .GPR = Gr at *
  have h3 : Gr[3]! = G0[7]! := hG.1
  ihave ⟨HS8, Z⟩ := zcut (a := xfdS G0 + 8#64) (b := xfdS G0 + 16#64) 8 24696 (by bv_omega) $$ Z
  ihave ⟨P0, Q⟩ := zcut (a := p) (b := p + 8#64) 8 128 (by bv_omega) $$ Hblk
  ihave ⟨Q, P128⟩ := (zeros_split (a := p + 8#64) (b := p + 128#64) 128 120 (by omega)
    (by bv_omega)).1 $$ Q
  ihave P128 := zeros_ptsN 8 $$ P128
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (xfdS G0 + 8#64) 0]
  xstep Hc with HS8 writes (bytesOf 8 p)
  all_goals try (rw [h4, show G0[4]! - (24808 : BitVec 64) + 56#64 = xfdS G0 + 8#64 by bv_omega])
  all_goals try (rw [h0])
  all_goals try mside
  ihave HS8 := ptsN_of_bytes $$ HS8
  xstep Hc
  rw [ptsN_eq_bytes 8 p 0]
  xstep Hc with P0 writes (bytesOf 8 0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h0])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (p + 128#64) 0]
  xstep Hc with P128 writes (bytesOf 8 0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h0])
  all_goals try mside
  have hand : p + 8#64 &&& 18446744073709551608#64 = p + 8#64 := by
    have hq : p &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and]
      rw [show (BitVec.toNat 15#64) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simp; omega
    bv_decide
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have r1 : ((f .GPR)[1]!).toNat = 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; simp only [gpr32]
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0, hand, show p - (p + 8#64) + 136#64 = 128#64 by bv_omega]; rfl
  have r7 : (f .GPR)[7]! = p + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0, hand]
  have r0 : (f .GPR)[0]! = 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rfl
  have r6 : (f .GPR)[6]! = 0x418104#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hG1 : FdG G0 (f .GPR) ig nm := by xfdg
  have r4 : (f .GPR)[4]! = G0[4]! - 24808 := by xfdreg; exact h4
  clear e1 hgpr
  ihave Q : bytesAt (p + 8#64) rwPerm (List.replicate (8 * 16) 0) $$ [Q P128]
  · rw [show 8 * 16 = 128 from rfl]
    iapply (zeros_split (a := p + 8#64) (b := p + 128#64) 128 120 (by omega) (by bv_omega)).2
    isplitl [Q]
    · iexact Q
    rw [show 128 - 120 = 8 from rfl, ← bytesOf_zero]; iexact P128
  iapply (wp_stosq0 (a := 0x403df0#64) (bs := xfdCode) (d := p + 8#64) (N := 16) (pd := rwPerm)
    hcfg hrip (by decide) r7 r0 r1 (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) rfl rfl) $$ Hc Q
  inext
  iintro Q %f3 %hm3
  obtain ⟨hcfg3, hrip3, hg3, -⟩ := hm3
  simp only [vectorUpdate, Functions.RDI, Functions.RCX] at hg3
  have hG2 : FdG G0 (f3 .GPR) ig nm := by
    rw [hg3]; repeat (first | assumption | refine FdG.set ?_ (by decide) _)
  have s4 : (f3 .GPR)[4]! = G0[4]! - 24808 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r4
  have s6 : (f3 .GPR)[6]! = 0x418104#64 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r6
  replace hrip3 : f3 .RIP = 0x403ead#64 := by rw [hrip3]; rfl
  clear hg3 hG1 r0 r1 r4 r6 r7 hrip hcfg hG h4 h0
  generalize hG3 : f3 .GPR = G3 at *
  have hS56 : G3[4]! + 56#64 = xfdS G0 + 8#64 := by rw [s4]; bv_omega
  have g3 : G3[3]! = G0[7]! := hG2.1
  xstep Hc
  rw [ptsN_eq_bytes 8 (xfdS G0 + 8#64) p]
  xstep Hc with HS8 (v := p)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [hS56])
  all_goals try mside
  ihave HS8 := ptsN_of_bytes $$ HS8
  ihave Hb : bytesAt p rwPerm (List.replicate 136 0) $$ [P0 Q]
  · iapply (zeros_split (a := p) (b := p + 8#64) 136 8 (by omega) (by bv_omega)).2
    rw [show 136 - 8 = 8 * 16 from rfl, ← bytesOf_zero 8]
    isplitl [P0]
    · iexact P0
    iexact Q
  ihave ⟨F8, F16, Fz⟩ := fn_zero p $$ Hb
  rw [ptsN_eq_bytes 8 (p + 8#64) 0]
  xstep Hc with F8 writes (bytesOf 8 nm)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [hG2.2.2.1])
  all_goals try mside
  ihave F8 := ptsN_of_bytes $$ F8
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) s]
  xstep Hc with Hfs writes (bytesOf 8 (xfdS G0))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [g3])
  all_goals try (rw [hG2.2.2.2.1])
  all_goals try mside
  ihave Hfs := ptsN_of_bytes $$ Hfs
  ihave ⟨ZA, Z⟩ := (zeros_split (a := xfdS G0 + 16#64) (b := xfdS G0 + 24680#64) 24696 24664
    (by omega) (by bv_omega)).1 $$ Z
  rw [show 24696 - 24664 = 8 + 24 from rfl]
  ihave ⟨ZM, ZB⟩ := zcut (a := xfdS G0 + 24680#64) (b := xfdS G0 + 24688#64) 8 24 (by bv_omega) $$ Z
  rw [ptsN_eq_bytes 8 (xfdS G0 + 24680#64) 0]
  xstep Hc with ZM writes (bytesOf 8 18446744073709551615#64)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [s4, show G0[4]! - (24808 : BitVec 64) + 24728#64 = xfdS G0 + 24680#64 by bv_omega])
  all_goals try mside
  ihave ZM := ptsN_of_bytes $$ ZM
  have k4 : (f3 .GPR)[4]! = G0[4]! - 24808 := by xfdreg; exact s4
  have k7 : (f3 .GPR)[7]! = G0[7]! := by xfdreg; exact g3
  have k6 : (f3 .GPR)[6]! = 0x418104#64 := by xfdreg; exact s6
  have kG : FdG G0 (f3 .GPR) ig nm := by xfdg
  iapply (xfd_lpar (p := p) (sn := sn) hpr' hal hsl hbs hsrc hI htb hn hig hnm ⟨hp.1, hp.2.1⟩
    hcfg hrip k4 kG k7 k6) $$ Hc HS HC HΦ Hsrc Hnm HF Lo S6 HS0 HW HGl HV HT HE Hcs Hlc HN HTl
    HLp HX HS8 F16 Fz F8 Hfs ZA ZM ZB
