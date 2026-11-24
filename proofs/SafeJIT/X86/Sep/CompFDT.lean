/-
`function_declaration` (`0x403df0`): the end of the body (`0x403f87`): `expect(c, "}")`,
`finish_function(c)`, restore `c->fs`, store the function in its global, and return.
-/
import SafeJIT.X86.Sep.CompFDA
import SafeJIT.X86.Sep.Globals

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403f87`: the end of the body. -/
theorem xfd_tail (hpr' : pm'.r = true) (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * stS n tb + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hI : e.Inv (B ++ chOpn L e.sp))
    {p nm : Addr} {ig np : Nat} {e' : Em} {ls' : List Loc} (hI' : e'.Inv []) (hnp : np ≤ e'.nlocals)
    (hig : ig < 4096) (htb : tb ≠ 0) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403f87#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24808) (hG : FdG G0 (f .GPR) ig nm) :
    ⊢ codeAt 0x403df0#64 xfdCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xfdR E Φ ra dq' pm' fa src bs s e B L ls n tb G0 p nm np -∗
      pStX G0[7]! src bs (xfdS G0) e' ls' -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc ⟨HB, Lo, H6, Hp, Hfn, HTl', HLp', Hpad, HW, HGl, HV, HN, HX⟩ HP
  icases HB with ⟨H13, H12, H5, H3, Ht, Hra, K, Hold, HE, Hcs, Hlc, HTl, HLp⟩
  ihave %hpm := lx_pm' $$ HC
  ihave #Hrb := ol_lit ol_rbrace (by decide) $$ HC
  have := stS_ge n tb
  have := stS_le n tb
  unfold pStX
  icases HP with ⟨HT, Hfs, HE', Hcs', Hlc'⟩
  unfold lvCs
  icases Hcs' with ⟨%cs, %hn, Hcs'⟩
  generalize hG0 : f .GPR = Gr at *
  -- `expect(c, "}")`
  ihave ⟨Hb, Hsp, S1⟩ := xfd_lo_open 246 (by omega) hsl (a := G0[4]! - 24816 - 1968)
    (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24816) w0]
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403f94#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h4])
  all_goals try (rw [show G0[4]! - (24808 : BitVec 64) - (8 : Addr) = G0[4]! - (24816 : Addr) by
    bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG1 : FdG G0 (f .GPR) ig nm := by
    rw [hgpr]; repeat (first | exact hG | refine FdG.set ?_ (by decide) _)
  have c4 : (f .GPR)[4]! = G0[4]! - 24816 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    rw [h4]; bv_omega
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact hG.1
  have c6 : (f .GPR)[6]! = 0x418449#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    try rfl
  have M := expect_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (fa := fa) (fn := fn) (src := src) (bs := bs) (p := pm) (s := [125]) hcfg hrip rfl hpm
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs (by rw [c6]; decide) (by decide) hsrc
  rw [c4, c7, c6] at M
  iapply M $$ HC HΦ Hsrc Hrb Hsp HW HV HT S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hsp, HW, HV, HT⟩ S0
  subst hra1
  clear M
  have hG2 : FdG G0 (f2 .GPR) ig nm := hG1.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 24808 := by rw [h42]; bv_omega
  clear hk2 hgpr h42 c4 c6 c7 hG1 hG hcfg hrip h4 s6
  generalize hG2' : f2 .GPR = G2 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xfd_lo_close 246 (by omega) hsl (a := G0[4]! - 24816 - 1968) (by bv_omega)
    $$ Hb Hsp S0
  -- `finish_function(c)`
  have hffw : ffWx = 28262 := rfl
  have hstb : 28263 ≤ stS n tb - 3101 := by unfold stS ppS; split; (next h => exact absurd h htb); omega
  ihave ⟨Hb, Hsp, S1⟩ := xfd_lo_open ffWx (by omega) hsl
    (a := G0[4]! - 24816 - BitVec.ofNat 64 (8 * ffWx)) rfl $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24816) w0]
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x403f9c#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [g4])
  all_goals try (rw [show G0[4]! - (24808 : BitVec 64) - (8 : Addr) = G0[4]! - (24816 : Addr) by
    bv_omega])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have hG1 : FdG G0 (f2 .GPR) ig nm := by
    rw [hgpr]; repeat (first | exact hG2 | refine FdG.set ?_ (by decide) _)
  have c4 : (f2 .GPR)[4]! = G0[4]! - 24816 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    rw [g4]; bv_omega
  have c7 : (f2 .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact hG2.1
  have M := finish_function_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (fa := fa) (fn := fn) (s := xfdS G0) (p := p) (nm := nm) (e := e') (cs := cs)
    (ls := ls') (np := np) hcfg hrip rfl (by rw [c4]; bv_omega)
    (by rw [c4]; bv_omega) hI' hn hnp
  rw [c4, c7] at M
  iapply M $$ HC HΦ HV Hsp HW HGl Hfs Hp HE' Hcs' Hlc' Hfn S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%hp0, #Hv, Hsp, HW, HGl, HV, Hfs, Hp, Hlc', Hsh⟩ S0
  subst hra2
  clear M
  have hG3 : FdG G0 (f3 .GPR) ig nm := hG1.ret hk3
  have g4' : (f3 .GPR)[4]! = G0[4]! - 24808 := by rw [h43]; bv_omega
  clear hk3 hgpr h43 c4 c7 hG1 hG2 hcfg g4 s6
  generalize hG3' : f3 .GPR = G3 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xfd_lo_close ffWx (by omega) hsl (a := G0[4]! - 24816 - BitVec.ofNat 64 (8 * ffWx)) rfl
    $$ Hb Hsp S0
  -- restore `c->fs`, store the function's global
  have hS : xfdS G0 = G0[4]! - 24760 := rfl
  simp only [hS]
  rw [ptsN_eq_bytes 8 (G0[4]! - 24760) s]
  xstep Hc with Hold (v := s)
  all_goals try (rw [show G3[4]! + 48#64 = G0[4]! - 24760 by rw [g4']; bv_omega])
  all_goals try mside
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload g4')
  have d2 := congrArg (·[2]!) hgpr
  have d3 := congrArg (·[3]!) hgpr
  simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hG3.1] at d2 d3
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64) (G0[4]! - 24760)]
  xstep Hc with Hfs writes (bytesOf 8 s)
  all_goals try (simp only [d2, d3, hG3.1] at hdat hfit huser ⊢)
  all_goals try mside
  ihave Hfs := ptsN_of_bytes $$ Hfs
  ihave Hold := ptsN_of_bytes $$ Hold
  ihave ⟨%wg, Hg, HGc⟩ := globalsInv_set ig hig $$ HGl
  rw [ptsN_eq_bytes 8 (gVals + _)]
  have hsh := xfd_gaddr ig hig
  xstep Hc
  xstep Hc
  xstep Hc with Hg writes (bytesOf 8 (p ||| objTag))
  all_goals unless_iris (try (simp only [hG3.2.1, hp0, hsh,
    show (18445618173802708992#64 : BitVec 64) = objTag from rfl] at hdat hfit huser ⊢))
  all_goals unless_iris (try mside)
  ihave Hg := ptsN_of_bytes $$ Hg
  ihave HGl := HGc $$ %(p ||| objTag) [] Hg
  · rw [BitVec.or_comm]; iexact Hv
  -- epilogue
  xstep Hc
  have k4 : (f3 .GPR)[4]! = G0[4]! - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g4']
    bv_omega
  have k14 : (f3 .GPR)[14]! = G0[14]! ∧ (f3 .GPR)[15]! = G0[15]! := by
    constructor <;> rw [hgpr] <;> simp (disch := decide) only [vector_set!_getElem!_ne]
    · exact hG3.2.2.2.2.1
    · exact hG3.2.2.2.2.2
  clear hgpr
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc with H3 (v := G0[3]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload k4)
  xstep Hc with H5 (v := G0[5]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload k4)
  xstep Hc with H12 (v := G0[12]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload k4)
  xstep Hc with H13 (v := G0[13]!)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload k4)
  xstep Hc with Hra (v := ra)
  all_goals try ((try rw [bytesOf_qword] at hdat hfit); sload k4)
  rw [bytesOf_qword G0[3]!, bytesOf_qword G0[5]!, bytesOf_qword G0[12]!, bytesOf_qword G0[13]!]
  ihave H3 := p_slot_of_qword $$ H3
  ihave H5 := p_slot_of_qword $$ H5
  ihave H12 := p_slot_of_qword $$ H12
  ihave H13 := p_slot_of_qword $$ H13
  ihave HS := fs_fin $$ [Hold Hp Hsh Hlc' HTl' HLp' Hpad]
  · iframe
  ihave H6 := (slots_tokW _).2 $$ H6
  ihave Hs := slots_cat (stS n tb - 3101) 6 (by bv_omega) $$ Lo H6
  ihave Hs := slots_cat (stS n tb - 3101 + 6) 3089 (by bv_omega) $$ Hs HS
  ihave Hs := slots_cat (stS n tb - 3101 + 6 + 3089) 2 (by bv_omega) $$ Hs Ht
  ihave Hs := slots_cat (stS n tb - 3101 + 6 + 3089 + 2) 1 (by bv_omega) $$ Hs H3
  ihave Hs := slots_cat (stS n tb - 3101 + 6 + 3089 + 2 + 1) 1 (by bv_omega) $$ Hs H5
  ihave Hs := slots_cat (stS n tb - 3101 + 6 + 3089 + 2 + 1 + 1) 1 (by bv_omega) $$ Hs H12
  ihave Hs := slots_cat (stS n tb - 3101 + 6 + 3089 + 2 + 1 + 1 + 1) 1 (by bv_omega) $$ Hs H13
  rw [show stS n tb - 3101 + 6 + 3089 + 2 + 1 + 1 + 1 + 1 = stS n tb by omega]
  iapply K $$ %f3 %⟨hcfg, hrip, ?_, ?_⟩ [Hs HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX] Hra
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, k4]; bv_omega
  · simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k14.1, k14.2]
  unfold xfdPost stPost pStX
  isplitl [Hs]
  · iexact Hs
  iexists e, ls, L
  isplitr
  · ipureintro; exact StE.refl hI
  iframe
  unfold lvCs
  iexact Hcs

end

end SafeJIT.X86.Sep
