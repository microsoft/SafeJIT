/-
`function_declaration` (`0x403df0`): one statement of the body (`0x403f44`): `nesting++`,
`statement_inner(c)`, `nesting--`.
-/
import SafeJIT.X86.Sep.CompFDA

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

/-- A statement at nesting `n + 1` fits below `function_declaration`'s frame. -/
theorem xfd_stS {n : Nat} {tb : BitVec 8} (htb : tb ≠ 0) (hn : n + 1 ≤ 1000) :
    stS (n + 1) 0#8 + 1 ≤ stS n tb - 3101 := by
  have h0 : ¬ tb = 0#8 := htb
  unfold stS ppS; rw [if_neg h0, if_pos rfl]; omega

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
  {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The body's loop head `0x403f6d` (the Löb hypothesis). -/
abbrev xfdH (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa src : Addr)
    (bs : List Byte) (s : Addr) (e : Em) (B : List (Nat × Nat)) (L : List Lp) (ls : List Loc)
    (n : Nat) (tb : BitVec 8) (G0 : Vector (BitVec 64) 16) (p nm : Addr) (ig np : Nat) : IP :=
  iprop(∀ (f : Regs) (e' : Em) (ls' : List Loc), ⌜Cfg f ∧ f .RIP = 0x403f6d#64 ∧
      (f .GPR)[4]! = G0[4]! - 24808 ∧ FdG G0 (f .GPR) ig nm ∧ e'.Inv [] ∧ np ≤ e'.nlocals⌝ -∗
    xfdR E Φ ra dq' pm' fa src bs s e B L ls n tb G0 p nm np -∗
    pStX G0[7]! src bs (xfdS G0) e' ls' -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x403f44`: one statement of the body, one nesting level deeper. -/
theorem xfd_stmt (hal : G0[4]!.toNat % 16 = 8)
    (hsl : 8 * stS n tb + 8 ≤ G0[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (htb : tb ≠ 0) (hn : n ≤ 1000)
    {p nm : Addr} {ig np : Nat} {e' : Em} {ls' : List Loc} (hI' : e'.Inv []) (hnp : np ≤ e'.nlocals)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403f44#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24808) (hG : FdG G0 (f .GPR) ig nm) :
    ⊢ codeAt 0x403df0#64 xfdCode -∗ □ STIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗
      □ xfdH E Φ ra dq' pm' fa src bs s e B L ls n tb G0 p nm ig np -∗
      xfdR E Φ ra dq' pm' fa src bs s e B L ls n tb G0 p nm np -∗
      pStX G0[7]! src bs (xfdS G0) e' ls' -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold STIX STAt
  iintro #Hc #HS #HC #HΦ #Hsrc #IH ⟨HB, Lo, H6, Hp, Hfn, HTl', HLp', Hpad, HW, HGl, HV, HN, HX⟩ HP
  have := stS_ge n tb
  have := stS_le n tb
  generalize hG0 : f .GPR = Gr at *
  have h3 : Gr[3]! = G0[7]! := hG.1
  unfold nestAt
  rw [ptsN_eq_bytes 4 (G0[7]! + 136#64)]
  xstep Hc with HN (v := BitVec.ofNat 32 n)
  all_goals try (rw [h3])
  all_goals try pside4
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 (n + 1)))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3])
  all_goals try (rw [h3])
  all_goals try pside4
  · simp (disch := decide) only [gpr32, s3, s2, vector_set!_getElem!_self]
    rw [ppr_inc]
    pside4
  have s4 := hgpr
  xstep Hc
  have s5 := hgpr
  xstep Hc
  have h1 : BitVec.ofNat 32 (n + 1) ≤ 1001#32 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; show n + 1 ≤ 1001; omega
  have k4 : (f .GPR)[4]! = G0[4]! - 24808 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne]; exact h4
  have hG1 : FdG G0 (f .GPR) ig nm := by xfdg
  clear hgpr s5
  generalize hG2 : f .GPR = G2 at *
  split at hrip <;> rename_i hz <;>
    simp (disch := decide) only [gpr32, s4, s3, s2, vector_set!_getElem!_self, Functions.RAX,
      ppr_inc] at hz
  · -- "nesting too deep"
    iapply xfd_err hal hsl hcfg (Or.inr hrip) (by rw [hG2]; exact k4) $$ Hc HC HΦ HV Lo HW
  have hn1 : n + 1 ≤ 1000 := by
    have := ppr_le h1 hz; rw [BitVec.le_def] at this; simp at this; omega
  have hst := xfd_stS htb hn1
  ihave ⟨Hb, Hsp, S1⟩ := xfd_lo_open (stS (n + 1) 0#8) hst hsl
    (a := G0[4]! - 24816 - BitVec.ofNat 64 (8 * stS (n + 1) 0#8)) rfl $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24816) w0]
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x403f66#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [k4])
  all_goals try (rw [show G0[4]! - (24808 : BitVec 64) - (8 : Addr) = G0[4]! - (24816 : Addr) by
    bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have hG3 : FdG G0 (f .GPR) ig nm := by
    rw [hgpr]; repeat (first | exact hG1 | refine FdG.set ?_ (by decide) _)
  have c4 : (f .GPR)[4]! = G0[4]! - 24816 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    rw [k4]; bv_omega
  have c7 : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
    exact hG1.1
  ihave HN := ptsN_of_bytes $$ HN
  have hI2 : e'.Inv ([] ++ chOpn [] e'.sp) := by simpa [chOpn] using hI'
  iapply HS $$ %E %Φ %ra1 %(DFrac.own 1) %rwPerm %f %pm %fa %fn %src %bs %(xfdS G0) %e'
    %([] : List (Nat × Nat)) %([] : List Lp) %ls' %(n + 1) %(0#8 : BitVec 8)
    %⟨hrip, rfl, hcfg, by rw [c4]; bv_omega, by rw [c4]; bv_omega, hn1, hI2, (fun _ h => nomatch h),
      hbs, hsrc.1, hsrc.2⟩ [HW HGl HV HP HN HTl' HLp' HX] [Hsp] [S0]
  · rw [c7]
    unfold stPre
    iframe
    isplitl []; · iexact HC
    isplitl []; · iexact HΦ
    iexact Hsrc
  · rw [c4]; iexact Hsp
  · rw [c4]; iexact S0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hsp, HQ⟩ S0
  subst hra1
  rw [c4, c7]
  unfold stPost
  icases HQ with ⟨%e2, %ls2, %L2, %hok2, HW, HGl, HV, HP, HN, HTl', HLp', HX⟩
  have hL2 : L2 = [] := List.map_eq_nil_iff.1 hok2.2.2.2
  subst hL2
  have hI3 : e2.Inv [] := by simpa [chOpn] using hok2.2.2.1
  have hnp2 : np ≤ e2.nlocals := Nat.le_trans hnp hok2.1.2.2.2.2.1
  have hG4 : FdG G0 (f2 .GPR) ig nm := hG3.ret hk2
  have g4 : (f2 .GPR)[4]! = G0[4]! - 24808 := by rw [h42, c4]; bv_omega
  clear hk2 hgpr h42 c4 c7 hG3 hG1 s6 k4
  generalize hG5 : f2 .GPR = G5 at *
  ihave S0 := p_slot_of_qword $$ S0
  ihave Lo := xfd_lo_close (stS (n + 1) 0#8) hst hsl
    (a := G0[4]! - 24816 - BitVec.ofNat 64 (8 * stS (n + 1) 0#8)) rfl $$ Hb Hsp S0
  unfold nestAt
  ihave HN := ppr_bytes $$ HN
  xstep Hc with HN writes (bytesOf 4 (BitVec.ofNat 32 n)) (v := BitVec.ofNat 32 (n + 1))
  all_goals try (rw [hG4.1])
  all_goals try pside4
  · rw [show BitVec.ofNat 32 (n + 1) - 1#32 = BitVec.ofNat 32 n by
      apply BitVec.eq_of_toNat_eq; simp; omega]
    pside4
  ihave HN := ptsN_of_bytes $$ HN
  iapply IH $$ %f %e2 %ls2 %⟨hcfg, hrip, ?_, ?_, hI3, hnp2⟩
    [HB Lo H6 Hp Hfn HTl' HLp' Hpad HW HGl HV HN HX] HP
  · rw [hgpr]; exact g4
  · rw [hgpr]; exact hG4
  · unfold xfdR nestAt; iframe

end

end SafeJIT.X86.Sep
