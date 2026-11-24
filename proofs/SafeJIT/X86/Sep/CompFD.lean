/-
`function_declaration` (`0x403df0`) meets `fd_spec`: the prologue (saving registers and
probing the stack), the checks that the function is declared at the top level, and the rest.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.CompFDG
import SafeJIT.X86.Sep.CompFDH
import SafeJIT.X86.Sep.Intf.CompFD

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.finish_function_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.expect_ident_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.declare_local_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.memset_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.global_index_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
theorem xfd_entry {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
    {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x403df0#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * stS n tb + 8 ≤ (f .GPR)[4]!.toNat)
    (hn : n ≤ 1000) (hI : e.Inv (B ++ chOpn L e.sp)) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ □ STIX -∗ stPre pm fa fn Φ (f .GPR)[7]! src bs s e ls L n tb -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * stS n tb)) (stS n tb) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (xfdPost fa src bs s e B L n tb (f .GPR)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hTC : cCtx pm fa fn ⊢ codeAt 0x403df0#64 xfdCode := cCtx_rt.trans (rtCtx_text.trans xfd_code)
  have := stS_ge n tb
  have := stS_le n tb
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  iintro #HS HPre Hs Hra K
  unfold stPre
  icases HPre with ⟨#HC, #HΦ, #Hsrc, HW, HGl, HV, HP, HN, HTl, HLp, HX⟩
  ihave #Hc := hTC $$ HC
  ihave Hs := slots_mvk (b := Gr[4]! - BitVec.ofNat 64 (8 * stS n tb)) rfl
    (k' := (stS n tb - 3101) + 3097 + 4) (by omega) $$ Hs
  ihave ⟨Hs, Hs4⟩ := (slots_split (b := Gr[4]! - 32) ((stS n tb - 3101) + 3097) 4
    (by bv_omega)).1 $$ Hs
  ihave ⟨Lo, Hbody⟩ := (slots_split (b := Gr[4]! - 24808) (stS n tb - 3101) 3097
    (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S32⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := Gr[4]! - 24) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w1, S24⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := Gr[4]! - 16) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w2, S16⟩, Hs4⟩ := slots_succ.1 $$ Hs4
  ihave Hs4 := slots_mv (b := Gr[4]! - 8) (by bv_omega) $$ Hs4
  ihave ⟨⟨%w3, S8⟩, -⟩ := slots_succ.1 $$ Hs4
  rw [ptsN_eq_bytes 8 (Gr[4]! - 8) w3, ptsN_eq_bytes 8 (Gr[4]! - 16) w2,
    ptsN_eq_bytes 8 (Gr[4]! - 24) w1, ptsN_eq_bytes 8 (Gr[4]! - 32) w0]
  rw [hsp] at hal hsl ⊢
  xstep Hc with S8 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  xstep Hc with S16 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try mside
  xstep Hc with S24 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega])
  all_goals try mside
  xstep Hc with S32 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne])
  all_goals try (rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega])
  all_goals try mside
  xstep Hc
  have p4 : (f .GPR)[4]! = sp - 24808 + BitVec.ofNat 64 (200 + 4096 * 6) := by
    xfdreg; bv_omega
  have p11 : (f .GPR)[11]! = sp - 24808 + 200#64 := by
    xfdreg; bv_omega
  have pk : ∀ i, i ≠ 4 → i ≠ 11 → (f .GPR)[i]! = Gr[i]! := by
    intro i h4 h11; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  iapply (xfd_probe (E := E) (Φ := Φ) (b := sp - 24808) (by bv_omega) 6 (by omega) (Nat.le_refl _) hcfg
    hrip p4 p11) $$ Hc Hbody
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hbody
  have q : ∀ i, i ≠ 4 → i ≠ 11 → (f2 .GPR)[i]! = Gr[i]! := fun i a b => by
    rw [hk2 i a, pk i a b]
  clear pk hk2 p4 p11
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  have r4 : (f2 .GPR)[4]! = sp - 24808 := by xfdreg; rw [h42]; bv_omega
  have r : ∀ i, i ≠ 4 → i ≠ 11 → (f2 .GPR)[i]! = Gr[i]! := fun i a b => by
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact q i a b
  clear hgpr q h42
  generalize hG3 : f2 .GPR = G3 at *
  unfold pStX
  icases HP with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  rw [ptsN_eq_bytes 8 (Gr[7]! + 128#64) s]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [r 7 (by decide) (by decide)])
  all_goals try mside
  rw [← ptsN_eq_bytes 8 (Gr[7]! + 128#64) s]
  have t0 : (f2 .GPR)[0]! = s := by xfdreg
  have t4 : (f2 .GPR)[4]! = sp - 24808 := by xfdreg; exact r4
  have t : ∀ i, i ≠ 0 → i ≠ 4 → i ≠ 11 → (f2 .GPR)[i]! = Gr[i]! := fun i a b c => by
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact r i b c
  clear hgpr r r4
  generalize hG4 : f2 .GPR = G4 at *
  unfold tlAt
  rw [ptsN_eq_bytes 1 (s + 24668#64) tb]
  xstep Hc with HTl (v := tb)
  all_goals try (rw [t0])
  all_goals try (simpa using (huser 0 (by simp)).canonical)
  all_goals try (simpa using hdat.readable hfit rfl (n := 1) (off := 0) (by simp))
  all_goals try (exact hdat.loadW hfit)
  xstep Hc
  have u4 : (f2 .GPR)[4]! = Gr[4]! - 24808 := by rw [hgpr, t4, hsp]
  ihave Lo : xfdLo Gr n tb $$ [Lo]
  · unfold xfdLo; rw [hsp]; iexact Lo
  by_cases htb : tb = 0
  · subst htb
    simp at hrip
    iapply (xfd_err (E := E) (Φ := Φ) (G0 := Gr) (by rw [hsp]; exact hal) (by rw [hsp]; exact hsl)
      hcfg (.inl hrip) u4) $$ Hc HC HΦ HV Lo HW
  rw [(beq_eq_false_iff_ne).mpr htb, if_neg (by decide)] at hrip
  ihave ⟨%sd, Hsd, Hlk⟩ := xvd_lc_sd $$ Hlc
  rw [ptsN_eq_bytes 4 (s + 24664#64)]
  xstep Hc with Hsd (v := sd)
  all_goals try (rw [hgpr])
  all_goals try (rw [t0])
  all_goals try (simpa using (huser 0 (by simp)).canonical)
  all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp))
  all_goals try (exact hdat.loadW hfit)
  ihave Hlc := Hlk $$ Hsd
  have v0 : (f2 .GPR)[0]! = BitVec.setWidth 64 sd := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have v4 : (f2 .GPR)[4]! = Gr[4]! - 24808 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [t4, hsp]
  have v : ∀ i, i ≠ 0 → i ≠ 4 → i ≠ 11 → (f2 .GPR)[i]! = Gr[i]! := fun i a b c => by
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact t i a b c
  clear hgpr t t0 t4 u4
  generalize hG5 : f2 .GPR = G5 at *
  xstep Hc
  xstep Hc
  have hsw : BitVec.setWidth 32 (BitVec.setWidth 64 sd) = sd := by
    apply BitVec.eq_of_toNat_eq; simp
  simp only [gpr32, hG5, v0, hsw] at hrip
  have w4 : (f2 .GPR)[4]! = Gr[4]! - 24808 := by rw [hgpr]; exact v4
  by_cases hsd : sd = 0
  · rw [hsd, if_neg (by decide)] at hrip
    have w : ∀ i, i ≠ 0 → i ≠ 4 → i ≠ 11 → (f2 .GPR)[i]! = Gr[i]! := fun i a b c => by
      rw [hgpr]; exact v i a b c
    rw [← hsp]
    ihave Hbody := slots_mvk (b := Gr[4]! - 24808) rfl (k' := 6 + (3089 + 2)) rfl $$ Hbody
    ihave ⟨S6, Hb2⟩ := (slots_split (b := Gr[4]! - 24760) 6 (3089 + 2) (by bv_omega)).1 $$ Hbody
    ihave ⟨Z, S48⟩ := (slots_split (b := Gr[4]! - 48) 3089 2 (by bv_omega)).1 $$ Hb2
    ihave HF : xfdF E Φ ra dq' pm' fa src bs s e B L n tb Gr $$ [S8 S16 S24 S32 S48 Hra K]
    · unfold xfdF; iframe
    rw [← ptsN_eq_bytes 1 (s + 24668#64) tb]
    iapply (xfd_setup (E := E) (Φ := Φ) (G0 := Gr) hpr' (by rw [hsp]; exact hal)
      (by rw [hsp]; exact hsl) hbs hsrc hI htb hn hcfg hrip w4 (w 7 (by decide) (by decide) (by decide))
      (w 14 (by decide) (by decide) (by decide)) (w 15 (by decide) (by decide) (by decide)))
      $$ Hc HS HC HΦ Hsrc HF Lo S6 Z HW HGl HV HT Hfs HE Hcs Hlc HN HTl HLp HX
  · rw [(beq_eq_false_iff_ne).mpr hsd, if_pos (by decide)] at hrip
    iapply (xfd_err (E := E) (Φ := Φ) (G0 := Gr) (by rw [hsp]; exact hal) (by rw [hsp]; exact hsl)
      hcfg (.inl hrip) w4) $$ Hc HC HΦ HV Lo HW

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
spec_holds fd_spec := by
  iintro #HS
  unfold STAt
  imodintro
  iintro %E %Φ %ra %dq' %pm' %f %pm %fa %fn %src %bs %s %e %B %L %ls %n %tb
    %⟨hrip, hpr', hcfg, hal, hsl, hn, hI, -, hbs, hs0, hs1⟩ HPre Hs Hra K
  replace hrip : f .RIP = 0x403df0#64 := hrip
  iapply (xfd_entry (E := E) (Φ := Φ) hcfg hrip hpr' hal hsl hn hI hbs ⟨hs0, hs1⟩)
    $$ HS HPre Hs Hra K

end

end SafeJIT.X86.Sep
