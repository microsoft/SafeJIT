/-
`primary_postfix` (`0x402620`): an identifier's advance (`0x402d70`: `cur = next`,
`next = lex(c)` through the scratch token, `cur_line = cur.line`), then the locals scan.
-/
import SafeJIT.X86.Sep.CompPPK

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

set_option hygiene false in
/-- A register after a run of moves. -/
macro "ppl_reg" : tactic =>
  `(tactic| (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.memcpy_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.global_index_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x402d70`: the identifier's advance, then the locals scan. -/
theorem ppl_id {off len : Nat} (hb : off + len ≤ bs.length) (hbs : bs.length ≤ 2 ^ 30)
    (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat)
    (hinv : e0.Inv opn) : ppwId E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 off len := by
  intro f hcfg hrip hP
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hG : f .GPR = Gr at *
  have g3 := hP.h3
  have g4 := hP.h4
  -- `cur = next`
  unfold pStX
  icases HPs with ⟨HT, Hfs, HE, Hcs, Hlc⟩
  iunfold cTkX at HT
  icases HT with ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩
  ihave ⟨%L1, %hL1, B1, -⟩ := tkX_open $$ T1
  ihave ⟨%L2, %hL2, B2, W2⟩ := tkX_open $$ T2
  xstep Hc
  xstep Hc
  xstep Hc
  have m6 : (f .GPR)[Functions.RSI]! = G0[7]! + 80#64 := by
    simp only [Functions.RSI]; ppl_reg; rw [g3]; try bv_omega
  have m7 : (f .GPR)[Functions.RDI]! = G0[7]! + 32#64 := by
    simp only [Functions.RDI]; ppl_reg; rw [g3]; try bv_omega
  have m2 : ((f .GPR)[Functions.RCX]!).toNat = 12 := by
    simp only [Functions.RCX]; ppl_reg; try rfl
  iapply (wp_movsl (a := 0x402620#64) (bs := ppCode) (N := 12) (dq := .own 1) (ps := rwPerm)
    (pd := rwPerm) (src := L2) (dst := L1) hcfg hrip (by decide) m6 m7 m2 (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by omega) (by omega) rfl rfl rfl) $$ Hc B2 B1
  inext
  iintro B2 B1 %f3 %hm3
  obtain ⟨hcfg3, hrip3, hg3, -⟩ := hm3
  simp only [vectorUpdate, Functions.RSI, Functions.RDI, Functions.RCX] at hg3
  have hP3 : PW G0 src off len (f3 .GPR) := by
    rw [hg3, hgpr]; repeat (first | exact hP | refine PW.set ?_)
  replace hrip3 : f3 .RIP = 0x402d7f#64 := by rw [hrip3]; rfl
  clear hg3 hgpr hrip hcfg m6 m7 m2
  ispecialize W2 $$ %(G0[7]! + 32#64) B1
  -- `next = lex(c)` (into the scratch token)
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Fsl, Fra, Fk⟩
  ihave ⟨S2, S6, S1⟩ := pp_loc_open.1 $$ Fsl
  clear g3 g4 hG
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have hPc : PW G0 src off len (f3 .GPR) := by pwinv hP3
  have c4 : (f3 .GPR)[4]! = G0[4]! - 120 := hPc.h4
  have c7 : (f3 .GPR)[7]! = G0[4]! - 104 := by ppl_reg; rw [hP3.h4]; bv_omega
  have c6 : (f3 .GPR)[6]! = G0[7]! := by ppl_reg; exact hP3.h3
  have c5 : (f3 .GPR)[5]! = G0[4]! - 104 := by ppl_reg; rw [hP3.h4]; bv_omega
  iapply (pp_lex (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hal hn hsl hbs (by decide)
    hcfg hrip c4 c7 c6) $$ Hc HC HΦ Hsrc Lo S6 HV HW HL
  iintro %f4 %o' %ln' %tk %⟨hcfg4, hrip4, h44, hk4⟩ Lo HT HV HW HL
  have hP4 : PW G0 src off len (f4 .GPR) := PW.ret hPc ⟨hcfg4, hrip4, h44, hk4⟩
  have h54 : (f4 .GPR)[5]! = G0[4]! - 104 := by rw [hk4 5 (by decide), c5]
  replace hrip4 : f4 .RIP = 0x402d8f#64 := by rw [hrip4]; rfl
  clear hk4 hgpr hcfg hrip c4 c5 c6 c7 hPc hP3 hG3
  generalize hG4 : f4 .GPR = G4 at *
  -- `line = cur.line`
  ihave ⟨%hb2, K2, P2, X2, N2, L2, M2, S2', Q2, P22, #D2⟩ := tokAtX_eq.1 $$ W2
  have q52 : G0[7]! + 32#64 + 20#64 = G0[7]! + 52#64 := by bv_omega
  rw [q52, ptsN_eq_bytes 4 (G0[7]! + 52#64)]
  have g3 : G4[3]! = G0[7]! := hP4.h3
  xstep Hc with L2 (v := t2.line)
  all_goals try rw [g3]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  ihave L2 := ptsN_of_bytes $$ L2
  rw [← q52]
  ihave T1 := tkX_close hb2 $$ K2 P2 X2 N2 L2 M2 S2' Q2 P22 D2
  have k0 : (f4 .GPR)[0]!.setWidth 32 = t2.line := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  -- `next = tmp` (and `r12 = c->fs`)
  ihave ⟨%L3, %hL3, B3, W3⟩ := tkX_open $$ HT
  xstep Hc
  xstep Hc
  have g3' : (f4 .GPR)[3]! = G0[7]! := by ppl_reg; exact g3
  rw [ptsN_eq_bytes 8 (G0[7]! + 128#64)]
  xstep Hc with Hfs (v := s)
  all_goals try (rw [g3])
  ppk_ms
  ihave Hfs := ptsN_of_bytes $$ Hfs
  xstep Hc
  have m6 : (f4 .GPR)[Functions.RSI]! = G0[4]! - 104 := by
    simp only [Functions.RSI]; ppl_reg; exact h54
  have m7 : (f4 .GPR)[Functions.RDI]! = G0[7]! + 80#64 := by
    simp only [Functions.RDI]; ppl_reg; rw [g3]; try bv_omega
  have m2 : ((f4 .GPR)[Functions.RCX]!).toNat = 12 := by
    simp only [Functions.RCX]; ppl_reg; try rfl
  have k0' : (f4 .GPR)[0]!.setWidth 32 = t2.line := by ppl_reg; first | exact k0 | bv_decide
  have k12 : (f4 .GPR)[12]! = s := by ppl_reg; try rfl
  have hP5 : PW G0 src off len (f4 .GPR) := by pwinv hP4
  iapply (wp_movsl (a := 0x402620#64) (bs := ppCode) (N := 12) (dq := .own 1) (ps := rwPerm)
    (pd := rwPerm) (src := L3) (dst := L2) hcfg hrip (by decide) m6 m7 m2 (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by omega) (by omega) rfl rfl rfl) $$ Hc B3 B2
  inext
  iintro B3 B2 %f5 %hm5
  obtain ⟨hcfg5, hrip5, hg5, -⟩ := hm5
  simp only [vectorUpdate, Functions.RSI, Functions.RDI, Functions.RCX] at hg5
  have hP6 : PW G0 src off len (f5 .GPR) := by
    rw [hg5]; repeat (first | exact hP5 | refine PW.set ?_)
  have b0 : (f5 .GPR)[0]!.setWidth 32 = t2.line := by
    rw [hg5]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k0'
  have b12 : (f5 .GPR)[12]! = s := by
    rw [hg5]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact k12
  replace hrip5 : f5 .RIP = 0x402da7#64 := by rw [hrip5]; rfl
  clear hg5 hgpr hrip hcfg hP4 hP5 k0 k0' k12 m6 m7 m2 g3 g3' h54
  generalize hG5' : f5 .GPR = G5 at *
  ispecialize W3 $$ %(G0[7]! + 80#64) B2
  ihave Htw := tokW_close hL3 $$ B3
  ihave S6 := (slots_tokW _).2 $$ Htw
  -- `cur_line = line`
  iunfold cpVarsF at HV
  icases HV with ⟨Hfn, ⟨%w, Hcl⟩, HJ0⟩
  rw [ptsN_eq_bytes 4 (&cur_line#64)]
  have el0 : gpr32 f5 0 = t2.line := by simp only [gpr32]; rw [hG5']; exact b0
  xstep Hc with Hcl writes (bytesOf 4 t2.line)
  all_goals try (simp only [el0])
  all_goals try (simp only [lx_curl] at *)
  all_goals first
    | (simpa using (huser 0 (by simp [bytesOf])).canonical)
    | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
    | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
    | (simp only [bytesOf_length]; exact writes_store _)
    | exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _
    | skip
  ihave Hcl := ptsN_of_bytes $$ Hcl
  ihave HV : cpVarsF fa $$ [Hfn Hcl HJ0]
  · iunfold cpVarsF; iframe Hfn HJ0; iexists _; iexact Hcl
  ihave HT := cTkX_intro $$ HL T1 W3
  ihave HPs : pStX G0[7]! src bs s e0 ls $$ [HT Hfs HE Hcs Hlc]
  · unfold pStX; iframe
  ihave Fsl : slots (G0[4]! - 120) 9 $$ [S2 S6 S1]
  · iapply pp_loc_open.2; iframe
  ihave HF : ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 $$ [F15 F14 F13 F12 F5 F3 Fsl Fra Fk]
  · unfold ppFr; iframe
  iapply (ppk_scan hb hbs hn hal hsl hinv hcfg (by first | exact hrip | (rw [hrip]; rfl))
    (by pwinv hP6) (by ppk b12)) $$ HP HF Lo HW HGl HV HPs HN

end

end SafeJIT.X86.Sep
