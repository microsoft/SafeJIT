/-
`primary_postfix` (`0x402620`): an identifier's resolution after the advance — the scan of the
locals from the top (`0x402dad`), a match (`0x402dfe`: kind 1, the local's slot).
-/
import SafeJIT.X86.Sep.CompPPJ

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

theorem ppk_locArr_get [HG : HeapGS] (s : Addr) : ∀ (ls : List Loc) (i j : Nat) (hj : j < ls.length),
    locArr s i ls ⊢ entAt (lcE s (i + j)) ls[j] ∗ (entAt (lcE s (i + j)) ls[j] -∗ locArr s i ls)
  | [], _, _, hj => absurd hj (by simp)
  | l :: ls, i, 0, _ => by
    simp only [locArr, List.getElem_cons_zero, Nat.add_zero]
    iintro ⟨H1, H2⟩; iframe H1; iintro H1; iframe
  | l :: ls, i, j + 1, hj => by
    simp only [locArr, List.getElem_cons_succ]
    rw [show i + (j + 1) = (i + 1) + j by omega]
    iintro ⟨H1, H2⟩
    ihave ⟨H, K⟩ := ppk_locArr_get s ls (i + 1) j (by simp at hj; omega) $$ H2
    iframe H; iintro H; iframe H1; iapply K; iexact H

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
  {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {G0 : Vector (BitVec 64) 16} {e0 : Em}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- Local `j` of the parser state, to read. -/
theorem ppk_loc {c : Addr} {e : Em} (j : Nat) (hj : j < ls.length) :
    pStX c src bs s e ls ⊢ ⌜LocOk ls e.nlocals⌝ ∗ entAt (lcE s j) ls[j] ∗
      □ cstrQ ls[j].p .discard rwPerm ls[j].name ∗ (entAt (lcE s j) ls[j] -∗ pStX c src bs s e ls) := by
  unfold pStX lcAt
  iintro ⟨HT, Hfs, HE, Hcs, %hok, HA, HSl, HC1, HC2, HSd, #HN⟩
  ihave ⟨H, K⟩ := ppk_locArr_get s ls 0 j hj $$ HA
  rw [Nat.zero_add]
  ihave #Hn := (BigSepL.bigSepL_lookup (Φ := fun _ l => cstrQ l.p .discard rwPerm l.name)
    (List.getElem?_eq_getElem hj)) $$ HN
  isplitr; · ipureintro; exact hok
  iframe H
  isplitr; · imodintro; iexact Hn
  iintro H
  ihave HA := K $$ H
  iframe
  isplitr
  · ipureintro; exact hok
  iexact HN

/-- The number of locals, to read. -/
theorem ppk_nn {c : Addr} {e : Em} :
    pStX c src bs s e ls ⊢ ⌜LocOk ls e.nlocals⌝ ∗
      ptsN (s + 24656#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ls.length) ∗
      (ptsN (s + 24656#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ls.length) -∗ pStX c src bs s e ls) := by
  unfold pStX lcAt
  iintro ⟨HT, Hfs, HE, Hcs, %hok, HA, HSl, HC1, HC2, HSd, #HN⟩
  isplitr; · ipureintro; exact hok
  iframe HC1
  iintro HC1
  iframe
  isplitr
  · ipureintro; exact hok
  iexact HN

variable [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.memcpy_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.global_index_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

/-- The locals scan at `0x402ddc`, local `j` next (RBP = `j`, RCX = `&locals[j]`, R12 = `fs`). -/
def ppkL (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (pm : Perm)
    (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e0 : Em)
    (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (G0 : Vector (BitVec 64) 16)
    (off len j : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x402ddc#64 → PW G0 src off len (f .GPR) → (f .GPR)[12]! = s →
    (f .GPR)[5]! = BitVec.ofNat 64 j → (f .GPR)[1]! = lcE s j →
    ⊢ ppB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x402dd0`: on to the previous local; past the first, the global fallback. -/
theorem ppk_dec {off len j : Nat} (hb : off + len ≤ bs.length) (hbs : bs.length ≤ 2 ^ 30)
    (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat)
    (hinv : e0.Inv opn) (hj : j ≤ 1024)
    (hnx : 0 < j → ppkL E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 off len (j - 1))
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402dd0#64) (hP : PW G0 src off len (f .GPR))
    (h12 : (f .GPR)[12]! = s) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 j) (h1 : (f .GPR)[1]! = lcE s j) :
    ⊢ ppB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  generalize hG : f .GPR = Gr at *
  xstep Hc
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  xstep Hc
  split at hrip
  · iapply (ppj_glob hb hbs hn hal hsl hinv hcfg hrip (by pwinv hP)) $$ HP HF Lo HW HGl HV HPs HN
  rename_i hc
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exfalso; apply hc
      simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, hG, h5]
      decide
    · exact h
  iapply (hnx hj0 f hcfg hrip (by pwinv hP) ?_ ?_ ?_) $$ HP HF Lo HW HGl HV HPs HN
  · simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h12
  · simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, hG, h5]
    apply BitVec.eq_of_toNat_eq; simp; omega
  · simp (disch := decide) only [hgpr, s2, s1, vector_set!_getElem!_ne, vector_set!_getElem!_self, h1]
    unfold lcE; apply BitVec.eq_of_toNat_eq; simp; omega

set_option hygiene false in
/-- The side conditions of a step on one `bytesAt` (fails fast on other goals). -/
macro "ppk_ms" : tactic => `(tactic| all_goals first
  | (refine (?_ : Canonical _); simpa using (huser 0 (by simp)).canonical)
  | (refine (?_ : Mem.readable _ _ _); simpa using hdat.readable hfit rfl (off := 0) (by simp))
  | (refine (?_ : Mem.writable _ _ _); simpa using hdat.writable hfit rfl (off := 0) (by simp))
  | (refine (?_ : Mem.load _ _ _ = _); exact hdat.loadW hfit)
  | exact writes_store _
  | exact hdat.store (by simp) (by decide) _
  | skip)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A call `strncmp(p, src + off, len)` from the body, `p` a local's name. -/
theorem ppk_strncmp {p : Addr} {nm : List Byte} {off len : Nat} (hoff : off ≤ bs.length)
    (hn : n ≤ 1000) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat) {a : Addr}
    (hc : (a, 0x40ae30#64) ∈ ppCalls) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = a)
    (h4 : (f .GPR)[4]! = G0[4]! - 120) (h7 : (f .GPR)[7]! = p)
    (h6 : (f .GPR)[6]! = src + BitVec.ofNat 64 off) (h2 : (f .GPR)[2]!.toNat = len) :
    ⊢ codeAt 0x402620#64 ppCode -∗ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗
      □ cstrQ p .discard rwPerm nm -∗ ppLo G0 n -∗
      (∀ f2, ⌜ppRet f f2 a G0⌝ -∗ ppLo G0 n -∗ WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #Hsrc #Hn Lo K
  ihave #Ht := lx_text' $$ HC
  ihave #Hd := cstr_dropQ off hoff $$ Hsrc
  iunfold cstrQ at Hd
  icases Hd with ⟨%h0a, #Hd⟩
  iunfold cstrQ at Hn
  icases Hn with ⟨%h0n, #Hn⟩
  iapply (pp_call (E := E) (Φ := Φ) hn hsl 0 (by omega) hc hcfg hrip h4) $$ Hc Lo
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hsp Hr Lo
  have M := strncmp_spec (E := E) (Φ := Φ) (ra := a + 5) (dq' := .own 1) (pm' := rwPerm)
    (dqa := .discard) (dqb := .discard) (pa := rwPerm) (pb := rwPerm) (sa := nm) (sb := bs.drop off)
    (n := len) hcfg' hrip' h0n h0a (by rw [hk' 2 (by decide), h2]) rfl rfl rfl
  rw [h4', hk' 7 (by decide), hk' 6 (by decide), h7, h6] at M
  iapply M $$ Ht Hn Hd Hr
  iintro %f2 %⟨hcfg2, hrip2, r0, r1, r8, hg2, -⟩ - - Hr
  ihave Lo := Lo $$ Hsp Hr
  iapply K $$ %f2 %⟨hcfg2, hrip2, ?_, ?_⟩ Lo
  · rw [hg2]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  · intro j hj
    have hj0 : j ≠ 0 := by rintro rfl; simp [calleeSaved] at hj
    have hj1 : j ≠ 1 := by rintro rfl; simp [calleeSaved] at hj
    have hj8 : j ≠ 8 := by rintro rfl; simp [calleeSaved] at hj
    have hj4 : j ≠ 4 := by rintro rfl; simp [calleeSaved] at hj
    rw [hg2, vector_set!_getElem!_ne _ _ _ _ hj4.symm, vector_set!_getElem!_ne _ _ _ _ hj8.symm,
      vector_set!_getElem!_ne _ _ _ _ hj1.symm, vector_set!_getElem!_ne _ _ _ _ hj0.symm, hk' j hj4]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x402ddc`: compare local `j`'s name with the identifier; a match is kind 1 at its slot. -/
theorem ppk_hd {off len j : Nat} (hb : off + len ≤ bs.length) (hbs : bs.length ≤ 2 ^ 30)
    (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat)
    (hinv : e0.Inv opn) (hj : j < ls.length)
    (hnx : 0 < j → ppkL E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 off len (j - 1)) :
    ppkL E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 off len j := by
  intro f hcfg hrip hP h12 h5 h1
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave %hpm := lx_pm' $$ HC
  have hp0 := ppS_ge n
  have hp1 := ppS_le n
  ihave ⟨%hok, HE, #Hnm, Kp⟩ := ppk_loc j hj $$ HPs
  have hj' := hok.1
  obtain ⟨hsl', hnl⟩ := hok.2.2 _ (List.getElem_mem hj)
  generalize hl : ls[j] = l at *
  unfold entAt
  icases HE with ⟨Ep, El, Es, Ed, Ew⟩
  generalize hG : f .GPR = Gr at *
  generalize hA : lcE s j = A at *
  rw [ptsN_eq_bytes 4 (A + 8#64) (BitVec.ofNat 32 l.name.length)]
  xstep Hc with El (v := BitVec.ofNat 32 l.name.length)
  all_goals try (rw [h1])
  · simpa using (huser 0 (by simp)).canonical
  · exact hdat.loadW hfit
  · simpa using hdat.readable hfit rfl (off := 0) (by simp)
  xstep Hc
  split at hrip
  · ihave HPs := Kp $$ [Ep El Es Ed Ew]
    · iframe
    iapply (ppk_dec hb hbs hn hal hsl hinv (by omega) hnx hcfg hrip (by pwinv hP) (by ppk h12)
      (by ppk h5) (by rw [hA]; ppk h1)) $$ HP HF Lo HW HGl HV HPs HN
  rename_i hne
  clear hne
  have c1 : (f .GPR)[1]! = A := by ppk h1
  have c4 : (f .GPR)[4]! = G0[4]! - 120 := by ppk hP.h4
  have hP1 : PW G0 src off len (f .GPR) := by pwinv hP
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 j := by ppk h5
  have c12 : (f .GPR)[12]! = s := by ppk h12
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 8 A l.p]
  xstep Hc with Ep (v := l.p)
  all_goals try (rw [c1])
  ppk_ms
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  icases HF with ⟨F15, F14, F13, F12, F5, F3, Fsl, Fra, Fk⟩
  ihave ⟨Fs0, ⟨%w, Fw⟩, Fs2⟩ := slots_pick (b := G0[4]! - 120 + 8#64) (c := G0[4]! - 104) 1 7 rfl
    (by bv_omega) (by bv_omega) $$ Fsl
  rw [ptsN_eq_bytes 8 (G0[4]! - 120 + 8#64) w]
  have d4 : (f .GPR)[4]! = G0[4]! - 120 := by
    simp (disch := decide) only [s3, s2, s1, vector_set!_getElem!_ne, c4]
  have d1 : (f .GPR)[1]! = A := by
    simp (disch := decide) only [s3, s2, s1, vector_set!_getElem!_ne, c1]
  xstep Hc with Fw writes (bytesOf 8 A)
  all_goals try (rw [c4])
  all_goals try (rw [c1])
  ppk_ms
  have e4 : (f .GPR)[4]! = G0[4]! - 120 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c4
  have e7 : (f .GPR)[7]! = l.p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have e6 : (f .GPR)[6]! = src + BitVec.ofNat 64 off := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self]; exact hP1.h14
  have e2 : (f .GPR)[2]!.toNat = len := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self]; rw [hP1.h15]; simp; omega
  have e5 : (f .GPR)[5]! = BitVec.ofNat 64 j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c5
  have e12 : (f .GPR)[12]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact c12
  have hP2 : PW G0 src off len (f .GPR) := by
    rw [hgpr]; repeat (first | refine PW.set ?_ | exact hP1)
  clear s1 s2 s3 d4 d1
  iapply (ppk_strncmp (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) (by omega : off ≤ bs.length)
    hn hsl (a := 0x402df0#64) (by decide) hcfg hrip hP2.h4 e7 e6 e2) $$ Hc HC Hsrc Hnm Lo
  iintro %f2 %hr Lo
  have hP3 := hP2.ret hr
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 j := by rw [hr.2.2.2 5 (by decide), e5]
  have g12 : (f2 .GPR)[12]! = s := by rw [hr.2.2.2 12 (by decide), e12]
  obtain ⟨hcfg2, hrip2, -, -⟩ := hr
  clear e4 e7 e6 e2 e5 e12 hP2 hcfg hrip
  have hcfg := hcfg2
  have hrip := hrip2
  simp only [BitVec.reduceAdd] at hrip
  clear hcfg2 hrip2
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Fw (v := A)
  all_goals try (rw [hP3.h4])
  ppk_ms
  have g1 : (f2 .GPR)[1]! = A := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  ihave Fw := ptsN_of_bytes $$ Fw
  ihave Fw := slots_of_ptsN $$ Fw
  ihave Fsl := slots_cat 1 1 (by bv_omega) $$ Fs0 Fw
  ihave Fsl := slots_cat 2 7 (b := G0[4]! - 104) (by bv_omega) $$ Fsl Fs2
  ihave Fsl : slots (G0[4]! - 120) 9 $$ [Fsl]
  · iexact Fsl
  ihave HF : ppFr E Φ ra dq' pm' fa src bs s e0 opn ls n G0 $$ [F15 F14 F13 F12 F5 F3 Fsl Fra Fk]
  · unfold ppFr; iframe
  have hP4 : PW G0 src off len (f2 .GPR) := by pwinv hP3
  have g5' : (f2 .GPR)[5]! = BitVec.ofNat 64 j := by ppk g5
  have g12' : (f2 .GPR)[12]! = s := by ppk g12
  clear hgpr hP3 g5 g12
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  xstep Hc
  split at hrip
  · ihave HPs := Kp $$ [Ep El Es Ed Ew]
    · iframe
    iapply (ppk_dec hb hbs hn hal hsl hinv (by omega) hnx hcfg hrip (by pwinv hP4) (by ppk g12')
      (by ppk g5') (by rw [hA]; ppk g1)) $$ HP HF Lo HW HGl HV HPs HN
  rename_i hne
  clear hne
  have w5 : gpr32 f2 5 = BitVec.ofNat 32 j := by
    simp only [gpr32, hgpr, g5']; apply BitVec.eq_of_toNat_eq; first | simp | (simp; omega)
  have ha : s + BitVec.signExtend 64 (BitVec.ofNat 32 j) * 24#64 + 92#64 = A + 12#64 := by
    rw [← hA, cs_sext_ofNat (by omega)]; unfold lcE; apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  have u1 := hgpr
  xstep Hc
  have u2 := hgpr
  rw [ptsN_eq_bytes 4 (A + 12#64) (BitVec.ofNat 32 l.slot)]
  xstep Hc with Es (v := BitVec.ofNat 32 l.slot)
  all_goals try (rw [g12', w5, ha])
  ppk_ms
  have v5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 l.slot := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hP5 : PW G0 src off len (f2 .GPR) := by pwinv hP4
  clear hgpr u1 u2
  generalize hG4 : f2 .GPR = G4 at *
  xstep Hc
  have r12 : (f2 .GPR)[12]!.setWidth 32 = 1#32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; decide
  have v5' : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 l.slot := by ppk v5
  have hP6 : PW G0 src off len (f2 .GPR) := by pwinv hP5
  have w5' : gpr32 f2 5 = BitVec.ofNat 32 l.slot := v5'
  clear hgpr
  generalize hG5 : f2 .GPR = G5 at *
  xstep Hc
  xstep Hc
  split at hrip
  · ihave HPs := Kp $$ [Ep El Es Ed Ew]
    · iframe
    ihave #Hpn : □ lvPN 1#32 l.slot $$ []
    · imodintro; unfold lvPN; ileft; ipureintro; decide
    have hnl' := hok.2.1
    iapply IH $$ %f2 %e0 %1#32 %l.slot %⟨hcfg, hrip, ?_, ?_, ?_, ?_,
      by rw [show lvW 1#32 = 0 by decide]; exact ⟨Em.Ext.refl e0, hinv, rfl, rfl, Em.PS.refl _⟩,
      ⟨by omega, Or.inr (Or.inl rfl), fun _ => hsl', fun h => absurd h (by decide)⟩⟩
      Hpn HF Lo HW HGl HV HPs HN
    all_goals try (rw [hgpr])
    · exact hP6.h3
    · exact hP6.h4
    · exact v5'
    · exact r12
  rename_i hc
  exfalso
  have hnl' := hok.2.1
  apply hc
  rw [w5']
  have : (BitVec.ofNat 32 l.slot).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  rw [this]; rfl

theorem ppk_all {off len : Nat} (hb : off + len ≤ bs.length) (hbs : bs.length ≤ 2 ^ 30)
    (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat)
    (hinv : e0.Inv opn) :
    ∀ j, j < ls.length → ppkL E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 off len j
  | 0, hj => ppk_hd hb hbs hn hal hsl hinv hj (fun h => absurd h (by omega))
  | j + 1, hj => ppk_hd hb hbs hn hal hsl hinv hj (fun _ => ppk_all hb hbs hn hal hsl hinv j (by omega))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `0x402dad`: the locals are scanned from the last; with none, the global fallback. -/
theorem ppk_scan {off len : Nat} (hb : off + len ≤ bs.length) (hbs : bs.length ≤ 2 ^ 30)
    (hn : n ≤ 1000) (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * (ppS n - 16) + 8 ≤ G0[4]!.toNat)
    (hinv : e0.Inv opn) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x402dad#64)
    (hP : PW G0 src off len (f .GPR)) (h12 : (f .GPR)[12]! = s) :
    ⊢ ppB E Φ ra dq' pm' pm fa fn src bs s e0 opn ls n G0 f := by
  iintro #HP HF Lo HW HGl HV HPs HN
  ihave ⟨#Hc, #HPI, #HC, #HΦ, #Hsrc, #IH⟩ := HP
  ihave ⟨%hok, Hnn, Kp⟩ := ppk_nn $$ HPs
  have hl := hok.1
  generalize hG : f .GPR = Gr at *
  rw [ptsN_eq_bytes 4 (s + 24656#64) (BitVec.ofNat 32 ls.length)]
  xstep Hc with Hnn (v := BitVec.ofNat 32 ls.length)
  all_goals try (rw [h12])
  ppk_ms
  rw [cs_sext_ofNat (by omega)] at hgpr
  ihave HPs := Kp $$ [Hnn]
  · iexact Hnn
  have s1 := hgpr
  xstep Hc
  have s2 := hgpr
  xstep Hc
  have s3 := hgpr
  xstep Hc
  split at hrip
  · iapply (ppj_glob hb hbs hn hal hsl hinv hcfg hrip (by pwinv hP)) $$ HP HF Lo HW HGl HV HPs HN
  rename_i hc
  have hl0 : 0 < ls.length := by
    rcases Nat.eq_zero_or_pos ls.length with h | h
    · exfalso; apply hc
      simp (disch := decide) only [gpr32, s3, s2, s1, vector_set!_getElem!_ne,
        vector_set!_getElem!_self, h]
      decide
    · exact h
  xstep Hc
  have s4 := hgpr
  xstep Hc
  have s5 := hgpr
  xstep Hc
  iapply (ppk_all hb hbs hn hal hsl hinv (ls.length - 1) (by omega) f hcfg hrip (by pwinv hP)
    ?_ ?_ ?_) $$ HP HF Lo HW HGl HV HPs HN
  · simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1, vector_set!_getElem!_ne]; exact h12
  · simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1, gpr32, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  · simp (disch := decide) only [hgpr, s5, s4, s3, s2, s1, vector_set!_getElem!_ne,
      vector_set!_getElem!_self, h12]
    unfold lcE; apply BitVec.eq_of_toNat_eq; simp; omega

end

end SafeJIT.X86.Sep
