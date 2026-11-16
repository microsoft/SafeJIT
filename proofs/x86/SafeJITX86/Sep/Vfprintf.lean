/-
`vfprintf` and `fprintf` in separation logic.
-/
import SafeJITX86.Sep.Intf.Vfprintf
import SafeJITX86.Sep.Lemmas
import SafeJITX86.Bridges

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `vfprintf`, `0x40fea0`–`0x40ff07`. -/
def vfCode : List Byte :=
  [0x53, 0x66, 0x0f, 0xef, 0xc0, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x20, 0x48, 0x89, 0x3c, 0x24,
   0x48, 0x89, 0xe7, 0x48, 0xc7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x29, 0x44, 0x24,
   0x10, 0xe8, 0xba, 0xef, 0xff, 0xff, 0x8b, 0x53, 0x08, 0x85, 0xd2, 0x75, 0x23, 0x8b, 0x43, 0x0c,
   0x85, 0xc0, 0x75, 0x2c, 0x48, 0x8b, 0x44, 0x24, 0x18, 0xba, 0xff, 0xff, 0xff, 0xff, 0x48, 0x3d,
   0xff, 0xff, 0xff, 0x7f, 0x0f, 0x47, 0xc2, 0x48, 0x83, 0xc4, 0x20, 0x5b, 0xc3, 0x0f, 0x1f, 0x00,
   0x48, 0x89, 0xdf, 0xe8, 0x78, 0xfe, 0xff, 0xff, 0xeb, 0xd3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0xb8, 0xff, 0xff, 0xff, 0xff, 0xeb, 0xe0]

theorem bytesOf_16 (V : BitVec 128) :
    bytesOf 16 V = bytesOf 8 (V.extractLsb' 0 64) ++ bytesOf 8 (V.extractLsb' 64 64) := by
  simp only [bytesOf, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem Holds.load4 {μ : Mem} {a : Addr} {p : Perm} {w : BitVec 32} (h : Holds μ a p (bytesOf 4 w))
    (hw : a.toNat + (bytesOf 4 w).length < 2 ^ 64) : μ.load a 4 = some w := by
  have := h.load hw (n := 4) (off := 0) (by simp [bytesOf])
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.zero_add] at this
  refine this.trans (congrArg some ?_)
  simp [bytesOf, leBytes]
  bv_decide

variable [G : EngineGS]

theorem vf_code : textCode ⊢ codeAt 0x40fea0#64 vfCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds SafeJIT.X86.Sep.fmt_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.flush_buf_spec.Stmt]

section vf
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 4000000 in
/-- `vfprintf`'s epilogue (`0x40fee7`): pop RBX and return. -/
theorem vf_epi (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40fee7#64)
    {b : BitVec 64} (h4 : (f .GPR)[4]! = sp - 40) :
    ⊢ codeAt 0x40fea0#64 vfCode -∗ ptsN (sp - 8) (.own 1) rwPerm 8 b -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = sp + 8 ∧ (f' .GPR)[3]! = b ∧
          ∀ i ∈ calleeSaved, i ≠ 3 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        ptsN (sp - 8) (.own 1) rwPerm 8 b -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  rw [ptsN_eq_bytes 8 (sp - 8)]
  iintro #Hc Hb Hr K
  xstep Hc
  xstep Hc with Hb (v := b)
  all_goals try (rw [h4, show (sp - 40 + 32#64 : BitVec 64) = sp - 8 by bv_omega])
  all_goals try mside
  xstep Hc with Hr (v := ra)
  all_goals try (rw [h4, show (sp - 40 + 32#64 + 8 : BitVec 64) = sp by bv_omega])
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_, ?_⟩ Hb Hr
  all_goals rw [hgpr]
  · simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  · intro i hi h3'
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    have h4' : i ≠ 4 := by omega
    simp only [vector_set!_getElem!_ne _ _ _ _ h4'.symm, vector_set!_getElem!_ne _ _ _ _ h3'.symm]

set_option maxHeartbeats 4000000 in
/-- `vfprintf` after the optional flush (`0x40fecd`): the error and length checks. -/
theorem vf_tail (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40fecd#64)
    {fp len b : BitVec 64} {fd u af : BitVec 32} {pos : Nat}
    (h4 : (f .GPR)[4]! = sp - 40) (h3 : (f .GPR)[3]! = fp) :
    ⊢ codeAt 0x40fea0#64 vfCode -∗ fileAt fp fd u af pos -∗ ptsN (sp - 16) (.own 1) rwPerm 8 len -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 b -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = sp + 8 ∧ (f' .GPR)[3]! = b ∧
          ∀ i ∈ calleeSaved, i ≠ 3 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        fileAt fp fd u af pos -∗ ptsN (sp - 16) (.own 1) rwPerm 8 len -∗
        ptsN (sp - 8) (.own 1) rwPerm 8 b -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Hc HF Hl Hb Hr K
  unfold fileAt
  icases HF with ⟨%hfa, Hfd, Hu, Haf, ⟨%we, He⟩, Hpos, Hbuf⟩
  rw [ptsN_eq_bytes 4 (fp + 12) we]
  xstep Hc with He (v := we)
  all_goals try rw [h3, show fp + 12#64 = fp + 12 by rfl]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · exact hdat.load4 hfit
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  have g0 : (f .GPR)[0]! = we.setWidth 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have g : ∀ j, j ≠ 0 → (f .GPR)[j]! = Gr[j]! := by
    intro j j0; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ j0.symm]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  have hw32 : gpr32 f 0 = we := by simp only [gpr32, hG1, g0]; simp
  xstep Hc; xstep Hc
  rw [hw32] at hrip
  have hcs : ∀ (f' : Regs), (∀ j, j ≠ 0 → j ≠ 2 → (f' .GPR)[j]! = G1[j]!) →
      (f' .GPR)[4]! = sp - 40 ∧ ∀ i ∈ calleeSaved, i ≠ 3 → (f' .GPR)[i]! = Gr[i]! := by
    intro f' hf'
    refine ⟨by rw [hf' 4 (by decide) (by decide), g 4 (by decide), h4], fun i hi _ => ?_⟩
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rw [hf' i (by omega) (by omega), g i (by omega)]
  ihave He := ptsN_of_bytes $$ He
  by_cases hw : we = 0
  · rw [if_neg (by rw [hw]; decide)] at hrip
    rw [ptsN_eq_bytes 8 (sp - 16) len]
    xstep Hc with Hl (v := len)
    all_goals try (rw [g 4 (by decide), h4, show (sp - 40 + 24#64 : BitVec 64) = sp - 16 by bv_omega])
    all_goals try mside
    xstep Hc; xstep Hc; xstep Hc
    obtain ⟨h4', hcsv⟩ := hcs f (fun j j0 j2 => by
      rw [hgpr]; split <;> simp only [vector_set!_getElem!_ne _ _ _ _ j0.symm, vector_set!_getElem!_ne _ _ _ _ j2.symm])
    iapply (vf_epi (b := b) hpr' hcfg hrip h4') $$ Hc Hb Hr
    iintro %f' %⟨hc', hr', h4'', h3', hk⟩ Hb Hr
    iapply K $$ %f' %⟨hc', hr', h4'', h3', fun i hi h3 => (hk i hi h3).trans (hcsv i hi h3)⟩ [Hfd Hu Haf He Hpos Hbuf] Hl Hb Hr
    · iframe Hfd Hu Haf Hpos Hbuf
      isplitr; · ipureintro; exact hfa
      iexists we; iexact He
  · rw [if_pos (by revert hw; bv_decide)] at hrip
    xstep Hc; xstep Hc
    obtain ⟨h4', hcsv⟩ := hcs f (fun j j0 j2 => by
      rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ j0.symm])
    iapply (vf_epi (b := b) hpr' hcfg hrip h4') $$ Hc Hb Hr
    iintro %f' %⟨hc', hr', h4'', h3', hk⟩ Hb Hr
    iapply K $$ %f' %⟨hc', hr', h4'', h3', fun i hi h3 => (hk i hi h3).trans (hcsv i hi h3)⟩ [Hfd Hu Haf He Hpos Hbuf] Hl Hb Hr
    · iframe Hfd Hu Haf Hpos Hbuf
      isplitr; · ipureintro; exact hfa
      iexists we; iexact He


/-- Unfold `sinkAt` in a hypothesis. -/
theorem vf_sinkAt_open {os : OS} {o : Addr} {acc : List Byte} {r : Nat} :
    sinkAt os o acc r ⊢ iprop(⌜o.toNat % 8 = 0 ∧ o.toNat + 32 < 2 ^ 64⌝ ∗ ∃ fp : BitVec 64,
      ptsN o sinkQ rwPerm 8 fp ∗ ptsN (o + 8 + 8 + 8) (.own 1) rwPerm 8 (BitVec.ofNat 64 acc.length) ∗
      ((⌜fp = 0⌝ ∗ sinkBuf o acc r) ∨ (⌜fp ≠ 0⌝ ∗ sinkFile os o fp))) := by
  unfold sinkAt; exact .rfl

/-- Unfold `fileAt` in a hypothesis. -/
theorem fileAt_open {fp : Addr} {fd u af : BitVec 32} {pos : Nat} :
    fileAt fp fd u af pos ⊢ iprop(⌜fp.toNat % 8 = 0 ∧ fp.toNat + 4120 < 2 ^ 64 ∧ pos ≤ 4096⌝ ∗
      ptsN fp (.own 1) rwPerm 4 fd ∗ ptsN (fp + 4) (.own 1) rwPerm 4 u ∗
      ptsN (fp + 8) (.own 1) rwPerm 4 af ∗ word4 (fp + 12) ∗
      ptsN (fp + 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 pos) ∗ anyBytes (fp + 24) 4096) := .rfl

/-- Fold `fileAt`. -/
theorem fileAt_close {fp : Addr} {fd u af : BitVec 32} {pos : Nat} :
    iprop(⌜fp.toNat % 8 = 0 ∧ fp.toNat + 4120 < 2 ^ 64 ∧ pos ≤ 4096⌝ ∗
      ptsN fp (.own 1) rwPerm 4 fd ∗ ptsN (fp + 4) (.own 1) rwPerm 4 u ∗
      ptsN (fp + 8) (.own 1) rwPerm 4 af ∗ word4 (fp + 12) ∗
      ptsN (fp + 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 pos) ∗ anyBytes (fp + 24) 4096) ⊢
    fileAt fp fd u af pos := .rfl

set_option maxHeartbeats 4000000 in
/-- `vfprintf` from `0x40fecd` on: the checks, the epilogue and the return to the caller. -/
theorem vf_join (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {os os' : OS} {fd u af : BitVec 32}
    {pos : Nat} {dqf : DFrac} {pf : Perm} {fs : List Byte} {dqr : DFrac} {pr : Perm} {dqa : DFrac} {pa : Perm} {rsa ov : Addr}
    {c' : VaCur} {R O : List (BitVec 64)} {ss : List StrR} {len : BitVec 64}
    (hs : SameFds os os') (hout : OutFd os fd) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40fecd#64)
    (h4 : (f .GPR)[4]! = sp - 40) (h3 : (f .GPR)[3]! = Gr[7]!)
    (hcs : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x40fea0#64 vfCode -∗ slots (sp - 1328) 160 -∗ word8 (sp - 48) -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 Gr[7]! -∗ word8 (sp - 32) -∗ word8 (sp - 24) -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 len -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[3]! -∗ osIs os' -∗
      fileAt Gr[7]! fd u af pos -∗
      bytesQ Gr[6]! dqf pf (fs ++ [0]) -∗ vaAt Gr[2]! rsa ov c' dqr pr dqa pa R O -∗ strsAt ss -∗
      bnAt eBn -∗ anyBytes eDig 780 -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(∃ os' c', ⌜SameFds os os'⌝ ∗
        slots (sp - 1328) 166 ∗ osIs os' ∗
        (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt Gr[7]! fd u af pos) ∗
        bytesQ Gr[6]! dqf pf (fs ++ [0]) ∗ vaAt Gr[2]! rsa ov c' dqr pr dqa pa R O ∗ strsAt ss ∗
        bnAt eBn ∗ anyBytes eDig 780)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs H0 H1 H2 H3 Hl H5 Hos HF HB HA HSs Hbn Hd Hr K
  iapply (vf_tail (fp := Gr[7]!) (len := len) (b := Gr[3]!) hpr' hcfg hrip h4 h3) $$ Hc HF Hl H5 Hr
  iintro %f' %⟨hc', hr', h4', h3', hk⟩ HF Hl H5 Hr
  ihave H1 := slots_of_ptsN $$ H1
  ihave Hl := slots_of_ptsN $$ Hl
  ihave H5 := slots_of_ptsN $$ H5
  ihave H0 := slots_of_word $$ H0
  ihave H2 := slots_of_word $$ H2
  ihave H3 := slots_of_word $$ H3
  ihave Hs := slots_cat 160 1 (by bv_omega) $$ Hs H0
  ihave Hs := slots_cat 161 1 (by bv_omega) $$ Hs H1
  ihave Hs := slots_cat 162 1 (by bv_omega) $$ Hs H2
  ihave Hs := slots_cat 163 1 (by bv_omega) $$ Hs H3
  ihave Hs := slots_cat 164 1 (by bv_omega) $$ Hs Hl
  ihave Hs := slots_cat 165 1 (by bv_omega) $$ Hs H5
  iapply K $$ %f' %⟨hc', hr', h4', ?_⟩ [Hs Hos HF HB HA HSs Hbn Hd] Hr
  · intro i hi
    by_cases i3 : i = 3
    · subst i3; exact h3'
    · exact (hk i hi i3).trans (hcs i hi i3)
  · iexists os', c'
    isplitr; · ipureintro; exact hs
    iframe Hs Hos HB HA HSs Hbn Hd
    iexists fd, u, af, pos
    isplitr; · ipureintro; exact hout
    iexact HF

end vf

set_option maxHeartbeats 16000000 in
spec_holds vfprintf_spec := by
  replace hrip : f .RIP = 0x40fea0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #HR Hs Hos HF HB HA HSs Hbn Hd Hr K
  ihave #Hc := vf_code $$ Ht
  ihave ⟨Hs, ⟨%w5, H5⟩, -⟩ := slots_pick (b := sp - 8) 165 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w4, H4⟩, -⟩ := slots_pick (b := sp - 16) 164 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w3, H3⟩, -⟩ := slots_pick (b := sp - 24) 163 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w2, H2⟩, -⟩ := slots_pick (b := sp - 32) 162 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w1, H1⟩, -⟩ := slots_pick (b := sp - 40) 161 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w0, H0⟩, -⟩ := slots_pick (b := sp - 48) 160 0 rfl (by bv_omega) rfl $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 8) w5]
  xstep Hc with H5 writes (bytesOf 8 Gr[3]!)
  all_goals try rw [hsp]
  all_goals try mside
  xstep Hc (b := (0 : BitVec 8) + (0xc0 : BitVec 8))
  xstep Hc
  xstep Hc
  have g4 : (f .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [hsp]; bv_omega
  have g3 : (f .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g : ∀ j, j ≠ 3 → j ≠ 4 → (f .GPR)[j]! = Gr[j]! := by
    intro j j3 j4; rw [hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ j3.symm, vector_set!_getElem!_ne _ _ _ _ j4.symm]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 8 (sp - 40) w1, ptsN_eq_bytes 8 (sp - 32) w2]
  xstep Hc with H1 writes (bytesOf 8 G1[7]!)
  all_goals try rw [g4]
  all_goals try mside
  xstep Hc
  xstep Hc with H2 writes (bytesOf 8 0)
  all_goals try rw [g4, show sp - 40 + 8#64 = sp - 32 by bv_omega]
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 24) w3, ptsN_eq_bytes 8 (sp - 16) w4]
  ihave H34 := (bytesQ_append (bytesOf 8 w3) (bytesOf 8 w4) (sp - 24)).2 $$ [H3 H4]
  · isplitl [H3]; · iexact H3
    rw [bytesOf_length, show sp - 24 + BitVec.ofNat 64 8 = sp - 16 by bv_omega]; iexact H4
  clear hzmm
  obtain ⟨V, hVz⟩ : ∃ V : BitVec 128, V = ((f .ZMM)[0]!).extractLsb' 0 128 := ⟨_, rfl⟩
  xstep Hc with H34 writes (bytesOf 16 V) (b := (0 : BitVec 8) + (0x44 : BitVec 8))
    (s := (0 : BitVec 8) + (0x24 : BitVec 8)) (d := (0 : BitVec 8) + (0x10 : BitVec 8))
  all_goals try rw [← hVz]
  all_goals try rw [g4, show sp - 40 + 16#64 = sp - 24 by bv_omega]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat]
    have : (sp - 24).toNat = sp.toNat - 24 := by bv_omega
    rw [this]; simp; omega
  · simpa using (huser 0 (by simp)).canonical
  · simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp)
  · simpa using writes_store (μ := μ) (a := sp - 24) (n := 16) V
  · exact hdat.store (by simp) (by decide) V
  rw [bytesOf_16 V]
  ihave ⟨H3, H4⟩ := (bytesQ_append _ _ (sp - 24)).1 $$ H34
  rw [bytesOf_length, show sp - 24 + BitVec.ofNat 64 8 = sp - 16 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fec6#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try rw [g4, show sp - 40 - 8 = sp - 48 by bv_omega]
  all_goals try (subst hra1; mside)
  have k4 : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [g4]; bv_omega
  have k7 : (f .GPR)[7]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact g4
  have k : ∀ j, j ≠ 4 → j ≠ 7 → (f .GPR)[j]! = G1[j]! := by
    intro j j4 j7; rw [hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ j4.symm, vector_set!_getElem!_ne _ _ _ _ j7.symm]
  have hal' : (f .GPR)[4]!.toNat % 16 = 8 := by rw [k4]; bv_omega
  have M := fmt_spec (E := E) (Φ := Φ) (os := os) (acc := List.replicate (V.extractLsb' 64 64).toNat 0)
    (r := m) (m := m) (dqf := dqf) (pf := pf) (fs := fs) (dqr := dqr) (pr := pr) (dqa := dqa) (pa := pa) (rsa := rsa) (ov := ov)
    (c := c) (R := R) (O := O) (args := args) (ss := ss) (pm := pm) (ra := ra1) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl hal' ‹pf.r = true› ‹pr.r = true› ‹pa.r = true› h0 (Nat.le_refl _) hm hfs hpm hva hV
  rw [k4, k7, k 6 (by decide) (by decide), k 2 (by decide) (by decide), g 6 (by decide) (by decide),
    g 2 (by decide) (by decide)] at M
  ihave Hs := slots_mv (b := sp - 48 - 1280) (by bv_omega) $$ Hs
  ihave H1 := ptsN_of_bytes $$ H1
  rw [g 7 (by decide) (by decide)]
  ihave ⟨H1a, H1b⟩ := (ptsN_halves 8 _ _).1 $$ H1
  ihave H4 : ptsN (sp - 40 + 8 + 8 + 8) (.own 1) rwPerm 8
      (BitVec.ofNat 64 (List.replicate (V.extractLsb' 64 64).toNat (0 : Byte)).length) $$ [H4]
  · simp only [List.length_replicate, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [show sp - 40 + 8 + 8 + 8 = sp - 16 by bv_omega, ptsN_eq_bytes]; iexact H4
  ihave H0 : bytesQ (sp - 48) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply M $$ Ht HR Hs Hos [H1a H4 H2 H3 HF] HB HA HSs Hbn Hd H0
  · unfold sinkAt
    isplitr; · ipureintro; constructor <;> bv_omega
    iexists Gr[7]!
    isplitl [H1a]; · iexact H1a
    isplitl [H4]; · iexact H4
    iright
    isplitr; · ipureintro; exact hfp
    unfold sinkFile
    isplitl [H2]
    · iexists 0; rw [ptsN_eq_bytes, show sp - 40 + 8 = sp - 32 by bv_omega]; iexact H2
    isplitl [H3]
    · iexists _; rw [ptsN_eq_bytes, show sp - 40 + 8 + 8 = sp - 24 by bv_omega]; iexact H3
    iexists fd, u, af, pos
    isplitr; · ipureintro; exact hout
    iexact HF
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%os', %out, %c', %⟨hsd, -, -⟩, Hs, Hos, Hk, HB, HA, HSs, Hbn, Hd⟩ H0
  rw [hra1] at hrip2
  ihave ⟨%-, %fp, Hfp, Hlen, HT⟩ := vf_sinkAt_open $$ Hk
  ihave %efp := ptsN_agree 8 _ _ _ $$ [$H1b $Hfp]
  subst efp
  icases HT with (⟨%h, -⟩ | ⟨%-, Hw1, Hw2, %fd', %u', %af', %pos', %hout', HF⟩)
  · exact absurd h hfp
  ihave H1 := (ptsN_halves 8 _ _).2 $$ [$H1b $Hfp]
  have h23 : (f2 .GPR)[3]! = Gr[7]! := by rw [hk2 3 (by decide), k 3 (by decide) (by decide), g3]
  have h2cs : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi i3
    have hi' := hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [hk2 i hi, k i (by omega) (by omega), g i i3 (by omega)]
  have h24 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  have hout2 : OutFd os fd' := by obtain ⟨s, h⟩ := hout'; exact ⟨s, by rw [← hsd.1]; exact h⟩
  clear hk2 h42 k k4 k7 hgpr
  generalize hG2 : f2 .GPR = G2 at *
  ihave ⟨%hfa, Hfd, Hu, Haf, Hw4, Hpos, Hbuf⟩ := fileAt_open $$ HF
  rw [ptsN_eq_bytes 4 (Gr[7]! + 8) af']
  xstep Hc with Haf (v := af')
  all_goals try rw [h23, show Gr[7]! + 8#64 = Gr[7]! + 8 by rfl]
  · simpa using (huser 0 (by simp [bytesOf])).canonical
  · exact hdat.load4 hfit
  · simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
  ihave Haf := ptsN_of_bytes $$ Haf
  have q2 : (f2 .GPR)[2]! = af'.setWidth 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have q : ∀ j, j ≠ 2 → (f2 .GPR)[j]! = G2[j]! := by
    intro j j2; rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ j2.symm]
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  have hw32 : gpr32 f2 2 = af' := by simp only [gpr32, hG3, q2]; simp
  xstep Hc; xstep Hc
  rw [hw32] at hrip
  have e4 : ∀ G : Vector (BitVec 64) 16, (∀ j, j ≠ 2 → j ≠ 7 → G[j]! = G3[j]!) → G[4]! = sp - 40 ∧
      G[3]! = Gr[7]! ∧ ∀ i ∈ calleeSaved, i ≠ 3 → G[i]! = Gr[i]! := by
    intro G hG
    refine ⟨by rw [hG 4 (by decide) (by decide), q 4 (by decide), h24],
      by rw [hG 3 (by decide) (by decide), q 3 (by decide), h23], fun i hi i3 => ?_⟩
    have hi' := hi
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
    rw [hG i (by omega) (by omega), q i (by omega), h2cs i hi i3]
  ihave HF := fileAt_close $$ [Hfd Hu Haf Hw4 Hpos Hbuf]
  · isplitr; · ipureintro; exact hfa
    iframe Hfd Hu Haf Hw4 Hpos Hbuf
  rw [show sp - 40 + 8 + 8 + 8 = sp - 16 by bv_omega, show sp - 40 + 8 + 8 = sp - 24 by bv_omega,
    show sp - 40 + 8 = sp - 32 by bv_omega, show sp - 48 - 1280 = sp - 1328 by bv_omega]
  ihave H5 := ptsN_of_bytes $$ H5
  by_cases hw : af' = 0
  · rw [if_neg (by rw [hw]; decide)] at hrip
    obtain ⟨e4, e3, ecs⟩ := e4 (f2 .GPR) (fun j _ _ => by rw [hgpr])
    ihave H0 : word8 (sp - 48) $$ [H0]
    · iexists ra1; rw [ptsN_eq_bytes, bytesOf_qword]; iexact H0
    iapply (vf_join (os := os) (os' := os') hpr' hsd hout2 hcfg hrip e4 e3 ecs) $$ Hc Hs H0 H1 Hw1 Hw2 Hlen H5 Hos HF HB HA HSs Hbn Hd Hr K
  · rw [if_pos (by revert hw; bv_decide)] at hrip
    xstep Hc
    ihave ⟨Hs, Hs6⟩ := (slots_split (a := sp - 1328) (b := sp - 96) 154 6 (by bv_omega)).1 $$ Hs
    ihave H0 : bytesAt (sp - 48) rwPerm (bytesOf 8 ra1) $$ [H0]
    · rw [bytesOf_qword]; iexact H0
    obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40fef8#64 := ⟨_, rfl⟩
    xstep Hc with H0 writes (bytesOf 8 ra2)
    all_goals try rw [q 4 (by decide), h24, show sp - 40 - 8 = sp - 48 by bv_omega]
    all_goals try (subst hra2; mside)
    have k4 : (f2 .GPR)[4]! = sp - 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      rw [q 4 (by decide), h24]; bv_omega
    have k7 : (f2 .GPR)[7]! = Gr[7]! := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      rw [q 3 (by decide), h23]
    have kk : ∀ j, j ≠ 4 → j ≠ 7 → (f2 .GPR)[j]! = G3[j]! := by
      intro j j4 j7; rw [hgpr]
      simp only [vector_set!_getElem!_ne _ _ _ _ j4.symm, vector_set!_getElem!_ne _ _ _ _ j7.symm]
    have M := flush_buf_spec (E := E) (Φ := Φ) (os := os') (fd := fd') (u := u') (af := af') (pos := pos')
      (ra := ra2) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl (fun _ => hout')
    rw [k4, k7, show sp - 48 - 48 = sp - 96 by bv_omega] at M
    ihave H0 : bytesQ (sp - 48) (.own 1) rwPerm (qword ra2) $$ [H0]
    · rw [← bytesOf_qword]; iexact H0
    iapply M $$ Ht Hs6 Hos HF H0
    iintro %f3 %⟨hc3, hr3, h43, hk3⟩ ⟨%os'', %hs2, Hs6, Hos, HF⟩ H0
    rw [hra2] at hr3
    obtain ⟨-, -, ecs⟩ := e4 G3 (fun _ _ _ => rfl)
    have e4' : (f3 .GPR)[4]! = sp - 40 := by rw [h43]; bv_omega
    have e3' : (f3 .GPR)[3]! = Gr[7]! := by
      rw [hk3 3 (by decide), kk 3 (by decide) (by decide), q 3 (by decide), h23]
    have ecs' : ∀ i ∈ calleeSaved, i ≠ 3 → (f3 .GPR)[i]! = Gr[i]! := by
      intro i hi i3
      have hi' := hi
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi'
      rw [hk3 i hi, kk i (by omega) (by omega), ecs i hi i3]
    clear hk3 h43 kk k4 k7 hgpr
    generalize hG4 : f3 .GPR = G4 at *
    xstep Hc
    ihave Hs := (slots_split (a := sp - 1328) (b := sp - 96) 154 6 (by bv_omega)).2 $$ [$Hs $Hs6]
    ihave H0 : word8 (sp - 48) $$ [H0]
    · iexists ra2; rw [ptsN_eq_bytes, bytesOf_qword]; iexact H0
    iapply (vf_join (os := os) (os' := os'') hpr' (hsd.trans hs2) hout2 hcfg hrip
      (by rw [hgpr, e4']) (by rw [hgpr, e3']) (fun i hi i3 => by rw [hgpr, ecs' i hi i3])) $$
      Hc Hs H0 H1 Hw1 Hw2 Hlen H5 Hos HF HB HA HSs Hbn Hd Hr K

end SafeJIT.X86.Sep
