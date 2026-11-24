/-
`flush_buf`, `__stdio_write` and `fflush` (`src/libc/stdio.c`) in the x86 separation logic.

`flush_buf` (`0x40a3d0`) writes the pending bytes with `__syscall(SYS_write, …)`,
retrying on `EINTR` (`-4`) and setting the error flag on any other failure.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.StdioSys
import SafeJIT.X86.Sep.BignumLemmas
import SafeJIT.X86.Sep.LeafPtsN

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS Fd)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The bytes of `flush_buf`, `0x40a3d0`–`0x40a44e`. -/
def fbufCode : List Byte :=
  [0x41, 0x54, 0x45, 0x31, 0xe4, 0x55, 0x48, 0x8d, 0x6f, 0x18, 0x53, 0x48, 0x8b, 0x4f, 0x10, 0x48,
   0x89, 0xfb, 0x48, 0x85, 0xc9, 0x75, 0x15, 0xeb, 0x58, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x49, 0x01, 0xc4, 0x48, 0x8b, 0x4b, 0x10, 0x49, 0x39, 0xcc, 0x73, 0x45, 0x8b, 0x43, 0x0c, 0x85,
   0xc0, 0x75, 0x3e, 0x48, 0x83, 0xec, 0x08, 0x48, 0x63, 0x33, 0x4c, 0x29, 0xe1, 0x4a, 0x8d, 0x54,
   0x25, 0x00, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xc0, 0xbf, 0x01, 0x00, 0x00, 0x00, 0xe8,
   0x7c, 0x12, 0x00, 0x00, 0x5a, 0x59, 0x48, 0x83, 0xf8, 0xfc, 0x74, 0xc7, 0x48, 0x85, 0xc0, 0x7f,
   0xbf, 0x48, 0x8b, 0x4b, 0x10, 0xc7, 0x43, 0x0c, 0x01, 0x00, 0x00, 0x00, 0x49, 0x39, 0xcc, 0x72,
   0xbb, 0x48, 0xc7, 0x43, 0x10, 0x00, 0x00, 0x00, 0x00, 0x5b, 0x5d, 0x41, 0x5c, 0xc3]

variable [G : EngineGS]

theorem fl_code : textCode ⊢ codeAt 0x40a3d0#64 fbufCode := textCode_code (by decide +kernel)

/-- R13–R15 of `G` are those of `Gr` (the other callee-saved registers are on the stack). -/
def flKeep (Gr G : Vector (BitVec 64) 16) : Prop := G[13]! = Gr[13]! ∧ G[14]! = Gr[14]! ∧ G[15]! = Gr[15]!

set_option hygiene false in
macro "flkeep" : tactic => `(tactic| (
  obtain ⟨hk13, hk14, hk15⟩ := hk
  refine ⟨?_, ?_, ?_⟩ <;> (rg; try assumption)))

/-- `flush_buf`'s saved registers and the stack below them. -/
abbrev flFr (sp : Addr) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(slots (sp - 48) 3 ∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! ∗
    ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! ∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]!)

/-- `flush_buf`'s return. -/
abbrev flK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (os0 : OS) (fp : Addr) (fd u af : BitVec 32) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun _ => iprop(∃ os', ⌜SameFds os0 os'⌝ ∗ slots (sp - 48) 6 ∗ osIs os' ∗
    fileAt fp fd u af 0))

theorem fl_slots {sp : Addr} {a b c : BitVec 64} :
    ⊢ slots (sp - 48) 3 -∗ bytesAt (sp - 24) rwPerm (bytesOf 8 a) -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 b) -∗
      bytesAt (sp - 8) rwPerm (bytesOf 8 c) -∗ slots (sp - 48) 6 := by
  iintro HL Ha Hb Hc
  simp only [← ptsN_eq_bytes]
  ihave Ha := slots_of_ptsN $$ Ha
  ihave Hb := slots_of_ptsN $$ Hb
  ihave Hc := slots_of_ptsN $$ Hc
  ihave H := slots_cat (a := sp - 16) 1 1 (by bv_omega) $$ Hb Hc
  ihave H := slots_cat (a := sp - 24) 1 2 (by bv_omega) $$ Ha H
  iapply slots_cat (a := sp - 48) 3 3 (by bv_omega) $$ HL H

/-- `flush_buf`'s loop at `0x40a3fc`, with `w < pos` bytes written. -/
abbrev flLoop (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (os0 : OS) (fp : Addr) (fd u af : BitVec 32) (pos : Nat) : IP :=
  iprop(∀ (f : Regs) (os : OS) (w : Nat), ⌜Cfg f ∧ f .RIP = 0x40a3fc#64 ∧ (f .GPR)[4]! = sp - 24 ∧
      (f .GPR)[3]! = fp ∧ (f .GPR)[5]! = fp + 24 ∧ (f .GPR)[12]! = BitVec.ofNat 64 w ∧
      (f .GPR)[1]! = BitVec.ofNat 64 pos ∧ flKeep Gr (f .GPR) ∧ SameFds os0 os ∧ w < pos⌝ -∗
    flFr sp Gr -∗ osIs os -∗ fileAt fp fd u af pos -∗ bytesQ sp dq' pm' (qword ra) -∗
    flK E Φ sp ra dq' pm' Gr os0 fp fd u af -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

theorem fl_file {fp : Addr} {fd u af e : BitVec 32} {pos : Nat} {buf : List Byte}
    (hfp : fp.toNat % 8 = 0 ∧ fp.toNat + 4120 < 2 ^ 64 ∧ pos ≤ 4096) (hbl : buf.length = 4096) :
    ⊢ bytesAt fp rwPerm (bytesOf 4 fd) -∗ bytesAt (fp + 4) rwPerm (bytesOf 4 u) -∗
      bytesAt (fp + 8) rwPerm (bytesOf 4 af) -∗ bytesAt (fp + 12) rwPerm (bytesOf 4 e) -∗
      bytesAt (fp + 16) rwPerm (bytesOf 8 (BitVec.ofNat 64 pos)) -∗ bytesAt (fp + 24) rwPerm buf -∗
      fileAt fp fd u af pos := by
  iintro Hfd Hu Haf Herr Hpos Hbuf
  simp only [fileAt, anyBytes, ptsN_eq_bytes]
  iframe Hfd Hu Haf Hpos
  isplitr; · ipureintro; exact hfp
  isplitl [Herr]; · iexists e; rw [ptsN_eq_bytes]; iexact Herr
  iexists buf; iframe Hbuf; ipureintro; exact hbl

omit G in
theorem fl_wr_same {os os' : OS} {s : Nat} {bs : List Byte} {v : BitVec 64}
    (h : WriteRes os s bs v os') : SameFds os os' := by
  rcases h with ⟨-, rfl⟩ | ⟨k, -, -, -, rfl⟩
  · exact SameFds.refl _
  · exact ⟨rfl, rfl⟩

theorem fl_slots3 {sp : Addr} {a b c : BitVec 64} :
    ⊢ bytesAt (sp - 48) rwPerm (bytesOf 8 a) -∗ bytesAt (sp - 40) rwPerm (bytesOf 8 b) -∗
      bytesAt (sp - 32) rwPerm (bytesOf 8 c) -∗ slots (sp - 48) 3 := by
  iintro Ha Hb Hc
  simp only [← ptsN_eq_bytes]
  ihave Ha := slots_of_ptsN $$ Ha
  ihave Hb := slots_of_ptsN $$ Hb
  ihave Hc := slots_of_ptsN $$ Hc
  ihave H := slots_cat (a := sp - 40) 1 1 (by bv_omega) $$ Hb Hc
  iapply slots_cat (a := sp - 48) 1 2 (by bv_omega) $$ Ha H

omit G in
theorem fl_jg {os os' : OS} {s : Nat} {bs : List Byte} {v : BitVec 64} {n : Nat} (hn : n ≤ 4096)
    (h : WriteRes os s bs v os') (hl : bs.length = n) :
    (BitVec.ofBool (v == 0) = 0#1 ∧ BitVec.ofBool v.msb = 0) ↔
      ∃ k, 0 < k ∧ k ≤ n ∧ v = BitVec.ofNat 64 k := by
  rcases h with ⟨⟨e, h1, h2, rfl⟩, -⟩ | ⟨k, hk, -, rfl, -⟩
  · have hm : (-(BitVec.ofNat 64 e)).msb = true := by
      rw [BitVec.msb_eq_decide]; simp only [decide_eq_true_eq]; bv_omega
    rw [hm]
    refine ⟨fun h => absurd h.2 (by decide), fun ⟨k, hk0, hk, he⟩ => ?_⟩
    exfalso; bv_omega
  · have hm : (BitVec.ofNat 64 k).msb = false := by
      rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not]; bv_omega
    rw [hm]
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨fun h => absurd h.1 (by decide), fun ⟨k, hk0, hk, he⟩ => ?_⟩
      exfalso; bv_omega
    · refine ⟨fun _ => ⟨k, by omega, by omega, rfl⟩, fun _ => ⟨?_, rfl⟩⟩
      rw [beq_eq_false_iff_ne.mpr (by bv_omega)]; rfl

omit G in
theorem fl_ne0 {pos : Nat} (hp : pos ≤ 4096) (h0 : pos ≠ 0) :
    BitVec.ofBool (BitVec.ofNat 64 pos == 0) = 0#1 := by
  rw [beq_eq_false_iff_ne.mpr (by bv_omega)]; rfl

omit G in
theorem fl_usub {w pos : Nat} (hw : w < 2 ^ 64) (hp : pos < 2 ^ 64) :
    (BitVec.ofNat 64 w).usubOverflow (BitVec.ofNat 64 pos) = decide (w < pos) := by
  simp [BitVec.usubOverflow, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp]

section flush
variable {E : CoPset} {Φ : Byte → IP} {sp ra fp : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16} {os0 : OS} {fd u af : BitVec 32}

set_option maxHeartbeats 4000000 in
/-- `0x40a441`: `pos = 0`, restore the saved registers and return. -/
theorem fl_exit (hpr' : pm'.r = true) {f : Regs} {os : OS} {pos : Nat} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40a441#64) (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = fp)
    (hk : flKeep Gr (f .GPR)) (hs : SameFds os0 os) :
    ⊢ codeAt 0x40a3d0#64 fbufCode -∗ flFr sp Gr -∗ osIs os -∗ fileAt fp fd u af pos -∗
      bytesQ sp dq' pm' (qword ra) -∗ flK E Φ sp ra dq' pm' Gr os0 fp fd u af -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc ⟨HL, H3, H5, H12⟩ Hos ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩ Hr K
  generalize hG : f .GPR = G0 at *
  subst h3
  simp only [ptsN_eq_bytes]
  xstep Hc with Hpos writes (bytesOf 8 0#64)
  all_goals try pside
  xstep Hc with H3 (v := Gr[3]!)
  all_goals try (simp only [h4]; pside)
  have a16 : G0[4]! + 8 = sp - 16 := by rw [h4]; bv_omega
  have a8 : G0[4]! + 8 + 8 = sp - 8 := by rw [h4]; bv_omega
  have a0 : G0[4]! + 8 + 8 + 8 = sp := by rw [h4]; bv_omega
  xstep Hc with H5 (v := Gr[5]!)
  all_goals try (simp only [a16]; pside)
  xstep Hc with H12 (v := Gr[12]!)
  all_goals try (simp only [a8]; pside)
  xstep Hc with Hr (v := ra)
  · rw [a0]; exact hdat.load8 hfit
  · rw [a0]; simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hx : XRet Gr sp ra f := by
    obtain ⟨hk13, hk14, hk15⟩ := hk
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rg; rw [a0]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (rg; try assumption)
  iapply K $$ %f %hx [HL H3 H5 H12 Hos Hfd Hu Haf Herr Hpos Hbuf] Hr
  iexists os; isplitr; · ipureintro; exact hs
  simp only [fileAt, ptsN_eq_bytes]
  isplitl [HL H3 H5 H12]; · iapply fl_slots $$ HL H3 H5 H12
  iframe Hos; iframe Hfd Hu Haf Herr Hpos Hbuf
  ipureintro; exact ⟨hfp.1, hfp.2.1, by omega⟩

set_option maxHeartbeats 4000000 in
/-- `0x40a3f3`: reload `pos` and loop while `w < pos`. -/
theorem fl_next (hpr' : pm'.r = true) {f : Regs} {os : OS} {w pos : Nat} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40a3f3#64) (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = fp)
    (h5 : (f .GPR)[5]! = fp + 24) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 w)
    (hk : flKeep Gr (f .GPR)) (hs : SameFds os0 os) (hw : w ≤ pos) :
    ⊢ codeAt 0x40a3d0#64 fbufCode -∗ flLoop E Φ sp ra dq' pm' Gr os0 fp fd u af pos -∗ flFr sp Gr -∗
      osIs os -∗ fileAt fp fd u af pos -∗ bytesQ sp dq' pm' (qword ra) -∗
      flK E Φ sp ra dq' pm' Gr os0 fp fd u af -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc L HF Hos ⟨%hfp, Hfd, Hu, Haf, Herr, Hpos, Hbuf⟩ Hr K
  generalize hG : f .GPR = G0 at *
  subst h3
  rw [ptsN_eq_bytes 8 _ (BitVec.ofNat 64 pos)]
  xstep Hc with Hpos (v := BitVec.ofNat 64 pos)
  all_goals try pside
  xstep Hc
  xstep Hc
  have hp4 := hfp.2.2
  rw [h12, fl_usub (by omega) (by omega)] at hrip
  have hk1 : flKeep Gr (f .GPR) := by flkeep
  by_cases hlt : w < pos
  · rw [if_neg (by simp [hlt])] at hrip
    iapply L $$ %f %os %w %⟨hcfg, hrip, by rg; exact h4, by rg, by rg; exact h5, by rg; exact h12,
      by rg, hk1, hs, hlt⟩ HF Hos [Hfd Hu Haf Herr Hpos Hbuf] Hr K
    simp only [fileAt, ptsN_eq_bytes]
    iframe Hfd Hu Haf Herr Hpos Hbuf; ipureintro; exact hfp
  · rw [if_pos (by simp [hlt])] at hrip
    iapply (fl_exit hpr' hcfg hrip (by rg; exact h4) (by rg) hk1 hs) $$ Hc HF Hos
      [Hfd Hu Haf Herr Hpos Hbuf] Hr K
    simp only [fileAt, ptsN_eq_bytes]
    iframe Hfd Hu Haf Herr Hpos Hbuf; ipureintro; exact hfp

set_option maxHeartbeats 16000000 in
/-- The loop at `0x40a3fc`: stop on the error flag, else `write` the pending bytes. -/
theorem fbuf_loop (hpr' : pm'.r = true) {pos : Nat} (hout : OutFd os0 fd) :
    ⊢ textCode -∗ flLoop E Φ sp ra dq' pm' Gr os0 fp fd u af pos := by
  iintro #Ht
  ihave #Hc := fl_code $$ Ht
  iloeb as IH
  iintro %f %os %w %⟨hcfg, hrip, h4, h3, h5, h12, h1, hk, hs, hw⟩ HF Hos
    ⟨%hfp, Hfd, Hu, Haf, ⟨%e, Herr⟩, Hpos, Hbuf⟩ Hr K
  unfold anyBytes
  icases Hbuf with ⟨%buf, %hbl, Hbuf⟩
  generalize hG : f .GPR = G0 at *
  subst h3
  rw [ptsN_eq_bytes 4 _ e]
  xstep Hc with Herr (v := e)
  all_goals try pside
  have e1 := hgpr
  xstep Hc
  xstep Hc
  simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_self] at hrip
  have hk1 : flKeep Gr (f .GPR) := by flkeep
  have hee : BitVec.setWidth 32 (BitVec.setWidth 64 e) = e := by bv_omega
  rw [hee] at hrip
  simp only [ptsN_eq_bytes]
  by_cases he : e = 0
  rotate_left
  · rw [if_pos (by rw [beq_eq_false_iff_ne.mpr he]; rfl)] at hrip
    iapply (fl_exit hpr' hcfg hrip (by rg; exact h4) (by rg) hk1 hs) $$ Hc HF Hos
      [Hfd Hu Haf Herr Hpos Hbuf] Hr K
    iapply fl_file hfp hbl $$ Hfd Hu Haf Herr Hpos Hbuf
  rw [if_neg (by simp [he])] at hrip
  icases HF with ⟨HL, H3, H5, H12⟩
  ihave ⟨⟨%w0, H0⟩, HL⟩ := slots_succ.1 $$ HL
  ihave ⟨⟨%w1, H1⟩, HL⟩ := slots_succ.1 $$ HL
  ihave ⟨⟨%w2, H2⟩, -⟩ := slots_succ.1 $$ HL
  rw [show sp - 48 + 8 = sp - 40 by bv_omega, show sp - 40 + 8 = sp - 32 by bv_omega]
  simp only [ptsN_eq_bytes]
  clear e1
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = sp - 24 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have g3 : G1[3]! = G0[3]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have g1 : G1[1]! = BitVec.ofNat 64 pos := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h1]
  have g5 : G1[5]! = G0[3]! + 24 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
  have g12 : G1[12]! = BitVec.ofNat 64 w := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
  xstep Hc
  have e2 := hgpr
  xstep Hc with Hfd (v := fd)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, g3]; pside)
  have e3 := hgpr
  xstep Hc
  xstep Hc
  have e4 := hgpr
  have a40 : G1[4]! - 8#64 - 8 = sp - 40 := by rw [g4]; bv_omega
  xstep Hc with H1 writes (bytesOf 8 0#64)
  all_goals try (rw [a40]; pside)
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40a424#64 := ⟨_, rfl⟩
  have a48 : G1[4]! - 8#64 - 8 - 8 = sp - 48 := by rw [g4]; bv_omega
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [a48]; subst hra1; pside)
  have k4 : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a48]
  have k7 : (f .GPR)[7]! = 1#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k6 : (f .GPR)[6]! = BitVec.signExtend 64 fd := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k1 : (f .GPR)[1]! = BitVec.ofNat 64 pos - BitVec.ofNat 64 w := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g1, g12]
  have k2 : (f .GPR)[2]! = G0[3]! + 24 + BitVec.ofNat 64 w := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g5, g12]
    bv_omega
  have hp4 := hfp.2.2
  obtain ⟨st, hst⟩ := hout.of_same hs
  have M := sx_write (E := E) (Φ := Φ) (os := os) (s := st) (ds := (buf.drop w).take (pos - w))
    (dqb := .own 1) (pb := rwPerm) (dq := .own 1) (p := rwPerm) (a6 := 0#64) (ra := ra1)
    (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl rfl k7 (by rw [k6]; exact hst)
    (by rw [k1]; simp only [List.length_take, List.length_drop, hbl]; bv_omega) rfl
  rw [k4, k2, show sp - 48 + 8 = sp - 40 by bv_omega] at M
  generalize hGc : f .GPR = Gc at *
  ihave ⟨Hb0, Hb1⟩ := (bytesQ_split buf w _).1 $$ Hbuf
  ihave ⟨Hb1, Hb2⟩ := (bytesQ_split (buf.drop w) (pos - w) _).1 $$ Hb1
  rw [hbl, Nat.min_eq_left (show w ≤ 4096 by omega)]
  ihave H0 : bytesQ (sp - 48) (.own 1) rwPerm (qword ra1) $$ [H0]
  · rw [← bytesOf_qword]; iexact H0
  iapply M $$ Ht [H1] [Hos Hb1] H0
  · rw [ptsN_eq_bytes]; iexact H1
  · iframe Hos; iexact Hb1
  iintro %f2 %hx ⟨%v, %hv, ⟨%os2, %hwr, Hos, Hb1⟩, H1⟩ H0
  clear M
  ihave Hb1 := (bytesQ_split (buf.drop w) (pos - w) _).2 $$ [Hb1 Hb2]
  · iframe Hb1; iexact Hb2
  have SP := bytesQ_split (dq := .own 1) (p := rwPerm) buf w (G0[3]! + 24)
  rw [hbl, Nat.min_eq_left (show w ≤ 4096 by omega)] at SP
  ihave Hbuf := SP.2 $$ [Hb0 Hb1]
  · iframe Hb0; iexact Hb1
  have hs2 := hs.trans (fl_wr_same hwr)
  obtain ⟨hk13, hk14, hk15⟩ := hk1
  have cs : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gc[i]! := hx.2.2.2
  have c3 : (f2 .GPR)[3]! = G0[3]! := by
    rw [cs 3 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g3]
  have c5 : (f2 .GPR)[5]! = G0[3]! + 24 := by
    rw [cs 5 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g5]
  have c12 : (f2 .GPR)[12]! = BitVec.ofNat 64 w := by
    rw [cs 12 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g12]
  have hk2 : flKeep Gr (f2 .GPR) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [cs 13 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk13]
    · rw [cs 14 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk14]
    · rw [cs 15 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk15]
  have c4 : (f2 .GPR)[4]! = sp - 48 + 8 := hx.2.2.1
  obtain ⟨hcfg, hrip, -, -⟩ := hx
  rw [hra1] at hrip
  clear cs hgpr k1 k2 k4 k6 k7 hk13 hk14 hk15 g1 g4 g5 g12 a40 a48
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes]
  xstep Hc with H1 (v := 0#64)
  all_goals try (rw [c4]; pside)
  have a32 : G2[4]! + 8 = sp - 32 := by rw [c4]; bv_omega
  xstep Hc with H2 (v := w2)
  all_goals try (rw [a32]; pside)
  have e5 := hgpr
  xstep Hc
  xstep Hc
  rw [hv] at hrip
  have d4 : (f2 .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, c4]
    bv_omega
  have d3 : (f2 .GPR)[3]! = G0[3]! := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c3]
  have d5 : (f2 .GPR)[5]! = G0[3]! + 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c5]
  have d12 : (f2 .GPR)[12]! = BitVec.ofNat 64 w := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c12]
  have hk3 : flKeep Gr (f2 .GPR) := by
    obtain ⟨hk13, hk14, hk15⟩ := hk2
    refine ⟨?_, ?_, ?_⟩ <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; assumption)
  ihave HF : flFr sp Gr $$ [H0 H1 H2 H3 H5 H12]
  · simp only [flFr, ptsN_eq_bytes]; iframe H3 H5 H12
    rw [show sp - 48 + 8 = sp - 40 by bv_omega, ← bytesOf_qword]
    iapply fl_slots3 $$ H0 H1 H2
  by_cases hm4 : v = 18446744073709551612#64
  · rw [if_pos (by simp [hm4])] at hrip
    iapply (fl_next hpr' hcfg hrip d4 d3 d5 d12 hk3 hs2 (Nat.le_of_lt hw)) $$ Hc IH HF Hos
      [Hfd Hu Haf Herr Hpos Hbuf] Hr K
    iapply fl_file hfp hbl $$ Hfd Hu Haf Herr Hpos Hbuf
  rw [if_neg (by rw [show (v - 18446744073709551612#64 == 0) = false from beq_eq_false_iff_ne.mpr
    (by intro h; exact hm4 (by bv_omega))]; decide)] at hrip
  have d0 : (f2 .GPR)[0]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hv]
  clear hzf hsf hpf hcf hof
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc
  xstep Hc
  have hjg := fl_jg (n := pos - w) (by omega) hwr (by simp only [List.length_take, List.length_drop, hbl]; omega)
  rw [d0] at hrip
  by_cases hk : ∃ k, 0 < k ∧ k ≤ pos - w ∧ v = BitVec.ofNat 64 k
  · rw [if_pos (hjg.2 hk)] at hrip
    obtain ⟨k, -, hkl, rfl⟩ := hk
    xstep Hc
    iapply (fl_next (w := w + k) hpr' hcfg hrip (by rg; exact d4) (by rg; exact d3) (by rg; exact d5)
      (by rg; rw [d12, d0]; bv_omega) (by have hk := hk3; flkeep) hs2 (by omega)) $$ Hc IH HF Hos [Hfd Hu Haf Herr Hpos Hbuf] Hr K
    iapply fl_file hfp hbl $$ Hfd Hu Haf Herr Hpos Hbuf
  rw [if_neg (fun h => hk (hjg.1 h))] at hrip
  xstep Hc with Hpos (v := BitVec.ofNat 64 pos)
  all_goals try (rw [d3]; pside)
  xstep Hc with Herr writes (bytesOf 4 1#32)
  all_goals try (rw [d3]; pside)
  xstep Hc
  xstep Hc
  rw [d12, fl_usub (by omega) (by omega), decide_eq_true hw] at hrip
  iapply IH $$ %f2 %os2 %w %⟨hcfg, hrip, by rg; exact d4, by rg; exact d3, by rg; exact d5,
    by rg; exact d12, by rg, by have hk := hk3; flkeep, hs2, hw⟩ HF Hos [Hfd Hu Haf Herr Hpos Hbuf] Hr K
  iapply fl_file hfp hbl $$ Hfd Hu Haf Herr Hpos Hbuf

end flush

set_option maxHeartbeats 4000000 in
spec_holds flush_buf_spec := by
  replace hrip : f .RIP = 0x40a3d0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht Hs Hos ⟨%hfa, Hfd, Hu, Haf, ⟨%e, Herr⟩, Hpos, Hbuf⟩ Hr K
  unfold anyBytes
  icases Hbuf with ⟨%buf, %hbl, Hbuf⟩
  ihave #Hc := fl_code $$ Ht
  ihave ⟨HL, Hs⟩ := (slots_split (a := sp - 48) (b := sp - 24) 3 3 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w12, H12⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  simp only [ptsN_eq_bytes]
  xstep Hc with H12 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp]; pside)
  xstep Hc
  have a16 : Gr[4]! - 8 - 8 = sp - 16 := by rw [hsp]; bv_omega
  xstep Hc with H5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [a16]; pside)
  xstep Hc
  have a24 : Gr[4]! - 8 - 8 - 8 = sp - 24 := by rw [hsp]; bv_omega
  xstep Hc with H3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [a24]; pside)
  xstep Hc with Hpos (v := BitVec.ofNat 64 pos)
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  have hp4 := hfa.2.2
  have k4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a24]
  have k3 : (f .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hk : flKeep Gr (f .GPR) := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  ihave HF : flFr sp Gr $$ [HL H3 H5 H12]
  · simp only [flFr, ptsN_eq_bytes]; iframe HL H3 H5 H12
  ihave HFl : fileAt Gr[7]! fd u af pos $$ [Hfd Hu Haf Herr Hpos Hbuf]
  · iapply fl_file hfa hbl $$ Hfd Hu Haf Herr Hpos Hbuf
  have k5 : (f .GPR)[5]! = Gr[7]! + 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have k12 : (f .GPR)[12]! = BitVec.ofNat 64 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have k1 : (f .GPR)[1]! = BitVec.ofNat 64 pos := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hgpr
  by_cases hp0 : pos = 0
  · have hc0 : ¬ (BitVec.ofBool (BitVec.ofNat 64 pos == 0) = 0#1) := by subst hp0; decide
    rw [if_neg hc0] at hrip
    have hk1 := hk
    xstep Hc
    have hk' : flKeep Gr (f .GPR) := by rw [hgpr]; exact hk1
    have k4' : (f .GPR)[4]! = sp - 24 := by rw [hgpr]; exact k4
    have k3' : (f .GPR)[3]! = Gr[7]! := by rw [hgpr]; exact k3
    iapply (fl_exit hpr' hcfg hrip k4' k3' hk' (SameFds.refl os)) $$ Hc HF Hos HFl Hr K
  rw [if_pos (fl_ne0 hp4 hp0)] at hrip
  ihave L := fbuf_loop (E := E) (Φ := Φ) (sp := sp) (ra := ra) (dq' := dq') (Gr := Gr) (fd := fd) (u := u)
    (af := af) (fp := Gr[7]!) (pos := pos) hpr' (hout hp0) $$ Ht
  have hpre : Cfg f ∧ f .RIP = 0x40a3fc#64 ∧ (f .GPR)[4]! = sp - 24 ∧ (f .GPR)[3]! = Gr[7]! ∧
      (f .GPR)[5]! = Gr[7]! + 24 ∧ (f .GPR)[12]! = BitVec.ofNat 64 0 ∧
      (f .GPR)[1]! = BitVec.ofNat 64 pos ∧ flKeep Gr (f .GPR) ∧ SameFds os os ∧ 0 < pos :=
    ⟨hcfg, hrip, k4, k3, k5, k12, k1, hk, SameFds.refl os, Nat.pos_of_ne_zero hp0⟩
  iapply L $$ %f %os %0 %hpre HF Hos HFl Hr K

end SafeJIT.X86.Sep
