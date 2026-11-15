import SafeJITX86.Sep.Calloc
import SafeJITX86.Sep.Memcpy
/-!
`realloc` (`src/libc/malloc.c`) in separation logic, on top of `malloc_spec`,
`memcpy_spec` and `free_spec`.
-/
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def reallocCode : List Byte :=
  [0x48, 0x85, 0xff, 0x74, 0x4b, 0x41, 0x54, 0x55, 0x48, 0x89, 0xfd, 0x53, 0x4c, 0x8b, 0x67, 0xf0,
   0x48, 0x89, 0xfb, 0x49, 0x39, 0xf4, 0x72, 0x08, 0x48, 0x89, 0xe8, 0x5b, 0x5d, 0x41, 0x5c, 0xc3,
   0x48, 0x89, 0xf7, 0xe8, 0x98, 0xfd, 0xff, 0xff, 0x48, 0x89, 0xc5, 0x48, 0x85, 0xc0, 0x74, 0xe8,
   0x4c, 0x89, 0xe2, 0x48, 0x89, 0xde, 0x48, 0x89, 0xc7, 0xe8, 0xf2, 0x0b, 0x00, 0x00, 0x48, 0x89,
   0xdf, 0xe8, 0x5a, 0xff, 0xff, 0xff, 0x48, 0x89, 0xe8, 0x5b, 0x5d, 0x41, 0x5c, 0xc3, 0x66, 0x90,
   0x48, 0x89, 0xf7, 0xe9, 0x68, 0xfd, 0xff, 0xff]

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `realloc`'s epilogue (`0x40fa48`, duplicated at `0x40fa76`): return RBP, restoring
RBX, RBP and R12. -/
theorem r_exit (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (pc : Addr)
    (hpc : pc = 0x40fa48#64 ∨ pc = 0x40fa76#64) (hrip : f .RIP = pc)
    (h4 : (f .GPR)[4]! = sp - 24) (b c d : BitVec 64) :
    ⊢ codeAt 0x40fa30#64 reallocCode -∗ ptsN (sp - 24) (.own 1) rwPerm 8 b -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 c -∗ ptsN (sp - 8) (.own 1) rwPerm 8 d -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[0]! = (f .GPR)[5]! ∧ (f' .GPR)[3]! = b ∧
          (f' .GPR)[5]! = c ∧ (f' .GPR)[12]! = d ∧ (f' .GPR)[4]! = sp + 8 ∧
          ∀ i, i ≠ 0 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 12 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        ptsN (sp - 24) (.own 1) rwPerm 8 b -∗ ptsN (sp - 16) (.own 1) rwPerm 8 c -∗
        ptsN (sp - 8) (.own 1) rwPerm 8 d -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  simp only [ptsN_eq_bytes, bytesOf_qword]
  iintro #Hc Hb Hc' Hd Hr K
  rcases hpc with rfl | rfl <;>
  · xstep Hc
    xstep Hc with Hb (v := b)
    · rw [h4]; exact hdat.load8 hfit
    · rw [h4]; simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
    xstep Hc with Hc' (v := c)
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
      rw [show sp - 24 + 8 = sp - 16 by bv_omega]; exact hdat.load8 hfit
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
      rw [show sp - 24 + 8 = sp - 16 by bv_omega]
      simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
    xstep Hc with Hd (v := d)
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
      rw [show sp - 24 + 8 + 8 = sp - 8 by bv_omega]; exact hdat.load8 hfit
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
      rw [show sp - 24 + 8 + 8 = sp - 8 by bv_omega]
      simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
    xstep Hc with Hr (v := ra)
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
      rw [show sp - 24 + 8 + 8 + 8 = sp by bv_omega]; exact hdat.load8 hfit
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
      rw [show sp - 24 + 8 + 8 + 8 = sp by bv_omega]
      simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_, ?_, ?_, ?_, ?_⟩ Hb Hc' Hd Hr
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self]; done)
    · rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), h4]; bv_omega
    · intro i h0 h3 h4 h5 h12
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]

theorem slot_of_qword {a : Addr} {w : BitVec 64} : ⊢ bytesAt a rwPerm (qword w) -∗ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

/-- `realloc`'s result: `0` or `p` with the old block kept, or a fresh grown block. -/
abbrev RR (p v : Addr) (n : Nat) (bs : List Byte) : IP :=
  iprop(((⌜v = 0⌝ ∨ ⌜v = p ∧ n ≤ bs.length⌝) ∗ (⌜p = 0 ∧ bs = []⌝ ∨ mblock p bs.length bs)) ∨
    mblock v n (bs ++ List.replicate (n - bs.length) 0))

/-- `realloc(p, n)`'s continuation. -/
abbrev reallocK (E : CoPset) (Φ : Byte → IP) (sp ra p : Addr) (n : Nat) (bs : List Byte) (os : OS)
    (dq' : DFrac) (pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f' v, ⌜MRet Gr sp ra f' v⌝ -∗ RR p v n bs -∗ allocInv -∗ slots (sp - 64) 8 -∗
    osIs os -∗ errno -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

set_option maxHeartbeats 4000000 in
/-- Return `v` (in RBP) through the epilogue and reassemble the frame. -/
theorem r_ret (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} {os : OS} {p v : Addr}
    {n : Nat} {bs : List Byte} (hcfg : Cfg f) (pc : Addr)
    (hpc : pc = 0x40fa48#64 ∨ pc = 0x40fa76#64) (hrip : f .RIP = pc)
    (h4 : (f .GPR)[4]! = sp - 24) (h5 : (f .GPR)[5]! = v)
    (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x40fa30#64 reallocCode -∗ slots (sp - 64) 5 -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗ bytesQ sp dq' pm' (qword ra) -∗ RR p v n bs -∗
      allocInv -∗ osIs os -∗ errno -∗ reallocK E Φ sp ra p n bs os dq' pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hb Hc' Hd Hr HR HA Hos He K
  iapply (r_exit hpr' hcfg pc hpc hrip h4) $$ Hc Hb Hc' Hd Hr
  iintro %f' %⟨hcfg', hrip', h0, h3, h5', h12, h4', hoth⟩ Hb Hc' Hd Hr
  have hret : MRet Gr sp ra f' v := by
    refine ⟨hcfg', hrip', by rw [h0, h5], h4', ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h3
    · exact h5'
    · exact h12
    all_goals
      rw [hoth _ (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hr _ (by simp)
  iapply K $$ %f' %v %hret HR HA [Hs Hb Hc' Hd] Hos He Hr
  ihave Hb := slots_of_ptsN $$ Hb
  ihave Hc' := slots_of_ptsN $$ Hc'
  ihave Hd := slots_of_ptsN $$ Hd
  ihave Hs := slots_cat 5 1 (by bv_omega) $$ Hs Hb
  ihave Hs := slots_cat 6 1 (by bv_omega) $$ Hs Hc'
  iapply (slots_cat 7 1 (by bv_omega)) $$ Hs Hd

set_option maxHeartbeats 16000000 in
/-- The grow path (`0x40fa50`): `malloc(n)`, copy, `free(p)`. -/
theorem r_grow (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} {os : OS}
    {p : Addr} {n : Nat} {bs : List Byte} (hcfg : Cfg f) (hrip : f .RIP = 0x40fa50#64)
    (h4 : (f .GPR)[4]! = sp - 24) (h3 : (f .GPR)[3]! = p) (h5 : (f .GPR)[5]! = p)
    (h6 : (f .GPR)[6]! = BitVec.ofNat 64 n) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 bs.length)
    (hr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]!) (hlt : bs.length < n) (hn : n < 2 ^ 64) :
    ⊢ codeAt 0x40fa30#64 reallocCode -∗ codeAt 0x40f7f0#64 mallocCode -∗
      codeAt 0x40f7a0#64 sizeClassCode -∗ codeAt 0x411080#64 mmapCode -∗
      codeAt 0x410660#64 memcpyCode -∗ codeAt 0x40f9d0#64 freeCode -∗
      allocInv -∗ osIs os -∗ errno -∗ slots (sp - 64) 4 -∗ slots (sp - 32) 1 -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗ bytesQ sp dq' pm' (qword ra) -∗
      mblock p bs.length bs -∗ reallocK E Φ sp ra p n bs os dq' pm' Gr -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Hm #Hz #Hy #Hmc #Hf HA Hos He Hs Hs1 Hb Hc' Hd Hr Hold K
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fa58#64 := ⟨_, rfl⟩
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have e7 : (f .GPR)[7]! = BitVec.ofNat 64 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h6]
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs32])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h7c : (f .GPR)[7]! = BitVec.ofNat 64 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e7]
  have hk : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl
  rw [h4c, h7c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, show sp - 32 - 32 = sp - 64 by bv_omega] at M
  iapply M $$ Hm Hz Hy HA Hos He Hs H0
  iintro %f2 %v %⟨hcfg2, hrip2, h02, h42, hk2⟩ Hv HA Hs Hos He H0
  ihave Hs := slots_mv (b := sp - 64) (by bv_omega) $$ Hs
  subst hra1
  have g4 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  have g3 : (f2 .GPR)[3]! = p := by rw [hk2 3 (by simp), hk 3 (by simp), h3]
  have g5 : (f2 .GPR)[5]! = p := by rw [hk2 5 (by simp), hk 5 (by simp), h5]
  have g12 : (f2 .GPR)[12]! = BitVec.ofNat 64 bs.length := by
    rw [hk2 12 (by simp), hk 12 (by simp), h12]
  have gr : ∀ i ∈ [13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hk2 i (by simp at hi ⊢; omega), hk i (by simp at hi ⊢; omega), hr i hi]
  clear hk2 hk h42 hgpr e1 hrip M h4c h7c hs32 e7 h3 h4 h5 h6 h12 hr
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc; xstep Hc; xstep Hc
  have q4 : (f2 .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]
  have q5 : (f2 .GPR)[5]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h02]
  have qr : ∀ i ∈ [13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, ← gr i hi]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (by rw [h02]; decide)] at hrip
    ihave H0 := slot_of_qword $$ H0
    ihave Hs : slots (sp - 64) 5 $$ [Hs H0]
    · iapply (slots_cat 4 1 (by bv_omega)) $$ Hs H0
    iapply (r_ret hpr' hcfg _ (.inl rfl) hrip q4 q5 qr) $$ Hc Hs Hb Hc' Hd Hr [Hold] HA Hos He K
    ileft; isplitl []
    · ileft; ipureintro; rfl
    · iright; iexact Hold
  rw [if_neg (by rw [h02, show (v == 0) = false by simpa using hv]; decide)] at hrip
  icases Hv with (%h0 | Hn)
  · exact absurd h0 hv
  ihave ⟨%hn', Hh', Ha', Hd'⟩ := mblock_eq.1 $$ Hn
  ihave ⟨%hb, Hh, Ha, Hd⟩ := mblock_eq.1 $$ Hold
  ihave ⟨Hd1, Hd2⟩ := bytesAt_zeros_split _ (m := bs.length) (by omega) $$ Hd'
  have e2 := hgpr
  clear q4 q5 qr
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc; xstep Hc; xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40fa6e#64 := ⟨_, rfl⟩
  ihave H0 := slot_of_qword $$ H0
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ H0
  rw [ptsN_eq_bytes 8 (sp - 32) w1]
  have hs32 : (f2 .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]; bv_omega
  have e3 := hgpr
  generalize hG4 : f2 .GPR = G4 at *
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs32])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have m2 : (f2 .GPR)[2]!.toNat = bs.length := by
    rw [hgpr, e3, e2]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g12]
    simp only [BitVec.toNat_ofNat]; omega
  have m4 : (f2 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have m6 : (f2 .GPR)[6]! = p := by
    rw [hgpr, e3, e2]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g3]
  have m7 : (f2 .GPR)[7]! = v := by
    rw [hgpr, e3, e2]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h02]
  have mk : ∀ i ∈ [3, 5, 13, 14, 15], (f2 .GPR)[i]! = (if i = 5 then v else G2[i]!) := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e3, e2]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h02,
        if_pos, if_neg]
  have M := memcpy_spec (E := E) (Φ := Φ) (bs := bs) (ds := List.replicate bs.length 0)
    (ra := ra2) (dq := .own 1) (dq' := .own 1) (pm := rwPerm) (pd := rwPerm) (pm' := rwPerm)
    hcfg hrip m2 (by simp) rfl ⟨rfl, rfl⟩ rfl
  rw [m4, m6, m7] at M
  iapply M $$ Hmc Hd Hd1 H0
  iintro %f3 %⟨hcfg3, hrip3, r1, r8, hg3⟩ Hd Hd1 H0
  subst hra2
  rw [m6, m7]
  have k4 : (f3 .GPR)[4]! = sp - 24 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_omega
  have kk : ∀ i ∈ [3, 5, 13, 14, 15], (f3 .GPR)[i]! = (if i = 5 then v else G2[i]!) := by
    intro i hi
    rw [← mk i hi, hg3]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hg3 mk m2 m4 m6 m7 M hgpr e3 hs32 hrip
  generalize hG5 : f3 .GPR = G5 at *
  xstep Hc
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40fa76#64 := ⟨_, rfl⟩
  ihave H0 := slot_of_qword $$ H0
  ihave ⟨⟨%w2, H0⟩, -⟩ := slots_succ.1 $$ H0
  rw [ptsN_eq_bytes 8 (sp - 32) w2]
  have hs32 : (f3 .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k4]; bv_omega
  have e5 := hgpr
  generalize hG6 : f3 .GPR = G6 at *
  xstep Hc with H0 writes (bytesOf 8 ra3)
  all_goals try (rw [hs32])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have n7 : (f3 .GPR)[7]! = p := by
    rw [hgpr, e5]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [kk 3 (by simp), if_neg (by decide), g3]
  have n4 : (f3 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have nk : ∀ i ∈ [3, 5, 13, 14, 15], (f3 .GPR)[i]! = (if i = 5 then v else G2[i]!) := by
    intro i hi
    rw [← kk i hi, hgpr, e5]
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have F := free_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (n := bs.length)
    (bs := bs) rfl hcfg hrip
  rw [n7, n4] at F
  iapply F $$ Hf HA [Hh Ha Hd] H0
  · iright; iapply mblock_eq.2; iframe Hh Ha Hd; ipureintro; exact hb
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ HA H0
  subst hra3
  have z4 : (f4 .GPR)[4]! = sp - 24 := by rw [h44, n4]; bv_omega
  have z5 : (f4 .GPR)[5]! = v := by
    rw [hk4 5 (by decide) (by decide) (by decide) (by decide), nk 5 (by simp), if_pos rfl]
  have zr : ∀ i ∈ [13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hi' : i ∈ [3, 5, 13, 14, 15] := by simp at hi ⊢; omega
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hk4 i (by omega) (by omega) (by omega) (by omega), nk i hi', if_neg (by omega)]
    exact gr i (by simp; omega)
  ihave H0 := slot_of_qword $$ H0
  ihave Hs : slots (sp - 64) 5 $$ [Hs H0]
  · iapply (slots_cat 4 1 (by bv_omega)) $$ Hs H0
  iapply (r_ret hpr' hcfg4 _ (.inr rfl) hrip4 z4 z5 zr) $$ Hc Hs Hb Hc' Hd Hr
    [Hh' Ha' Hd1 Hd2] HA Hos He K
  iright
  iapply mblock_eq.2
  iframe Hh' Ha'
  isplitl []
  · ipureintro
    refine ⟨hn'.1, hn'.2.1, hn'.2.2.1, ?_⟩
    simp only [List.length_append, List.length_replicate]
    omega
  iapply (bytesQ_append bs _ _).2
  isplitl [Hd1]
  · iexact Hd1
  · iexact Hd2

set_option maxHeartbeats 16000000 in
/-- **`realloc(p, n)`** (`0x40fa30`) for a block `p` holding `bs` (or `p = 0`): returns `0` or
`p` itself if `n` fits (keeping the old block), or a fresh block holding `bs` padded with zeros
(freeing the old one). -/
theorem realloc_spec (hpr' : pm'.r = true) {f : Regs} {os : OS} {bs : List Byte} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40fa30#64) :
    ⊢ codeAt 0x40fa30#64 reallocCode -∗ codeAt 0x40f7f0#64 mallocCode -∗
      codeAt 0x40f7a0#64 sizeClassCode -∗ codeAt 0x411080#64 mmapCode -∗
      codeAt 0x410660#64 memcpyCode -∗ codeAt 0x40f9d0#64 freeCode -∗
      allocInv -∗ osIs os -∗ errno -∗ slots ((f .GPR)[4]! - 64) 8 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      (⌜(f .GPR)[7]! = 0 ∧ bs = []⌝ ∨ mblock (f .GPR)[7]! bs.length bs) -∗
      reallocK E Φ (f .GPR)[4]! ra (f .GPR)[7]! (f .GPR)[6]!.toNat bs os dq' pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp
  generalize hp : Gr[7]! = p
  generalize hN : Gr[6]!.toNat = n
  have hdi : Gr[6]! = BitVec.ofNat 64 n := by rw [← hN]; simp
  have hn64 : n < 2 ^ 64 := by rw [← hN]; exact BitVec.isLt _
  iintro #Hc #Hm #Hz #Hy #Hmc #Hf HA Hos He Hs Hr Hold K
  xstep Hc; xstep Hc
  by_cases hp0 : p = 0
  · subst hp0
    rw [if_pos (by rw [hp]; decide)] at hrip
    icases Hold with (⟨%-, %hbs⟩ | Hb)
    rotate_left
    · ihave ⟨%hb, -⟩ := mblock_eq.1 $$ Hb
      exfalso; simp at hb
    subst hbs
    xstep Hc; xstep Hc
    ihave ⟨Hl, Hs⟩ := (slots_split (b := sp - 32) 4 4 (by bv_omega)).1 $$ Hs
    have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra) (dq' := dq') hcfg hrip hpr'
    have m4 : (f .GPR)[4]! = sp := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp]
    have m7 : (f .GPR)[7]! = BitVec.ofNat 64 n := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hdi]
    have mk : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [m4, m7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at M
    iapply M $$ Hm Hz Hy HA Hos He Hs Hr
    iintro %f' %v %hret Hv HA Hs Hos He Hr
    iapply K $$ %f' %v %(MRet_mono hret mk) [Hv] HA [Hl Hs] Hos He Hr
    · icases Hv with (%h | H)
      · ileft; isplitl []
        · ileft; ipureintro; exact h
        · ileft; ipureintro; exact ⟨rfl, rfl⟩
      · iright
        simp only [List.nil_append, List.length_nil, Nat.sub_zero]
        iexact H
    · iapply (slots_cat 4 4 (by bv_omega)) $$ Hl Hs
  rw [if_neg (by rw [hp, show (p == 0) = false by simpa using hp0]; decide)] at hrip
  icases Hold with (⟨%h, -⟩ | Hb)
  · exact absurd h hp0
  ihave ⟨%hb, Hh, Ha, Hd⟩ := mblock_eq.1 $$ Hb
  ihave ⟨Hs, ⟨%w7, H7⟩, -⟩ := slots_pick (b := sp - 8) 7 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w6, H6⟩, -⟩ := slots_pick (b := sp - 16) 6 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w5, H5⟩, -⟩ := slots_pick (b := sp - 24) 5 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, H4, -⟩ := slots_pick (b := sp - 32) 4 0 rfl (by bv_omega) rfl $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 8) w7, ptsN_eq_bytes 8 (sp - 16) w6, ptsN_eq_bytes 8 (sp - 24) w5,
    ptsN_eq_bytes 8 (p - 16)]
  obtain ⟨b12, hb12⟩ : ∃ v : BitVec 64, v = Gr[12]! := ⟨_, rfl⟩
  have hs8 : (f .GPR)[4]! - 8 = sp - 8 := by rw [hgpr, hsp]
  xstep Hc with H7 writes (bytesOf 8 b12)
  all_goals try (rw [hs8])
  all_goals try (rw [hsp])
  all_goals try (subst hb12; mside)
  obtain ⟨b5, hb5⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have q5 : (f .GPR)[5]! = b5 := by
    rw [hgpr, hb5]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e0 := hgpr
  generalize hG0 : f .GPR = G0 at *
  xstep Hc with H6 writes (bytesOf 8 b5)
  all_goals try (rw [hs16])
  all_goals try (rw [q5])
  all_goals try mside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  have hs24 : (f .GPR)[4]! - 8 = sp - 24 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs16]
    bv_omega
  have q3 : (f .GPR)[3]! = b3 := by
    rw [hgpr, e1, e0, hb3]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with H5 writes (bytesOf 8 b3)
  all_goals try (rw [hs24])
  all_goals try (rw [q3])
  all_goals try mside
  have h7 : (f .GPR)[7]! - 16 = p - 16 := by
    rw [hgpr, e2, e1, e0]; simp (disch := decide) only [vector_set!_getElem!_ne, hp]
  have h7' : (f .GPR)[7]! + 18446744073709551600#64 = p - 16 := by rw [← h7]; bv_omega
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  xstep Hc with Hh (v := BitVec.ofNat 64 bs.length)
  all_goals try (rw [h7'])
  all_goals try mside
  have e4 := hgpr
  generalize hG4 : f .GPR = G4 at *
  xstep Hc; xstep Hc; xstep Hc
  have hlen : bs.length < 2 ^ 64 := by omega
  have g12 : G4[12]! = BitVec.ofNat 64 bs.length := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self]
  have g6 : G4[6]! = BitVec.ofNat 64 n := by
    rw [e4, e3, e2, e1, e0]; simp (disch := decide) only [vector_set!_getElem!_ne, hdi]
  have r4 : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr, e4, e3]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs24]
  have r3 : (f .GPR)[3]! = p := by
    rw [hgpr, e4, e3, e2, e1, e0]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hp]
  have r5 : (f .GPR)[5]! = p := by
    rw [hgpr, e4, e3, e2, e1, e0]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hp]
  have r6 : (f .GPR)[6]! = BitVec.ofNat 64 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g6]
  have r12 : (f .GPR)[12]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g12]
  have rr : ∀ i ∈ [13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e4, e3, e2, e1, e0]
    rcases hi with rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  subst hb3 hb5 hb12
  ihave H5 := ptsN_of_bytes $$ H5
  ihave H6 := ptsN_of_bytes $$ H6
  ihave H7 := ptsN_of_bytes $$ H7
  ihave Hh := ptsN_of_bytes $$ Hh
  ihave Hold : mblock p bs.length bs $$ [Hh Ha Hd]
  · iapply mblock_eq.2; iframe Hh Ha Hd; ipureintro; exact hb
  rw [g12, g6] at hrip
  by_cases hlt : bs.length < n
  · rw [if_pos (by simp [BitVec.usubOverflow, Nat.mod_eq_of_lt hlen, Nat.mod_eq_of_lt hn64, hlt])]
      at hrip
    ihave H4 := slots_of_word $$ H4
    iapply (r_grow hpr' hcfg hrip r4 r3 r5 r6 r12 rr hlt hn64) $$ Hc Hm Hz Hy Hmc Hf HA Hos He Hs H4
      H5 H6 H7 Hr Hold K
  rw [if_neg (by simp [BitVec.usubOverflow, Nat.mod_eq_of_lt hlen, Nat.mod_eq_of_lt hn64, hlt])]
    at hrip
  ihave H4 := slots_of_word $$ H4
  ihave Hs : slots (sp - 64) 5 $$ [Hs H4]
  · iapply (slots_cat 4 1 (by bv_omega)) $$ Hs H4
  iapply (r_ret hpr' hcfg _ (.inl rfl) hrip r4 r5 rr) $$ Hc Hs H5 H6 H7 Hr [Hold] HA Hos He K
  ileft; isplitl []
  · iright; ipureintro; exact ⟨rfl, by omega⟩
  · iright; iexact Hold
end
end SafeJIT.X86.Sep
