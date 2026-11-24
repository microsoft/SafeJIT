import SafeJIT.X86.Sep.ToStrArr5

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s array join: the loop head (`0x4069a0`), which calls `to_string` recursively. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem tsh_slots_addr {sp : Addr} {nj : Nat} (hsl : 8 * tsWx nj ≤ sp.toNat) (hnj : nj < 1000) :
    sp - 224 - BitVec.ofNat 64 (8 * tsWx (nj + 1)) = sp - BitVec.ofNat 64 (8 * tsWx nj) ∧
      tsWx (nj + 1) = (tsWx nj - 226) + 198 ∧
      sp - 1808 = sp - BitVec.ofNat 64 (8 * tsWx nj) + BitVec.ofNat 64 (8 * (tsWx nj - 226)) := by
  have h1 : tsWx (nj + 1) = (tsWx nj - 226) + 198 := by unfold tsWx; omega
  have h2 : 226 ≤ tsWx nj := tsWx_ge nj
  have h3 : tsWx (nj + 1) + 28 = tsWx nj := by omega
  generalize tsWx nj = w at *
  generalize tsWx (nj + 1) = w' at *
  subst h3
  refine ⟨?_, h1, ?_⟩ <;> bv_omega

omit G in
theorem tsh_sh {i : Nat} (_h : i < 2 ^ 28) : BitVec.ofNat 64 i <<< 3#2 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem tsh_jle {n : Nat} : joinSt n ⊢ ⌜n ≤ 1000⌝ ∗ joinSt n := by
  unfold joinSt
  iintro ⟨%h, A, B⟩
  isplitr
  · ipureintro; exact h
  iframe; ipureintro; exact h

/-- `to_string`'s specification at join depth `nj` (the statement of `to_string_spec`). -/
def tsSpecAt (pm : Perm) (nj : Nat) : Prop :=
  ∀ {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs},
    Cfg f → f .RIP = 0x406350#64 → pm'.r = true → (f .GPR)[4]!.toNat % 16 = 8 →
    8 * tsWx nj ≤ (f .GPR)[4]!.toNat →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * tsWx nj)) (tsWx nj) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ cs, objAt (f' .GPR)[0]! (.str cs) ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * tsWx nj)) (tsWx nj) ∗ rtWorld ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
  [SafeJIT.Holds str_new_spec.Stmt] [SafeJIT.Holds free_spec.Stmt]
  [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]
  [SafeJIT.Holds js_error_lit.Stmt]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- The loop head `0x4069a0` for element `i`, given the next one and `to_string` one level deeper. -/
theorem tsa_head {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {p : Addr} {i : Nat}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (REC : tsSpecAt pm (nj + 1)) (NEXT : tsaHdAt E Φ sp ra dq' pm' pm Gr nj p (i + 1)) :
    tsaHdAt E Φ sp ra dq' pm' pm Gr nj p i := by
  intro f b cap pos bs hcfg hrip h4 h12 h13 h14 h15 hpos hc0 hc1 hlp
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #Ha F Hi ⟨%vs, %hiv, Hraw, #Hvs, Hcl⟩ HJ Hm
  ihave #Ht := (rtCtx_text (pm := pm)) $$ HC
  ihave #Hc := ts_code $$ Ht
  unfold arrRaw
  icases Hraw with ⟨%acap, %d, %rest, %hac, Hal, Hacap, Hpad, Hd, Hdm⟩
  have hi28 : i < 2 ^ 28 := by omega
  ihave Hdm := mblock_eq.1 $$ Hdm
  icases Hdm with ⟨%hdm, Hdh, Hdp, Hdb⟩
  ihave ⟨He, Hbc⟩ := arr_elem vs rest i d hiv $$ Hdb
  rw [ptsN_eq_bytes 8 (p + 16#64) d]
  xstep Hc with Hd (v := d)
  all_goals try (simp (disch := decide) only [h15])
  all_goals try mside
  all_goals try pside
  xstep Hc with Hi (v := BitVec.ofNat 64 i)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
  all_goals try (simpa using (huser 0 (by simp [qword])).canonical)
  all_goals try (simpa using hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  rw [ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * i))]
  xstep Hc with He (v := vs[i])
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try (rw [tsh_sh hi28])
  all_goals try (simpa using (huser 0 (by simp)).canonical)
  all_goals try (simp only [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit)
  all_goals try (simpa using hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  have e7 : (f .GPR)[7]! = vs[i] := by tsrfact []
  have e4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have e12 : (f .GPR)[12]! = BitVec.ofNat 64 pos := by tsrfact [h12]
  have e13 : (f .GPR)[13]! = BitVec.ofNat 64 cap := by tsrfact [h13]
  have e14 : (f .GPR)[14]! = b := by tsrfact [h14]
  have e15 : (f .GPR)[15]! = p := by tsrfact [h15]
  clear hgpr
  rw [← ptsN_eq_bytes 8 (d + BitVec.ofNat 64 (8 * i)), ← ptsN_eq_bytes 8 (p + 16#64) d]
  ihave Hdb := Hbc $$ He
  ihave HW := Hcl $$ [Hal Hacap Hpad Hd Hdh Hdp Hdb]
  · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, d, rest
    isplitr
    · ipureintro; exact hac
    iframe; iapply mblock_eq.2; iframe; ipureintro; exact hdm
  ihave #Hv := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hiv)) $$ Hvs
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have r4 : (f .GPR)[4]! = sp - 216 := by tsrfact [e4]
  have r7 : (f .GPR)[7]! = vs[i] := by tsrfact [e7]
  have r12 : (f .GPR)[12]! = BitVec.ofNat 64 pos := by tsrfact [e12]
  have r13 : (f .GPR)[13]! = BitVec.ofNat 64 cap := by tsrfact [e13]
  have r14 : (f .GPR)[14]! = b := by tsrfact [e14]
  have r15 : (f .GPR)[15]! = p := by tsrfact [e15]
  clear hgpr
  split at hrip
  · iapply (tsa_nul hpr' hsl hal hcfg hrip r4 r12 r13 r14 r15 hpos hc0 hc1 hlp hi28 NEXT) $$ HC HΦ Ha F Hi HW HJ Hm
  icases F with ⟨Hs, Hr, H20, Fr⟩
  unfold tsFr
  icases Fr with ⟨Hsv, Hdeep, Hra, K⟩
  ihave ⟨%hnj, HJ⟩ := tsh_jle $$ HJ
  obtain ⟨tw1, tw2, tw3⟩ := tsh_slots_addr hsl (by omega : nj < 1000)
  ihave Hsl := slots_cat _ 198 tw3 $$ Hdeep Hs
  rw [← tw2]
  ihave ⟨⟨%w0, Hr⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (sp - 224) w0]
  have s4 : (f .GPR)[4]! - 8 = sp - 224 := by rw [r4]; bv_omega
  generalize hG2 : f .GPR = G2 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4069c8#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [s4])
  all_goals try (subst hra1; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra1]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra1]
  have t4 : (f .GPR)[4]! = sp - 224 := by tsrfact [s4]
  have t7 : (f .GPR)[7]! = vs[i] := by tsrfact [r7]
  have t12 : (f .GPR)[12]! = BitVec.ofNat 64 pos := by tsrfact [r12]
  have t13 : (f .GPR)[13]! = BitVec.ofNat 64 cap := by tsrfact [r13]
  have t14 : (f .GPR)[14]! = b := by tsrfact [r14]
  have t15 : (f .GPR)[15]! = p := by tsrfact [r15]
  clear hgpr
  have R := REC (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl
    (by rw [t4]; bv_omega) (by rw [t4, tw2]; unfold tsWx at hsl ⊢; bv_omega)
  rw [t4, t7, tw1] at R
  iapply R $$ HC HΦ Hv Hsl HW HJ Hr
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ ⟨%cs, #Ho, Hsl, HW, HJ⟩ Hr
  rw [hra1] at hrip'
  have u4 : (f' .GPR)[4]! = sp - 216 := by rw [h4']; bv_omega
  have u12 : (f' .GPR)[12]! = BitVec.ofNat 64 pos := (hk' 12 (by decide)).trans t12
  have u13 : (f' .GPR)[13]! = BitVec.ofNat 64 cap := (hk' 13 (by decide)).trans t13
  have u14 : (f' .GPR)[14]! = b := (hk' 14 (by decide)).trans t14
  have u15 : (f' .GPR)[15]! = p := (hk' 15 (by decide)).trans t15
  clear hk' h4'
  generalize hs : (f' .GPR)[0]! = s at *
  generalize hG3 : f' .GPR = G3 at *
  xstep Hc
  have v3 : (f' .GPR)[3]! = s := by tsrfact [hs]
  have v4 : (f' .GPR)[4]! = sp - 216 := by tsrfact [u4]
  have v12 : (f' .GPR)[12]! = BitVec.ofNat 64 pos := by tsrfact [u12]
  have v13 : (f' .GPR)[13]! = BitVec.ofNat 64 cap := by tsrfact [u13]
  have v14 : (f' .GPR)[14]! = b := by tsrfact [u14]
  have v15 : (f' .GPR)[15]! = p := by tsrfact [u15]
  rw [tw2]
  ihave ⟨Hdeep, Hs⟩ := (slots_split _ _ tw3).1 $$ Hsl
  ihave Hr := ts_slot1 $$ Hr
  iapply (tsa_mid hpr' hsl hal hcfg hrip v4 v3 v12 v13 v14 v15 hpos hc0 hc1 hlp hi28 NEXT) $$ HC HΦ Ha Ho
    [Hs Hr H20 Hsv Hdeep Hra K] Hi HW HJ Hm
  simp only [tsaF, tsFr]; iframe

/-- No element has an index of `2^28` or more. -/
theorem tsa_big {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {p : Addr} {i : Nat} (hi : 2 ^ 28 ≤ i) :
    tsaHdAt E Φ sp ra dq' pm' pm Gr nj p i := by
  intro f b cap pos bs _ _ _ _ _ _ _ _ _ _ _
  iintro #_ #_ #_ _ _ ⟨%vs, %hiv, Hraw, _, _⟩ _ _
  unfold arrRaw
  icases Hraw with ⟨%acap, %d, %rest, %hac, -⟩
  exfalso; omega

/-- The loop head, for every element. -/
theorem tsa_loop {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {p : Addr}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (REC : tsSpecAt pm (nj + 1)) : ∀ i, tsaHdAt E Φ sp ra dq' pm' pm Gr nj p i := by
  suffices h : ∀ n i, 2 ^ 28 - i = n → tsaHdAt E Φ sp ra dq' pm' pm Gr nj p i from fun i => h _ i rfl
  intro n
  induction n with
  | zero => intro i hi; exact tsa_big (by omega)
  | succ n IH => intro i hi; exact tsa_head hpr' hsl hal REC (IH (i + 1) (by omega))

end heap
end SafeJIT.X86.Sep
