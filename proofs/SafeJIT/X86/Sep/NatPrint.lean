/-
`nat_print` (at `0x406bc0`) in the separation logic, on top of `to_string_spec`, `fputc_spec`
and `fwrite_spec`.
-/
import SafeJIT.X86.Sep.NatBase
import SafeJIT.X86.Sep.Intf.Stdio
import SafeJIT.X86.Sep.Intf.ToStr

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `nat_print`, `0x406bc0`–`0x406c4a`. -/
def prCode : List Byte :=
  [0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x48, 0x83, 0xec, 0x08, 0x85, 0xf6, 0x7e, 0x56, 0x49, 0x89,
   0xfd, 0x4c, 0x63, 0xe6, 0x31, 0xed, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x49, 0x8b, 0x7c, 0xed, 0x00, 0xe8, 0x66, 0xf7, 0xff, 0xff, 0x48, 0x89, 0xc3, 0x48, 0x85, 0xed,
   0x74, 0x11, 0x48, 0x8b, 0x35, 0x8f, 0xb5, 0x01, 0x00, 0xbf, 0x20, 0x00, 0x00, 0x00, 0xe8, 0x9d,
   0x3a, 0x00, 0x00, 0x8b, 0x53, 0x04, 0x48, 0x8d, 0x7b, 0x08, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x48,
   0x83, 0xc5, 0x01, 0x48, 0x8b, 0x0d, 0x6e, 0xb5, 0x01, 0x00, 0xe8, 0x61, 0x3c, 0x00, 0x00, 0x49,
   0x39, 0xec, 0x75, 0xbc, 0x48, 0x8b, 0x35, 0x5d, 0xb5, 0x01, 0x00, 0xbf, 0x0a, 0x00, 0x00, 0x00,
   0xe8, 0x6b, 0x3a, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x08, 0x48, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00,
   0x00, 0xfa, 0xff, 0x5b, 0x5d, 0x41, 0x5c, 0x41, 0x5d, 0xc3]

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

theorem nat_print_code : textCode ⊢ codeAt 0x406bc0#64 prCode := textCode_code (by decide +kernel)

/-- `nat_print`'s frame below its saved registers (`sp - 40`). -/
abbrev prR (nj : Nat) (sp : Addr) : IP := slots (sp - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj - 5)

/-- A callee's block of `w` words below its return address at `sp - 48`, and the rest. -/
theorem pr_blk {sp : Addr} {nj : Nat} (w : Nat) (hw : w + 6 ≤ natWx nj)
    (_hsl : 8 * natWx nj ≤ sp.toNat) :
    prR nj sp ⊣⊢ slots (sp - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj - 6 - w) ∗
      slots (sp - 48 - BitVec.ofNat 64 (8 * w)) w ∗ slots (sp - 48) 1 := by
  have h1 := slots_split_top (a := sp - BitVec.ofNat 64 (8 * natWx nj))
    (b := sp - 48 - BitVec.ofNat 64 (8 * w)) (k := natWx nj - 5) (w + 1) (by omega) (by bv_omega)
  have h2 := slots_split (a := sp - 48 - BitVec.ofNat 64 (8 * w)) (b := sp - 48) w 1 (by bv_omega)
  rw [show natWx nj - 5 - (w + 1) = natWx nj - 6 - w by omega] at h1
  exact h1.trans (sep_congr_right h2)

section heap
variable [HG : HeapGS]
variable [SafeJIT.Holds to_string_spec.Stmt] [SafeJIT.Holds fputc_spec.Stmt]
  [SafeJIT.Holds fwrite_spec.Stmt]

/-- `stdout` and the heap of the runtime's world. -/
theorem pr_out : rtWorld ⊢ ∃ os po fo uo ao qo, osIs os ∗ ptsN &stdout#64 (.own 1) rwPerm 8 po ∗
    fileAt po fo uo ao qo ∗ ⌜OutFd os fo⌝ ∗ heapInv ∗
    (∀ os' q', ⌜SameFds os os'⌝ -∗ osIs os' -∗ ptsN &stdout#64 (.own 1) rwPerm 8 po -∗
      fileAt po fo uo ao q' -∗ heapInv -∗ rtWorld) := by
  unfold rtWorld
  iintro ⟨%os, Hos, HS, He, HA, HH, HR⟩
  icases HS with ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe,
    %⟨ho, he, hpo, hpe⟩⟩
  iexists os, po, fo, uo, ao, qo
  iframe Hos Hpo HFo HH
  isplitr; · ipureintro; exact ho
  iintro %os' %q' %hs Hos Hpo HFo HH
  iexists os'; iframe
  iexists po, pe, fo, uo, ao, fe, ue, ae, q', qe; iframe
  ipureintro; exact ⟨ho.of_same hs, he.of_same hs, hpo, hpe⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x406be5`: `call to_string`. -/
theorem pr_ts {E : CoPset} {Φ : Byte → IP} {f : Regs} {nj : Nat} {pm : Perm} {sp : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x406be5#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hal : sp.toNat % 16 = 8) (hsl : 8 * natWx nj ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x406bc0#64 prCode -∗ □ valOk (f .GPR)[7]! -∗
      prR nj sp -∗ rtWorld -∗ joinSt nj -∗
      (∀ f' cs, ⌜Cfg f' ∧ f' .RIP = 0x406bea#64 ∧ (f' .GPR)[4]! = sp - 40 ∧
          ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        □ objAt (f' .GPR)[0]! (.str cs) -∗ prR nj sp -∗ rtWorld -∗ joinSt nj -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc #Hx A HW HJ K
  ihave ⟨R, A, B⟩ := (pr_blk (tsWx nj) (by unfold natWx; omega) hsl).1 $$ A
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = sp - 48 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406bea#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F0[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have M := to_string_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (nj := nj) hcfg hrip rfl (by rw [h4c]; bv_omega)
    (by rw [h4c]; unfold natWx at hsl; bv_omega)
  rw [h4c, g 7 (by decide)] at M
  iapply M $$ HC HΦ Hx A HW HJ B
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%cs, #Ho, A, HW, HJ⟩ B
  ihave B := nat_slot $$ B
  ihave R := (pr_blk (tsWx nj) (by unfold natWx; omega) hsl).2 $$ [R A B]
  · iframe R A B
  iapply K $$ %f3 %cs [] Ho R HW HJ
  ipureintro
  exact ⟨hcfg3, by rw [hrip3, hra1], by rw [h43]; bv_omega,
    fun i hi => (hk3 i hi).trans (g i (by simp [calleeSaved] at hi; omega))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x406bf2` (`fputc(' ', stdout)`) or `0x406c24` (`fputc('\n', stdout)`). -/
theorem pr_pc {E : CoPset} {Φ : Byte → IP} {f : Regs} {nj : Nat} {pm : Perm} {sp ra : Addr}
    (hr : (f .RIP = 0x406bf2#64 ∧ ra = 0x406c03#64) ∨ (f .RIP = 0x406c24#64 ∧ ra = 0x406c35#64))
    (hcfg : Cfg f) (h4 : (f .GPR)[4]! = sp - 40) (hsl : 8 * natWx nj ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406bc0#64 prCode -∗ prR nj sp -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = sp - 40 ∧
          ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        prR nj sp -∗ rtWorld -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc A HW K
  ihave #Ht := rtCtx_text $$ HC
  ihave ⟨R, A, B⟩ := (pr_blk 16 (by unfold natWx; omega) hsl).1 $$ A
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  ihave ⟨%os, %po, %fo, %uo, %ao, %qo, Hos, Hpo, HF, %ho, HH, HWc⟩ := pr_out $$ HW
  rw [ptsN_eq_bytes 8 &stdout#64]
  generalize hF : f .GPR = F0 at *
  have hs8 : F0[4]! - 8 = sp - 48 := by rw [h4]; bv_omega
  rcases hr with ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩
  all_goals
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = (f .RIP) + 17 := ⟨_, rfl⟩
    rw [hrip] at hra1; simp only [BitVec.reduceAdd] at hra1
    xstep Hc with Hpo (v := po)
    all_goals try mside
    have e1 := hgpr
    xstep Hc
    have e2 := hgpr
    xstep Hc with B writes (bytesOf 8 ra1)
    all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e1, e2, vector_set!_getElem!_ne, hs8]))
    all_goals nat_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e1, e2, vector_set!_getElem!_ne, hs8]
    have h6c : (f .GPR)[6]! = po := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e1, e2, vector_set!_getElem!_ne]
    have g : ∀ i, i ≠ 4 → i ≠ 6 → i ≠ 7 → (f .GPR)[i]! = F0[i]! := by
      intro i h0 h1 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne, e1, e2]
    have M := fputc_spec (E := E) (Φ := Φ) (os := os) (fd := fo) (u := uo) (af := ao) (pos := qo)
      (ra := ra1) (dq' := .own 1) (pm' := rwPerm) hcfg hrip rfl ho
    rw [h4c, h6c] at M
    ihave A := (show slots (sp - 48 - BitVec.ofNat 64 (8 * 16)) 16 ⊢ slots (sp - 48 - 128) 16
      from .rfl) $$ A
    iapply M $$ Ht A Hos HF B
    iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%os', %pos', %hs, A, Hos, HF⟩ B
    ihave B := nat_slot $$ B
    ihave HW := HWc $$ %os' %pos' %hs Hos Hpo HF HH
    ihave R := (pr_blk 16 (by unfold natWx; omega) hsl).2 $$ [R A B]
    · iframe R B; iexact A
    iapply K $$ %f3 [] R HW
    ipureintro
    exact ⟨hcfg3, by rw [hrip3, hra1], by rw [h43]; bv_omega,
      fun i hi => (hk3 i hi).trans (g i (by simp [calleeSaved] at hi; omega)
        (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega))⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x406c03`: `fwrite(s->chars, 1, s->len, stdout)` and `rbp++`. -/
theorem pr_fw {E : CoPset} {Φ : Byte → IP} {f : Regs} {nj : Nat} {pm : Perm} {sp p : Addr}
    {cs : List Byte} (hcfg : Cfg f) (hrip : f .RIP = 0x406c03#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h3 : (f .GPR)[3]! = p) (hsl : 8 * natWx nj ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ codeAt 0x406bc0#64 prCode -∗ □ objAt p (.str cs) -∗ prR nj sp -∗ rtWorld -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x406c1f#64 ∧ (f' .GPR)[4]! = sp - 40 ∧
          (f' .GPR)[5]! = (f .GPR)[5]! + 1#64 ∧
          ∀ i ∈ calleeSaved, i ≠ 5 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        prR nj sp -∗ rtWorld -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hc #Ho A HW K
  ihave #Ht := rtCtx_text $$ HC
  ihave %hcs := objAt_str_len $$ Ho
  ihave ⟨R, A, B⟩ := (pr_blk 14 (by unfold natWx; omega) hsl).1 $$ A
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  ihave ⟨%os, %po, %fo, %uo, %ao, %qo, Hos, Hpo, HF, %ho, HH, HWc⟩ := pr_out $$ HW
  ihave ⟨%dq0, H0, H1, H2, Hhc⟩ := heap_str (LS := []) $$ HH Ho
  ihave ⟨Hcs, Hz0⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [ptsN_eq_bytes 8 &stdout#64]
  rw [ptsN_eq_bytes 4 (p + 4#64)]
  generalize hF : f .GPR = F0 at *
  xstep Hc with H1 (v := BitVec.ofNat 32 cs.length)
  all_goals nat_noniris (try (simp (disch := decide) only [h3]))
  all_goals nat_noniris pside
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc with Hpo (v := po)
  all_goals try mside
  have e5 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [e1, e2, e3, e4, vector_set!_getElem!_ne, h4]; bv_omega
  have hs8' : F0[4]! - 8 = sp - 48 := by rw [h4]; bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406c1f#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra1)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (rw [hs8']))
  all_goals nat_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8, hs8']
  have h1c : (f .GPR)[1]! = po := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e5, vector_set!_getElem!_ne]
  have h7c : (f .GPR)[7]! = p + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e1, e2, e3, e4, e5,
      vector_set!_getElem!_ne, h3]
  have h6c : (f .GPR)[6]! = 1#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e1, e2, e3, e4, e5,
      vector_set!_getElem!_ne]
  have h2c : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 32 cs.length) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e1, e2, e3, e4, e5,
      vector_set!_getElem!_ne]
  have h5c : (f .GPR)[5]! = F0[5]! + 1#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e1, e2, e3, e4, e5,
      vector_set!_getElem!_ne]
  have g : ∀ i ∈ calleeSaved, i ≠ 5 → (f .GPR)[i]! = F0[i]! := by
    intro i hi h5; rw [hgpr]
    simp [calleeSaved] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | simp (disch := decide) only [vector_set!_getElem!_ne, e1, e2, e3, e4, e5]
  have hlen : cs.length = (f .GPR)[6]!.toNat * (f .GPR)[2]!.toNat := by
    rw [h6c, h2c]; unfold maxStrLen at hcs; simp; omega
  have M := fwrite_spec (E := E) (Φ := Φ) (os := os) (fd := fo) (u := uo) (af := ao) (pos := qo)
    (dq := dq0) (p := rwPerm) (bs := cs) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl ho hlen rfl
  rw [h4c, h1c, h7c] at M
  ihave A := (show slots (sp - 48 - BitVec.ofNat 64 (8 * 14)) 14 ⊢ slots (sp - 48 - 112) 14
    from .rfl) $$ A
  iapply M $$ Ht A Hos HF Hcs B
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%os', %pos', %hs, A, Hos, HF, Hcs⟩ B
  ihave B := nat_slot $$ B
  ihave HH := Hhc $$ H0 [H1] [Hcs Hz0]
  · rw [← ptsN_eq_bytes]; iexact H1
  · iapply (bytesQ_append _ _ _).2; iframe Hcs; iexact Hz0
  ihave HW := HWc $$ %os' %pos' %hs Hos Hpo HF HH
  ihave R := (pr_blk 14 (by unfold natWx; omega) hsl).2 $$ [R A B]
  · iframe R B; iexact A
  iapply K $$ %f3 [] R HW
  ipureintro
  exact ⟨hcfg3, by rw [hrip3, hra1], by rw [h43]; bv_omega, by rw [hk3 5 (by decide), h5c],
    fun i hi h5 => (hk3 i hi).trans (g i hi h5)⟩

/-- `nat_print`'s saved registers, return address and final continuation. -/
abbrev prT (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (dq' : DFrac)
    (pm' : Perm) (nj : Nat) (dq : DFrac) (ps : Perm) (vs : List (BitVec 64)) : IP :=
  iprop(slots (sp - 40) 1 ∗ bytesQ (sp - 32) (.own 1) rwPerm (qword Gr[3]!) ∗
    bytesQ (sp - 24) (.own 1) rwPerm (qword Gr[5]!) ∗ bytesQ (sp - 16) (.own 1) rwPerm (qword Gr[12]!) ∗
    bytesQ (sp - 8) (.own 1) rwPerm (qword Gr[13]!) ∗ bytesQ sp dq' pm' (qword ra) ∗
    retK E Φ sp ra dq' pm' Gr (fun f' => iprop(□ valOk (f' .GPR)[0]! ∗
      bytesQ Gr[7]! dq ps (wordsBytes vs) ∗
      slots (sp - BitVec.ofNat 64 (8 * natWx nj)) (natWx nj) ∗ rtWorld ∗ joinSt nj)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x406c24`: `fputc('\n', stdout)`, restore the saved registers and return `undefined`. -/
theorem pr_tail {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {dq : DFrac} {ps : Perm} {vs : List (BitVec 64)} {f : Regs}
    (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x406c24#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hsl : 8 * natWx nj ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ bytesQ Gr[7]! dq ps (wordsBytes vs) -∗ prR nj sp -∗ rtWorld -∗ joinSt nj -∗
      prT E Φ Gr sp ra dq' pm' nj dq ps vs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC Ha R HW HJ ⟨S0, S1, S2, S3, S4, Hra, K⟩
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := nat_print_code $$ Ht
  iapply (pr_pc (E := E) (Φ := Φ) (.inr ⟨hrip, rfl⟩) hcfg h4 hsl) $$ HC Hc R HW
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ R HW
  clear hcfg hrip
  have k14 := (hk3 14 (by decide)).trans h14
  have k15 := (hk3 15 (by decide)).trans h15
  clear hk3 h14 h15 h4
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc; xstep Hc
  have e1 := hgpr
  xstep Hc with S1 (v := Gr[3]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h43]))
  all_goals nat_noniris (try (rw [show sp - 40 + 8#64 = sp - 32 by bv_omega]))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e2 := hgpr
  xstep Hc with S2 (v := Gr[5]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h43]))
  all_goals nat_noniris (first | rw [show sp - 40 + 8#64 + 8 + 8 + 8 + 8 = sp by bv_omega] | rw [show sp - 40 + 8#64 + 8 + 8 + 8 = sp - 8 by bv_omega] | rw [show sp - 40 + 8#64 + 8 + 8 = sp - 16 by bv_omega] | rw [show sp - 40 + 8#64 + 8 = sp - 24 by bv_omega] | skip)
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e3 := hgpr
  xstep Hc with S3 (v := Gr[12]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e1, e2, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h43]))
  all_goals nat_noniris (first | rw [show sp - 40 + 8#64 + 8 + 8 + 8 + 8 = sp by bv_omega] | rw [show sp - 40 + 8#64 + 8 + 8 + 8 = sp - 8 by bv_omega] | rw [show sp - 40 + 8#64 + 8 + 8 = sp - 16 by bv_omega] | rw [show sp - 40 + 8#64 + 8 = sp - 24 by bv_omega] | skip)
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e4 := hgpr
  xstep Hc with S4 (v := Gr[13]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e1, e2, e3, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h43]))
  all_goals nat_noniris (first | rw [show sp - 40 + 8#64 + 8 + 8 + 8 + 8 = sp by bv_omega] | rw [show sp - 40 + 8#64 + 8 + 8 + 8 = sp - 8 by bv_omega] | rw [show sp - 40 + 8#64 + 8 + 8 = sp - 16 by bv_omega] | rw [show sp - 40 + 8#64 + 8 = sp - 24 by bv_omega] | skip)
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  have e5 := hgpr
  xstep Hc with Hra (v := ra)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e1, e2, e3, e4, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, h43]))
  all_goals nat_noniris (first | rw [show sp - 40 + 8#64 + 8 + 8 + 8 + 8 = sp by bv_omega] | rw [show sp - 40 + 8#64 + 8 + 8 + 8 = sp - 8 by bv_omega] | rw [show sp - 40 + 8#64 + 8 + 8 = sp - 16 by bv_omega] | rw [show sp - 40 + 8#64 + 8 = sp - 24 by bv_omega] | skip)
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])))
  have hret : XRet Gr sp ra f3 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
        e1, e2, e3, e4, e5, h43]
      bv_omega
    · intro j hj
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj
      rw [hgpr]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
          e1, e2, e3, e4, e5, k14, k15]
  have hr0 : (f3 .GPR)[0]! = 0xfffa000000000003#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
      e1, e2, e3, e4, e5]
  ihave #Hv := (show valOk 0xfffa000000000003#64 ⊢ valOk (f3 .GPR)[0]! by rw [hr0]) $$ [] 
  · iapply nat_undef
  ihave S1 := nat_slot $$ S1
  ihave S2 := nat_slot $$ S2
  ihave S3 := nat_slot $$ S3
  ihave S4 := nat_slot $$ S4
  iapply K $$ %f3 %hret [-Hra] Hra
  isplitr; · iexact Hv
  iframe Ha HW HJ
  ihave S := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).2 $$ [S3 S4]
  · iframe S3; iexact S4
  ihave S := (slots_split (a := sp - 24) (b := sp - 16) 1 2 (by bv_omega)).2 $$ [S2 S]
  · iframe S2; iexact S
  ihave S := (slots_split (a := sp - 32) (b := sp - 24) 1 3 (by bv_omega)).2 $$ [S1 S]
  · iframe S1; iexact S
  ihave S := (slots_split (a := sp - 40) (b := sp - 32) 1 4 (by bv_omega)).2 $$ [S0 S]
  · iframe S0; iexact S
  iapply (nat_top (sp := sp) (b := sp - 40) 5 (by rfl) (by unfold natWx; omega)).2
  iframe R; iexact S

/-- `nat_print`'s loop registers at argument `i` of `n`. -/
def PrRegs (Gr : Vector (BitVec 64) 16) (sp : Addr) (n i : Nat) (F : Vector (BitVec 64) 16) : Prop :=
  F[4]! = sp - 40 ∧ F[13]! = Gr[7]! ∧ F[12]! = BitVec.ofNat 64 n ∧ F[5]! = BitVec.ofNat 64 i ∧
    F[14]! = Gr[14]! ∧ F[15]! = Gr[15]!

theorem PrRegs.keep {Gr F F' : Vector (BitVec 64) 16} {sp : Addr} {n i : Nat} (h : PrRegs Gr sp n i F)
    (h4 : F'[4]! = sp - 40) (hk : ∀ j ∈ calleeSaved, F'[j]! = F[j]!) : PrRegs Gr sp n i F' :=
  ⟨h4, (hk 13 (by decide)).trans h.2.1, (hk 12 (by decide)).trans h.2.2.1,
    (hk 5 (by decide)).trans h.2.2.2.1, (hk 14 (by decide)).trans h.2.2.2.2.1,
    (hk 15 (by decide)).trans h.2.2.2.2.2⟩

/-- What remains to be proved of `nat_print` from state `f`. -/
abbrev prP (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (dq' : DFrac)
    (pm' : Perm) (nj : Nat) (pm : Perm) (dq : DFrac) (ps : Perm) (vs : List (BitVec 64)) (f : Regs) : IP :=
  iprop(□ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗ bytesQ Gr[7]! dq ps (wordsBytes vs) -∗
    prR nj sp -∗ rtWorld -∗ joinSt nj -∗ prT E Φ Gr sp ra dq' pm' nj dq ps vs -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x406be0`, the loop head: `to_string(args[i])`, then (if `i ≠ 0`) `fputc(' ', stdout)`. -/
theorem pr_head {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {dq : DFrac} {ps : Perm} {vs : List (BitVec 64)}
    (hsl : 8 * natWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hps : ps.r = true)
    (i : Nat) (hi : i < vs.length)
    (hmid : ∀ (f : Regs) (p : Addr) (cs : List Byte), Cfg f → f .RIP = 0x406c03#64 →
      PrRegs Gr sp vs.length i (f .GPR) → (f .GPR)[3]! = p →
      ⊢ □ objAt p (.str cs) -∗ prP E Φ Gr sp ra dq' pm' nj pm dq ps vs f)
    (f : Regs) (hcfg : Cfg f) (hrip : f .RIP = 0x406be0#64) (hR : PrRegs Gr sp vs.length i (f .GPR)) :
    ⊢ prP E Φ Gr sp ra dq' pm' nj pm dq ps vs f := by
  iintro #HC #HΦ #Hvs Ha R HW HJ T
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := nat_print_code $$ Ht
  obtain ⟨h4, h13, h12, h5, h14, h15⟩ := hR
  have e := args_elem (dq := dq) (p := ps) vs i Gr[7]! hi
  ihave ⟨Hp, Hcl⟩ := e $$ Ha
  ihave #Hx := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hi)) $$ Hvs
  rw [ptsN_eq_bytes 8 (Gr[7]! + BitVec.ofNat 64 (8 * i)), bytesOf_qword]
  have hadr : Gr[7]! + BitVec.ofNat 64 i <<< 3#2 + 0#64 = Gr[7]! + BitVec.ofNat 64 (8 * i) := by
    rw [BitVec.add_zero]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  generalize hF : f .GPR = F0 at *
  xstep Hc with Hp (v := vs[i])
  all_goals nat_noniris (try (simp (disch := decide) only [h13, h5]))
  all_goals nat_noniris (try (rw [hadr]))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit hps (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  rw [← bytesOf_qword vs[i], ← ptsN_eq_bytes 8 (Gr[7]! + BitVec.ofNat 64 (8 * i))]
  ihave Ha := Hcl $$ Hp
  have g7 : (f .GPR)[7]! = vs[i] := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have g : ∀ j, j ≠ 7 → (f .GPR)[j]! = F0[j]! := by
    intro j h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  ihave #Hx := (show valOk vs[i] ⊢ valOk (f .GPR)[7]! by rw [g7]) $$ Hx
  iapply (pr_ts hcfg hrip ((g 4 (by decide)).trans h4) hal hsl) $$ HC HΦ Hc Hx R HW HJ
  iintro %f3 %cs %⟨hcfg3, hrip3, h43, hk3⟩ #Ho R HW HJ
  clear hcfg hrip
  have hR3 : PrRegs Gr sp vs.length i (f3 .GPR) :=
    PrRegs.keep ⟨h4, h13, h12, h5, h14, h15⟩ h43
      (fun j hj => (hk3 j hj).trans (g j (by simp [calleeSaved] at hj; omega)))
  clear hk3 g g7 hgpr
  generalize hp : (f3 .GPR)[0]! = p at *
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc; xstep Hc; xstep Hc
  have hR4 : PrRegs Gr sp vs.length i (f3 .GPR) := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hR3
    unfold PrRegs; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne]
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  have h3p : (f3 .GPR)[3]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hp]
  clear hgpr
  split at hrip
  · iapply (hmid f3 p cs hcfg hrip hR4 h3p) $$ Ho HC HΦ Hvs Ha R HW HJ T
  · iapply (pr_pc (E := E) (Φ := Φ) (.inl ⟨hrip, rfl⟩) hcfg hR4.1 hsl) $$ HC Hc R HW
    iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ R HW
    iapply (hmid f4 p cs hcfg4 hrip4 (hR4.keep h44 hk4) ((hk4 3 (by decide)).trans h3p)) $$
      Ho HC HΦ Hvs Ha R HW HJ T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- The loop from `0x406c03` (printing argument `i`, string `p`) with `k` more arguments. -/
theorem pr_mid {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm} {nj : Nat}
    {pm : Perm} {Gr : Vector (BitVec 64) 16} {dq : DFrac} {ps : Perm} {vs : List (BitVec 64)}
    (hpr' : pm'.r = true) (hsl : 8 * natWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hps : ps.r = true)
    (hn : vs.length < 2 ^ 31) (k : Nat) :
    ∀ (i : Nat) (f : Regs) (p : Addr) (cs : List Byte), vs.length = i + k + 1 → Cfg f →
      f .RIP = 0x406c03#64 → PrRegs Gr sp vs.length i (f .GPR) → (f .GPR)[3]! = p →
      ⊢ □ objAt p (.str cs) -∗ prP E Φ Gr sp ra dq' pm' nj pm dq ps vs f := by
  induction k with
  | zero =>
    intro i f p cs hik hcfg hrip hR h3
    iintro #Ho #HC #HΦ #Hvs Ha R HW HJ T
    ihave #Ht := rtCtx_text $$ HC
    ihave #Hc := nat_print_code $$ Ht
    iapply (pr_fw hcfg hrip hR.1 h3 hsl) $$ HC Hc Ho R HW
    iintro %f3 %⟨hcfg3, hrip3, h43, h53, hk3⟩ R HW
    obtain ⟨_, h13, h12, h5, h14, h15⟩ := hR
    have k12 : (f3 .GPR)[12]! = BitVec.ofNat 64 vs.length := (hk3 12 (by decide) (by decide)).trans h12
    have k5 : (f3 .GPR)[5]! = BitVec.ofNat 64 (i + 1) := by
      rw [h53, h5]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    have k14 := (hk3 14 (by decide) (by decide)).trans h14
    have k15 := (hk3 15 (by decide) (by decide)).trans h15
    clear hcfg hrip
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc; xstep Hc
    have hz : F3[12]! - F3[5]! = 0#64 := by rw [k12, k5, show vs.length = i + 1 by omega]; simp
    rw [hz] at hrip; simp at hrip
    iapply (pr_tail hpr' hcfg hrip (by rw [hgpr]; exact h43) (by rw [hgpr]; exact k14)
      (by rw [hgpr]; exact k15) hsl) $$ HC Ha R HW HJ T
  | succ k IH =>
    intro i f p cs hik hcfg hrip hR h3
    iintro #Ho #HC #HΦ #Hvs Ha R HW HJ T
    ihave #Ht := rtCtx_text $$ HC
    ihave #Hc := nat_print_code $$ Ht
    iapply (pr_fw hcfg hrip hR.1 h3 hsl) $$ HC Hc Ho R HW
    iintro %f3 %⟨hcfg3, hrip3, h43, h53, hk3⟩ R HW
    obtain ⟨_, h13, h12, h5, h14, h15⟩ := hR
    have k12 : (f3 .GPR)[12]! = BitVec.ofNat 64 vs.length := (hk3 12 (by decide) (by decide)).trans h12
    have k5 : (f3 .GPR)[5]! = BitVec.ofNat 64 (i + 1) := by
      rw [h53, h5]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    have k13 := (hk3 13 (by decide) (by decide)).trans h13
    have k14 := (hk3 14 (by decide) (by decide)).trans h14
    have k15 := (hk3 15 (by decide) (by decide)).trans h15
    clear hcfg hrip
    generalize hF3 : f3 .GPR = F3 at *
    xstep Hc; xstep Hc
    have hz : F3[12]! - F3[5]! ≠ 0 := by
      rw [k12, k5]; intro h
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_pos (by rw [beq_eq_false_iff_ne.mpr hz]; rfl)] at hrip
    have hR' : PrRegs Gr sp vs.length (i + 1) (f3 .GPR) := by
      rw [hgpr]; exact ⟨h43, k13, k12, k5, k14, k15⟩
    iapply (pr_head hsl hal hps (i + 1) (by omega)
      (fun f p cs => IH (i + 1) f p cs (by omega)) f3 hcfg hrip hR') $$ HC HΦ Hvs Ha R HW HJ T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem nat_print_ns : NatSpec Layout.natPrint := by
  intro HG E Φ ra dq' pm' f nj pm ps dq vs hcfg hrip hpr' hal hsl hnj hlen h6 h7 hps
  replace hrip : f .RIP = 0x406bc0#64 := hrip
  iintro #HC #HΦ #Hvs Ha Hs HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := nat_print_code $$ Ht
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  have hal' : sp.toNat % 16 = 8 := hal
  ihave ⟨R, S⟩ := (nat_top (sp := sp) (b := sp - 40) 5 (by rfl) (by unfold natWx; omega)).1 $$ Hs
  ihave ⟨S0, S⟩ := (slots_split (a := sp - 40) (b := sp - 32) 1 4 (by bv_omega)).1 $$ S
  ihave ⟨S1, S⟩ := (slots_split (a := sp - 32) (b := sp - 24) 1 3 (by bv_omega)).1 $$ S
  ihave ⟨S2, S⟩ := (slots_split (a := sp - 24) (b := sp - 16) 1 2 (by bv_omega)).1 $$ S
  ihave ⟨S3, S4⟩ := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).1 $$ S
  ihave ⟨⟨%w1, S1⟩, -⟩ := slots_succ.1 $$ S1
  ihave ⟨⟨%w2, S2⟩, -⟩ := slots_succ.1 $$ S2
  ihave ⟨⟨%w3, S3⟩, -⟩ := slots_succ.1 $$ S3
  ihave ⟨⟨%w4, S4⟩, -⟩ := slots_succ.1 $$ S4
  rw [ptsN_eq_bytes 8 (sp - 8) w4, ptsN_eq_bytes 8 (sp - 16) w3, ptsN_eq_bytes 8 (sp - 24) w2,
    ptsN_eq_bytes 8 (sp - 32) w1]
  xstep Hc with S4 writes (bytesOf 8 Gr[13]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hsp]))
  all_goals nat_noniris pside
  have e1 := hgpr
  xstep Hc with S3 writes (bytesOf 8 Gr[12]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, hsp]))
  all_goals nat_noniris (first | rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega] | rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega] | rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega] | rw [show sp - 8 - 8 = sp - 16 by bv_omega] | skip)
  all_goals nat_noniris pside
  have e2 := hgpr
  xstep Hc with S2 writes (bytesOf 8 Gr[5]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, hsp]))
  all_goals nat_noniris (first | rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega] | rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega] | rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega] | rw [show sp - 8 - 8 = sp - 16 by bv_omega] | skip)
  all_goals nat_noniris pside
  have e3 := hgpr
  xstep Hc with S1 writes (bytesOf 8 Gr[3]!)
  all_goals nat_noniris (try (simp (disch := decide) only [hgpr, e1, e2, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, hsp]))
  all_goals nat_noniris (first | rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega] | rw [show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega] | rw [show sp - 8 - 8 - 8 = sp - 24 by bv_omega] | rw [show sp - 8 - 8 = sp - 16 by bv_omega] | skip)
  all_goals nat_noniris pside
  rw [bytesOf_qword Gr[13]!, bytesOf_qword Gr[12]!, bytesOf_qword Gr[5]!, bytesOf_qword Gr[3]!]
  have e4 := hgpr
  xstep Hc
  have hT : gpr32 f 6 = BitVec.ofNat 32 vs.length := by
    simp (disch := decide) only [gpr32, hgpr, e1, e2, e3, e4, vector_set!_getElem!_ne, h6]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have h4 : (f .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne,
      e1, e2, e3, e4, hsp]; bv_omega
  have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = Gr[i]! := by
    intro i h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne, e1, e2, e3, e4]
  clear hgpr e1 e2 e3 e4
  generalize hF0 : f .GPR = F0 at *
  xstep Hc; xstep Hc
  rw [hT] at hrip
  split at hrip
  · iapply (pr_tail (E := E) (Φ := Φ) (sp := sp) (ra := ra) (dq' := dq') (pm' := pm') (nj := nj)
      (pm := pm) (Gr := Gr) (dq := dq) (ps := ps) (vs := vs) hpr' hcfg hrip (by rw [hgpr]; exact h4) (by rw [hgpr]; exact g 14 (by decide))
      (by rw [hgpr]; exact g 15 (by decide)) hsl) $$ HC Ha R HW HJ
    isplitl [S0]; · iexact S0
    isplitl [S1]; · iexact S1
    isplitl [S2]; · iexact S2
    isplitl [S3]; · iexact S3
    isplitl [S4]; · iexact S4
    isplitl [Hra]; · iexact Hra
    iexact K
  rename_i hne
  have hl : 0 < vs.length := by
    rcases Nat.eq_zero_or_pos vs.length with h | h
    · exfalso; apply hne; left; simp [h]
    · exact h
  xstep Hc
  have hT' : gpr32 f 6 = BitVec.ofNat 32 vs.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    simpa [gpr32, hF0] using hT
  have e1 := hgpr
  xstep Hc; xstep Hc; xstep Hc
  rw [hT'] at hgpr
  have hR : PrRegs Gr sp vs.length 0 (f .GPR) := by
    have hse : BitVec.signExtend 64 (BitVec.ofNat 32 vs.length) = BitVec.ofNat 64 vs.length := by
      rw [BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.2
        (by simp; omega))]
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hgpr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1, hse, h4,
        g 7 (by decide), g 14 (by decide), g 15 (by decide), BitVec.ofNat_eq_ofNat]
  iapply (pr_head hsl hal' hps 0 hl (fun f p cs => pr_mid hpr' hsl hal' hps hlen (vs.length - 1) 0 f p cs
    (by omega)) f hcfg hrip hR) $$ HC HΦ Hvs Ha R HW HJ
  isplitl [S0]; · iexact S0
  isplitl [S1]; · iexact S1
  isplitl [S2]; · iexact S2
  isplitl [S3]; · iexact S3
  isplitl [S4]; · iexact S4
  isplitl [Hra]; · iexact Hra
  iexact K

end heap
end SafeJIT.X86.Sep
