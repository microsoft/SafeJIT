import SafeJIT.X86.Sep.Intf.PropGet
import SafeJIT.X86.Sep.PropLemmas

set_option linter.unusedSectionVars false
/-! Pieces of the `rt_get_prop` (`0x4080a0`) proof: its code, `ret`s and shape walk. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def gpCode : List Byte :=
  [0x48, 0x89, 0xf8, 0x48, 0xc1, 0xe8, 0x30, 0x48, 0x3d, 0xfc, 0xff, 0x00, 0x00, 0x74, 0x29, 0x48,
   0xb8, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0x05, 0x00, 0x48, 0x01, 0xf8, 0x48, 0x83, 0xf8, 0x01,
   0x0f, 0x86, 0x8d, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff,
   0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   0x00, 0x00, 0x48, 0x21, 0xc7, 0x48, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0x83,
   0x3f, 0x04, 0x75, 0xdc, 0x4c, 0x8b, 0x47, 0x08, 0x4c, 0x3b, 0x06, 0x74, 0x43, 0x8b, 0x4e, 0x10,
   0x4c, 0x89, 0xc0, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x48, 0x89, 0xc2, 0x48, 0x8b, 0x00, 0x48, 0x85,
   0xc0, 0x74, 0xb3, 0x3b, 0x4a, 0x08, 0x75, 0xf0, 0x8b, 0x42, 0x0c, 0x83, 0xe8, 0x01, 0x78, 0xa6,
   0x48, 0x8b, 0x57, 0x10, 0x89, 0x46, 0x14, 0x48, 0x98, 0x4c, 0x89, 0x06, 0x48, 0xc7, 0x46, 0x08,
   0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0xc2, 0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x83, 0x7e, 0x08, 0x00, 0x75, 0xb6, 0x8b, 0x56, 0x14, 0x48, 0x8b, 0x47, 0x10, 0x48, 0x8b,
   0x04, 0xd0, 0xc3, 0x50, 0x8b, 0x46, 0x10, 0x48, 0x8b, 0x0c, 0xc5, 0x40, 0xd3, 0x43, 0x00, 0xe8,
   0x8c, 0xeb, 0xff, 0xff, 0xbf, 0xa8, 0x8a, 0x41, 0x00, 0x48, 0x89, 0xc6, 0x48, 0x89, 0xca, 0x31,
   0xc0, 0xe8, 0x7a, 0xde, 0xff, 0xff]

variable [G : EngineGS]

theorem gp_code : textCode ⊢ codeAt 0x4080a0#64 gpCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- The `ret`s of `rt_get_prop`. -/
theorem gp_ret {E : CoPset} {Φ : Byte → IP} {f : Regs} {Gr : Vector (BitVec 64) 16} {sp ra : Addr}
    {dq' : DFrac} {pm' : Perm} (hpr' : pm'.r = true) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4080d0#64 ∨ f .RIP = 0x408138#64 ∨ f .RIP = 0x408152#64)
    (h4 : (f .GPR)[4]! = sp) (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x4080a0#64 gpCode -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f' ∧ (f' .GPR)[0]! = (f .GPR)[0]!⌝ -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hra K
  generalize hG : f .GPR = Gr0 at *
  rcases hrip with hrip | hrip | hrip
  all_goals
    xstep Hc with Hra (v := ra)
    · simp (disch := decide) only [h4]; exact hdat.load8 hfit
    · simp (disch := decide) only [h4]
      simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    have hret : XRet Gr sp ra f ∧ (f .GPR)[0]! = Gr0[0]! := by
      refine ⟨⟨hcfg, hrip, ?_, ?_⟩, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
      · intro i hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by simp [calleeSaved] at hi; omega)]
        exact hk i hi
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    iapply K $$ %f %hret Hra

set_option hygiene false in
/-- Resolve the register reads in `xstep`'s side conditions and discharge them. -/
macro "gside" : tactic => `(tactic| (
  all_goals pl_noniris (try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne,
    vector_set!_getElem!_self, *] at *))
  all_goals pl_noniris pside))

set_option maxHeartbeats 8000000 in
/-- The shape walk of `rt_get_prop` (`0x408108`, the shape in RAX): it leaves for `undefined`
(`0x4080c6`) or with a slot of the shape in RAX (`0x408120`). -/
theorem gp_loop {E : CoPset} {Φ : Byte → IP} : ∀ (ms : List Nat) (f : Regs) (s : Addr),
    ms.length < 2 ^ 31 → Cfg f → f .RIP = 0x408108#64 → (f .GPR)[0]! = s →
    ⊢ codeAt 0x4080a0#64 gpCode -∗ shapeAt s ms -∗
      (∀ f', ⌜Cfg f' ∧ (∀ i, i ≠ 0 → i ≠ 2 → (f' .GPR)[i]! = (f .GPR)[i]!) ∧
          (f' .RIP = 0x4080c6#64 ∨ f' .RIP = 0x408120#64 ∧
            ∃ m, m < ms.length ∧ (f' .GPR)[0]! = BitVec.ofNat 64 m)⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro ms
  induction ms with
  | nil =>
    intro f s hl hcfg hrip h0
    iintro #Hc #Hs K
    simp only [shapeAt]
    icases Hs with ⟨%hs, -, H0, -⟩
    generalize hG : f .GPR = Gr at *
    rw [ptsN_eq_bytes]
    xstep Hc
    xstep Hc with H0 (v := 0#64)
    gside
    xstep Hc; xstep Hc
    split at hrip
    · have hk : Cfg f ∧ (∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]!) ∧ (f .RIP = 0x4080c6#64 ∨
          f .RIP = 0x408120#64 ∧ ∃ m', m' < ([] : List Nat).length ∧ (f .GPR)[0]! = BitVec.ofNat 64 m') := by
        refine ⟨hcfg, fun i h0 h2 => ?_, Or.inl hrip⟩
        rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
      iapply K $$ %f %hk
    · exfalso; simp_all
  | cons m ms ih =>
    intro f s hl hcfg hrip h0
    iintro #Hc #Hs K
    simp only [shapeAt]
    icases Hs with ⟨%par, %⟨hs0, hsa, -⟩, -, -, H0, H1, H2, #Hp⟩
    generalize hG : f .GPR = Gr at *
    rw [ptsN_eq_bytes 8 s, ptsN_eq_bytes 4 (s + 8#64), ptsN_eq_bytes 4 (s + 12#64)]
    xstep Hc
    xstep Hc with H0 (v := par)
    gside
    xstep Hc; xstep Hc
    split at hrip
    · have hk : Cfg f ∧ (∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]!) ∧ (f .RIP = 0x4080c6#64 ∨
          f .RIP = 0x408120#64 ∧ ∃ m', m' < (m :: ms).length ∧ (f .GPR)[0]! = BitVec.ofNat 64 m') := by
        refine ⟨hcfg, fun i h0 h2 => ?_, Or.inl hrip⟩
        rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
      iapply K $$ %f %hk
    rename_i hnz
    have g1 : ∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
      intro i h0 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h2s : (f .GPR)[2]! = s := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h0]
    have h0p : (f .GPR)[0]! = par := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    clear hgpr hzf hsf hpf hcf hof hnz
    generalize hG1 : f .GPR = G1 at *
    xstep Hc with H1 (v := BitVec.ofNat 32 m)
    gside
    xstep Hc
    split at hrip
    · iapply (ih f par (by simp at hl; omega) hcfg hrip (by rw [hgpr]; exact h0p)) $$ Hc Hp
      iintro %f' %⟨hc', hk', hr'⟩
      have hk : Cfg f' ∧ (∀ i, i ≠ 0 → i ≠ 2 → (f' .GPR)[i]! = Gr[i]!) ∧ (f' .RIP = 0x4080c6#64 ∨
          f' .RIP = 0x408120#64 ∧ ∃ m', m' < (m :: ms).length ∧ (f' .GPR)[0]! = BitVec.ofNat 64 m') := by
        refine ⟨hc', fun i h0 h2 => ?_, ?_⟩
        · rw [hk' i h0 h2, hgpr, g1 i h0 h2]
        · rcases hr' with h | ⟨h, m', hm', h'⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, m', by simp; omega, h'⟩
      iapply K $$ %f' %hk
    rename_i hne
    clear hzf hsf hpf hcf hof hne
    xstep Hc with H2 (v := BitVec.ofNat 32 (ms.length + 1))
    gside
    xstep Hc
    gfix
    have hax : (f .GPR)[0]! = BitVec.ofNat 64 ms.length := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      simp at hl
      generalize ms.length = L at *
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub]
      omega
    have g2 : ∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
      intro i h0 h2; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
      exact g1 i h0 h2
    clear hgpr
    generalize hG2 : f .GPR = G2 at *
    xstep Hc
    split at hrip
    · have hk : Cfg f ∧ (∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]!) ∧ (f .RIP = 0x4080c6#64 ∨
          f .RIP = 0x408120#64 ∧ ∃ m', m' < (m :: ms).length ∧ (f .GPR)[0]! = BitVec.ofNat 64 m') := by
        refine ⟨hcfg, fun i h0 h2 => ?_, Or.inl hrip⟩
        rw [hgpr]; exact g2 i h0 h2
      iapply K $$ %f %hk
    · have hk : Cfg f ∧ (∀ i, i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = Gr[i]!) ∧ (f .RIP = 0x4080c6#64 ∨
          f .RIP = 0x408120#64 ∧ ∃ m', m' < (m :: ms).length ∧ (f .GPR)[0]! = BitVec.ofNat 64 m') := by
        refine ⟨hcfg, fun i h0 h2 => ?_, Or.inr ⟨hrip, ms.length, by simp, ?_⟩⟩
        · rw [hgpr]; exact g2 i h0 h2
        · rw [hgpr]; exact hax
      iapply K $$ %f %hk

/-- A shape is not null. -/
theorem gp_shapeAt_ne0 {s : Addr} {ns : List Nat} : shapeAt s ns ⊢ ⌜s ≠ 0⌝ := by
  cases ns with
  | nil => simp only [shapeAt]; iintro ⟨%h, -⟩; ipureintro; subst h; decide
  | cons m ns => simp only [shapeAt]; iintro ⟨%par, %h, -⟩; ipureintro; exact h.1

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem gp_valOk_undef : ⊢ valOk 0xfffa000000000003#64 := by
  unfold valOk
  iright; ileft; ipureintro; unfold IsSpecial ptrMask; constructor <;> decide

set_option maxHeartbeats 4000000 in
/-- `0x4080c6`: return `undefined`. -/
theorem gp_undef {E : CoPset} {Φ : Byte → IP} {f : Regs} {Gr : Vector (BitVec 64) 16} {sp ra : Addr}
    {dq' : DFrac} {pm' : Perm} (hpr' : pm'.r = true) (hcfg : Cfg f) (hrip : f .RIP = 0x4080c6#64)
    (h4 : (f .GPR)[4]! = sp) (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) :
    ⊢ codeAt 0x4080a0#64 gpCode -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ valOk (f' .GPR)[0]! -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hra K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have h4' : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hk' : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by simp [calleeSaved] at hi; omega)]
    exact hk i hi
  have h0 : (f .GPR)[0]! = 0xfffa000000000003#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  iapply (gp_ret hpr' hcfg (Or.inl hrip) h4' hk') $$ Hc Hra
  iintro %f' %⟨hr, h0'⟩ Hra
  iapply K $$ %f' %hr [] Hra
  rw [h0', h0]
  iapply gp_valOk_undef


end heap

end SafeJIT.X86.Sep
