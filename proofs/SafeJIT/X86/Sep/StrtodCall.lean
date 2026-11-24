/-
`strtod`'s calls of the bignum helpers and of `__make_double`.
-/
import SafeJIT.X86.Sep.StrtodCode
import SafeJIT.X86.Sep.Intf.Bignum

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `strtod`'s call sites: the address of the `call` and its target. -/
def sdCalls : List (Addr × Addr) :=
  [(0x40b332#64, 0x408440#64), (0x40b353#64, 0x408460#64), (0x40b367#64, 0x408440#64),
   (0x40b381#64, 0x408530#64), (0x40b38b#64, 0x4088d0#64), (0x40b398#64, 0x4088d0#64),
   (0x40b3bb#64, 0x4085d0#64), (0x40b3cc#64, 0x4085d0#64), (0x40b3f5#64, 0x4087f0#64),
   (0x40b40c#64, 0x408850#64), (0x40b431#64, 0x408910#64), (0x40b4bd#64, 0x408710#64),
   (0x40b4ed#64, 0x4085d0#64), (0x40b505#64, 0x408530#64), (0x40b537#64, 0x408910#64)]

section
variable {E : CoPset} {Φ : Byte → IP} {sp : Addr}

set_option maxHeartbeats 8000000 in
/-- A call from `strtod`'s body (RSP = `sp - 40`): the callee gets the slots below the
return address and the resources `A`, and gives them back. -/
theorem sd_call (A : IP) {f : Regs} (hcfg : Cfg f) (pc tgt : Addr) (hpc : (pc, tgt) ∈ sdCalls)
    (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 40)
    (spec : ∀ f1 : Regs, Cfg f1 → f1 .RIP = tgt → f1 .GPR = (f .GPR).set! 4 (sp - 48) →
      ⊢ textCode -∗ A -∗ slots (sp - 80) 4 -∗ bytesQ (sp - 48) (.own 1) rwPerm (qword (pc + 5)) -∗
        retK E Φ (sp - 48) (pc + 5) (.own 1) rwPerm (f1 .GPR) (fun _ => iprop(A ∗ slots (sp - 80) 4)) -∗
        WP (AExpr.run f1) @ Stuckness.NotStuck; E {{ Φ }}) :
    ⊢ codeAt 0x40b040#64 strtodCode -∗ textCode -∗ slots (sp - 80) 5 -∗ A -∗
      (∀ f2 : Regs, ⌜Cfg f2 ∧ f2 .RIP = pc + 5 ∧ (f2 .GPR)[4]! = sp - 40 ∧
          ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots (sp - 80) 5 -∗ A -∗ WP (AExpr.run f2) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc #Ht Hs HA K
  ihave ⟨Hs, ⟨%w0, H0⟩, -⟩ := slots_pick (b := sp - 48) 4 0 rfl (by bv_omega) rfl $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = pc + 5 := ⟨_, rfl⟩
  have hs48 : G0[4]! - 8 = sp - 48 := by rw [h4]; bv_omega
  simp only [sdCalls, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, _root_.or_false] at hpc
  rcases hpc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · xstep Hc with H0 writes (bytesOf 8 ra1)
    all_goals try (rw [hs48])
    all_goals try (subst hra1; mside)
    rw [bytesOf_qword ra1]
    subst hra1
    rw [hs48] at hgpr
    iapply (spec f hcfg hrip hgpr) $$ Ht HA Hs H0
    iintro %f2 %⟨hc2, hr2, h42, hk2⟩ ⟨HA, Hs⟩ H0
    have hk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi =>
      (hk2 i hi).trans (by
        rw [hgpr]; exact vector_set!_getElem!_ne _ _ _ _ (by simp [calleeSaved] at hi; omega))
    iapply K $$ %f2 %⟨hc2, hr2, by rw [h42]; bv_omega, hk⟩ [Hs H0] HA
    ihave H0 := sd_slot_of_qword $$ H0
    iapply (slots_cat 4 1 (by bv_omega)) $$ Hs H0
/-- The form of a callee taking `A` and giving it back, at a call from `strtod`. -/
abbrev SdCallee (E : CoPset) (Φ : Byte → IP) (sp : Addr) (f : Regs) (A : IP) (pc tgt : Addr) : Prop :=
  ∀ f1 : Regs, Cfg f1 → f1 .RIP = tgt → f1 .GPR = (f .GPR).set! 4 (sp - 48) →
    ⊢ textCode -∗ A -∗ slots (sp - 80) 4 -∗ bytesQ (sp - 48) (.own 1) rwPerm (qword (pc + 5)) -∗
      retK E Φ (sp - 48) (pc + 5) (.own 1) rwPerm (f1 .GPR) (fun _ => iprop(A ∗ slots (sp - 80) 4)) -∗
      WP (AExpr.run f1) @ Stuckness.NotStuck; E {{ Φ }}

omit G in
theorem sd_g4 {f : Regs} {f1 : Regs} (hg : f1 .GPR = (f .GPR).set! 4 (sp - 48)) :
    (f1 .GPR)[4]! = sp - 48 := by
  rw [hg]; exact vector_set!_getElem!_self _ _ _ (by decide)

omit G in
theorem sd_gi {f : Regs} {f1 : Regs} (hg : f1 .GPR = (f .GPR).set! 4 (sp - 48)) (i : Nat)
    (hi : 4 ≠ i := by decide) : (f1 .GPR)[i]! = (f .GPR)[i]! := by
  rw [hg]; exact vector_set!_getElem!_ne _ _ _ _ hi

/-- A callee of one bignum (RDI). -/
theorem sdc_bn1 {tgt a : Addr}
    (S : ∀ {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs},
      Cfg f → f .RIP = tgt → pm'.r = true →
      ⊢ textCode -∗ bnAt (f .GPR)[7]! -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
        retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(bnAt (f .GPR)[7]!)) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})
    {f : Regs} (h7 : (f .GPR)[7]! = a) (pc : Addr) : SdCallee E Φ sp f (bnAt a) pc tgt := by
  intro f1 hc hr hg
  have M := S (E := E) (Φ := Φ) (ra := pc + 5) (dq' := .own 1) (pm' := rwPerm) hc hr rfl
  rw [sd_g4 hg, sd_gi hg 7, h7] at M
  iintro #Ht HA Hs Hr K
  iapply M $$ Ht HA Hr
  iintro %f2 %hx HA Hr
  iapply K $$ %f2 %hx [HA Hs] Hr
  isplitl [HA]
  · iexact HA
  · iexact Hs

/-- A callee of two bignums (RDI, RSI). -/
theorem sdc_bn2 {tgt a b : Addr}
    (S : ∀ {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs},
      Cfg f → f .RIP = tgt → pm'.r = true →
      ⊢ textCode -∗ bnAt (f .GPR)[7]! -∗ bnAt (f .GPR)[6]! -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
        retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(bnAt (f .GPR)[7]! ∗ bnAt (f .GPR)[6]!)) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})
    {f : Regs} (h7 : (f .GPR)[7]! = a) (h6 : (f .GPR)[6]! = b) (pc : Addr) :
    SdCallee E Φ sp f iprop(bnAt a ∗ bnAt b) pc tgt := by
  intro f1 hc hr hg
  have M := S (E := E) (Φ := Φ) (ra := pc + 5) (dq' := .own 1) (pm' := rwPerm) hc hr rfl
  rw [sd_g4 hg, sd_gi hg 7, h7, sd_gi hg 6, h6] at M
  iintro #Ht ⟨HA, HB⟩ Hs Hr K
  iapply M $$ Ht HA HB Hr
  iintro %f2 %hx ⟨HA, HB⟩ Hr
  iapply K $$ %f2 %hx [HA HB Hs] Hr
  isplitl [HA HB]
  · isplitl [HA]
    · iexact HA
    · iexact HB
  · iexact Hs

/-- A callee of one bignum using `k` slots below the return address. -/
theorem sdc_bnk {tgt a : Addr} (k : Nat) (hk : k ≤ 4)
    (S : ∀ {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs},
      Cfg f → f .RIP = tgt → pm'.r = true →
      ⊢ textCode -∗ bnAt (f .GPR)[7]! -∗ slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * k)) k -∗
        bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
        retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR)
          (fun _ => iprop(bnAt (f .GPR)[7]! ∗ slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * k)) k)) -∗
        WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})
    {f : Regs} (h7 : (f .GPR)[7]! = a) (pc : Addr) : SdCallee E Φ sp f (bnAt a) pc tgt := by
  intro f1 hc hr hg
  have M := S (E := E) (Φ := Φ) (ra := pc + 5) (dq' := .own 1) (pm' := rwPerm) hc hr rfl
  rw [sd_g4 hg, sd_gi hg 7, h7] at M
  iintro #Ht HA Hs Hr K
  have e : 4 = (4 - k) + k := by omega
  rw [e]
  ihave ⟨Hl, Hs⟩ := (slots_split (b := sp - 48 - BitVec.ofNat 64 (8 * k)) (4 - k) k
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega)).1 $$ Hs
  iapply M $$ Ht HA Hs Hr
  iintro %f2 %hx ⟨HA, Hs⟩ Hr
  iapply K $$ %f2 %hx [HA Hl Hs] Hr
  isplitl [HA]
  · iexact HA
  · iapply (slots_split (b := sp - 48 - BitVec.ofNat 64 (8 * k)) (4 - k) k
      (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega)).2
    isplitl [Hl]
    · iexact Hl
    · iexact Hs

/-- `__make_double`. -/
theorem sdc_md [SafeJIT.Holds SafeJIT.X86.Sep.make_double_spec.Stmt] {f : Regs} (pc : Addr) :
    SdCallee E Φ sp f iprop(emp) pc 0x408910#64 := by
  intro f1 hc hr hg
  have M := make_double_spec (E := E) (Φ := Φ) (ra := pc + 5) (dq' := .own 1) (pm' := rwPerm) hc hr rfl
  rw [sd_g4 hg] at M
  iintro #Ht HA Hs Hr K
  iapply M $$ Ht Hr
  iintro %f2 %hx - Hr
  iapply K $$ %f2 %hx [Hs] Hr
  isplitl []
  · iempintro
  · iexact Hs
end

/-- What `strtod` gives back besides its stack: the string, `*end`, and `dig`. -/
abbrev sdP (s e : Addr) (dq : DFrac) (ps : Perm) (str : List Byte) : IP :=
  iprop(bytesQ s dq ps (str ++ [0]) ∗ endIn e s str.length ∗
    (∃ ds', ⌜ds'.length = 801⌝ ∗ bytesAt 0x447f60#64 rwPerm ds'))

/-- `strtod`'s return continuation. -/
abbrev sdK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (s e : Addr) (dq : DFrac) (ps : Perm) (str : List Byte) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun _ => iprop(slots (sp - 80) 10 ∗
    (sdP s e dq ps str ∗ errno ∗ bnAt 0x447d40#64 ∗ bnAt 0x447b20#64)))

end SafeJIT.X86.Sep
