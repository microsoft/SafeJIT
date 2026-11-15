import SafeJITX86.Sep.Malloc
import SafeJITX86.Sep.LibcSys
import SafeJIT.Sep.Slots
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem bytesOf_qword (w : BitVec 64) : bytesOf 8 w = qword w := by
  simp only [bytesOf, qword, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

def mallocCode : List Byte :=
  [0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x48, 0x39, 0xf8, 0x0f, 0x82, 0x9d,
   0x01, 0x00, 0x00, 0x55, 0x53, 0x48, 0x89, 0xfb, 0x48, 0x83, 0xec, 0x08, 0xe8, 0x8f, 0xff, 0xff,
   0xff, 0x48, 0x83, 0xf8, 0x40, 0x0f, 0x87, 0x95, 0x00, 0x00, 0x00, 0x48, 0x89, 0xc6, 0x48, 0x8b,
   0x14, 0xc5, 0x00, 0xc8, 0x43, 0x00, 0x48, 0xc1, 0xe6, 0x04, 0x48, 0x8d, 0x6e, 0x10, 0x48, 0x85,
   0xd2, 0x0f, 0x84, 0xe9, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x4a, 0xf0, 0x48, 0x8d, 0x7a, 0xf0, 0x48,
   0x89, 0x0c, 0xc5, 0x00, 0xc8, 0x43, 0x00, 0x48, 0x85, 0xf6, 0x0f, 0x84, 0xf7, 0x00, 0x00, 0x00,
   0x48, 0x8d, 0x46, 0xff, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x02, 0x00, 0x00, 0x00, 0x00,
   0x48, 0xc1, 0xe8, 0x03, 0x83, 0xe0, 0x01, 0x48, 0x39, 0xf1, 0x0f, 0x83, 0xd7, 0x00, 0x00, 0x00,
   0x48, 0x85, 0xc0, 0x74, 0x1b, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x42, 0x08, 0x00, 0x00,
   0x00, 0x00, 0x48, 0x39, 0xf1, 0x0f, 0x83, 0xbc, 0x00, 0x00, 0x00, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0xc7, 0x04, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x44, 0x0a, 0x08, 0x00, 0x00, 0x00,
   0x00, 0x48, 0x83, 0xc1, 0x10, 0x48, 0x39, 0xf1, 0x72, 0xe6, 0xe9, 0x98, 0x00, 0x00, 0x00, 0x90,
   0x48, 0x8b, 0x14, 0xc5, 0x00, 0xc8, 0x43, 0x00, 0x8d, 0x48, 0xbf, 0xbe, 0x00, 0x08, 0x00, 0x00,
   0x48, 0xd3, 0xe6, 0x48, 0x85, 0xd2, 0x0f, 0x85, 0x6b, 0xff, 0xff, 0xff, 0x48, 0x8d, 0x6e, 0x10,
   0x48, 0x81, 0xfd, 0x00, 0x00, 0x00, 0x04, 0x76, 0x47, 0x31, 0xff, 0x45, 0x31, 0xc9, 0x41, 0xb8,
   0xff, 0xff, 0xff, 0xff, 0xb9, 0x22, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc6, 0x0f, 0x10, 0x00, 0x00,
   0xba, 0x03, 0x00, 0x00, 0x00, 0x48, 0x81, 0xe6, 0x00, 0xf0, 0xff, 0xff, 0xe8, 0x7f, 0x17, 0x00,
   0x00, 0x48, 0x89, 0xc7, 0x48, 0x83, 0xf8, 0xff, 0x74, 0x08, 0x48, 0x89, 0xc2, 0x48, 0x85, 0xc0,
   0x75, 0x31, 0x48, 0x83, 0xc4, 0x08, 0x31, 0xc0, 0x5b, 0x5d, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0x8b, 0x15, 0xd9, 0xd1, 0x02, 0x00, 0x48, 0x8b, 0x05, 0xca, 0xd1, 0x02, 0x00, 0x48, 0x29,
   0xd0, 0x48, 0x89, 0xd7, 0x48, 0x39, 0xe8, 0x72, 0x1f, 0x48, 0x01, 0xd5, 0x48, 0x89, 0x2d, 0xbd,
   0xd1, 0x02, 0x00, 0x48, 0x83, 0xc2, 0x10, 0x48, 0x89, 0x1f, 0x48, 0x83, 0xc4, 0x08, 0x48, 0x89,
   0xd0, 0x5b, 0x5d, 0xc3, 0x0f, 0x1f, 0x40, 0x00, 0x31, 0xff, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0xff,
   0xff, 0xff, 0xff, 0xb9, 0x22, 0x00, 0x00, 0x00, 0xba, 0x03, 0x00, 0x00, 0x00, 0xbe, 0x00, 0x00,
   0x00, 0x04, 0xe8, 0x09, 0x17, 0x00, 0x00, 0x48, 0x89, 0xc7, 0x48, 0x83, 0xf8, 0xff, 0x74, 0x92,
   0x48, 0x89, 0xc2, 0x48, 0x85, 0xc0, 0x74, 0x8a, 0x48, 0x8d, 0x80, 0x00, 0x00, 0x00, 0x04, 0x48,
   0x89, 0x05, 0x62, 0xd1, 0x02, 0x00, 0xeb, 0xa1, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x31, 0xc0, 0xc3]

/-- `malloc`'s registers on return to `ra` with RAX = `v`: RSP popped and the
callee-saved registers restored. -/
def MRet (Gr : Vector (BitVec 64) 16) (sp ra : Addr) (f' : Regs) (v : Addr) : Prop :=
  Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[0]! = v ∧ (f' .GPR)[4]! = sp + 8 ∧
    ∀ i ∈ [3, 5, 12, 13, 14, 15], (f' .GPR)[i]! = Gr[i]!

variable [G : EngineGS]

/-- `malloc(n)`'s continuation: `0`, or a fresh zero-filled block of `n` bytes. -/
abbrev mallocK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (n : Nat) (os : OS) (dq' : DFrac)
    (pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f' v, ⌜MRet Gr sp ra f' v⌝ -∗ (⌜v = 0⌝ ∨ mblock v n (List.replicate n 0)) -∗
    allocInv -∗ slots (sp - 32) 4 -∗ osIs os -∗ errno -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

theorem slots4_mk {a x y : Addr} {b c : BitVec (8 * 8)} (hx : x = a + 16) (hy : y = a + 24) :
    ⊢ slots a 2 -∗ ptsN x (.own 1) rwPerm 8 b -∗ ptsN y (.own 1) rwPerm 8 c -∗
      slots a 4 := by
  subst hx hy
  iintro Hs Hb Hc
  ihave Hb := slots_of_ptsN $$ Hb
  ihave Hc := slots_of_ptsN $$ Hc
  ihave Hbc := slots_cat 1 1 (by bv_omega) $$ Hb Hc
  iapply (slots_cat 2 2 (by bv_omega)) $$ Hs Hbc

section
variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 2000000 in
theorem m_pop (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (pc : Addr)
    (hpc : pc = 0x40f918#64 ∨ pc = 0x40f951#64) (hrip : f .RIP = pc)
    (h4 : (f .GPR)[4]! = sp - 16) (b c : BitVec 64) :
    ⊢ codeAt 0x40f7f0#64 mallocCode -∗ ptsN (sp - 16) (.own 1) rwPerm 8 b -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 c -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[3]! = b ∧ (f' .GPR)[5]! = c ∧
          (f' .GPR)[4]! = sp + 8 ∧ ∀ i, i ≠ 3 → i ≠ 4 → i ≠ 5 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        ptsN (sp - 16) (.own 1) rwPerm 8 b -∗ ptsN (sp - 8) (.own 1) rwPerm 8 c -∗
        bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  simp only [ptsN_eq_bytes, bytesOf_qword]
  iintro #Hc Hb Hc' Hr K
  rcases hpc with rfl | rfl <;>
  · xstep Hc with Hb (v := b)
    · rw [h4]; exact hdat.load8 hfit
    · rw [h4]; simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
    xstep Hc with Hc' (v := c)
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
      rw [show sp - 16 + 8 = sp - 8 by bv_omega]; exact hdat.load8 hfit
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
      rw [show sp - 16 + 8 = sp - 8 by bv_omega]
      simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])
    xstep Hc with Hr (v := ra)
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
      rw [show sp - 16 + 8 + 8 = sp by bv_omega]; exact hdat.load8 hfit
    · simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
      rw [show sp - 16 + 8 + 8 = sp by bv_omega]
      simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_, ?_, ?_⟩ Hb Hc' Hr
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self]; done)
    · rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), h4]; bv_omega
    · intro i h3 h4 h5
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]

theorem ptsN_of_bytes {a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * n)} :
    bytesAt a p (bytesOf n w) ⊢ ptsN a (.own 1) p n w := by rw [ptsN_eq_bytes]

set_option hygiene false in
/-- The side conditions of an 8-byte access to owned bytes. -/
macro "mside" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf_qword, qword])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf_qword, qword]))
  | (simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp [bytesOf_qword, qword]))
  | exact writes_store _
  | (simp only [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit)
  | exact hdat.store (n := 8) (by simp) (by decide) _)

/-- The frame's registers: RSP below the saved RBP, RBX and the call slot, RBX = `n`,
and R12–R15 untouched. -/
def MFr (Gr : Vector (BitVec 64) 16) (sp : Addr) (G : Vector (BitVec 64) 16) : Prop :=
  G[4]! = sp - 24 ∧ ∀ i ∈ [12, 13, 14, 15], G[i]! = Gr[i]!

/-- `malloc`'s failure exit (`0x40f912`): return `0`. -/
theorem m_fail (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {n : Nat} {os : OS} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40f912#64) (hfr : MFr Gr sp (f .GPR)) :
    ⊢ codeAt 0x40f7f0#64 mallocCode -∗ slots (sp - 32) 2 -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗
      bytesQ sp dq' pm' (qword ra) -∗ allocInv -∗ osIs os -∗ errno -∗
      mallocK E Φ sp ra n os dq' pm' Gr -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h4, hk⟩ := hfr
  generalize hG : f .GPR = G at *
  iintro #Hc Hs Hb Hp Hr HA Hos He K
  xstep Hc; xstep Hc
  iapply (m_pop hpr' hcfg _ (.inl rfl) hrip (by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    bv_omega)) $$ Hc Hb Hp Hr
  iintro %f' %⟨hcfg', hrip', h3, h5, h4', hr⟩ Hb Hp Hr
  iapply K $$ %f' %0 %⟨hcfg', hrip', ?_, h4', ?_⟩ [] HA [Hs Hb Hp] Hos He Hr
  · rw [hr 0 (by decide) (by decide) (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  · simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h3
    · exact h5
    all_goals
      rw [hr _ (by decide) (by decide) (by decide), hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne]
      exact hk _ (by simp)
  · ileft; ipureintro; rfl
  · iapply (slots4_mk (a := sp - 32) (by bv_omega) (by bv_omega)) $$ Hs Hb Hp

/-- `malloc`'s exit (`0x40f947`): store the size RBX in the header RDI and return RDX. -/
theorem m_exit (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40f947#64) (hfr : MFr Gr sp (f .GPR)) (w : BitVec (8 * 8)) :
    ⊢ codeAt 0x40f7f0#64 mallocCode -∗ ptsN (f .GPR)[7]! (.own 1) rwPerm 8 w -∗ slots (sp - 32) 2 -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜MRet Gr sp ra f' (f .GPR)[2]!⌝ -∗ ptsN (f .GPR)[7]! (.own 1) rwPerm 8 (f .GPR)[3]! -∗
        slots (sp - 32) 4 -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨h4, hk⟩ := hfr
  generalize hG : f .GPR = G at *
  rw [ptsN_eq_bytes]
  iintro #Hc Hh Hs Hb Hp Hr K
  xstep Hc with Hh writes (bytesOf 8 G[3]!)
  all_goals try (simpa using (huser 0 (by simp)).canonical)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  all_goals try (simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp))
  all_goals try exact writes_store _
  all_goals try exact hdat.store (n := 8) (by simp) (by decide) _
  xstep Hc; xstep Hc
  iapply (m_pop hpr' hcfg _ (.inr rfl) hrip (by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    bv_omega)) $$ Hc Hb Hp Hr
  iintro %f' %⟨hcfg', hrip', h3, h5, h4', hr⟩ Hb Hp Hr
  ihave Hh := ptsN_of_bytes $$ Hh
  iapply K $$ %f' %⟨hcfg', hrip', ?_, h4', ?_⟩ Hh [Hs Hb Hp] Hr
  · rw [hr 0 (by decide) (by decide) (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  · simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h3
    · exact h5
    all_goals
      rw [hr _ (by decide) (by decide) (by decide), hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne]
      exact hk _ (by simp)
  · iapply (slots4_mk (a := sp - 32) (by bv_omega) (by bv_omega)) $$ Hs Hb Hp

/-- The zeroing loop of a reused block (`0x40f890`): RDX = `p` the block, RCX = `i` the
offset, RSI = `cap` its capacity, `16 * (j + 1)` bytes to go. -/
def MZ (E : CoPset) (Φ : Byte → IP) (G : Vector (BitVec 64) 16) (p : Addr) (cap j i : Nat) : Prop :=
  ∀ f : Regs, cap = i + 16 * (j + 1) → Cfg f → f .RIP = 0x40f890#64 →
      f .GPR = G.set! 1 (BitVec.ofNat 64 i) →
    ⊢ codeAt 0x40f7f0#64 mallocCode -∗ anyBytes (p + BitVec.ofNat 64 i) (16 * (j + 1)) -∗
      (bytesAt (p + BitVec.ofNat 64 i) rwPerm (List.replicate (16 * (j + 1)) 0) -∗
        ∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40f8aa#64 ∧ f' .GPR = G.set! 1 (BitVec.ofNat 64 cap)⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 4000000 in
theorem mz_iter {G : Vector (BitVec 64) 16} {p : Addr} {cap : Nat} (hp : G[2]! = p)
    (hs : G[6]! = BitVec.ofNat 64 cap) (hcap : p.toNat + cap < 2 ^ 64) (j i : Nat)
    (hnext : ∀ j', j = j' + 1 → MZ E Φ G p cap j' (i + 16)) : MZ E Φ G p cap j i := by
    intro f hc hcfg hrip hgpr
    iintro #Hc Hb K
    rw [show 16 * (j + 1) = 8 + (8 + 16 * j) by omega]
    ihave ⟨⟨%w0, H0⟩, Hb⟩ := anyB_word _ (8 + 16 * j) $$ Hb
    ihave ⟨⟨%w1, H1⟩, Hb⟩ := anyB_word _ (16 * j) $$ Hb
    subst hp
    rw [ptsN_eq_bytes, ptsN_eq_bytes]
    xstep Hc with H0 writes (bytesOf 8 0#64)
    all_goals try mside
    xstep Hc with H1 writes (bytesOf 8 0#64)
    all_goals try mside
    xstep Hc
    xstep Hc
    xstep Hc
    have hcl : cap < 2 ^ 64 := by omega
    have e16 : BitVec.ofNat 64 i + 16#64 = BitVec.ofNat 64 (i + 16) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hlt_iff : (BitVec.ofNat 64 (i + 16)).usubOverflow (BitVec.ofNat 64 cap) = decide (i + 16 < cap) := by
      simp only [BitVec.usubOverflow, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e16] at hgpr
    rw [e16, hs, hlt_iff] at hrip
    have hz : bytesOf 8 (0#64) = List.replicate 8 (0 : Byte) := by decide
    rw [hz]
    cases j with
    | zero =>
      rw [if_neg (by simp [show ¬ (i + 16 < cap) by omega])] at hrip
      iapply K $$ [H0 H1 Hb] %f []
      · iapply (bytesAt_replicate_add _ 8 (8 + 16 * 0)).2
        isplitl [H0]; iexact H0
        iapply (bytesAt_replicate_add _ 8 (16 * 0)).2
        isplitl [H1]; iexact H1
        simp only [Nat.mul_zero, List.replicate, bytesQ_nil]; iempintro
      · ipureintro; exact ⟨hcfg, hrip, by rw [hgpr]; congr 2; omega⟩
    | succ j =>
      rw [if_pos (by simp [show i + 16 < cap by omega])] at hrip
      have ea : G[2]! + BitVec.ofNat 64 i + 8#64 + 8#64 = G[2]! + BitVec.ofNat 64 (i + 16) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [ea]
      iapply (hnext j rfl f (by omega) hcfg hrip hgpr) $$ Hc Hb
      iintro R %f' %hf'
      iapply K $$ [H0 H1 R] %f' []
      · iapply (bytesAt_replicate_add _ 8 (8 + 16 * (j + 1))).2
        isplitl [H0]; iexact H0
        iapply (bytesAt_replicate_add _ 8 (16 * (j + 1))).2
        isplitl [H1]; iexact H1
        rw [ea]; iexact R
      · ipureintro; exact hf'

theorem mz_loop {G : Vector (BitVec 64) 16} {p : Addr} {cap : Nat} (hp : G[2]! = p)
    (hs : G[6]! = BitVec.ofNat 64 cap) (hcap : p.toNat + cap < 2 ^ 64) :
    ∀ j i, MZ E Φ G p cap j i := by
  intro j
  induction j with
  | zero => intro i; exact mz_iter hp hs hcap 0 i fun _ h => absurd h (by omega)
  | succ j ih =>
    intro i
    exact mz_iter hp hs hcap _ i fun j' h => by
      obtain rfl : j = j' := by omega
      exact ih _

omit G in
theorem MFr_set {Gr G : Vector (BitVec 64) 16} {i : Nat} (v : BitVec 64) (h : MFr Gr sp G)
    (hi : i ∉ [4, 12, 13, 14, 15]) (hi' : i < 16 := by decide) : MFr Gr sp (G.set! i v) := by
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false, not_or] at hi
  refine ⟨?_, fun j hj => ?_⟩
  · rw [vector_set!_getElem!_ne _ _ _ _ (by omega)]; exact h.1
  · have : j ≠ i := by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hj; omega
    rw [vector_set!_getElem!_ne _ _ _ _ (Ne.symm this)]; exact h.2 j hj

set_option maxHeartbeats 2000000 in
/-- `malloc`'s exit for a recycled block `p` whose capacity has been zeroed. -/
theorem m_fin (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} {n : Nat}
    {p nx : Addr} (hn : n ≤ 2 ^ 40) (hcfg : Cfg f) (hrip : f .RIP = 0x40f947#64)
    (hfr : MFr Gr sp (f .GPR)) (h2 : (f .GPR)[2]! = p) (h7 : (f .GPR)[7]! = p - 16)
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 n)
    (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + mcap n < 2 ^ 64) (bk : Addr) :
    ⊢ codeAt 0x40f7f0#64 mallocCode -∗ ptsN bk (.own 1) rwPerm 8 nx -∗
      ptsN (p - 16) (.own 1) rwPerm 8 nx -∗ anyBytes (p - 8) 8 -∗
      bytesAt p rwPerm (List.replicate (mcap n) 0) -∗
      slots (sp - 32) 2 -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜MRet Gr sp ra f' p⌝ -∗ mblock p n (List.replicate n 0) -∗
        ptsN bk (.own 1) rwPerm 8 nx -∗
        slots (sp - 32) 4 -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hbk Hh H8 Hz Hs Hb3 Hb5 Hr K
  rw [← h7]
  iapply (m_exit hpr' hcfg hrip hfr nx) $$ Hc Hh Hs Hb3 Hb5 Hr
  iintro %f' %hret Hh Hs Hr
  rw [h2] at hret
  iapply K $$ %f' %hret [Hh H8 Hz] Hbk Hs Hr
  rw [h7, h3]
  iapply (mblock_mk p n _ rfl ⟨hp.1, hp.2.1, hn, hp.2.2⟩)
  iframe Hh H8
  iapply zeros_mblock p n hn $$ Hz

omit G in
/-- The parity of the capacity's words (`((cap - 1) >> 3) & 1`): a multiple of 16 has an
even number of words. -/
theorem rax_one {c : Nat} (h16 : c % 16 = 0) (hc : 16 ≤ c) (hcl : c < 2 ^ 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      ((BitVec.ofNat 64 c + 18446744073709551615#64) >>> (3#8 &&& 63#8)) &&& 1#32) = 1#64 := by
  have e : BitVec.ofNat 64 c + 18446744073709551615#64 = BitVec.ofNat 64 (c - 1) := by bv_omega
  rw [e, show ∀ x : BitVec 64, x >>> (3#8 &&& 63#8) = x >>> (3 : Nat) from fun _ => rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, show 1 % 2 ^ 32 = 1 from rfl, Nat.and_one_is_mod]
  omega

omit G in
theorem binsAddr_x86 : (binsAddr : Addr) = 4442112#64 := rfl

omit G in
theorem bins_slot {k : Nat} (hk : k ≤ 94) :
    BitVec.ofNat 64 k <<< 3#2 + 4442112#64 = binsAddr + BitVec.ofNat 64 (8 * k) := by
  rw [binsAddr_x86, show ∀ x : BitVec 64, x <<< 3#2 = x <<< (3 : Nat) from fun _ => rfl,
    BitVec.shiftLeft_eq_mul_twoPow]
  have : k < 2 ^ 64 := by omega
  change BitVec.ofNat 64 k * 8#64 + _ = _
  bv_omega

set_option maxHeartbeats 4000000 in
/-- Reusing the head `p` of the free list of class `mclass n` (`0x40f837`): unlink it,
zero its capacity, store the size in its header and return it. -/
theorem m_reuse (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} {n : Nat}
    {p nx : Addr} (hn : n ≤ 2 ^ 40) (hcfg : Cfg f) (hrip : f .RIP = 0x40f837#64)
    (hfr : MFr Gr sp (f .GPR)) (h2 : (f .GPR)[2]! = p)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 (mclass n)) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 (mcap n))
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 n)
    (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + mcap n < 2 ^ 64) :
    ⊢ codeAt 0x40f7f0#64 mallocCode -∗
      ptsN (binsAddr + BitVec.ofNat 64 (8 * mclass n)) (.own 1) rwPerm 8 p -∗
      ptsN (p - 16) (.own 1) rwPerm 8 nx -∗ anyBytes (p - 8) 8 -∗ anyBytes p (mcap n) -∗
      slots (sp - 32) 2 -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜MRet Gr sp ra f' p⌝ -∗ mblock p n (List.replicate n 0) -∗
        ptsN (binsAddr + BitVec.ofNat 64 (8 * mclass n)) (.own 1) rwPerm 8 nx -∗
        slots (sp - 32) 4 -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hk, hle, hcap, hc16⟩ := mclass_spec hn
  have hfr' := hfr
  obtain ⟨h4, hcs⟩ := hfr
  generalize hG : f .GPR = G at *
  subst h2
  iintro #Hc Hbk Hh H8 Hb Hs Hb3 Hb5 Hr K
  rw [ptsN_eq_bytes, ptsN_eq_bytes]
  xstep Hc with Hh (v := nx)
  all_goals try (rw [show G[2]! + 18446744073709551600#64 = G[2]! - 16 by bv_omega])
  all_goals try mside
  xstep Hc
  have hba : G[0]! <<< 3#2 + 4442112#64 = binsAddr + BitVec.ofNat 64 (8 * mclass n) := by
    rw [h0]; exact bins_slot hk
  xstep Hc with Hbk writes (bytesOf 8 nx)
  all_goals try rw [hba]
  all_goals try mside
  xstep Hc; xstep Hc
  have hp16 : G[2]! + 18446744073709551600#64 = G[2]! - 16 := by bv_omega
  ihave Hh := ptsN_of_bytes $$ Hh
  ihave Hbk := ptsN_of_bytes $$ Hbk
  by_cases hz : mcap n = 0
  · rw [if_pos (by rw [h6, hz]; rfl)] at hrip
    iapply (m_fin hpr' hn hcfg hrip (by rw [hgpr]; exact MFr_set _ (MFr_set _ hfr' (by decide)) (by decide))
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hp16])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]) hp)
      $$ Hc Hbk Hh H8 [] Hs Hb3 Hb5 Hr K
    rw [hz]; simp only [List.replicate, bytesQ_nil]; iempintro
  have hne : (BitVec.ofNat 64 (mcap n) == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro h; apply hz
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simpa using this
  rw [if_neg (by rw [h6, hne]; decide)] at hrip
  rw [show mcap n = 8 + (mcap n - 8) by omega]
  ihave ⟨⟨%w0, H0⟩, Hb⟩ := anyB_word _ (mcap n - 8) $$ Hb
  rw [ptsN_eq_bytes 8 G[2]! w0]
  xstep Hc; xstep Hc
  xstep Hc with H0 writes (bytesOf 8 0#64)
  all_goals try mside
  xstep Hc; xstep Hc
  have hcl : mcap n < 2 ^ 64 := by omega
  simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hgpr
  rw [rax_one hc16 (by omega) hcl] at hgpr
  xstep Hc; xstep Hc
  have h8lt : (8#64).usubOverflow (BitVec.ofNat 64 (mcap n)) = true := by
    simp only [BitVec.usubOverflow, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  rw [h6, h8lt] at hrip
  rw [if_neg (by decide)] at hrip
  xstep Hc; xstep Hc
  rw [if_neg (by decide)] at hrip
  have hz : bytesOf 8 (0#64) = List.replicate 8 (0 : Byte) := by decide
  rw [show mcap n - 8 = 8 + (mcap n - 16) by omega]
  ihave ⟨⟨%w1, H1⟩, Hb⟩ := anyB_word _ (mcap n - 16) $$ Hb
  rw [ptsN_eq_bytes 8 (G[2]! + 8#64) w1]
  xstep Hc
  xstep Hc with H1 writes (bytesOf 8 0#64)
  all_goals try mside
  xstep Hc; xstep Hc
  have h16 : (16#64).usubOverflow (BitVec.ofNat 64 (mcap n)) = decide (16 < mcap n) := by
    simp only [BitVec.usubOverflow, BitVec.toNat_ofNat]
    simp [Nat.mod_eq_of_lt hcl]
  rw [h6, h16] at hrip
  generalize hG' : (((((G.set! 1 nx).set! 7 (G[2]! - 16)).set! 0
      (BitVec.ofNat 64 (mcap n) + 18446744073709551615#64)).set! 1 8#64).set! 0 1#64) = G' at hgpr
  have hfrG0 : MFr Gr sp G' := by
    rw [← hG']
    exact MFr_set _ (MFr_set _ (MFr_set _ (MFr_set _ (MFr_set _ hfr' (by decide)) (by decide))
      (by decide)) (by decide)) (by decide)
  have hfrG := MFr_set (i := 1) 16#64 hfrG0 (by decide)
  have hG'2 : G'[2]! = G[2]! := by
    rw [← hG']; simp (disch := decide) only [vector_set!_getElem!_ne]
  have hG'7 : G'[7]! = G[2]! - 16 := by
    rw [← hG']; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hG'3 : G'[3]! = BitVec.ofNat 64 n := by
    rw [← hG']; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have hG'6 : G'[6]! = BitVec.ofNat 64 (mcap n) := by
    rw [← hG']; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  rw [hz]
  by_cases h1 : mcap n = 16
  · rw [if_pos (by simp [h1])] at hrip
    iapply (m_fin hpr' hn hcfg hrip (by rw [hgpr]; exact hfrG)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hG'2])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hG'7])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hG'3]) hp)
      $$ Hc Hbk Hh H8 [H0 H1] Hs Hb3 Hb5 Hr K
    rw [h1]
    iapply (bytesAt_replicate_add _ 8 8).2
    isplitl [H0]; iexact H0
    iexact H1
  rw [if_neg (by simp [show 16 < mcap n by omega])] at hrip
  xstep Hc
  have hj : mcap n = 16 + 16 * ((mcap n - 32) / 16 + 1) := by omega
  ihave Hb := anyB_cast (b := G[2]! + BitVec.ofNat 64 16) (m := 16 * ((mcap n - 32) / 16 + 1))
    (by bv_omega) (by omega) $$ Hb
  iapply (mz_loop hG'2 hG'6 (by omega) _ 16 f hj hcfg hrip hgpr) $$ Hc Hb
  iintro Hz %f' %⟨hcfg, hrip, hgpr⟩
  xstep Hc
  iapply (m_fin hpr' hn hcfg hrip (by rw [hgpr]; exact MFr_set _ hfrG0 (by decide))
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hG'2])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hG'7])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hG'3]) hp)
      $$ Hc Hbk Hh H8 [H0 H1 Hz] Hs Hb3 Hb5 Hr K
  have e : mcap n = 8 + (8 + 16 * ((mcap n - 32) / 16 + 1)) := by omega
  generalize (mcap n - 32) / 16 + 1 = k at e ⊢
  rw [e]
  iapply (bytesAt_replicate_add _ 8 _).2
  isplitl [H0]; iexact H0
  iapply (bytesAt_replicate_add _ 8 _).2
  isplitl [H1]; iexact H1
  iapply bytesAt_mv _ $$ Hz; bv_omega
end
end SafeJIT.X86.Sep
