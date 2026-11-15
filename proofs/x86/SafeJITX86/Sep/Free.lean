import SafeJITX86.Sep.MallocMain
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def freeCode : List Byte :=
  [0x48, 0x85, 0xff, 0x74, 0x43, 0x48, 0x8b, 0x4f, 0xf0, 0x48, 0x81, 0xf9, 0x00, 0x04, 0x00, 0x00,
   0x76, 0x3e, 0xba, 0x41, 0x00, 0x00, 0x00, 0xb8, 0x00, 0x08, 0x00, 0x00, 0x48, 0x81, 0xf9, 0x00,
   0x08, 0x00, 0x00, 0x76, 0x0f, 0x0f, 0x1f, 0x00, 0x48, 0x01, 0xc0, 0x48, 0x83, 0xc2, 0x01, 0x48,
   0x39, 0xc8, 0x72, 0xf4, 0x48, 0x8b, 0x04, 0xd5, 0x00, 0xc8, 0x43, 0x00, 0x48, 0x89, 0x3c, 0xd5,
   0x00, 0xc8, 0x43, 0x00, 0x48, 0x89, 0x47, 0xf0, 0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x8d, 0x51, 0x0f, 0x48, 0xc1, 0xea, 0x04, 0xeb, 0xda]

/-- `free`'s registers on return to `ra`: RSP popped, RAX, RCX and RDX clobbered. -/
def FRet (Gr : Vector (BitVec 64) 16) (ra : Addr) (f' : Regs) : Prop :=
  Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = Gr[4]! + 8 ∧
    ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → (f' .GPR)[i]! = Gr[i]!

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

set_option maxHeartbeats 4000000 in
/-- `free`'s tail (`0x40fa04`): push the block `p` = RDI of class RDX onto its free list. -/
theorem free_tail (hpr' : pm'.r = true) {Gr : Vector (BitVec 64) 16} {f : Regs} {n : Nat}
    {p : Addr} (w : BitVec (8 * 8)) (hn : n ≤ 2 ^ 40) (hcfg : Cfg f) (hrip : f .RIP = 0x40fa04#64)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 (mclass n)) (h7 : Gr[7]! = p)
    (hr : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = Gr[i]!)
    (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + mcap n < 2 ^ 64) :
    ⊢ codeAt 0x40f9d0#64 freeCode -∗ binsFrom 0 95 -∗ ptsN (p - 16) (.own 1) rwPerm 8 w -∗
      anyBytes (p - 8) 8 -∗ anyBytes p (mcap n) -∗ bytesQ Gr[4]! dq' pm' (qword ra) -∗
      (∀ f', ⌜FRet Gr ra f'⌝ -∗ binsFrom 0 95 -∗ bytesQ Gr[4]! dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hk, -, -, -⟩ := mclass_spec hn
  have h4 := hr 4 (by decide) (by decide) (by decide)
  have h7' := hr 7 (by decide) (by decide) (by decide)
  rw [h7] at h7'
  generalize hG : f .GPR = G at *
  iintro #Hc HB Hh H8 Hb Hr K
  ihave ⟨Hbk, HBw⟩ := binsFrom_get 95 0 (mclass n) (by omega) (by omega) $$ HB
  unfold binAt
  icases Hbk with ⟨%h, %l, Hbin, Hfl⟩
  have hba : G[2]! <<< 3#2 + 4442112#64 = binsAddr + BitVec.ofNat 64 (8 * mclass n) := by
    rw [h2]; exact bins_slot hk
  rw [ptsN_eq_bytes 8 _ h, ptsN_eq_bytes 8 _ w]
  xstep Hc with Hbin (v := h)
  all_goals try rw [hba]
  all_goals try mside
  xstep Hc with Hbin writes (bytesOf 8 p)
  all_goals try rw [hba]
  all_goals try rw [h7']
  all_goals try mside
  xstep Hc with Hh writes (bytesOf 8 h)
  all_goals try rw [show G[7]! + 18446744073709551600#64 = p - 16 by rw [h7']; bv_omega]
  all_goals try mside
  rw [← h4]
  xstep Hc with Hr (v := ra)
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  ihave Hbin := ptsN_of_bytes $$ Hbin
  ihave Hh := ptsN_of_bytes $$ Hh
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ [HBw Hbin Hh H8 Hb Hfl] Hr
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
  · intro i h0 h1 h2' h4'
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    exact hr i h0 h1 h2'
  · iapply HBw
    iexists p, (p :: l)
    iframe Hbin
    simp only [freeL]
    isplitl []; · ipureintro; exact ⟨trivial, hp⟩
    iexists h
    iframe Hh H8 Hb Hfl

/-- `free`'s class loop (`0x40f9f8`): RAX = `ccap k` the capacity of class RDX = `k`,
RCX = `n` the size. -/
def FL (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (n k : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x40f9f8#64 → (f .GPR)[0]! = BitVec.ofNat 64 (ccap k) →
    (f .GPR)[2]! = BitVec.ofNat 64 k → (f .GPR)[1]! = BitVec.ofNat 64 n →
    (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = Gr[i]!) →
    ⊢ codeAt 0x40f9d0#64 freeCode -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40fa04#64 ∧ (f' .GPR)[2]! = BitVec.ofNat 64 (bigCls n (ccap k) k) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f' .GPR)[i]! = Gr[i]!⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

set_option maxHeartbeats 4000000 in
theorem fl_iter {Gr : Vector (BitVec 64) 16} {n : Nat} (hn : n ≤ 2 ^ 40) (k : Nat)
    (hk : 64 < k) (hk' : k ≤ 94) (hc : ccap k < n)
    (hnext : ccap (k + 1) < n → FL E Φ Gr n (k + 1)) : FL E Φ Gr n k := by
  intro f hcfg hrip h0 h2 h1 hr
  have hk94 : k < 94 := by
    refine Nat.lt_of_le_of_ne hk' fun h' => ?_
    subst h'; rw [ccap_94] at hc; omega
  have hcl := ccap_le hk hk'
  have hc1 := ccap_le (k := k + 1) (by omega) (by omega)
  have hstep := bigCls_step (n := n) hc hk94
  rw [← ccap_succ hk] at hstep
  generalize hG : f .GPR = G at *
  iintro #Hc K
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have e0 : G[0]! + G[0]! = BitVec.ofNat 64 (ccap (k + 1)) := by
    rw [h0, ccap_succ hk]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have e2 : G[2]! + 1#64 = BitVec.ofNat 64 (k + 1) := by
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp
  have hu : (BitVec.ofNat 64 (ccap (k + 1))).usubOverflow G[1]! = decide (ccap (k + 1) < n) := by
    rw [h1]; simp only [BitVec.usubOverflow, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e0, hu] at hrip
  rw [e0, e2] at hgpr
  have hr' : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
    intro i a b c; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hr i a b c
  have hf2 : (f .GPR)[2]! = BitVec.ofNat 64 (k + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  by_cases hlt : ccap (k + 1) < n
  · rw [if_pos (by simp [hlt])] at hrip
    iapply (hnext hlt f hcfg hrip (by rw [hgpr]; simp (disch := decide) only
      [vector_set!_getElem!_ne, vector_set!_getElem!_self]) hf2
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h1) hr') $$ Hc
    iintro %f' %⟨a, b, c, d⟩
    iapply K; ipureintro; exact ⟨a, b, by rw [c, hstep], d⟩
  · rw [if_neg (by simp [hlt])] at hrip
    iapply K; ipureintro
    exact ⟨hcfg, hrip, by rw [hf2, hstep, bigCls_stop (by omega)], hr'⟩

theorem fl_loop {Gr : Vector (BitVec 64) 16} {n : Nat} (hn : n ≤ 2 ^ 40) :
    ∀ d k, d = 94 - k → 64 < k → k ≤ 94 → ccap k < n → FL E Φ Gr n k := by
  intro d
  induction d with
  | zero =>
    intro k hd hk hk' hc
    obtain rfl : k = 94 := by omega
    rw [ccap_94] at hc; omega
  | succ d ih =>
    intro k hd hk hk' hc
    exact fl_iter hn k hk hk' hc fun h => ih (k + 1) (by omega) (by omega) (by omega) h

set_option maxHeartbeats 8000000 in
/-- **`free`.** Called with a `malloc` block (or `0`) at RDI and the return address `ra`
on the stack, `free` pushes the block onto the free list of its class and returns to
`ra`, clobbering only RAX, RCX and RDX. -/
theorem free_spec (hpr' : pm'.r = true) {f : Regs} {n : Nat} {bs : List Byte} (hcfg : Cfg f)
    (hrip : f .RIP = 0x40f9d0#64) :
    ⊢ codeAt 0x40f9d0#64 freeCode -∗ allocInv -∗ (⌜(f .GPR)[7]! = 0⌝ ∨ mblock (f .GPR)[7]! n bs) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      (∀ f', ⌜FRet (f .GPR) ra f'⌝ -∗ allocInv -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Hc HA Hb Hr K
  xstep Hc; xstep Hc
  by_cases hp0 : Gr[7]! = 0
  · rw [if_pos (by rw [hp0]; decide)] at hrip
    xstep Hc with Hr (v := ra)
    · exact hdat.load8 hfit
    · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ HA Hr
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    · intro i h0 h1 h2 h4'
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  rw [if_neg (by rw [show (Gr[7]! == 0) = false by simpa using hp0]; decide)] at hrip
  icases Hb with (%h | Hb)
  · exact absurd h hp0
  ihave ⟨%hp, Hh, H8, Hb⟩ := mblock_open $$ Hb
  obtain ⟨hp16, hp1, hn, hpc⟩ := hp
  obtain ⟨hk, hnc, hcap, -⟩ := mclass_spec hn
  unfold allocInv
  icases HA with ⟨HAr, HB⟩
  rw [ptsN_eq_bytes]
  xstep Hc with Hh (v := BitVec.ofNat 64 n)
  all_goals try rw [show Gr[7]! + 18446744073709551600#64 = Gr[7]! - 16 by bv_omega]
  all_goals try mside
  ihave Hh := ptsN_of_bytes $$ Hh
  xstep Hc; xstep Hc
  have hn64 : n < 2 ^ 64 := by omega
  have hbe : ∀ x : BitVec 64, (BitVec.ofBool (x.usubOverflow 1024#64) = 1#1 ∨
      BitVec.ofBool (x - 1024#64 == 0) = 1#1) ↔ x ≤ 1024#64 := by intro x; bv_decide
  have hbe2 : ∀ x : BitVec 64, (BitVec.ofBool (x.usubOverflow 2048#64) = 1#1 ∨
      BitVec.ofBool (x - 2048#64 == 0) = 1#1) ↔ x ≤ 2048#64 := by intro x; bv_decide
  have hK : ∀ g : Regs, Cfg g → g .RIP = 0x40fa04#64 → (g .GPR)[2]! = BitVec.ofNat 64 (mclass n) →
      (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (g .GPR)[i]! = Gr[i]!) →
      ⊢ codeAt 0x40f9d0#64 freeCode -∗ binsFrom 0 95 -∗ ptsN (Gr[7]! - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 n) -∗
        anyBytes (Gr[7]! - 8) 8 -∗ anyBytes Gr[7]! (mcap n) -∗ bytesQ Gr[4]! dq' pm' (qword ra) -∗
        arenaInv -∗
        (∀ f', ⌜FRet Gr ra f'⌝ -∗ arenaInv ∗ binsFrom 0 95 -∗ bytesQ Gr[4]! dq' pm' (qword ra) -∗
          WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
    intro g hcg hrg h2 hr
    iintro #Hc HB Hh H8 Hb Hr HAr K
    iapply (free_tail hpr' _ hn hcg hrg h2 rfl hr ⟨hp16, hp1, hpc⟩) $$ Hc HB Hh H8 Hb Hr
    iintro %f' %hf HB Hr
    iapply K $$ %f' %hf [HAr HB] Hr
    iframe HAr HB
  have hr1 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
    intro i a b c; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  by_cases hs : n ≤ 1024
  · rw [if_pos ((hbe _).2 (by bv_omega))] at hrip
    xstep Hc; xstep Hc; xstep Hc
    have hsh : ∀ x : BitVec 64, x >>> (4#8 &&& 63#8) = x / 16#64 := by intro x; bv_decide
    iapply (hK f hcfg hrip ?_ ?_) $$ Hc HB Hh H8 Hb Hr HAr K
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      rw [hsh, mclass, if_pos hs]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    · intro i a b c; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  rw [if_neg (mt (hbe _).1 (by bv_omega))] at hrip
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have hr2 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
    intro i a b c; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have hf2 : (f .GPR)[2]! = 65#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hf1 : (f .GPR)[1]! = BitVec.ofNat 64 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  by_cases h2 : n ≤ 2048
  · rw [if_pos ((hbe2 _).2 (by bv_omega))] at hrip
    iapply (hK f hcfg hrip ?_ hr2) $$ Hc HB Hh H8 Hb Hr HAr K
    rw [hf2, mclass, if_neg hs, bigCls_stop h2]
  rw [if_neg (mt (hbe2 _).1 (by bv_omega))] at hrip
  xstep Hc
  have hr3 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = Gr[i]! := by
    intro i a b c; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have hg2 : (f .GPR)[2]! = 65#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hg1 : (f .GPR)[1]! = BitVec.ofNat 64 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hg0 : (f .GPR)[0]! = BitVec.ofNat 64 (ccap 65) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
  have L := fl_loop (E := E) (Φ := Φ) (Gr := Gr) hn _ 65 rfl (by decide) (by decide)
    (by show 2048 < n; omega) f hcfg hrip hg0 hg2 hg1 hr3
  iapply L $$ Hc
  iintro %f' %⟨a, b, c, d⟩
  iapply (hK f' a b ?_ d) $$ Hc HB Hh H8 Hb Hr HAr K
  rw [c, mclass, if_neg hs]; rfl
end
end SafeJIT.X86.Sep
