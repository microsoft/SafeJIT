import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterBase
import SafeJITX86.Jit.XJcFix
import SafeJITX86.Sep.LeafPtsN

/-! # One iteration of `jit_compile`'s main loop: the deopt stub's `patch_to` byte loops

The three unrolled-by-`ecx` loops `buf[at + k] = rel >> 8k` of the stub at `0x40f1e0`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

omit HG in
set_option maxHeartbeats 4000000 in
/-- One byte store of the loop at `0x40f22a`: `buf[a + k] = D >> 8k`. -/
theorem xji_byteA {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f22a#64) (h0 : (g .GPR)[0]! = b + BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (h2 : gpr32 g 10 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40f1e0#64 xjiStCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x40f23e#64 else 0x40f22a#64) ∧
          (g' .GPR)[0]! = b + BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 10 = D ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hb K
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  have t6 : gpr32 f 2 = D := by simp [gpr32, hgpr, ← h2]
  xstep Hc
  have t1p : gpr32 f 1 = BitVec.ofNat 32 (8 * k) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h1]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  ihave ⟨%w, %hadr, Hw, Kb⟩ := gbuf_setB (a + k) hak hc $$ Hb
  rw [ptsN_eq_bytes 1]
  have hA : G0[0]! + 1#64 + 18446744073709551615#64 = b + BitVec.ofNat 64 (a + k) := by rw [h0]; bv_omega
  xstep Hc with Hw writes (bytesOf 1 ((D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8))
  all_goals try rw [hA]
  all_goals try (rw [t6, h1, xjf_sw])
  all_goals try pside
  have r1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [t1p]; apply BitVec.eq_of_toNat_eq; simp; omega
  have t1 : gpr32 f 1 = BitVec.ofNat 32 (8 * (k + 1)) := by
    simp only [gpr32, r1]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  rw [t1] at hrip
  have hr' : f .RIP = if k = 3 then 0x40f23e#64 else 0x40f22a#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_pos h3, if_neg (by rw [xjf_cmp32 hk]; simpa using h3)]
    · rw [if_neg h3, if_pos ((xjf_cmp32 hk).2 h3)]
  have r1' : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [t1p]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have r0 : (f .GPR)[0]! = b + BitVec.ofNat 64 (a + (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have r2 : gpr32 f 10 = D := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG]; exact h2
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  ihave Hb := Kb $$ %((D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8) [Hw]
  · rw [ptsN_eq_bytes]; iexact Hw
  rw [xjf_byteval D hk]
  iapply K $$ %f %⟨hcfg, hr', r0, r1', r2, rk⟩ Hb

omit HG in
/-- The whole loop at `0x40f22a`: `buf[a .. a + 3] = D`. -/
theorem xji_p4A {E : CoPset} {Φ : Byte → IP} {g : Regs} {a : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f22a#64) (h0 : (g .GPR)[0]! = b + BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (h2 : gpr32 g 10 = D) (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40f1e0#64 xjiStCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40f23e#64 ∧ (g' .GPR)[0]! = b + BitVec.ofNat 64 (a + 4) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        gbuf b cap (xjSet4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hb K
  iapply (xji_byteA (k := 0) (a := a) (bs := bs) (b := b) hcfg hrip (by rw [h0]; rfl) (by rw [h1]; try rfl) h2 (by omega) (by omega) hc) $$ Hc Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hb
  rw [if_neg (by decide)] at p1
  iapply (xji_byteA (k := 1) c1 p1 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hb
  rw [if_neg (by decide)] at p2
  iapply (xji_byteA (k := 2) c2 p2 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hb
  rw [if_neg (by decide)] at p3
  iapply (xji_byteA (k := 3) c3 p3 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g4 %⟨c4, p4, a4, -, -, e4⟩ Hb
  rw [if_pos rfl] at p4
  rw [show xjSet4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, a4, fun i h0 h1 h2 => by rw [e4 i h0 h1 h2, e3 i h0 h1 h2, e2 i h0 h1 h2, e1 i h0 h1 h2]⟩
  iexact Hb

omit HG in
set_option maxHeartbeats 4000000 in
/-- One byte store of the loop at `0x40f297`: `buf[a + k] = D >> 8k`. -/
theorem xji_byteB {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f297#64) (h0 : (g .GPR)[0]! = b + BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (h2 : gpr32 g 13 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40f1e0#64 xjiStCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x40f2ac#64 else 0x40f297#64) ∧
          (g' .GPR)[0]! = b + BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 13 = D ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hb K
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  have t6 : gpr32 f 6 = D := by simp [gpr32, hgpr, ← h2]
  xstep Hc
  have t1p : gpr32 f 1 = BitVec.ofNat 32 (8 * k) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h1]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  ihave ⟨%w, %hadr, Hw, Kb⟩ := gbuf_setB (a + k) hak hc $$ Hb
  rw [ptsN_eq_bytes 1]
  have hA : G0[0]! + 1#64 + 18446744073709551615#64 = b + BitVec.ofNat 64 (a + k) := by rw [h0]; bv_omega
  xstep Hc with Hw writes (bytesOf 1 ((D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8))
  all_goals try rw [hA]
  all_goals try (rw [t6, h1, xjf_sw])
  all_goals try pside
  have r1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [t1p]; apply BitVec.eq_of_toNat_eq; simp; omega
  have t1 : gpr32 f 1 = BitVec.ofNat 32 (8 * (k + 1)) := by
    simp only [gpr32, r1]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  rw [t1] at hrip
  have hr' : f .RIP = if k = 3 then 0x40f2ac#64 else 0x40f297#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_pos h3, if_neg (by rw [xjf_cmp32 hk]; simpa using h3)]
    · rw [if_neg h3, if_pos ((xjf_cmp32 hk).2 h3)]
  have r1' : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [t1p]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have r0 : (f .GPR)[0]! = b + BitVec.ofNat 64 (a + (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have r2 : gpr32 f 13 = D := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG]; exact h2
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 6 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  ihave Hb := Kb $$ %((D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8) [Hw]
  · rw [ptsN_eq_bytes]; iexact Hw
  rw [xjf_byteval D hk]
  iapply K $$ %f %⟨hcfg, hr', r0, r1', r2, rk⟩ Hb

omit HG in
/-- The whole loop at `0x40f297`: `buf[a .. a + 3] = D`. -/
theorem xji_p4B {E : CoPset} {Φ : Byte → IP} {g : Regs} {a : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f297#64) (h0 : (g .GPR)[0]! = b + BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (h2 : gpr32 g 13 = D) (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40f1e0#64 xjiStCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40f2ac#64 ∧ (g' .GPR)[0]! = b + BitVec.ofNat 64 (a + 4) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        gbuf b cap (xjSet4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hb K
  iapply (xji_byteB (k := 0) (a := a) (bs := bs) (b := b) hcfg hrip (by rw [h0]; rfl) (by rw [h1]; try rfl) h2 (by omega) (by omega) hc) $$ Hc Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hb
  rw [if_neg (by decide)] at p1
  iapply (xji_byteB (k := 1) c1 p1 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hb
  rw [if_neg (by decide)] at p2
  iapply (xji_byteB (k := 2) c2 p2 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hb
  rw [if_neg (by decide)] at p3
  iapply (xji_byteB (k := 3) c3 p3 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g4 %⟨c4, p4, a4, -, -, e4⟩ Hb
  rw [if_pos rfl] at p4
  rw [show xjSet4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, a4, fun i h0 h1 h2 => by rw [e4 i h0 h1 h2, e3 i h0 h1 h2, e2 i h0 h1 h2, e1 i h0 h1 h2]⟩
  iexact Hb

omit HG in
set_option maxHeartbeats 4000000 in
/-- One byte store of the loop at `0x40f2ba`: `buf[a + k] = D >> 8k`. -/
theorem xji_byteC {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f2ba#64) (h0 : (g .GPR)[5]! = b + BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (h2 : gpr32 g 6 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40f1e0#64 xjiStCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x40f2cd#64 else 0x40f2ba#64) ∧
          (g' .GPR)[5]! = b + BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 6 = D ∧ ∀ i, i ≠ 5 → i ≠ 1 → i ≠ 0 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hb K
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  have t6 : gpr32 f 0 = D := by simp [gpr32, hgpr, ← h2]
  xstep Hc
  have t1p : gpr32 f 1 = BitVec.ofNat 32 (8 * k) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h1]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  ihave ⟨%w, %hadr, Hw, Kb⟩ := gbuf_setB (a + k) hak hc $$ Hb
  rw [ptsN_eq_bytes 1]
  have hA : G0[5]! + 1#64 + 18446744073709551615#64 = b + BitVec.ofNat 64 (a + k) := by rw [h0]; bv_omega
  xstep Hc with Hw writes (bytesOf 1 ((D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8))
  all_goals try rw [hA]
  all_goals try (rw [t6, h1, xjf_sw])
  all_goals try pside
  have r1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [t1p]; apply BitVec.eq_of_toNat_eq; simp; omega
  have t1 : gpr32 f 1 = BitVec.ofNat 32 (8 * (k + 1)) := by
    simp only [gpr32, r1]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  rw [t1] at hrip
  have hr' : f .RIP = if k = 3 then 0x40f2cd#64 else 0x40f2ba#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_pos h3, if_neg (by rw [xjf_cmp32 hk]; simpa using h3)]
    · rw [if_neg h3, if_pos ((xjf_cmp32 hk).2 h3)]
  have r1' : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [t1p]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have r0 : (f .GPR)[5]! = b + BitVec.ofNat 64 (a + (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have r2 : gpr32 f 6 = D := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG]; exact h2
  have rk : ∀ i, i ≠ 5 → i ≠ 1 → i ≠ 0 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  ihave Hb := Kb $$ %((D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8) [Hw]
  · rw [ptsN_eq_bytes]; iexact Hw
  rw [xjf_byteval D hk]
  iapply K $$ %f %⟨hcfg, hr', r0, r1', r2, rk⟩ Hb

omit HG in
/-- The whole loop at `0x40f2ba`: `buf[a .. a + 3] = D`. -/
theorem xji_p4C {E : CoPset} {Φ : Byte → IP} {g : Regs} {a : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f2ba#64) (h0 : (g .GPR)[5]! = b + BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (h2 : gpr32 g 6 = D) (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40f1e0#64 xjiStCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40f2cd#64 ∧ (g' .GPR)[5]! = b + BitVec.ofNat 64 (a + 4) ∧
          ∀ i, i ≠ 5 → i ≠ 1 → i ≠ 0 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        gbuf b cap (xjSet4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hb K
  iapply (xji_byteC (k := 0) (a := a) (bs := bs) (b := b) hcfg hrip (by rw [h0]; rfl) (by rw [h1]; try rfl) h2 (by omega) (by omega) hc) $$ Hc Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hb
  rw [if_neg (by decide)] at p1
  iapply (xji_byteC (k := 1) c1 p1 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hb
  rw [if_neg (by decide)] at p2
  iapply (xji_byteC (k := 2) c2 p2 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hb
  rw [if_neg (by decide)] at p3
  iapply (xji_byteC (k := 3) c3 p3 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g4 %⟨c4, p4, a4, -, -, e4⟩ Hb
  rw [if_pos rfl] at p4
  rw [show xjSet4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, a4, fun i h0 h1 h2 => by rw [e4 i h0 h1 h2, e3 i h0 h1 h2, e2 i h0 h1 h2, e1 i h0 h1 h2]⟩
  iexact Hb

end SafeJIT.X86.Sep
