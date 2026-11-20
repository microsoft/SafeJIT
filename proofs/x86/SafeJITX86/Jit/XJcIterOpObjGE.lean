import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjGL

/-! # `xji_case` for `GET_PROP`: the helper call, `patchHere(done)` and the result store
(`0x4109d3`); this file has the model, the code and the inlined `patchHere` byte loop. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xjo10_gpE_model (d done : Nat) (hd : 1 ≤ d) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.xo10GpE (d : Int) done) i s).2 =
      { s with
        buf := xjSet4 (s.buf ++ Jit.callMB 13 72) done (Jit.relTo done (s.buf ++ Jit.callMB 13 72).length) ++
          Jit.emitB 0 1 0x89 0 true 3 (((i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8)
        stype := s.stype.set (d - 1) 0
        ssrc := s.ssrc.set (d - 1) (-1) } := by
  have e1 : ((d : Int) - 1).toNat = d - 1 := by omega
  have e2 : ((d : Int) - 1) = ((d - 1 : Nat) : Int) := by omega
  simp [Jit.xo10GpE, Jit.callHelper, Jit.storeStack, Jit.STORE, Jit.stackOff, Jit.patchHere, Jit.patchTo,
    Jit.jexec_bind, Jit.len, xjSet4, Jit.jexec_CALL_M, Jit.jexec_emit, Jit.H_GET_PROP, Jit.R_HELPERS,
    Jit.R_SLOTS, Jit.RAX, Jit.RBX, Jit.R13, Jit.AT_UNKNOWN, e1, e2]

variable [G : EngineGS]

def xjoGeCode : List Byte :=
  [0x89, 0x44, 0x24, 0x08, 0xb9, 0xff, 0x00, 0x00, 0x00, 0x31, 0xd2, 0x31, 0xf6, 0x6a, 0x48, 0x41,
   0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x6a, 0x0d, 0x48, 0x8d, 0x7c,
   0x24, 0x70, 0xe8, 0xc6, 0xb3, 0xff, 0xff, 0x48, 0x63, 0x44, 0x24, 0x18, 0x8b, 0x94, 0x24, 0x80,
   0x00, 0x00, 0x00, 0x8d, 0x48, 0x04, 0x48, 0x03, 0x44, 0x24, 0x78, 0x29, 0xca, 0x59, 0x31, 0xc9,
   0x5e, 0x89, 0xd6, 0x48, 0x83, 0xc0, 0x01, 0xd3, 0xee, 0x83, 0xc1, 0x08, 0x40, 0x88, 0x70, 0xff,
   0x83, 0xf9, 0x20, 0x75, 0xec, 0x48, 0x8b, 0x44, 0x24, 0x60, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x45,
   0x31, 0xc0, 0x31, 0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x44,
   0x03, 0x78, 0x14, 0x44, 0x89, 0xf8, 0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24,
   0x70, 0xe8, 0x67, 0xb3, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x8b,
   0x4c, 0x24, 0x20, 0xc6, 0x04, 0x08, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xc7,
   0x04, 0x88, 0xff, 0xff, 0xff, 0xff, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x41, 0x5b, 0x5d,
   0xe9, 0x98, 0xe1, 0xff, 0xff]

theorem xjo10_ge_code : textCode ⊢ codeAt 0x4109d3#64 xjoGeCode := textCode_code (by decide +kernel)

variable [HG : HeapGS]

omit HG in
set_option maxHeartbeats 4000000 in
/-- One byte store of the loop at `0x410a14`: `buf[a + k] = D >> 8k`. -/
theorem xjo10_geB {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x410a14#64) (h0 : (g .GPR)[0]! = b + BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (hD : gpr32 g 2 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x4109d3#64 xjoGeCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x410a28#64 else 0x410a14#64) ∧
          (g' .GPR)[0]! = b + BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 2 = D ∧ ∀ i, i ≠ 1 → i ≠ 0 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hb K
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  have t6 : gpr32 f 6 = D := by simp [gpr32, hgpr, ← hD]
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
  have hr' : f .RIP = if k = 3 then 0x410a28#64 else 0x410a14#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_pos h3, if_neg (by rw [xjf_cmp32 hk]; simpa using h3)]
    · rw [if_neg h3, if_pos ((xjf_cmp32 hk).2 h3)]
  have r1' : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [t1p]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have r0 : (f .GPR)[0]! = b + BitVec.ofNat 64 (a + (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have r2 : gpr32 f 2 = D := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG]; exact hD
  have rk : ∀ i, i ≠ 1 → i ≠ 0 → i ≠ 6 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  ihave Hb := Kb $$ %((D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8) [Hw]
  · rw [ptsN_eq_bytes]; iexact Hw
  rw [xjf_byteval D hk]
  iapply K $$ %f %⟨hcfg, hr', r0, r1', r2, rk⟩ Hb

omit HG in
/-- The whole inner loop at `0x410a14`: `buf[a .. a + 3] = D`. -/
theorem xjo10_geP {E : CoPset} {Φ : Byte → IP} {g : Regs} {a : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x410a14#64) (h0 : (g .GPR)[0]! = b + BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (hD : gpr32 g 2 = D) (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x4109d3#64 xjoGeCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x410a28#64 ∧
          ∀ i, i ≠ 1 → i ≠ 0 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        gbuf b cap (xjSet4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hb K
  iapply (xjo10_geB (k := 0) (a := a) (bs := bs) (b := b) hcfg hrip (by rw [h0]; rfl) (by rw [h1]; try rfl) hD (by omega) (by omega) hc) $$ Hc Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hb
  rw [if_neg (by decide)] at p1
  iapply (xjo10_geB (k := 1) c1 p1 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hb
  rw [if_neg (by decide)] at p2
  iapply (xjo10_geB (k := 2) c2 p2 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hb
  rw [if_neg (by decide)] at p3
  iapply (xjo10_geB (k := 3) c3 p3 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g4 %⟨c4, p4, -, -, -, e4⟩ Hb
  rw [if_pos rfl] at p4
  rw [show xjSet4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, fun i h0 h1 h2 => by rw [e4 i h0 h1 h2, e3 i h0 h1 h2, e2 i h0 h1 h2, e1 i h0 h1 h2]⟩
  iexact Hb

end SafeJIT.X86.Sep
