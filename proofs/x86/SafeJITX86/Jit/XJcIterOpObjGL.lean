import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjGD
import SafeJITX86.Jit.XJcIterPatch

/-! # `xji_case` for `GET_PROP`: the inlined `patchHere` loop over the four guards (`0x410987`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjo10GlCode : List Byte :=
  [0x8b, 0x7c, 0x24, 0x08, 0x85, 0xff, 0x78, 0x44, 0x48, 0x8b, 0x4c, 0x24, 0x18, 0x44, 0x8b, 0x44,
   0x24, 0x70, 0x48, 0x8b, 0x7c, 0x24, 0x68, 0x4c, 0x8d, 0x54, 0x8c, 0x54, 0x48, 0x63, 0x55, 0x00,
   0x44, 0x89, 0xc6, 0x8d, 0x4a, 0x04, 0x48, 0x01, 0xfa, 0x29, 0xce, 0x31, 0xc9, 0x41, 0x89, 0xf1,
   0x48, 0x83, 0xc2, 0x01, 0x41, 0xd3, 0xe9, 0x83, 0xc1, 0x08, 0x44, 0x88, 0x4a, 0xff, 0x83, 0xf9,
   0x20, 0x75, 0xea, 0x48, 0x83, 0xc5, 0x04, 0x49, 0x39, 0xea, 0x75, 0xd0]

theorem xjo10_gl_code : textCode ⊢ codeAt 0x410987#64 xjo10GlCode := textCode_code (by decide +kernel)

omit G in
theorem xjo10_rel (a L : Nat) : Jit.relTo a L = BitVec.ofNat 32 L - BitVec.ofNat 32 (a + 4) := by
  unfold Jit.relTo
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofInt]
  omega

variable [HG : HeapGS]

omit HG in
set_option maxHeartbeats 4000000 in
/-- One byte store of the loop at `0x4109b4`: `buf[a + k] = D >> 8k`. -/
theorem xjo10_glB {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x4109b4#64) (h2 : (g .GPR)[2]! = b + BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (h6 : gpr32 g 6 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x410987#64 xjo10GlCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x4109ca#64 else 0x4109b4#64) ∧
          (g' .GPR)[2]! = b + BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 6 = D ∧ ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 9 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hb K
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  have t6 : gpr32 f 9 = D := by simp [gpr32, hgpr, ← h6]
  xstep Hc
  have t1p : gpr32 f 1 = BitVec.ofNat 32 (8 * k) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h1]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  ihave ⟨%w, %hadr, Hw, Kb⟩ := gbuf_setB (a + k) hak hc $$ Hb
  rw [ptsN_eq_bytes 1]
  have hA : G0[2]! + 1#64 + 18446744073709551615#64 = b + BitVec.ofNat 64 (a + k) := by rw [h2]; bv_omega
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
  have hr' : f .RIP = if k = 3 then 0x4109ca#64 else 0x4109b4#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_pos h3, if_neg (by rw [xjf_cmp32 hk]; simpa using h3)]
    · rw [if_neg h3, if_pos ((xjf_cmp32 hk).2 h3)]
  have r1' : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [t1p]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have r0 : (f .GPR)[2]! = b + BitVec.ofNat 64 (a + (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [h2]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have r2 : gpr32 f 6 = D := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG]; exact h6
  have rk : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 9 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  ihave Hb := Kb $$ %((D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8) [Hw]
  · rw [ptsN_eq_bytes]; iexact Hw
  rw [xjf_byteval D hk]
  iapply K $$ %f %⟨hcfg, hr', r0, r1', r2, rk⟩ Hb

omit HG in
/-- The whole inner loop at `0x4109b4`: `buf[a .. a + 3] = D`. -/
theorem xjo10_glP {E : CoPset} {Φ : Byte → IP} {g : Regs} {a : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x4109b4#64) (h2 : (g .GPR)[2]! = b + BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (h6 : gpr32 g 6 = D) (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x410987#64 xjo10GlCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x4109ca#64 ∧
          ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 9 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        gbuf b cap (xjSet4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hb K
  iapply (xjo10_glB (k := 0) (a := a) (bs := bs) (b := b) hcfg hrip (by rw [h2]; rfl) (by rw [h1]; try rfl) h6 (by omega) (by omega) hc) $$ Hc Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hb
  rw [if_neg (by decide)] at p1
  iapply (xjo10_glB (k := 1) c1 p1 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hb
  rw [if_neg (by decide)] at p2
  iapply (xjo10_glB (k := 2) c2 p2 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hb
  rw [if_neg (by decide)] at p3
  iapply (xjo10_glB (k := 3) c3 p3 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g4 %⟨c4, p4, -, -, -, e4⟩ Hb
  rw [if_pos rfl] at p4
  rw [show xjSet4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, fun i h0 h1 h2 => by rw [e4 i h0 h1 h2, e3 i h0 h1 h2, e2 i h0 h1 h2, e1 i h0 h1 h2]⟩
  iexact Hb

set_option maxHeartbeats 8000000 in
/-- One iteration of the outer loop at `0x4109a3`: patch the guard whose offset is at `r`. -/
theorem xjo10_glI {E : CoPset} {Φ : Byte → IP} {g : Regs} {a L : Nat} {bs : List Byte}
    {cap : Nat} {b r : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x4109a3#64) (h5 : (g .GPR)[5]! = r) (h7 : (g .GPR)[7]! = b)
    (h8 : (g .GPR)[8]! = BitVec.ofNat 64 L) (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap)
    (hL : bs.length < 2 ^ 29) (hLL : L < 2 ^ 29) :
    ⊢ codeAt 0x410987#64 xjo10GlCode -∗ ptsN r (.own 1) rwPerm 4 (BitVec.ofNat 32 a) -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if r + 4#64 = (g .GPR)[10]! then 0x4109d3#64 else 0x4109a3#64) ∧
          (g' .GPR)[5]! = r + 4#64 ∧
          ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 5 → i ≠ 6 → i ≠ 9 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN r (.own 1) rwPerm 4 (BitVec.ofNat 32 a) -∗
        gbuf b cap (xjSet4 bs a (Jit.relTo a L)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hm Hb K
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 4 r (BitVec.ofNat 32 a)]
  xstep Hc with Hm (v := BitVec.ofNat 32 a)
  all_goals try (rw [h5]; try rw [show r + 0#64 = r by bv_omega])
  all_goals try pside
  have q8 : gpr32 f 8 = BitVec.ofNat 32 L := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h8]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  xstep Hc
  have q6 : gpr32 f 6 = BitVec.ofNat 32 L := by
    have : (f .GPR)[6]! = BitVec.setWidth 64 (BitVec.ofNat 32 L) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [q8]
    simp only [gpr32, this]; bv_decide
  have q1 : gpr32 f 1 = BitVec.ofNat 32 (a + 4) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have q2 : (f .GPR)[2]! = b + BitVec.ofNat 64 a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega), h7]; bv_omega
  have e3 := hgpr
  xstep Hc
  xstep Hc
  have q6' : gpr32 f 6 = Jit.relTo a L := by
    rw [xjo10_rel]
    have : (f .GPR)[6]! = BitVec.setWidth 64 (BitVec.ofNat 32 L - BitVec.ofNat 32 (a + 4)) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [q6, q1]
    simp only [gpr32, this]; bv_decide
  have rk : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 6 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply xjo10_glP (a := a) (bs := bs) (b := b) (cap := cap) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        rw [cs_sext_ofNat (by omega), h7]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]) q6' hak hc $$ Hc Hb
  iintro %g4 %⟨hcfg4, hrip4, e4⟩ Hb
  clear hgpr e3 hcfg hrip
  have r5 : (g4 .GPR)[5]! = r := by rw [e4 5 (by decide) (by decide) (by decide), rk 5 (by decide) (by decide) (by decide), h5]
  generalize hG4 : g4 .GPR = G4 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have h10 : G4[10]! = G0[10]! := by
    rw [e4 10 (by decide) (by decide) (by decide), rk 10 (by decide) (by decide) (by decide)]
  rw [r5, h10] at hrip
  have hr' : f .RIP = (if r + 4#64 = G0[10]! then 0x4109d3#64 else 0x4109a3#64) := by
    rw [hrip]
    by_cases he : r + 4#64 = G0[10]!
    · rw [if_pos he, if_neg]; rw [(xjf_cmp_eq _ _).2 he]; decide
    · rw [if_neg he, if_pos]
      have hz : (G0[10]! - (r + 4#64) == 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; apply he; bv_omega
      rw [hz]; decide
  iapply K $$ %f %⟨hcfg, hr', by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, r5],
    fun i h1 h2 h5 h6 h9 => by
      rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; rw [e4 i h1 h2 h9, rk i h1 h2 h6]⟩ Hm Hb

omit HG in
theorem xjo10_patch4 (a0 a1 a2 a3 : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.patchAll [a0, a1, a2, a3]) i s).2 = { s with buf := (xjSet4 (xjSet4 (xjSet4
      (xjSet4 s.buf a0 (Jit.relTo a0 s.buf.length)) a1 (Jit.relTo a1 s.buf.length))
        a2 (Jit.relTo a2 s.buf.length)) a3 (Jit.relTo a3 s.buf.length)) } := by
  simp [Jit.patchAll, Jit.patchHere, Jit.patchTo, Jit.jexec_bind, Jit.len, xjSet4]

omit HG in
theorem xjo10_closeS {j b : Addr} {bs bs' : List Byte} {cap : Nat} (he : bs'.length = bs.length)
    (h1 : cap ≤ max 4096 (2 * bs.length)) (h2 : bs.length < 2 ^ 29) :
    ptsN (j + 8#64) (.own 1) rwPerm 8 b ∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) ∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf b cap bs' ⊢ xjBuf j bs' := by
  iintro ⟨Hpb, Hlen, Hcap, Bc⟩
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; rw [he]; omega
  rw [he]
  iframe Hpb Hlen Hcap Bc

set_option maxHeartbeats 16000000 in
/-- `0x410987` → `0x4109d3`: `for (k = 0; k <= count; k++) patchHere(m[k])` over the four guard
offsets at `S + 0x50 .. S + 0x5c`. -/
theorem xjo10_gpL {E : CoPset} {Φ : Byte → IP} {f : Regs} {S pmp : Addr} {s : Jit.JS} {i : Jit.JIn}
    {a0 a1 a2 a3 : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x410987#64) (h4 : (f .GPR)[4]! = S) (h5 : (f .GPR)[5]! = S + 0x50#64)
    (ha0 : a0 + 4 ≤ s.buf.length) (ha1 : a1 + 4 ≤ s.buf.length) (ha2 : a2 + 4 ≤ s.buf.length)
    (ha3 : a3 + 4 ≤ s.buf.length) :
    ⊢ codeAt 0x410987#64 xjo10GlCode -∗ xjSt (S + 0x60#64) pmp s -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 (3#32)) -∗ bytesAt (S + 0x18#64) rwPerm (bytesOf 8 (3#64)) -∗
      ptsN (S + 0x50#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 a0) -∗
      ptsN (S + 0x54#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 a1) -∗
      ptsN (S + 0x58#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 a2) -∗
      ptsN (S + 0x5c#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 a3) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x4109d3#64 ∧ (f' .GPR)[4]! = S ∧
          ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 10 →
            (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xjSt (S + 0x60#64) pmp (Jit.jexec (Jit.patchAll [a0, a1, a2, a3]) i s).2 -∗
        bytesAt (S + 8#64) rwPerm (bytesOf 4 (3#32)) -∗ bytesAt (S + 0x18#64) rwPerm (bytesOf 8 (3#64)) -∗
        ptsN (S + 0x50#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 a0) -∗
        ptsN (S + 0x54#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 a1) -∗
        ptsN (S + 0x58#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 a2) -∗
        ptsN (S + 0x5c#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 a3) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hst H8 H18 Hm0 Hm1 Hm2 Hm3 K
  rw [xjo10_patch4]
  ihave ⟨HB, Hstc⟩ := xjo10_xjB $$ Hst
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  generalize hG : f .GPR = G0 at *
  xstep Hc with H8 (v := 3#32)
  all_goals try (rw [h4, show S + 8#64 = S + 8#64 by rfl])
  all_goals try pside
  have q7 : gpr32 f 7 = 3#32 := by simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
  xstep Hc
  xstep Hc
  rw [q7, if_neg (by decide)] at hrip
  xstep Hc with H18 (v := 3#64)
  all_goals try (rw [h4, show S + 24#64 = S + 0x18#64 by rfl])
  all_goals try pside
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64) (BitVec.ofNat 32 s.buf.length),
    ptsN_eq_bytes 8 (S + 0x60#64 + 8#64) b]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h4, show S + 112#64 = S + 0x60#64 + 16#64 by bv_omega])
  all_goals try pside
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h4, show S + 104#64 = S + 0x60#64 + 8#64 by bv_omega])
  all_goals try mside
  xstep Hc
  have r10 : (f .GPR)[10]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [show (3#64 <<< 2#2 : BitVec 64) = 12#64 by decide, h4]; bv_omega
  have r5 : (f .GPR)[5]! = S + 0x50#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
  have r7 : (f .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have r8 : (f .GPR)[8]! = BitVec.ofNat 64 s.buf.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have rk0 : ∀ i, i ≠ 1 → i ≠ 7 → i ≠ 8 → i ≠ 10 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hpb := ptsN_of_bytes $$ Hpb
  have l1 : ∀ (l : List Byte) a v, (xjSet4 l a v).length = l.length := by intros; simp [xjSet4]
  iapply xjo10_glI (a := a0) (L := s.buf.length) (bs := s.buf) (cap := cap) (b := b) (r := S + 0x50#64)
    hcfg hrip r5 r7 r8 ha0 hle hc2 hc2 $$ Hc Hm0 Bc
  iintro %g1 %⟨c1, p1, q1, e1⟩ Hm0 Bc
  rw [r10, if_neg (by bv_omega)] at p1
  iapply xjo10_glI (a := a1) (L := s.buf.length) (bs := xjSet4 s.buf a0 (Jit.relTo a0 s.buf.length))
    (cap := cap) (b := b) (r := S + 0x54#64) c1 p1 (by rw [q1]; bv_omega)
    (by rw [e1 7 (by decide) (by decide) (by decide) (by decide) (by decide), r7]) (by rw [e1 8 (by decide) (by decide) (by decide) (by decide) (by decide), r8])
    (by rw [l1]; exact ha1) (by rw [l1]; exact hle) (by rw [l1]; exact hc2) hc2 $$ Hc Hm1 Bc
  iintro %g2 %⟨c2, p2, q2, e2⟩ Hm1 Bc
  rw [e1 10 (by decide) (by decide) (by decide) (by decide) (by decide), r10, if_neg (by bv_omega)] at p2
  iapply xjo10_glI (a := a2) (L := s.buf.length)
    (bs := xjSet4 (xjSet4 s.buf a0 (Jit.relTo a0 s.buf.length)) a1 (Jit.relTo a1 s.buf.length))
    (cap := cap) (b := b) (r := S + 0x58#64) c2 p2 (by rw [q2]; bv_omega)
    (by rw [e2 7 (by decide) (by decide) (by decide) (by decide) (by decide), e1 7 (by decide) (by decide) (by decide) (by decide) (by decide), r7]) (by rw [e2 8 (by decide) (by decide) (by decide) (by decide) (by decide), e1 8 (by decide) (by decide) (by decide) (by decide) (by decide), r8])
    (by rw [l1, l1]; exact ha2) (by rw [l1, l1]; exact hle) (by rw [l1, l1]; exact hc2) hc2 $$ Hc Hm2 Bc
  iintro %g3 %⟨c3, p3, q3, e3⟩ Hm2 Bc
  rw [e2 10 (by decide) (by decide) (by decide) (by decide) (by decide), e1 10 (by decide) (by decide) (by decide) (by decide) (by decide), r10, if_neg (by bv_omega)] at p3
  iapply xjo10_glI (a := a3) (L := s.buf.length)
    (bs := xjSet4 (xjSet4 (xjSet4 s.buf a0 (Jit.relTo a0 s.buf.length)) a1 (Jit.relTo a1 s.buf.length))
      a2 (Jit.relTo a2 s.buf.length))
    (cap := cap) (b := b) (r := S + 0x5c#64) c3 p3 (by rw [q3]; bv_omega)
    (by rw [e3 7 (by decide) (by decide) (by decide) (by decide) (by decide), e2 7 (by decide) (by decide) (by decide) (by decide) (by decide), e1 7 (by decide) (by decide) (by decide) (by decide) (by decide), r7]) (by rw [e3 8 (by decide) (by decide) (by decide) (by decide) (by decide), e2 8 (by decide) (by decide) (by decide) (by decide) (by decide), e1 8 (by decide) (by decide) (by decide) (by decide) (by decide), r8])
    (by rw [l1, l1, l1]; exact ha3) (by rw [l1, l1, l1]; exact hle) (by rw [l1, l1, l1]; exact hc2) hc2
    $$ Hc Hm3 Bc
  iintro %g4 %⟨c4, p4, -, e4⟩ Hm3 Bc
  rw [e3 10 (by decide) (by decide) (by decide) (by decide) (by decide), e2 10 (by decide) (by decide) (by decide) (by decide) (by decide), e1 10 (by decide) (by decide) (by decide) (by decide) (by decide), r10, if_pos (by bv_omega)] at p4
  ihave HB := xjo10_closeS (j := S + 0x60#64) (bs := s.buf)
    (bs' := xjSet4 (xjSet4 (xjSet4 (xjSet4 s.buf a0 (Jit.relTo a0 s.buf.length)) a1 (Jit.relTo a1 s.buf.length))
      a2 (Jit.relTo a2 s.buf.length)) a3 (Jit.relTo a3 s.buf.length)) (by simp only [l1]) hc1 hc2 $$ [Hpb Hlen Hcap Bc]
  · iframe
  ihave Hst := Hstc $$ HB
  have ek : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 10 →
      (g4 .GPR)[i]! = G0[i]! := by
    intro i n1 n2 n5 n6 n7 n8 n9 n10
    rw [e4 i n1 n2 n5 n6 n9, e3 i n1 n2 n5 n6 n9, e2 i n1 n2 n5 n6 n9, e1 i n1 n2 n5 n6 n9, rk0 i n1 n7 n8 n10]
  iapply K $$ %g4 %⟨c4, p4, by rw [ek 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4], ek⟩
    Hst H8 H18 Hm0 Hm1 Hm2 Hm3

end SafeJIT.X86.Sep
