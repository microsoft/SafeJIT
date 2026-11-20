/-
`gen_binop`, integer path, DIV: the inlined `patchHere(nonzero)` loop (`0x40dff4` → `0x40e019`).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIDivM

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option maxHeartbeats 8000000 in
/-- One byte store of the loop at `0x40e001`: `buf[a + k] = D >> 8k`. -/
theorem xgbi10_cB {E : CoPset} {Φ : Byte → IP} {g : Regs} {j b : Addr} {a k : Nat} {D : BitVec 32}
    {bs : List Byte} {cap : Nat}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40e001#64) (h0 : (g .GPR)[0]! = BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (hD : gpr32 g 7 = D) (h3 : (g .GPR)[3]! = j)
    (hk : k < 4) (hak : a + k < bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x40e019#64 else 0x40e001#64) ∧
          (g' .GPR)[0]! = BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 7 = D ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hpb Hb K
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h3])
  all_goals try mside
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  ihave ⟨%w, %hadr, Hw, Kb⟩ := gbuf_setB (a + k) hak hc $$ Hb
  rw [ptsN_eq_bytes 1]
  have hv : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.setWidth 32 G0[7]!)) >>> (BitVec.setWidth 8 G0[1]! &&& 31#8))) =
      (D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8 := by
    rw [h1, ← hD, gpr32, hG]; bv_decide
  xstep Hc with Hw writes (bytesOf 1 ((D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8))
  all_goals try (simp (disch := decide) only [gpr32, hgpr, e4, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self, h0])
  all_goals try (rw [hv])
  all_goals try pside
  have t1p : gpr32 f 1 = BitVec.ofNat 32 (8 * (k + 1)) := by
    simp (disch := decide) only [gpr32, hgpr, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h1]; apply BitVec.eq_of_toNat_eq; simp; omega
  have e5 := hgpr
  xstep Hc
  have e6 := hgpr
  have t1q : gpr32 f 1 = BitVec.ofNat 32 (8 * (k + 1)) := by
    rw [← t1p]; simp (disch := decide) only [gpr32, hgpr, e5, vector_set!_getElem!_ne]
  xstep Hc
  xstep Hc
  rw [t1q] at hrip
  have hr' : f .RIP = if k = 3 then 0x40e019#64 else 0x40e001#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_pos h3, if_neg (by rw [xgbi10_cmp32 hk]; simpa using h3)]
    · rw [if_neg h3, if_pos ((xgbi10_cmp32 hk).2 h3)]
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 (a + (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    try simp (disch := decide) only [e6, e5, e4, e3, e2, e1, vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have r1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    try simp (disch := decide) only [gpr32, e6, e5, e4, e3, e2, e1, vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [h1]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _ _; rw [hgpr]
    simp (disch := omega) only [vector_set!_getElem!_ne]
    try simp (disch := omega) only [e6, e5, e4, e3, e2, e1, vector_set!_getElem!_ne]
  have r7 : gpr32 f 7 = D := by
    rw [gpr32, rk 7 (by omega) (by omega) (by omega) (by omega), ← hD, gpr32, hG]
  ihave Hb := Kb $$ %((D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8) [Hw]
  · rw [ptsN_eq_bytes]; iexact Hw
  rw [xgbi10_byteval D hk]
  rw [← ptsN_eq_bytes 8 (j + 8#64) b]
  iapply K $$ %f %⟨hcfg, hr', r0, r1, r7, rk⟩ Hpb Hb

/-- The whole loop at `0x40e001`: `buf[a .. a + 3] = D`. -/
theorem xgbi10_cP {E : CoPset} {Φ : Byte → IP} {g : Regs} {j b : Addr} {a : Nat} {D : BitVec 32}
    {bs : List Byte} {cap : Nat}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40e001#64) (h0 : (g .GPR)[0]! = BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (hD : gpr32 g 7 = D) (h3 : (g .GPR)[3]! = j)
    (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40e019#64 ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xgbi10Set4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hpb Hb K
  iapply (xgbi10_cB (k := 0) (a := a) (bs := bs) (b := b) hcfg hrip (by rw [h0]; rfl) (by rw [h1]; try rfl)
    hD h3 (by omega) (by omega) hc) $$ Hc Hpb Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hpb Hb
  rw [if_neg (by decide)] at p1
  iapply (xgbi10_cB (k := 1) c1 p1 a1 b1 d1 (by rw [e1 3 (by omega) (by omega) (by omega) (by omega)]; exact h3)
    (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hpb Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hpb Hb
  rw [if_neg (by decide)] at p2
  iapply (xgbi10_cB (k := 2) c2 p2 a2 b2 d2 (by rw [e2 3 (by omega) (by omega) (by omega) (by omega),
      e1 3 (by omega) (by omega) (by omega) (by omega)]; exact h3)
    (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hpb Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hpb Hb
  rw [if_neg (by decide)] at p3
  iapply (xgbi10_cB (k := 3) c3 p3 a3 b3 d3 (by rw [e3 3 (by omega) (by omega) (by omega) (by omega),
      e2 3 (by omega) (by omega) (by omega) (by omega), e1 3 (by omega) (by omega) (by omega) (by omega)]; exact h3)
    (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hpb Hb
  iintro %g4 %⟨c4, p4, -, -, -, e4⟩ Hpb Hb
  rw [if_pos rfl] at p4
  rw [show xgbi10Set4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, fun i h0 h1 h2 h6 => by
    rw [e4 i h0 h1 h2 h6, e3 i h0 h1 h2 h6, e2 i h0 h1 h2 h6, e1 i h0 h1 h2 h6]⟩ Hpb
  iexact Hb

theorem xgbi10_closeS {j b : Addr} {bs bs' : List Byte} {cap : Nat} (he : bs'.length = bs.length)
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

theorem xgbi10_sx (n : Nat) (h : n < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have h0 : ∀ b : BitVec 32, b < 0x80000000#32 → BitVec.signExtend 64 b = BitVec.setWidth 64 b := by
    intro b hb; bv_decide
  rw [h0 _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

section
variable [J : SafeJIT.Sep.JitModel]

set_option maxHeartbeats 8000000 in
/-- `0x40dff4` → `0x40e019`: `patchHere(nz)` with `rbp = nz`. -/
theorem xgbi10_C {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS}
    {s : Jit.JS} {nz : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40dff4#64) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 nz)
    (hnz : nz + 4 ≤ s.buf.length) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = 0x40e019#64 ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xgboF sp j p pmp dq os [] (xgbi10sC nz s) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  unfold xgboF
  iintro #Hc ⟨Hp, Hq, Hos, Hst⟩ K
  ihave ⟨Hb, Kst⟩ := xgbo_xjB $$ Hst
  ihave ⟨%b, %cap, %⟨hcb, hlb⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ Hb
  ihave ⟨%hbc, Bc⟩ := xp_gbuf_len $$ Bc
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (j + 16#64)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (rw [h3])
  all_goals try pside
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc
  have t7 : gpr32 f 7 = Jit.relTo nz s.buf.length := by
    have hlen : s.buf.length < 2 ^ 32 := by omega
    simp (disch := decide) only [gpr32, hgpr, e4, e3, e2, e1, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [xgbi10_rel]
    have : BitVec.setWidth 32 (G0[5]! + 4#64) = BitVec.ofNat 32 (nz + 4) := by
      rw [show BitVec.ofNat 32 (nz + 4) = BitVec.ofNat 32 nz + 4#32 by
        apply BitVec.eq_of_toNat_eq; simp, ← h5]; bv_decide
    rw [this]; apply BitVec.eq_of_toNat_eq; simp
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 nz := by
    simp (disch := decide) only [hgpr, gpr32, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h5]; exact xgbi10_sx nz (by omega)
  have r1 : (f .GPR)[1]! = 0#64 := by
    simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 7 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _; rw [hgpr]
    simp (disch := omega) only [vector_set!_getElem!_ne]
  rw [← ptsN_eq_bytes 4 (j + 16#64)]
  iapply (xgbi10_cP (a := nz) hcfg hrip r0 r1 t7 (by rw [rk 3 (by omega) (by omega) (by omega)]; exact h3)
    hnz hbc) $$ Hc Hpb Bc
  iintro %g' %⟨c', p', e'⟩ Hpb Bc
  have hk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → (g' .GPR)[i]! = G0[i]! := by
    intro i a b c d e; rw [e' i a b c d, rk i a b e]
  ihave Hb := xgbi10_closeS (j := j) (bs := s.buf) (bs' := xgbi10Set4 s.buf nz (Jit.relTo nz s.buf.length))
    (by simp [xgbi10Set4]) hcb hlb $$ [Hpb Hlen Hcap Bc]
  · iframe Hpb Hlen Hcap Bc
  ihave Hst := Kst $$ Hb
  iapply K $$ %g' %⟨⟨c', by rw [hk 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h4,
    by rw [hk 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3⟩, p', hk⟩
  unfold xgbi10sC
  iframe Hp Hq Hos
  iexact Hst

end

end SafeJIT.X86.Sep
