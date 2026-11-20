/-
`gen_binop`, integer path, MUL/MOD: the models, `branch_fwd(j, CC_NE)`, `add rsp, 0x20` and the inlined
`patchHere(nz)` loop (`0x40e337`, `0x40deca`; after the DIV versions on branch x86-w1).
-/
import SafeJITX86.Jit.XhGenBinopIH2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ### Models -/

/-- The four bytes `w` at `a`. -/
def xgbi11Set4 (bs : List Byte) (a : Nat) (w : BitVec 32) : List Byte :=
  (((bs.set a (w.extractLsb' 0 8)).set (a + 1) (w.extractLsb' 8 8)).set (a + 2) (w.extractLsb' 16 8)).set
    (a + 3) (w.extractLsb' 24 8)

/-- `patchHere nz`. -/
def xgbi11sC (nz : Nat) (s : Jit.JS) : Jit.JS :=
  { s with buf := xgbi11Set4 s.buf nz (Jit.relTo nz s.buf.length) }

theorem xgbi11_patchHere (a : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.patchHere a) i s = ((), xgbi11sC a s) := rfl

/-- MUL: `MOV RDX RAX; IMUL RDX RCX; deoptIf O`. -/
def xgbi11mA (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.deoptIf (some 0)) i
    { s with buf := s.buf ++ Jit.emitB 0 1 0x89 0 false 2 0 ++ Jit.emitB 0 0 0xfaf 2 false 1 0 }).2

/-- MUL: `branchFwd NE; MOV T0 RAX; OR T0 RCX; deoptIf S` (after `TEST RDX RDX`). -/
def xgbi11mB (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.deoptIf (some 8)) i
    { s with buf := s.buf ++ Jit.branchFwdB (some 5) ++ Jit.emitB 0 1 0x89 0 false 0xb 0 ++
      Jit.emitB 0 0 9 1 false 0xb 0 }).2

theorem xgbi11_mmul (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.genIntArith 10) i s).2 =
      let s1 := (xgbi11mA i s).buf ++ Jit.emitB 0 0 0x85 2 false 2 0
      let s2 := xgbi11sC (s1.length + 2) (xgbi11mB i { xgbi11mA i s with buf := s1 })
      { s2 with buf := s2.buf ++ Jit.emitB 0 1 0x89 2 false 0 0 } := by
  have hb : ∀ (s : Jit.JS), (s.buf ++ Jit.emitB 0 0 0x85 2 false 2 0 ++ Jit.branchFwdB (some 5)).length - 4 =
      (s.buf ++ Jit.emitB 0 0 0x85 2 false 2 0).length + 2 := by
    intro s; simp [Jit.branchFwdB, Jit.le32]; omega
  unfold Jit.genIntArith
  rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  simp only [Jit.jexec_bind, xgbi11_patchHere, Jit.MOV, Jit.IMUL,
    Jit.TEST, Jit.jexec_emit, Jit.jexec_branchFwdB, Jit.ALU,
    Jit.RCX, Jit.RAX, Jit.RDX, Jit.T0, Jit.R11, Jit.ALU_OR, Jit.CC_O, Jit.CC_S, Jit.CC_NE]
  simp only [hb]
  rfl

/-- MOD: `TEST RCX RCX; deoptIf E`. -/
def xgbi11dA (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.deoptIf (some 4)) i { s with buf := s.buf ++ Jit.emitB 0 1 0x85 1 false 1 0 }).2

/-- MOD: `branchFwd NE; TEST T0 T0; deoptIf S`. -/
def xgbi11dB (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.deoptIf (some 8)) i
    { s with buf := s.buf ++ Jit.branchFwdB (some 5) ++ Jit.emitB 0 1 0x85 0xb false 0xb 0 }).2

theorem xgbi11_mmod (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.genIntArith 12) i s).2 =
      let s1 := (xgbi11dA i s).buf ++ Jit.emitB 0 1 0x89 0 false 0xb 0 ++ [0x48] ++ [0x99] ++
        Jit.emitB 0 1 0xf7 7 false 1 0 ++ Jit.emitB 0 1 0x85 2 false 2 0
      let s2 := xgbi11sC (s1.length + 2) (xgbi11dB i { xgbi11dA i s with buf := s1 })
      { s2 with buf := s2.buf ++ Jit.emitB 0 1 0x89 2 false 0 0 } := by
  have hb : ∀ (b : List Byte), (b ++ Jit.branchFwdB (some 5)).length - 4 = b.length + 2 := by
    intro s; simp [Jit.branchFwdB, Jit.le32]
  unfold Jit.genIntArith
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  simp only [Jit.jexec_bind, xgbi11_patchHere, Jit.MOV, Jit.CQO, Jit.jexec_put8, Jit.IDIV,
    Jit.TEST, Jit.jexec_emit, Jit.jexec_branchFwdB,
    Jit.RCX, Jit.RAX, Jit.RDX, Jit.T0, Jit.R11, Jit.CC_E, Jit.CC_S, Jit.CC_NE]
  simp only [hb]
  rfl

theorem xgbi11_dlen (c : Nat) (i : Jit.JIn) (s : Jit.JS) :
    s.buf.length ≤ (Jit.jexec (Jit.deoptIf (some c)) i s).2.buf.length := by
  by_cases h : s.guards.length = 64
  · rw [xgbi15_jdf c i s h]; exact Nat.le_refl _
  · rw [xgbi15_jds c i s h]; simp

theorem xgbi11_rel (a L : Nat) : Jit.relTo a L = BitVec.ofNat 32 L - BitVec.ofNat 32 (a + 4) := by
  unfold Jit.relTo
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofInt]
  omega

theorem xgbi11_byteval (D : BitVec 32) {k : Nat} (hk : k < 4) :
    (D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8 = D.extractLsb' (8 * k) 8 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> bv_decide

theorem xgbi11_cmp32 {k : Nat} (hk : k < 4) :
    (BitVec.ofBool (BitVec.ofNat 32 (8 * (k + 1)) - 32#32 == 0) = 0#1) ↔ k ≠ 3 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide

variable [G : EngineGS]

theorem xgbi11_closeS {j b : Addr} {bs bs' : List Byte} {cap : Nat} (he : bs'.length = bs.length)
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

/-- The patch loops `(start, loop, exit)`. -/
def xgbi11PL : List (BitVec 64 × BitVec 64 × BitVec 64) :=
  [(0x40e337, 0x40e344, 0x40e35c), (0x40deca, 0x40ded7, 0x40deef)]

set_option maxHeartbeats 16000000 in
/-- One byte store of a patch loop: `buf[a + k] = D >> 8k`. -/
theorem xgbi11_cB {E : CoPset} {Φ : Byte → IP} {g : Regs} {j b : Addr} {a k : Nat} {D : BitVec 32}
    {bs : List Byte} {cap : Nat} {a0 L e : BitVec 64} (hL : (a0, L, e) ∈ xgbi11PL)
    (hcfg : Cfg g) (hrip : g .RIP = L) (h0 : (g .GPR)[0]! = BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (hD : gpr32 g 7 = D) (h3 : (g .GPR)[3]! = j)
    (hk : k < 4) (hak : a + k < bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then e else L) ∧
          (g' .GPR)[0]! = BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 7 = D ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hpb Hb K
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (j + 8#64) b]
  simp only [xgbi11PL, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at hL
  rcases hL with ⟨-, hLL, hLe⟩ | ⟨-, hLL, hLe⟩
  all_goals (
  rw [hLL] at hrip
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
  have hr' : f .RIP = if k = 3 then e else L := by
    rw [hrip, hLe, hLL]; by_cases h3 : k = 3
    · rw [if_pos h3, if_neg (by rw [xgbi11_cmp32 hk]; simpa using h3)]; try rfl
    · rw [if_neg h3, if_pos ((xgbi11_cmp32 hk).2 h3)]; try rfl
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
  rw [xgbi11_byteval D hk]
  rw [← ptsN_eq_bytes 8 (j + 8#64) b]
  iapply K $$ %f %⟨hcfg, hr', r0, r1, r7, rk⟩ Hpb Hb)

/-- A whole patch loop: `buf[a .. a + 3] = D`. -/
theorem xgbi11_cP {E : CoPset} {Φ : Byte → IP} {g : Regs} {j b : Addr} {a : Nat} {D : BitVec 32}
    {bs : List Byte} {cap : Nat} {a0 L e : BitVec 64} (hL : (a0, L, e) ∈ xgbi11PL)
    (hcfg : Cfg g) (hrip : g .RIP = L) (h0 : (g .GPR)[0]! = BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (hD : gpr32 g 7 = D) (h3 : (g .GPR)[3]! = j)
    (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = e ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xgbi11Set4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hpb Hb K
  iapply (xgbi11_cB (k := 0) (a := a) (bs := bs) (b := b) hL hcfg hrip (by rw [h0]; rfl) (by rw [h1]; try rfl)
    hD h3 (by omega) (by omega) hc) $$ Hc Hpb Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hpb Hb
  rw [if_neg (by decide)] at p1
  iapply (xgbi11_cB (k := 1) hL c1 p1 a1 b1 d1 (by rw [e1 3 (by omega) (by omega) (by omega) (by omega)]; exact h3)
    (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hpb Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hpb Hb
  rw [if_neg (by decide)] at p2
  iapply (xgbi11_cB (k := 2) hL c2 p2 a2 b2 d2 (by rw [e2 3 (by omega) (by omega) (by omega) (by omega),
      e1 3 (by omega) (by omega) (by omega) (by omega)]; exact h3)
    (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hpb Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hpb Hb
  rw [if_neg (by decide)] at p3
  iapply (xgbi11_cB (k := 3) hL c3 p3 a3 b3 d3 (by rw [e3 3 (by omega) (by omega) (by omega) (by omega),
      e2 3 (by omega) (by omega) (by omega) (by omega), e1 3 (by omega) (by omega) (by omega) (by omega)]; exact h3)
    (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hpb Hb
  iintro %g4 %⟨c4, p4, -, -, -, e4⟩ Hpb Hb
  rw [if_pos rfl] at p4
  rw [show xgbi11Set4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, fun i h0 h1 h2 h6 => by
    rw [e4 i h0 h1 h2 h6, e3 i h0 h1 h2 h6, e2 i h0 h1 h2 h6, e1 i h0 h1 h2 h6]⟩ Hpb
  iexact Hb

section
variable [J : SafeJIT.Sep.JitModel]

set_option maxHeartbeats 16000000 in
/-- A patch loop from its start: `patchHere(nz)` with `rbp = nz`. -/
theorem xgbi11_C {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp j p pmp : Addr} {dq : DFrac} {os : OS}
    {s : Jit.JS} {nz : Nat} {a0 L e : BitVec 64} (hL : (a0, L, e) ∈ xgbi11PL)
    (hR : xgboR sp j 0 f) (hrip : f .RIP = a0) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 nz)
    (hnz : nz + 4 ≤ s.buf.length) :
    ⊢ codeAt 0x40d8d0#64 xgboCode -∗ xgboF sp j p pmp dq os [] s -∗
      (∀ f', ⌜xgboR sp j 0 f' ∧ f' .RIP = e ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xgboF sp j p pmp dq os [] (xgbi11sC nz s) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3⟩ := hR
  unfold xgboF
  iintro #Hc ⟨Hp, Hq, Hos, Hst⟩ K
  ihave ⟨Hb, Kst⟩ := xgbo_xjB $$ Hst
  ihave ⟨%b, %cap, %⟨hcb, hlb⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ Hb
  ihave ⟨%hbc, Bc⟩ := xp_gbuf_len $$ Bc
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (j + 16#64)]
  have hL' := hL
  simp only [xgbi11PL, List.mem_cons, List.mem_nil_iff, _root_.or_false, Prod.mk.injEq] at hL'
  rcases hL' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals (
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
    rw [xgbi11_rel]
    have : BitVec.setWidth 32 (G0[5]! + 4#64) = BitVec.ofNat 32 (nz + 4) := by
      rw [show BitVec.ofNat 32 (nz + 4) = BitVec.ofNat 32 nz + 4#32 by
        apply BitVec.eq_of_toNat_eq; simp, ← h5]; bv_decide
    rw [this]; apply BitVec.eq_of_toNat_eq; simp
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 nz := by
    simp (disch := decide) only [hgpr, gpr32, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h5]; exact xgbi11_sx nz (by omega)
  have r1 : (f .GPR)[1]! = 0#64 := by
    simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 7 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _; rw [hgpr]
    simp (disch := omega) only [vector_set!_getElem!_ne]
  rw [← ptsN_eq_bytes 4 (j + 16#64)]
  iapply (xgbi11_cP (a := nz) hL hcfg hrip r0 r1 t7 (by rw [rk 3 (by omega) (by omega) (by omega)]; exact h3)
    hnz hbc) $$ Hc Hpb Bc
  iintro %g' %⟨c', p', e'⟩ Hpb Bc
  have hk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → (g' .GPR)[i]! = G0[i]! := by
    intro i a b c d e; rw [e' i a b c d, rk i a b e]
  ihave Hb := xgbi11_closeS (j := j) (bs := s.buf) (bs' := xgbi11Set4 s.buf nz (Jit.relTo nz s.buf.length))
    (by simp [xgbi11Set4]) hcb hlb $$ [Hpb Hlen Hcap Bc]
  · iframe Hpb Hlen Hcap Bc
  ihave Hst := Kst $$ Hb
  iapply K $$ %g' %⟨⟨c', by rw [hk 4 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h4,
    by rw [hk 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3⟩, p', hk⟩
  unfold xgbi11sC
  iframe Hp Hq Hos
  iexact Hst)

end

end SafeJIT.X86.Sep
