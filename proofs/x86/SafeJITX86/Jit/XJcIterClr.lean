import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterCase
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Bridges

/-! # One iteration of `jit_compile`'s main loop: clearing the `pc_map` of the operand bytes

`0x40b72d` → `0x40b78c`: `for (i = pc + 1; i < next; i++) pc_map[i] = -1; pc = next;`
(unrolled twice). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

omit G in
theorem xji_m1 : (0xffffffff#32 : BitVec 32) = BitVec.ofInt 32 (-1) := by decide

/-- Entry `i` of an array of `int`s, to be overwritten. -/
theorem xji_ints_set {p : Addr} {ws : List (BitVec 32)} (i : Nat) (h : i < ws.length) :
    bytesAt p rwPerm (xjI32 ws) ⊢ bytesAt (p + BitVec.ofNat 64 (4 * i)) rwPerm (bytesOf 4 ws[i]) ∗
      (∀ w : BitVec 32, bytesAt (p + BitVec.ofNat 64 (4 * i)) rwPerm (bytesOf 4 w) -∗
        bytesAt p rwPerm (xjI32 (ws.set i w))) := by
  have hA : (xjI32 (ws.take i)).length = 4 * i := by rw [xjf_I32_length]; simp; omega
  rw [xjf_I32_split ws i h]
  iintro H
  ihave ⟨HA, HC⟩ := (bytesQ_append _ _ p).1 $$ H
  ihave ⟨HA, HB⟩ := (bytesQ_append _ _ p).1 $$ HA
  rw [hA]
  iframe HB
  iintro %w HB
  have hs : i < (ws.set i w).length := by simp; exact h
  rw [xjf_I32_split (ws.set i w) i hs, List.take_set_of_le (le_refl _), List.drop_set_of_lt (by omega),
    List.getElem_set_self]
  iapply (bytesQ_append _ _ p).2
  have e1 : ∀ x y : BitVec 32, (xjI32 (List.take i ws) ++ bytesOf 4 x).length =
      (xjI32 (List.take i ws) ++ bytesOf 4 y).length := by intro x y; simp
  rw [e1 w ws[i]]
  iframe HC
  iapply (bytesQ_append _ _ p).2
  rw [hA]
  iframe

/-- Clearing the entry `a + j` of the pc map. -/
theorem xji_clr_set {pmp : Addr} {P : List Int} {a j : Nat} (h : a + j < P.length) :
    bytesAt pmp rwPerm (xjI32 ((Jit.xjiClr P a j).map (BitVec.ofInt 32))) ⊢ ∃ w : BitVec 32,
      bytesAt (pmp + BitVec.ofNat 64 (4 * (a + j))) rwPerm (bytesOf 4 w) ∗
      (bytesAt (pmp + BitVec.ofNat 64 (4 * (a + j))) rwPerm (bytesOf 4 0xffffffff#32) -∗
        bytesAt pmp rwPerm (xjI32 ((Jit.xjiClr P a (j + 1)).map (BitVec.ofInt 32)))) := by
  iintro H
  ihave ⟨Hx, K⟩ := xji_ints_set (a + j) (by simp; omega) $$ H
  iexists _
  iframe Hx
  iintro Hy
  ihave R := K $$ %(0xffffffff#32) Hy
  rw [Jit.xjiClr_snoc, List.map_set, xji_m1]
  iexact R

omit G in
theorem xji_jgb (a b : BitVec 32) (ha : a < 0x80000000#32) (hb : b < 0x80000000#32) :
    (BitVec.ofBool (a - b == 0) = 0#1 ∧ BitVec.ofBool (a - b).msb = BitVec.ofBool (a.ssubOverflow b)) ↔
      b < a := by
  bv_decide

omit G in
theorem xji_jg (n k : Nat) (hn : n < 2 ^ 31) (hk : k < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 n - BitVec.ofNat 32 k == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 n - BitVec.ofNat 32 k).msb =
        BitVec.ofBool ((BitVec.ofNat 32 n).ssubOverflow (BitVec.ofNat 32 k))) ↔ k < n := by
  rw [xji_jgb _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.lt_def]
  simp only [BitVec.toNat_ofNat]; omega

set_option hygiene false in
macro "xji_side" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp)).canonical)
  | (simpa using hdat.readable hfit rfl (off := 0) (by simp))
  | (simpa using hdat.writable hfit rfl (off := 0) (by simp))
  | exact writes_store _
  | exact hdat.loadW hfit
  | exact hdat.store (by simp) (by decide) _)

variable [HG : HeapGS]

def xjiLpCode : List Byte := [0xc7, 0x04, 0x99, 0xff, 0xff, 0xff, 0xff, 0xc7, 0x44, 0x99, 0x04, 0xff, 0xff, 0xff, 0xff, 0x48,
   0x83, 0xc3, 0x02, 0x41, 0x39, 0xdc, 0x7f, 0xe8, 0x44, 0x89, 0x24, 0x24]

omit HG in
set_option maxHeartbeats 4000000 in
/-- The unrolled loop at `0x40b770`, from entry `k` (an even number of entries to go). -/
theorem xji_clr_loop {E : CoPset} {Φ : Byte → IP} {pmp : Addr} {P : List Int} {a nx : Nat}
    (hnx : nx ≤ P.length) (hL : P.length < 2 ^ 30) :
    ∀ m k g, nx - k ≤ 2 * m → a ≤ k → k + 2 ≤ nx → (nx - k) % 2 = 0 → Cfg g → g .RIP = 0x40b770#64 →
      (g .GPR)[1]! = pmp → (g .GPR)[3]! = BitVec.ofNat 64 k → (g .GPR)[12]! = BitVec.ofNat 64 nx →
    ⊢ codeAt 0x40b770#64 xjiLpCode -∗
      bytesAt pmp rwPerm (xjI32 ((Jit.xjiClr P a (k - a)).map (BitVec.ofInt 32))) -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40b788#64 ∧ ∀ i, i ≠ 3 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        bytesAt pmp rwPerm (xjI32 ((Jit.xjiClr P a (nx - a)).map (BitVec.ofInt 32))) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro m
  induction m with
  | zero => intro k g hm _ hk; omega
  | succ m ih =>
  intro k g hm hak hk hev hcfg hrip h1 h3 h12
  iintro #Hc Hp K
  generalize hG : g .GPR = Gr at *
  have hk60 : k + 1 < 2 ^ 30 := by omega
  ihave ⟨%w, Hx, Kx⟩ := xji_clr_set (P := P) (a := a) (j := k - a) (by omega) $$ Hp
  have ha : pmp + BitVec.ofNat 64 (4 * (a + (k - a))) = Gr[1]! + Gr[3]! <<< 2#2 := by
    rw [h1, h3]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
  rw [ha]
  obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
  xstep Hc with Hx writes (bytesOf 4 w1)
  all_goals try xji_side
  all_goals try (subst hw1; xji_side)
  ihave Hp := Kx $$ [Hx]
  · subst hw1; iexact Hx
  ihave ⟨%w', Hx, Kx⟩ := xji_clr_set (P := P) (a := a) (j := k - a + 1) (by omega) $$ Hp
  have ha2 : pmp + BitVec.ofNat 64 (4 * (a + (k - a + 1))) = Gr[1]! + Gr[3]! <<< 2#2 + 4#64 := by
    rw [h1, h3]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
  rw [ha2]
  xstep Hc with Hx writes (bytesOf 4 w1)
  all_goals try (subst hw1; xji_side)
  ihave Hp := Kx $$ [Hx]
  · subst hw1; iexact Hx
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have hg32 : ((Gr[3]! + 2#64).setWidth 32 : BitVec 32) = BitVec.ofNat 32 (k + 2) := by
    rw [h3]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have hn32 : (Gr[12]!.setWidth 32 : BitVec 32) = BitVec.ofNat 32 nx := by
    rw [h12]; apply BitVec.eq_of_toNat_eq; simp; try omega
  simp (disch := decide) only [gpr32, e1, vector_set!_getElem!_self, vector_set!_getElem!_ne, hg32, hn32] at hzf hsf hof
  xstep Hc
  have hk2 : k - a + 1 + 1 = k + 2 - a := by omega
  rw [hk2]
  have hreg : ∀ i, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi)]
  have hj := xji_jg nx (k + 2) (by omega) (by omega)
  split at hrip
  · rename_i hc; have hc := hj.1 hc
    iapply ih (k + 2) f (by omega) (by omega) (by omega) (by omega) hcfg hrip
      (by rw [hreg 1 (by decide), h1]) (by rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), h3]; apply BitVec.eq_of_toNat_eq; simp; try omega)
      (by rw [hreg 12 (by decide), h12]) $$ Hc Hp
    iintro %g' %⟨hc', hr', hi'⟩ Hq
    iapply K $$ %g' %⟨hc', hr', fun i hi => by rw [hi' i hi, hreg i hi]⟩ Hq
  · rename_i hc; have hc := mt hj.2 hc
    have : k + 2 = nx := by omega
    rw [this]
    iapply K $$ %f %⟨hcfg, hrip, hreg⟩ Hp

omit HG in
theorem xji_lp_code : textCode ⊢ codeAt 0x40b770#64 xjiLpCode := textCode_code (by decide +kernel)

omit HG in
set_option maxHeartbeats 4000000 in
/-- `pc = next` at `0x40b788`. -/
theorem xji_clr_end {E : CoPset} {Φ : Byte → IP} {S : Addr} {pc nx : Nat}
    (f : Regs) (hcfg : Cfg f) (hrip : f .RIP = 0x40b788#64) (h4 : (f .GPR)[4]! = S)
    (h12 : (f .GPR)[12]! = BitVec.ofNat 64 nx) :
    ⊢ codeAt 0x40b650#64 xjiHdCode -∗ xjcPc S pc -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40b78c#64 ∧ g' .GPR = f .GPR⌝ -∗ xjcPc S nx -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hpc K
  unfold xjcPc
  icases Hpc with ⟨Hp, Ha⟩
  generalize hG : f .GPR = Gr at *
  rw [ptsN_eq_bytes 4 S (BitVec.ofNat 32 pc)]
  subst h4
  have hn : gpr32 f 12 = BitVec.ofNat 32 nx := by
    simp only [gpr32, hG, h12]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hp writes (bytesOf 4 (BitVec.ofNat 32 nx))
  all_goals try xji_side
  all_goals try (rw [hn]; xji_side)
  rw [ptsN_eq_bytes 4 _ (BitVec.ofNat 32 nx)]
  iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]; try exact hG⟩ [Hp Ha]
  isplitl [Hp]
  · iexact Hp
  · iexact Ha

omit G HG in
theorem xji_jge (n k : Nat) (hn : n < 2 ^ 31) (hk : k < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 k - BitVec.ofNat 32 n).msb =
        BitVec.ofBool ((BitVec.ofNat 32 k).ssubOverflow (BitVec.ofNat 32 n))) ↔ n ≤ k := by
  have h := xji_jg k n hk hn
  have hb : ∀ a b : BitVec 32, a < 0x80000000#32 → b < 0x80000000#32 →
      ((BitVec.ofBool (a - b).msb = BitVec.ofBool (a.ssubOverflow b)) ↔ b ≤ a) := by
    intro a b; bv_decide
  rw [hb _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.le_def]
  simp only [BitVec.toNat_ofNat]; omega

omit G HG in
theorem xji_jle (n k : Nat) (hn : n < 2 ^ 31) (hk : k < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 n - BitVec.ofNat 32 k == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 n - BitVec.ofNat 32 k).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 n).ssubOverflow (BitVec.ofNat 32 k))) ↔ n ≤ k := by
  have hb : ∀ a b : BitVec 32, a < 0x80000000#32 → b < 0x80000000#32 →
      ((BitVec.ofBool (a - b == 0) = 1#1 ∨ BitVec.ofBool (a - b).msb ≠ BitVec.ofBool (a.ssubOverflow b)) ↔
        a ≤ b) := by
    intro a b; bv_decide
  rw [hb _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega), BitVec.le_def]
  simp only [BitVec.toNat_ofNat]; omega

omit G HG in
theorem xji_par (k n : Nat) (hk : k < n) (_hn : n < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      ((~~~(BitVec.ofNat 64 k)).setWidth 32 + BitVec.ofNat 32 n))) &&& 1#32) =
      BitVec.ofNat 32 ((n - (k + 1)) % 2) := by
  have hb : ∀ a : BitVec 64, ∀ b : BitVec 32,
      BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
        ((~~~a).setWidth 32 + b))) &&& 1#32) = (b - a.setWidth 32 - 1#32) &&& 1#32 := by
    intro a b; bv_decide
  rw [hb]
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofNat 32 n - (BitVec.ofNat 64 k).setWidth 32 - 1#32) = BitVec.ofNat 32 (n - (k + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  rw [e, BitVec.toNat_and]; simp [Nat.and_one_is_mod]; omega

omit HG in
set_option maxHeartbeats 4000000 in
/-- `0x40b72d` → `0x40b78c`: clearing the pc map entries `pc + 1 .. nx - 1` and setting `pc = nx`. -/
theorem xji_clr {E : CoPset} {Φ : Byte → IP} {S pmp : Addr} {P : List Int} {pc nx : Nat}
    (hnx : nx ≤ P.length) (hL : P.length < 2 ^ 30) (hpn : pc < nx)
    (g : Regs) (hcfg : Cfg g) (hrip : g .RIP = 0x40b72d#64) (h4 : (g .GPR)[4]! = S)
    (h1 : (g .GPR)[1]! = pmp) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 nx) :
    ⊢ codeAt 0x40b650#64 xjiHdCode -∗ codeAt 0x40b770#64 xjiLpCode -∗ xjcPc S pc -∗
      bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40b78c#64 ∧ ∀ i, i ≠ 0 → i ≠ 3 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        xjcPc S nx -∗ bytesAt pmp rwPerm (xjI32 ((Jit.xjiClr P (pc + 1) (nx - (pc + 1))).map (BitVec.ofInt 32))) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hl Hpc Hp K
  generalize hG : g .GPR = Gr at *
  unfold xjcPc
  icases Hpc with ⟨Hs, Ha⟩
  rw [ptsN_eq_bytes 4 S (BitVec.ofNat 32 pc)]
  subst h4
  xstep Hc with Hs (v := BitVec.ofNat 32 pc)
  all_goals try xji_side
  all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  have t0 : gpr32 f 0 = BitVec.ofNat 32 pc := by simp [gpr32, hgpr]
  xstep Hc
  have u0 : gpr32 f 0 = BitVec.ofNat 32 (pc + 1) := by
    conv => lhs; unfold gpr32
    simp only [hgpr, t0, vector_set!_getElem!_self _ _ _ (by decide : 0 < 16)]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have u12 : gpr32 f 12 = BitVec.ofNat 32 nx := by
    simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, h12]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  have hreg0 : ∀ i, i ≠ 0 → (f .GPR)[i]! = Gr[i]! := fun i hi => by
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi)]
  simp only [u0, u12] at hrip
  have hj := xji_jge nx (pc + 1) (by omega) (by omega)
  split at hrip
  · rename_i hc; have hc := hj.1 hc
    have : nx - (pc + 1) = 0 := by omega
    rw [this]
    iapply xji_clr_end f hcfg hrip (hreg0 4 (by decide)) (by rw [hreg0 12 (by decide), h12]) $$ Hc [Hs Ha]
    · unfold xjcPc; rw [ptsN_eq_bytes 4 _ (BitVec.ofNat 32 pc)]
      isplitl [Hs]
      · iexact Hs
      · iexact Ha
    iintro %g' %⟨hc', hr', he'⟩ Hq
    unfold xjcPc
    iapply K $$ %g' %⟨hc', hr', fun i h0 _ => by rw [he', hreg0 i h0]⟩ Hq
    simp only [Jit.xjiClr]
    iexact Hp
  rename_i hc; have hc := mt hj.2 hc
  have k1 : (f .GPR)[1]! = pmp := by rw [hreg0 1 (by decide), h1]
  have k3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by rw [hreg0 3 (by decide), h3]
  have k12 : (f .GPR)[12]! = BitVec.ofNat 64 nx := by rw [hreg0 12 (by decide), h12]
  clear hgpr t0 u0 u12 hj
  generalize hG2 : f .GPR = Gr2 at k1 k3 k12 hreg0
  xstep Hc
  have hs := xji_clr_set (pmp := pmp) (P := P) (a := pc + 1) (j := 0) (by omega)
  rw [show Jit.xjiClr P (pc + 1) 0 = P from rfl] at hs
  ihave ⟨%w, Hx, Kx⟩ := hs $$ Hp
  have ha : pmp + BitVec.ofNat 64 (4 * (pc + 1 + 0)) = Gr2[1]! + Gr2[3]! <<< 2#2 := by
    rw [k1, k3]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
  rw [ha]
  obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
  xstep Hc with Hx writes (bytesOf 4 w1)
  all_goals try xji_side
  all_goals try (subst hw1; xji_side)
  ihave Hp := Kx $$ [Hx]
  · subst hw1; iexact Hx
  xstep Hc
  xstep Hc
  have v0 : (f .GPR)[0]! = ~~~(BitVec.ofNat 64 (pc + 1)) := by
    rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), k3]
  have v12 : (f .GPR)[12]! = BitVec.ofNat 64 nx := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k12]
  xstep Hc
  have w0 : (f .GPR)[0]! = BitVec.setWidth 64 ((~~~(BitVec.ofNat 64 (pc + 1))).setWidth 32 + BitVec.ofNat 32 nx) := by
    rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide)]; unfold gpr32; rw [v0, v12]
    congr 2; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  have eA := hgpr
  have x0 : gpr32 f 0 = BitVec.ofNat 32 ((nx - (pc + 2)) % 2) := by
    unfold gpr32; rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide)]; unfold gpr32; rw [w0]
    exact xji_par _ _ (by omega) (by omega)
  have x3 : gpr32 f 3 = BitVec.ofNat 32 (pc + 2) := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k3]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have x12 : gpr32 f 12 = BitVec.ofNat 32 nx := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, k12]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  simp only [x3, x12] at hrip
  have hr2 : ∀ i, i ≠ 0 → i ≠ 3 → (f .GPR)[i]! = Gr[i]! := fun i h0 h3 => by
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h3),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), hreg0 i h0]
  have hl := xji_jle nx (pc + 2) (by omega) (by omega)
  split at hrip
  · rename_i hc2; have hc2 := hl.1 hc2
    have : nx - (pc + 1) = 0 + 1 := by omega
    rw [this]
    iapply xji_clr_end f hcfg hrip (by rw [hr2 4 (by decide) (by decide)]) (by rw [hr2 12 (by decide) (by decide), h12]) $$ Hc [Hs Ha]
    · unfold xjcPc; rw [ptsN_eq_bytes 4 _ (BitVec.ofNat 32 pc)]
      isplitl [Hs]
      · iexact Hs
      · iexact Ha
    iintro %g' %⟨hc', hr', he'⟩ Hq
    unfold xjcPc
    iapply K $$ %g' %⟨hc', hr', fun i h0 h3 => by rw [he', hr2 i h0 h3]⟩ Hq Hp
  rename_i hc2; have hc2 := mt hl.2 hc2
  have y0 : gpr32 f 0 = BitVec.ofNat 32 ((nx - (pc + 2)) % 2) := by
    unfold gpr32 at x0 ⊢; rw [hgpr, ← eA]; exact x0
  have y3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k3]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  rw [y0] at hrip
  have y3' : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, k3]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have hr3 : ∀ i, i ≠ 0 → i ≠ 3 → (f .GPR)[i]! = Gr[i]! := fun i h0 h3 => by
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h3),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), hreg0 i h0]
  have hp1 : Jit.xjiClr P (pc + 1) (0 + 1) = Jit.xjiClr P (pc + 1) (pc + 2 - (pc + 1)) := by
    rw [show pc + 2 - (pc + 1) = 0 + 1 by omega]
  rw [hp1]
  split at hrip
  · rename_i hz
    have hev : (nx - (pc + 2)) % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (nx - (pc + 2)) with h | h
      · exact h
      · rw [h] at hz; exact absurd hz (by decide)
    iapply xji_clr_loop (pmp := pmp) (P := P) (a := pc + 1) (nx := nx) hnx hL nx (pc + 2) f (by omega) (by omega)
      (by omega) hev hcfg hrip (by rw [hr3 1 (by decide) (by decide), h1]) y3' (by rw [hr3 12 (by decide) (by decide), h12])
      $$ Hl Hp
    iintro %g1 %⟨hc1, hr1, he1⟩ Hp
    iapply xji_clr_end g1 hc1 hr1 (by rw [he1 4 (by decide), hr3 4 (by decide) (by decide)])
      (by rw [he1 12 (by decide), hr3 12 (by decide) (by decide), h12]) $$ Hc [Hs Ha]
    · unfold xjcPc; rw [ptsN_eq_bytes 4 _ (BitVec.ofNat 32 pc)]
      isplitl [Hs]
      · iexact Hs
      · iexact Ha
    iintro %g' %⟨hc', hr', he'⟩ Hq
    unfold xjcPc
    iapply K $$ %g' %⟨hc', hr', fun i h0 h3 => by rw [he', he1 i h3, hr3 i h0 h3]⟩ Hq Hp
  rename_i hz
  have hod : (nx - (pc + 2)) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (nx - (pc + 2)) with h | h
    · rw [h] at hz; exact absurd (by decide) hz
    · exact h
  have z1 : (f .GPR)[1]! = pmp := by rw [hr3 1 (by decide) (by decide), h1]
  have z12 : (f .GPR)[12]! = BitVec.ofNat 64 nx := by rw [hr3 12 (by decide) (by decide), h12]
  clear hgpr hr2 eA x0 x3 x12 y0 y3 v0 v12 w0
  generalize hG3 : f .GPR = Gr3 at z1 z12 y3' hr3
  have hs := xji_clr_set (pmp := pmp) (P := P) (a := pc + 1) (j := pc + 2 - (pc + 1)) (by omega)
  ihave ⟨%w2, Hx, Kx⟩ := hs $$ Hp
  have ha3 : pmp + BitVec.ofNat 64 (4 * (pc + 1 + (pc + 2 - (pc + 1)))) = Gr3[1]! + Gr3[3]! <<< 2#2 := by
    rw [z1, y3']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
  rw [ha3]
  xstep Hc with Hx writes (bytesOf 4 w1)
  all_goals try xji_side
  all_goals try (subst hw1; xji_side)
  ihave Hp := Kx $$ [Hx]
  · subst hw1; iexact Hx
  xstep Hc
  have q3 : gpr32 f 3 = BitVec.ofNat 32 (pc + 3) := by
    unfold gpr32; rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), y3']
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have q12 : gpr32 f 12 = BitVec.ofNat 32 nx := by
    unfold gpr32; rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by decide), z12]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have q3' : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 3) := by
    rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), y3']
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have hr4 : ∀ i, i ≠ 0 → i ≠ 3 → (f .GPR)[i]! = Gr[i]! := fun i h0 h3 => by
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h3), hr3 i h0 h3]
  have eB := hgpr
  xstep Hc
  xstep Hc
  simp only [q3, q12] at hrip
  have hr5 : ∀ i, i ≠ 0 → i ≠ 3 → (f .GPR)[i]! = Gr[i]! := fun i h0 h3 => by rw [hgpr, ← eB]; exact hr4 i h0 h3
  have q3'' : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 3) := by rw [hgpr, ← eB]; exact q3'
  have hp2 : Jit.xjiClr P (pc + 1) (pc + 2 - (pc + 1) + 1) = Jit.xjiClr P (pc + 1) (pc + 3 - (pc + 1)) := by
    rw [show pc + 3 - (pc + 1) = pc + 2 - (pc + 1) + 1 by omega]
  rw [hp2]
  have hl3 := xji_jle nx (pc + 3) (by omega) (by omega)
  split at hrip
  · rename_i hc3; have hc3 := hl3.1 hc3
    have : nx - (pc + 1) = pc + 3 - (pc + 1) := by omega
    rw [this]
    iapply xji_clr_end f hcfg hrip (by rw [hr5 4 (by decide) (by decide)]) (by rw [hr5 12 (by decide) (by decide), h12]) $$ Hc [Hs Ha]
    · unfold xjcPc; rw [ptsN_eq_bytes 4 _ (BitVec.ofNat 32 pc)]
      isplitl [Hs]
      · iexact Hs
      · iexact Ha
    iintro %g' %⟨hc', hr', he'⟩ Hq
    unfold xjcPc
    iapply K $$ %g' %⟨hc', hr', fun i h0 h3 => by rw [he', hr5 i h0 h3]⟩ Hq Hp
  rename_i hc3; have hc3 := mt hl3.2 hc3
  xstep Hc
  have hr6 : ∀ i, i ≠ 0 → i ≠ 3 → (f .GPR)[i]! = Gr[i]! := fun i h0 h3 => by
    rw [hgpr, ← eB]; exact hr4 i h0 h3
  have q36 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 3) := by rw [hgpr, ← eB]; exact q3'
  iapply xji_clr_loop (pmp := pmp) (P := P) (a := pc + 1) (nx := nx) hnx hL nx (pc + 3) f (by omega) (by omega)
    (by omega) (by omega) hcfg hrip (by rw [hr6 1 (by decide) (by decide), h1]) q36 (by rw [hr6 12 (by decide) (by decide), h12])
    $$ Hl Hp
  iintro %g1 %⟨hc1, hr1, he1⟩ Hp
  iapply xji_clr_end g1 hc1 hr1 (by rw [he1 4 (by decide), hr6 4 (by decide) (by decide)])
    (by rw [he1 12 (by decide), hr6 12 (by decide) (by decide), h12]) $$ Hc [Hs Ha]
  · unfold xjcPc; rw [ptsN_eq_bytes 4 _ (BitVec.ofNat 32 pc)]
    isplitl [Hs]
    · iexact Hs
    · iexact Ha
  iintro %g' %⟨hc', hr', he'⟩ Hq
  unfold xjcPc
  iapply K $$ %g' %⟨hc', hr', fun i h0 h3 => by rw [he', he1 i h3, hr6 i h0 h3]⟩ Hq Hp

end SafeJIT.X86.Sep
