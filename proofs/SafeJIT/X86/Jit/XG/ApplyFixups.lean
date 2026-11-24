import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr
import SafeJIT.X86.Jit.Intf.XGenTop
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.CompState
import SafeJIT.X86.Sep.BignumLemmas
import SafeJIT.Sep.Model.CompOps
import SafeJIT.Sep.Model.CompStmtE

/-! `apply_fixups` (`src/x86_64/jit.c`): proof of `apply_fixups_spec` (a leaf: a loop over the
fixups, each either setting `failed` or patching four bytes of the code). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `apply_fixups`, `0x40bcd0`–`0x40bd35`. -/
def xafCode : List Byte :=
  [0x8b, 0x47, 0x28, 0x85, 0xc0, 0x7e, 0x5d, 0x31, 0xf6, 0xeb, 0x15, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0xc6, 0x87, 0x58, 0x01, 0x00, 0x00, 0x01, 0x48, 0x83, 0xc6, 0x01, 0x39, 0x77, 0x28, 0x7e, 0x44,
   0x48, 0x8b, 0x47, 0x20, 0x48, 0x8b, 0x57, 0x18, 0x48, 0x8d, 0x04, 0xf0, 0x48, 0x63, 0x48, 0x04,
   0x8b, 0x14, 0x8a, 0x85, 0xd2, 0x78, 0xd9, 0x48, 0x63, 0x00, 0x8d, 0x48, 0x04, 0x29, 0xca, 0x31,
   0xc9, 0x4c, 0x8b, 0x47, 0x08, 0x41, 0x89, 0xd1, 0x41, 0xd3, 0xe9, 0x83, 0xc1, 0x08, 0x45, 0x88,
   0x0c, 0x00, 0x48, 0x83, 0xc0, 0x01, 0x83, 0xf9, 0x20, 0x75, 0xe6, 0x48, 0x83, 0xc6, 0x01, 0x39,
   0x77, 0x28, 0x7f, 0xbc, 0xc3]

variable [G : EngineGS]

theorem xafCode_code : textCode ⊢ codeAt 0x40bcd0#64 xafCode := textCode_code (by decide +kernel)

/-- `patch_to`'s four byte stores. -/
def xafSet4 (bs : List Byte) (a : Nat) (w : BitVec 32) : List Byte :=
  (((bs.set a (w.extractLsb' 0 8)).set (a + 1) (w.extractLsb' 8 8)).set (a + 2) (w.extractLsb' 16 8)).set
    (a + 3) (w.extractLsb' 24 8)

omit G in
theorem xaf_I32_split (ws : List (BitVec 32)) (i : Nat) (h : i < ws.length) :
    xjI32 ws = xjI32 (ws.take i) ++ bytesOf 4 ws[i] ++ xjI32 (ws.drop (i + 1)) :=
  intsBytes_split ws i h

omit G in
theorem xaf_I32_length (ws : List (BitVec 32)) : (xjI32 ws).length = 4 * ws.length := intsBytes_length ws

/-- Entry `i` of an array of `int`s. -/
theorem xaf_ints_get {p : Addr} {ws : List (BitVec 32)} (i : Nat) (h : i < ws.length) :
    bytesAt p rwPerm (xjI32 ws) ⊢ ptsN (p + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 ws[i] ∗
      (ptsN (p + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 ws[i] -∗ bytesAt p rwPerm (xjI32 ws)) := by
  have hA : (xjI32 (ws.take i)).length = 4 * i := by rw [xaf_I32_length]; simp; omega
  rw [xaf_I32_split ws i h]
  iintro H
  ihave ⟨HA, HC⟩ := (bytesQ_append _ _ p).1 $$ H
  ihave ⟨HA, HB⟩ := (bytesQ_append _ _ p).1 $$ HA
  rw [hA, ptsN_eq_bytes]
  iframe HB
  iintro HB
  iapply (bytesQ_append _ _ p).2
  iframe HC
  iapply (bytesQ_append _ _ p).2
  rw [hA]
  iframe

omit G in
theorem xaf_msb {v : Int} (hv : -2 ^ 31 ≤ v ∧ v < 2 ^ 31) :
    (BitVec.ofInt 32 v).msb = decide (v < 0) := by
  rw [BitVec.msb_eq_toInt, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by simp; omega) (by simp; omega)]

omit G in
theorem xaf_fixW_cons (A B : List (Nat × Nat)) (a t : Nat) :
    xjI32 (xjFixW (A ++ (a, t) :: B)) = xjI32 (xjFixW A) ++
      (bytesOf 4 (BitVec.ofNat 32 a) ++ (bytesOf 4 (BitVec.ofNat 32 t) ++ xjI32 (xjFixW B))) := by
  simp [xjI32, xjFixW, List.flatMap_append]

omit G in
theorem xaf_fixW_length (A : List (Nat × Nat)) : (xjI32 (xjFixW A)).length = 8 * A.length := by
  rw [xaf_I32_length]
  induction A with
  | nil => rfl
  | cons x A ih => simp only [xjFixW, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega

/-- The fixup entry after `A`. -/
theorem xaf_fix_get {fx : Addr} (A B : List (Nat × Nat)) (a t : Nat) :
    bytesAt fx rwPerm (xjI32 (xjFixW (A ++ (a, t) :: B))) ⊢
      ptsN (fx + BitVec.ofNat 64 (8 * A.length)) (.own 1) rwPerm 4 (BitVec.ofNat 32 a) ∗
      ptsN (fx + BitVec.ofNat 64 (8 * A.length) + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t) ∗
      (ptsN (fx + BitVec.ofNat 64 (8 * A.length)) (.own 1) rwPerm 4 (BitVec.ofNat 32 a) -∗
        ptsN (fx + BitVec.ofNat 64 (8 * A.length) + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t) -∗
        bytesAt fx rwPerm (xjI32 (xjFixW (A ++ (a, t) :: B)))) := by
  rw [xaf_fixW_cons]
  iintro H
  ihave ⟨HA, HC⟩ := (bytesQ_append _ _ fx).1 $$ H
  ihave ⟨HB, HC⟩ := (bytesQ_append _ _ _).1 $$ HC
  ihave ⟨HC, HD⟩ := (bytesQ_append _ _ _).1 $$ HC
  rw [xaf_fixW_length, ptsN_eq_bytes, ptsN_eq_bytes]
  simp only [bytesOf_length]
  iframe HB
  isplitl [HC]
  · iexact HC
  iintro HB HC
  iapply (bytesQ_append _ _ fx).2
  rw [xaf_fixW_length]
  iframe HA
  iapply (bytesQ_append _ _ _).2
  simp only [bytesOf_length]
  iframe HB
  iapply (bytesQ_append _ _ _).2
  simp only [bytesOf_length]
  iframe

omit G in
theorem xaf_modify (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (modify g : Jit.JM Unit) i s = ((), g s) := rfl

omit G in
theorem xaf_ite {α} (c : Prop) [Decidable c] (a b : Jit.JM α) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (if c then a else b) i s = if c then Jit.jexec a i s else Jit.jexec b i s := by split <;> rfl

omit G in
theorem xaf_gen_cons (i : Jit.JIn) (s : Jit.JS) (a t : Nat) (R : List (Nat × Nat)) {v : Int}
    (hv : s.pcMap.getD t (-1) = v) :
    (Jit.jexec (Jit.genFixups ((a, t) :: R)) i s).2 = (Jit.jexec (Jit.genFixups R) i
      (if v < 0 then { s with failed := true } else { s with buf := xafSet4 s.buf a (Jit.relTo a v.toNat) })).2 := by
  simp only [Jit.genFixups, Jit.jexec_bind, Jit.jexec_get, xaf_ite, hv]
  by_cases hneg : v < 0
  · simp only [if_pos hneg, Jit.fail, xaf_modify]
  · simp only [if_neg hneg, Jit.patchTo, xaf_modify]; rfl

omit G in
theorem xaf_le_bv (x y : BitVec 32) (hx : x < 0x80000000#32) (hy : y < 0x80000000#32) :
    (BitVec.ofBool (x - y == 0) = 1#1 ∨ BitVec.ofBool (x - y).msb ≠ BitVec.ofBool (x.ssubOverflow y)) ↔
      x ≤ y := by
  bv_decide

omit G in
theorem xaf_le {N m : Nat} (hN : N < 2 ^ 31) (hm : m < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 N - BitVec.ofNat 32 m == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 N - BitVec.ofNat 32 m).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 N).ssubOverflow (BitVec.ofNat 32 m))) ↔ N ≤ m := by
  rw [xaf_le_bv _ _ (by apply BitVec.lt_def.2; simp; omega) (by apply BitVec.lt_def.2; simp; omega)]
  rw [BitVec.le_def]; simp; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

omit G in
theorem xaf_gt_bv (x y : BitVec 32) (hx : x < 0x80000000#32) (hy : y < 0x80000000#32) :
    (BitVec.ofBool (x - y == 0) = 0#1 ∧ BitVec.ofBool (x - y).msb = BitVec.ofBool (x.ssubOverflow y)) ↔
      y < x := by
  bv_decide

omit G in
theorem xaf_gt {N m : Nat} (hN : N < 2 ^ 31) (hm : m < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 N - BitVec.ofNat 32 m == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 N - BitVec.ofNat 32 m).msb =
        BitVec.ofBool ((BitVec.ofNat 32 N).ssubOverflow (BitVec.ofNat 32 m))) ↔ m < N := by
  rw [xaf_gt_bv _ _ (by apply BitVec.lt_def.2; simp; omega) (by apply BitVec.lt_def.2; simp; omega)]
  rw [BitVec.lt_def]; simp; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

omit G in
theorem xaf_pos_bv (x : BitVec 32) (hx : x < 0x80000000#32) (h0 : x ≠ 0) :
    ¬(BitVec.ofBool (x == 0) = 1#1 ∨ BitVec.ofBool x.msb ≠ 0) := by
  bv_decide

omit G in
theorem xaf_pos {N : Nat} (hN : N < 2 ^ 31) (h0 : 0 < N) :
    ¬(BitVec.ofBool (BitVec.ofNat 32 N == 0) = 1#1 ∨ BitVec.ofBool (BitVec.ofNat 32 N).msb ≠ 0) := by
  apply xaf_pos_bv
  · apply BitVec.lt_def.2; simp; omega
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega

omit G in
theorem xaf_sw (x : BitVec 32) : BitVec.setWidth 8 (BitVec.setWidth 64 x) = BitVec.setWidth 8 x := by
  bv_decide

omit G in
theorem xaf_byteval (D : BitVec 32) {k : Nat} (hk : k < 4) :
    (D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8 = D.extractLsb' (8 * k) 8 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> bv_decide

omit G in
theorem xaf_cmp32 {k : Nat} (hk : k < 4) :
    (BitVec.ofBool (BitVec.ofNat 32 (8 * (k + 1)) - 32#32 == 0) = 0#1) ↔ k ≠ 3 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide

/-- One byte store of the `rel32` (`0x40bd11`): `buf[a + k] = D >> 8k`. -/
theorem xaf_byte {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b j : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40bd11#64) (h7 : (g .GPR)[7]! = j)
    (h0 : (g .GPR)[0]! = BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (h2 : gpr32 g 2 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40bcd0#64 xafCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x40bd2b#64 else 0x40bd11#64) ∧
          (g' .GPR)[0]! = BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 2 = D ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 8 → i ≠ 9 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Hb K
  simp only [gpr32] at h2
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (j + 8#64)]
  xstep Hc with Hp (v := b)
  all_goals try rw [h7]
  all_goals try pside
  have v2 : gpr32 f 2 = D := by
    rw [← h2]; simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [v2] at hgpr
  have v9 : gpr32 f 9 = D := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [v9, h1] at hgpr
  have c0 : gpr32 f 1 = BitVec.ofNat 32 (8 * k) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h1]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [c0] at hgpr
  have hv8 : BitVec.setWidth 8 (BitVec.setWidth 64 (D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8))) =
      (D.extractLsb' (8 * k) 8 : BitVec (8 * 1)) := by rw [xaf_sw, xaf_byteval D hk]
  ihave ⟨%w, %hadr, Hw, Kb⟩ := gbuf_setB (a + k) hak hc $$ Hb
  rw [ptsN_eq_bytes 1]
  xstep Hc with Hw writes (bytesOf 1 (D.extractLsb' (8 * k) 8 : BitVec (8 * 1)))
  all_goals try (rw [h0])
  all_goals try (rw [hv8])
  all_goals try pside
  ihave Hw := ptsN_of_bytes $$ Hw
  ihave Hb := Kb $$ %_ Hw
  xstep Hc
  have c1 : gpr32 f 1 = BitVec.ofNat 32 (8 * (k + 1)) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  have r1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 (a + (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have r2 : gpr32 f 2 = D := by
    rw [← h2]; simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 8 → i ≠ 9 → (f .GPR)[i]! = G0[i]! := by
    intro i a0 a1 a8 a9; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  simp only [gpr32] at c1 r2
  clear hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc
  xstep Hc
  simp only [gpr32, hF, c1] at hrip
  have hrip' : f .RIP = if k = 3 then 0x40bd2b#64 else 0x40bd11#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_neg (mt (xaf_cmp32 hk).1 (by simpa using h3)), if_pos h3]
    · rw [if_pos ((xaf_cmp32 hk).2 h3), if_neg h3]
  iapply K $$ %f %⟨hcfg, hrip', by rw [hgpr]; exact r0,
    by rw [hgpr]; exact r1, by simp only [gpr32, hgpr]; exact r2,
    fun i a0 a1 a8 a9 => by rw [hgpr]; exact rk i a0 a1 a8 a9⟩ Hp Hb

set_option maxHeartbeats 4000000 in
/-- One fixup `(a, t)` (from the loop head `0x40bcf0`, `i = A.length`): `pc_map[t] = v`; if
`v < 0`, set `failed`, else patch the `rel32` at `a`; then `i++` and the loop test. -/
theorem xaf_iter {E : CoPset} {Φ : Byte → IP} {g : Regs} {A R : List (Nat × Nat)} {a t : Nat} {v : Int}
    {bs : List Byte} {cap : Nat} {P : List Int} {b pmp fx j : Addr} {fl : Bool}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40bcf0#64) (h7 : (g .GPR)[7]! = j)
    (h6 : (g .GPR)[6]! = BitVec.ofNat 64 A.length) (hFl : (A ++ (a, t) :: R).length < 2 ^ 27)
    (ha : a + 4 ≤ bs.length) (hbl : bs.length < 2 ^ 31) (htv : P[t]? = some v) (hv : -2 ^ 31 ≤ v ∧ v < 2 ^ 31)
    (hat : a < 2 ^ 31) (ht : t < 2 ^ 31) (hcap : bs.length ≤ cap) :
    ⊢ codeAt 0x40bcd0#64 xafCode -∗ ptsN (j + 32#64) (.own 1) rwPerm 8 fx -∗
      ptsN (j + 24#64) (.own 1) rwPerm 8 pmp -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (A ++ (a, t) :: R).length) -∗
      bytesAt fx rwPerm (xjI32 (xjFixW (A ++ (a, t) :: R))) -∗
      bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗ gbuf b cap bs -∗ xjFailed j fl -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if R = [] then 0x40bd34#64 else 0x40bcf0#64) ∧
          (g' .GPR)[7]! = j ∧ (g' .GPR)[6]! = BitVec.ofNat 64 (A.length + 1) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 8 → i ≠ 9 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 32#64) (.own 1) rwPerm 8 fx -∗
        ptsN (j + 24#64) (.own 1) rwPerm 8 pmp -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (A ++ (a, t) :: R).length) -∗
        bytesAt fx rwPerm (xjI32 (xjFixW (A ++ (a, t) :: R))) -∗
        bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
        gbuf b cap (if v < 0 then bs else xafSet4 bs a (Jit.relTo a v.toNat)) -∗
        xjFailed j (if v < 0 then true else fl) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hfx Hpm Hb8 Hn Hf Hp Hb Hfl K
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (j + 32#64)]
  xstep Hc with Hfx (v := fx)
  all_goals try rw [h7]
  all_goals try pside
  rw [ptsN_eq_bytes 8 (j + 24#64)]
  xstep Hc with Hpm (v := pmp)
  all_goals try rw [h7]
  all_goals try pside
  xstep Hc
  ihave ⟨Ha, Ht, Kf⟩ := xaf_fix_get A R a t $$ Hf
  rw [ptsN_eq_bytes 4 (fx + _ + 4#64)]
  have hFA : 8 * A.length < 2 ^ 31 := by simp at hFl; omega
  have hadrF : fx + G0[6]! <<< 3#2 = fx + BitVec.ofNat 64 (8 * A.length) := by
    rw [h6]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  xstep Hc with Ht (v := BitVec.ofNat 32 t)
  all_goals try rw [hadrF]
  all_goals try pside
  have hti : t < (P.map (BitVec.ofInt 32)).length := by
    simp; exact (List.getElem?_eq_some_iff.1 htv).1
  have hvt : (P.map (BitVec.ofInt 32))[t] = BitVec.ofInt 32 v := by
    simp [List.getElem_map]; rw [(List.getElem?_eq_some_iff.1 htv).2]
  ihave ⟨Hv, Kp⟩ := xaf_ints_get t hti $$ Hp
  rw [hvt, ptsN_eq_bytes 4 (pmp + _)]
  have hadrP : pmp + BitVec.signExtend 64 (BitVec.ofNat 32 t) <<< 2#2 = pmp + BitVec.ofNat 64 (4 * t) := by
    rw [cs_sext_ofNat ht]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  xstep Hc with Hv (v := BitVec.ofInt 32 v)
  all_goals try rw [hadrP]
  all_goals try pside
  have t2 : gpr32 f 2 = BitVec.ofInt 32 v := by simp [gpr32, hgpr]
  xstep Hc
  xstep Hc
  rw [t2, xaf_msb hv] at hrip
  ihave Hp := Kp $$ Hv
  have r6 : (f .GPR)[6]! = BitVec.ofNat 64 A.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  have r7 : (f .GPR)[7]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  by_cases hneg : v < 0
  · rw [if_pos (by simp [hneg])] at hrip
    unfold xjFailed
    obtain ⟨w, hw⟩ : ∃ w : BitVec (8 * 1), (if fl = true then (1 : BitVec (8 * 1)) else 0) = w := ⟨_, rfl⟩
    rw [hw, ptsN_eq_bytes 1 (j + 344#64)]
    xstep Hc with Hfl writes (bytesOf 1 (1 : BitVec (8 * 1)))
    all_goals try rw [h7]
    all_goals try pside
    xstep Hc
    have c6 : gpr32 f 6 = BitVec.ofNat 32 (A.length + 1) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [h6]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega
    have r6 : (f .GPR)[6]! = BitVec.ofNat 64 (A.length + 1) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [h6]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega
    have r7 : (f .GPR)[7]! = j := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
    have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 8 → i ≠ 9 → (f .GPR)[i]! = G0[i]! := by
      intro i _ _ _ _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    simp only [gpr32] at c6
    clear hgpr
    generalize hF : f .GPR = F1 at *
    rw [ptsN_eq_bytes 4 (j + 40#64)]
    xstep Hc with Hn (v := BitVec.ofNat 32 (A ++ (a, t) :: R).length)
    all_goals try rw [r7]
    all_goals try pside
    xstep Hc
    simp only [gpr32, hF, c6] at hrip
    have hr' : f .RIP = if R = [] then 0x40bd34#64 else 0x40bcf0#64 := by
      rw [hrip]; by_cases hR : R = []
      · subst hR; rw [if_pos ((xaf_le (by omega) (by omega)).2 (by simp)), if_pos rfl]
      · rw [if_neg hR, if_neg (mt (xaf_le (by omega) (by omega)).1 ?_)]
        obtain ⟨y, R', rfl⟩ := List.exists_cons_of_ne_nil hR; simp
    ihave Hfl := ptsN_of_bytes $$ Hfl
    rw [← hadrF]
    ihave Hf := Kf $$ Ha Ht
    rw [if_pos hneg, if_pos hneg]
    iapply K $$ %f %⟨hcfg, hr', by rw [hgpr]; exact r7, by rw [hgpr]; exact r6,
      fun i a0 a1 a2 a6 a8 a9 => by rw [hgpr]; exact rk i a0 a1 a2 a6 a8 a9⟩ Hfx Hpm Hb8 Hn Hf Hp Hb
    rw [if_pos rfl]; iexact Hfl
  · rw [if_neg (by simp [hneg])] at hrip
    rw [← hadrF]
    rw [ptsN_eq_bytes 4 (fx + G0[6]! <<< 3#2)]
    xstep Hc with Ha (v := BitVec.ofNat 32 a)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    all_goals try pside
    xstep Hc
    have t1 : gpr32 f 1 = BitVec.ofNat 32 (a + 4) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [cs_sext_ofNat hat]; apply BitVec.eq_of_toNat_eq; simp; try omega
    have t2' : gpr32 f 2 = BitVec.ofInt 32 v := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      simp
    simp only [gpr32] at t1 t2'
    xstep Hc
    xstep Hc
    have q0 : (f .GPR)[0]! = BitVec.ofNat 64 (a + 0) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact cs_sext_ofNat hat
    have q1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * 0) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl
    have q2 : gpr32 f 2 = BitVec.ofInt 32 v - BitVec.ofNat 32 (a + 4) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [t1, t2']; simp
    have q7 : (f .GPR)[7]! = j := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
    have qk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = G0[i]! := by
      intro i _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have hD : BitVec.ofInt 32 v - BitVec.ofNat 32 (a + 4) = Jit.relTo a v.toNat := by
      rw [Jit.relTo, Int.toNat_of_nonneg (by omega)]
      have : BitVec.ofNat 32 (a + 4) = BitVec.ofInt 32 ((a : Int) + 4) := by
        rw [show ((a:Int) + 4) = ((a + 4 : Nat) : Int) by omega, BitVec.ofInt_natCast]
      rw [this]
      apply BitVec.eq_of_toInt_eq
      simp only [BitVec.toInt_sub, BitVec.toInt_ofInt]
      rw [Int.bmod_sub_bmod, Int.sub_bmod_bmod]
    rw [hD] at q2
    generalize Jit.relTo a v.toNat = D at q2 ⊢
    iapply (xaf_byte (k := 0) hcfg hrip q7 q0 q1 q2 (by omega) (by omega) hcap) $$ Hc Hb8 Hb
    iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hb8 Hb
    rw [if_neg (by decide)] at p1
    have q7 : (g1 .GPR)[7]! = j := by rw [e1 7 (by decide) (by decide) (by decide) (by decide), q7]
    iapply (xaf_byte (k := 1) c1 p1 q7 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb8 Hb
    iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hb8 Hb
    rw [if_neg (by decide)] at p2
    have q7 : (g2 .GPR)[7]! = j := by rw [e2 7 (by decide) (by decide) (by decide) (by decide), q7]
    iapply (xaf_byte (k := 2) c2 p2 q7 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb8 Hb
    iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hb8 Hb
    rw [if_neg (by decide)] at p3
    have q7 : (g3 .GPR)[7]! = j := by rw [e3 7 (by decide) (by decide) (by decide) (by decide), q7]
    iapply (xaf_byte (k := 3) c3 p3 q7 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb8 Hb
    iintro %g4 %⟨c4, p4, -, -, -, e4⟩ Hb8 Hb
    rw [if_pos rfl] at p4
    have ek : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 8 → i ≠ 9 → (g4 .GPR)[i]! = G0[i]! := by
      intro i h0 h1 h2 h8 h9
      rw [e4 i h0 h1 h8 h9, e3 i h0 h1 h8 h9, e2 i h0 h1 h8 h9, e1 i h0 h1 h8 h9, qk i h0 h1 h2]
    have s7 : (g4 .GPR)[7]! = j := by rw [ek 7 (by decide) (by decide) (by decide) (by decide) (by decide), h7]
    have s6 : (g4 .GPR)[6]! = BitVec.ofNat 64 A.length := by
      rw [ek 6 (by decide) (by decide) (by decide) (by decide) (by decide), h6]
    clear e1 e2 e3 e4 qk
    generalize hG4 : g4 .GPR = G4 at *
    xstep Hc
    have c6 : gpr32 f 6 = BitVec.ofNat 32 (A.length + 1) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [s6]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega
    have r6 : (f .GPR)[6]! = BitVec.ofNat 64 (A.length + 1) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [s6]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega
    have r7 : (f .GPR)[7]! = j := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact s7
    have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 8 → i ≠ 9 → (f .GPR)[i]! = G0[i]! := by
      intro i _ _ _ _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ek i ‹_› ‹_› ‹_› ‹_› ‹_›
    simp only [gpr32] at c6
    clear hgpr
    generalize hF : f .GPR = F1 at *
    rw [ptsN_eq_bytes 4 (j + 40#64)]
    xstep Hc with Hn (v := BitVec.ofNat 32 (A ++ (a, t) :: R).length)
    all_goals try rw [r7]
    all_goals try pside
    xstep Hc
    simp only [gpr32, hF, c6] at hrip
    have hr' : f .RIP = if R = [] then 0x40bd34#64 else 0x40bcf0#64 := by
      rw [hrip]; by_cases hR : R = []
      · subst hR; rw [if_neg (mt (xaf_gt (by omega) (by omega)).1 (by simp)), if_pos rfl]
      · rw [if_neg hR, if_pos ((xaf_gt (by omega) (by omega)).2 ?_)]
        obtain ⟨y, R', rfl⟩ := List.exists_cons_of_ne_nil hR; simp
    ihave Hf := Kf $$ Ha Ht
    rw [if_neg hneg, if_neg hneg]
    rw [show ∀ D : BitVec 32, ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
        (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
        (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) = xafSet4 bs a D from fun _ => rfl]
    iapply K $$ %f %⟨hcfg, hr', by rw [hgpr]; exact r7, by rw [hgpr]; exact r6,
      fun i a0 a1 a2 a6 a8 a9 => by rw [hgpr]; exact rk i a0 a1 a2 a6 a8 a9⟩ Hfx Hpm Hb8 Hn Hf Hp Hb Hfl
omit G in
theorem xaf_set4_length (bs : List Byte) (a : Nat) (w : BitVec 32) : (xafSet4 bs a w).length = bs.length := by
  simp [xafSet4]

/-- The fixup loop from the fixup `(a, t)` (`i = A.length`) to its exit `0x40bd34`. -/
theorem xaf_loop {E : CoPset} {Φ : Byte → IP} {i : Jit.JIn} {cap : Nat} {P : List Int} {b pmp fx j : Addr}
    (hP : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 31) :
    ∀ (R A : List (Nat × Nat)) (a t : Nat) (s : Jit.JS) (g : Regs),
    (A ++ (a, t) :: R).length < 2 ^ 27 → s.pcMap = P →
    (∀ x ∈ (a, t) :: R, x.1 + 4 ≤ s.buf.length ∧ x.2 < P.length ∧ x.1 < 2 ^ 31 ∧ x.2 < 2 ^ 31) →
    s.buf.length < 2 ^ 31 → s.buf.length ≤ cap →
    Cfg g → g .RIP = 0x40bcf0#64 → (g .GPR)[7]! = j → (g .GPR)[6]! = BitVec.ofNat 64 A.length →
    ⊢ codeAt 0x40bcd0#64 xafCode -∗ ptsN (j + 32#64) (.own 1) rwPerm 8 fx -∗
      ptsN (j + 24#64) (.own 1) rwPerm 8 pmp -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (A ++ (a, t) :: R).length) -∗
      bytesAt fx rwPerm (xjI32 (xjFixW (A ++ (a, t) :: R))) -∗
      bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗ gbuf b cap s.buf -∗ xjFailed j s.failed -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40bd34#64 ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 8 → i ≠ 9 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 32#64) (.own 1) rwPerm 8 fx -∗
        ptsN (j + 24#64) (.own 1) rwPerm 8 pmp -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (A ++ (a, t) :: R).length) -∗
        bytesAt fx rwPerm (xjI32 (xjFixW (A ++ (a, t) :: R))) -∗
        bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
        gbuf b cap (Jit.jexec (Jit.genFixups ((a, t) :: R)) i s).2.buf -∗
        xjFailed j (Jit.jexec (Jit.genFixups ((a, t) :: R)) i s).2.failed -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro R
  induction R with
  | nil =>
    intro A a t s g hFl hsP hR hbl hcap hcfg hrip h7 h6
    iintro #Hc Hfx Hpm Hb8 Hn Hf Hp Hb Hfl K
    obtain ⟨ha4, htl, hat, ht⟩ := hR (a, t) List.mem_cons_self
    obtain ⟨v, htv⟩ : ∃ v, P[t]? = some v := ⟨_, List.getElem?_eq_getElem htl⟩
    have hv : -2 ^ 31 ≤ v ∧ v < 2 ^ 31 := by
      obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 htv; exact hP v (e ▸ List.getElem_mem h)
    have hgetD : s.pcMap.getD t (-1) = v := by simp [hsP, List.getD_eq_getElem?_getD, htv]
    rw [xaf_gen_cons i s a t _ hgetD]
    iapply (xaf_iter (R := []) (fl := s.failed) hcfg hrip h7 h6 hFl ha4 hbl htv hv hat ht hcap) $$
      Hc Hfx Hpm Hb8 Hn Hf Hp Hb Hfl
    iintro %g' %⟨c', p', -, -, k'⟩ Hfx Hpm Hb8 Hn Hf Hp Hb Hfl
    simp only [if_pos rfl] at p'
    have hg : ∀ s : Jit.JS, (Jit.jexec (Jit.genFixups []) i s).2 = s := fun _ => rfl
    rw [hg]
    by_cases hneg : v < 0
    · simp only [if_pos hneg]
      iapply K $$ %g' %⟨c', p', k'⟩ Hfx Hpm Hb8 Hn Hf Hp Hb Hfl
    · simp only [if_neg hneg]
      iapply K $$ %g' %⟨c', p', k'⟩ Hfx Hpm Hb8 Hn Hf Hp Hb Hfl
  | cons y R ih =>
    intro A a t s g hFl hsP hR hbl hcap hcfg hrip h7 h6
    iintro #Hc Hfx Hpm Hb8 Hn Hf Hp Hb Hfl K
    obtain ⟨ha4, htl, hat, ht⟩ := hR (a, t) List.mem_cons_self
    obtain ⟨v, htv⟩ : ∃ v, P[t]? = some v := ⟨_, List.getElem?_eq_getElem htl⟩
    have hv : -2 ^ 31 ≤ v ∧ v < 2 ^ 31 := by
      obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 htv; exact hP v (e ▸ List.getElem_mem h)
    have hgetD : s.pcMap.getD t (-1) = v := by simp [hsP, List.getD_eq_getElem?_getD, htv]
    rw [xaf_gen_cons i s a t _ hgetD]
    generalize hs1 : (if v < 0 then { s with failed := true } else
      { s with buf := xafSet4 s.buf a (Jit.relTo a v.toNat) } : Jit.JS) = s1
    have hs1p : s1.pcMap = P := by subst hs1; split <;> exact hsP
    have hs1b : s1.buf = if v < 0 then s.buf else xafSet4 s.buf a (Jit.relTo a v.toNat) := by
      subst hs1; split <;> rfl
    have hs1f : s1.failed = if v < 0 then true else s.failed := by
      subst hs1; split <;> rfl
    have hs1l : s1.buf.length = s.buf.length := by
      rw [hs1b]; split
      · rfl
      · exact xaf_set4_length _ _ _
    iapply (xaf_iter (R := y :: R) (fl := s.failed) hcfg hrip h7 h6 hFl ha4 hbl htv hv hat ht hcap) $$
      Hc Hfx Hpm Hb8 Hn Hf Hp Hb Hfl
    iintro %g1 %⟨c1, p1, q7, q6, qk⟩ Hfx Hpm Hb8 Hn Hf Hp Hb Hfl
    rw [if_neg (List.cons_ne_nil _ _)] at p1
    rw [← hs1b, ← hs1f]
    obtain ⟨a2, t2⟩ := y
    have hA : A ++ (a, t) :: (a2, t2) :: R = (A ++ [(a, t)]) ++ (a2, t2) :: R := by simp
    rw [hA]
    rw [hA] at hFl
    have := ih (A ++ [(a, t)]) a2 t2 s1 g1 hFl hs1p
      (fun x hx => by rw [hs1l]; exact hR x (List.mem_cons_of_mem _ hx)) (by rw [hs1l]; exact hbl)
      (by rw [hs1l]; exact hcap) c1 p1 q7 (by rw [q6]; simp)
    iapply this $$ Hc Hfx Hpm Hb8 Hn Hf Hp Hb Hfl
    iintro %g' %⟨c', p', qk'⟩ Hfx Hpm Hb8 Hn Hf Hp Hb Hfl
    iapply K $$ %g' %⟨c', p', fun k h0 h1 h2 h6 h8 h9 => by
      rw [qk' k h0 h1 h2 h6 h8 h9, qk k h0 h1 h2 h6 h8 h9]⟩ Hfx Hpm Hb8 Hn Hf Hp Hb Hfl

omit G in
/-- The fixups only change the code (not its length) and `failed`. -/
theorem xaf_shape (i : Jit.JIn) : ∀ (F : List (Nat × Nat)) (s : Jit.JS),
    (Jit.jexec (Jit.genFixups F) i s).2 =
      { s with buf := (Jit.jexec (Jit.genFixups F) i s).2.buf,
               failed := (Jit.jexec (Jit.genFixups F) i s).2.failed } ∧
      (Jit.jexec (Jit.genFixups F) i s).2.buf.length = s.buf.length
  | [], s => ⟨rfl, rfl⟩
  | (a, t) :: F, s => by
    rw [xaf_gen_cons i s a t F rfl]
    split
    · exact ⟨(xaf_shape i F _).1, (xaf_shape i F _).2⟩
    · exact ⟨(xaf_shape i F _).1, (xaf_shape i F _).2.trans (xaf_set4_length _ _ _)⟩

theorem xaf_gbuf_len {p : Addr} {cap : Nat} {bs : List Byte} :
    gbuf p cap bs ⊢ ⌜bs.length ≤ cap⌝ ∗ gbuf p cap bs := by
  unfold gbuf
  iintro ⟨%rest, %hr, Ho⟩
  isplitr
  · ipureintro; exact hr.1
  iexists rest; isplitr; · ipureintro; exact hr
  iexact Ho

theorem xaf_gbuf_open {p : Addr} {cap : Nat} {bs : List Byte} (hne : bs ≠ []) :
    gbuf p cap bs ⊢ bytesAt p rwPerm bs ∗ (bytesAt p rwPerm bs -∗ gbuf p cap bs) := by
  unfold gbuf
  iintro ⟨%rest, %hr, Ho⟩
  have hne' : bs ++ rest ≠ [] := by simp [hne]
  ihave ⟨%hm, Hb, K⟩ := oldBlk_bytes hne' $$ Ho
  ihave ⟨HA, HB⟩ := (bytesQ_append _ _ p).1 $$ Hb
  iframe HA
  iintro HA
  iexists rest; isplitr; · ipureintro; exact hr
  iapply K $$ %(bs ++ rest) %rfl
  iapply (bytesQ_append _ _ p).2
  iframe

theorem xaf_mblock_open {p : Addr} {n : Nat} {bs : List Byte} :
    mblock p n bs ⊢ bytesAt p rwPerm bs ∗ (bytesAt p rwPerm bs -∗ mblock p n bs) := by
  unfold mblock
  iintro ⟨%hm, H1, H2, Hb⟩
  iframe Hb
  iintro Hb
  isplitr; · ipureintro; exact hm
  iframe

/-- Open `xgW` for `apply_fixups`: the code buffer, `pc_map`, the fixups and `failed`; a new
code of the same length and any `failed` close it again. -/
theorem xaf_open {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ∃ (b : Addr) (cap : Nat) (fx : Addr) (fcap : Nat),
      ⌜s.buf.length < 2 ^ 29 ∧ s.buf.length ≤ cap ∧ s.fix.length < 2 ^ 27 ∧
        ∀ x ∈ s.fix, x.1 + 4 ≤ s.buf.length ∧ x.2 < s.pcMap.length ∧ x.1 < 2 ^ 31 ∧ x.2 < 2 ^ 31⌝ ∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b ∗ gbuf b cap s.buf ∗
      ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp ∗
      mblock e.pmp (4 * s.pcMap.length) (xjI32 (s.pcMap.map (BitVec.ofInt 32))) ∗
      ptsN (e.j + 32#64) (.own 1) rwPerm 8 fx ∗
      ptsN (e.j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.fix.length) ∗
      gbuf fx (8 * fcap) (xjI32 (xjFixW s.fix)) ∗ xjFailed e.j s.failed ∗
      (∀ (bs : List Byte) (fl : Bool), ⌜bs.length = s.buf.length⌝ -∗
        ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
        ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp -∗
        mblock e.pmp (4 * s.pcMap.length) (xjI32 (s.pcMap.map (BitVec.ofInt 32))) -∗
        ptsN (e.j + 32#64) (.own 1) rwPerm 8 fx -∗
        ptsN (e.j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.fix.length) -∗
        gbuf fx (8 * fcap) (xjI32 (xjFixW s.fix)) -∗ xjFailed e.j fl -∗
        xgW e n sp { s with buf := bs, failed := fl }) := by
  unfold xgW xgR xjSt xjBuf xjPcMap xjFix
  iintro ⟨%hk, Hs, Hos, ⟨%hfx, ⟨%b, %cap, %hbc, Hb8, Hb16, Hb20, Hgb⟩, ⟨Hpp, Hmb⟩,
    ⟨%fx, %fcap, %hfc, Hf32, Hf40, Hf44, Hfg⟩, Hde, Hg, HT, Hf⟩, Hfn, HL, Hfb, HV, %ht⟩
  ihave ⟨%hcl, Hgb⟩ := xaf_gbuf_len $$ Hgb
  iexists b, cap, fx, fcap
  isplitr
  · ipureintro
    refine ⟨hbc.2, hcl, hfc.2.1, fun x hx => ⟨ht.2.2.2.2.2.2.1 x hx, hfx x hx, hfc.2.2 x hx⟩⟩
  iframe Hb8 Hgb Hpp Hmb Hf32 Hf40 Hfg Hf
  iintro %bs %fl %hbl Hb8 Hgb Hpp Hmb Hf32 Hf40 Hfg Hf
  dsimp only
  iframe Hs Hos Hpp Hmb Hde Hg HT Hf Hfn HL Hfb HV
  isplitr; · ipureintro; exact hk
  isplitl [Hb8 Hb16 Hb20 Hgb Hf32 Hf40 Hf44 Hfg]
  · isplitr; · ipureintro; exact hfx
    isplitl [Hb8 Hb16 Hb20 Hgb]
    · iexists b, cap
      rw [hbl]
      iframe Hb8 Hb16 Hb20 Hgb
      ipureintro; exact hbc
    · iexists fx, fcap
      iframe Hf32 Hf40 Hf44 Hfg
      ipureintro; exact hfc
  · ipureintro; exact ht.mono (by omega)

variable {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16}

/-- `ret` (`0x40bd34`). -/
theorem xaf_ret (hpr' : pm'.r = true) {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x40bd34#64)
    (h4 : (f .GPR)[4]! = sp) (hcs : Keep Gr (f .GPR)) :
    ⊢ codeAt 0x40bcd0#64 xafCode -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hr K
  generalize hG : f .GPR = G0 at *
  subst h4
  xret
  iapply K $$ %f %(by xret_k) Hr

spec_holds apply_fixups_spec := by
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40bcd0#64 := hc.rip
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xafCode_code) $$ HP
  ihave ⟨%b, %cap, %fx, %fcap, %⟨hbl, hcap, hFl, hR⟩, Hb8, Hgb, Hpp, Hmb, Hf32, Hf40, Hfg, Hfl, Kc⟩ :=
    xaf_open $$ HW
  rw [ptsN_eq_bytes 4 (e.j + 40#64)]
  xstep Hc with Hf40 (v := BitVec.ofNat 32 s.fix.length)
  all_goals try rw [h7]
  all_goals try pside
  have e0 : gpr32 f 0 = BitVec.ofNat 32 s.fix.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  simp only [e0] at hrip
  have hk0 : Keep Gr (f .GPR) := by rw [hgpr]; exact keep_set _ (keep_refl _)
  have h40 : (f .GPR)[4]! = Gr[4]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  by_cases hF0 : s.fix = []
  · simp only [hF0, List.length_nil] at hrip
    rw [if_pos (by decide)] at hrip
    rw [show Jit.jexec (Jit.genFixups s.fix) e.i s = ((), s) by rw [hF0]; rfl]
    iapply (xaf_ret (Gr := Gr) hpm hcfg hrip h40 hk0) $$ Hc Hr
    iintro %f' %hret Hr
    iapply Hk $$ %f' %hret [Hb8 Hgb Hpp Hmb Hf32 Hf40 Hfg Hfl Kc] Hr
    isplitr; · ipureintro; trivial
    iapply Kc $$ %s.buf %s.failed %rfl Hb8 Hgb Hpp Hmb Hf32 Hf40 Hfg Hfl
  obtain ⟨⟨a, t⟩, R, hFc⟩ := List.exists_cons_of_ne_nil hF0
  rw [if_neg (xaf_pos (by omega) (by rw [hFc]; simp))] at hrip
  xstep Hc
  xstep Hc
  have r7 : (f .GPR)[7]! = e.j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  have r6 : (f .GPR)[6]! = BitVec.ofNat 64 ([] : List (Nat × Nat)).length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
  have L := xaf_loop (E := E) (Φ := Φ) (i := e.i) (cap := cap) (b := b) (pmp := e.pmp) (fx := fx)
    (j := e.j) hpv R [] a t s f (by rw [hFc] at hFl; simpa using hFl) rfl
    (fun x hx => hR x (by rw [hFc]; exact hx)) (by omega) hcap hcfg hrip r7 r6
  simp only [List.nil_append, ← hFc] at L
  rw [ptsN_eq_bytes 4 (e.j + 40#64)] at L
  have hfne : xjI32 (xjFixW s.fix) ≠ [] := by rw [hFc]; simp [xjI32, xjFixW, bytesOf]
  ihave ⟨Hfb, Kfg⟩ := xaf_gbuf_open hfne $$ Hfg
  ihave ⟨Hpb, Kmb⟩ := xaf_mblock_open $$ Hmb
  iapply L $$ Hc Hf32 Hpp Hb8 Hf40 Hfb Hpb Hgb Hfl
  iintro %g' %⟨c', p', k'⟩ Hf32 Hpp Hb8 Hf40 Hfb Hpb Hgb Hfl
  ihave Hfg := Kfg $$ Hfb
  ihave Hmb := Kmb $$ Hpb
  have g4 : (g' .GPR)[4]! = Gr[4]! := by
    rw [k' 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne]
  have gk : Keep Gr (g' .GPR) := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [k' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgpr]
       simp (disch := decide) only [vector_set!_getElem!_ne])
  iapply (xaf_ret (Gr := Gr) hpm c' p' g4 gk) $$ Hc Hr
  iintro %f' %hret Hr
  iapply Hk $$ %f' %hret [Hb8 Hgb Hpp Hmb Hf32 Hf40 Hfg Hfl Kc] Hr
  isplitr; · ipureintro; trivial
  rw [(xaf_shape e.i s.fix s).1]
  iapply Kc $$ %_ %_ %(xaf_shape e.i s.fix s).2 Hb8 Hgb Hpp Hmb Hf32 Hf40 Hfg Hfl

end SafeJIT.X86.Sep
