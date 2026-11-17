import SafeJITX86.Jit.Intf.XJc
import SafeJITX86.Jit.XFinal
import SafeJITX86.Sep.LeafPtsN
import SafeJITX86.Bridges
import SafeJIT.Sep.Model.CompOps
import SafeJIT.Sep.Model.CompStmtE
import SafeJIT.Sep.Model.ToStrArr

/-! # `jit_compile`'s jump fixups (`0x40b799` → `0x40c9ce` / `0x40b826`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `0x40b799` … `0x40b826`. -/
def xjcFixCode : List Byte := [0x48, 0x8b, 0x44, 0x24, 0x68, 0x48, 0x89, 0xcd, 0x48, 0x89, 0x44, 0x24, 0x10, 0x48, 0x63, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0x85, 0xc0, 0x0f, 0x8e, 0x10, 0x12, 0x00, 0x00, 0x4c, 0x8b, 0x54, 0x24, 0x10, 0x4c, 0x89, 0xff, 0x4d, 0x8d, 0x04, 0xc7, 0x45, 0x31, 0xc9, 0xeb, 0x10, 0x90, 0x48, 0x83, 0xc7, 0x08, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x49, 0x39, 0xf8, 0x74, 0x36, 0x48, 0x63, 0x47, 0x04, 0x8b, 0x54, 0x85, 0x00, 0x85, 0xd2, 0x78, 0xe5, 0x48, 0x63, 0x07, 0x8d, 0x48, 0x04, 0x4c, 0x01, 0xd0, 0x29, 0xca, 0x31, 0xc9, 0x89, 0xd6, 0x48, 0x83, 0xc0, 0x01, 0xd3, 0xee, 0x83, 0xc1, 0x08, 0x40, 0x88, 0x70, 0xff, 0x83, 0xf9, 0x20, 0x75, 0xec, 0x48, 0x83, 0xc7, 0x08, 0x49, 0x39, 0xf8, 0x75, 0xca, 0x45, 0x84, 0xc9, 0x0f, 0x84, 0xb0, 0x11, 0x00, 0x00, 0xc6, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x01]

variable [G : EngineGS]

theorem xjc_fix_code : textCode ⊢ codeAt 0x40b799#64 xjcFixCode := textCode_code (by decide +kernel)

/-- `patch_to`'s four byte stores. -/
def xjSet4 (bs : List Byte) (a : Nat) (w : BitVec 32) : List Byte :=
  (((bs.set a (w.extractLsb' 0 8)).set (a + 1) (w.extractLsb' 8 8)).set (a + 2) (w.extractLsb' 16 8)).set
    (a + 3) (w.extractLsb' 24 8)

omit G in
theorem xjf_I32_split (ws : List (BitVec 32)) (i : Nat) (h : i < ws.length) :
    xjI32 ws = xjI32 (ws.take i) ++ bytesOf 4 ws[i] ++ xjI32 (ws.drop (i + 1)) :=
  intsBytes_split ws i h

omit G in
theorem xjf_I32_length (ws : List (BitVec 32)) : (xjI32 ws).length = 4 * ws.length := intsBytes_length ws

/-- Entry `i` of an array of `int`s. -/
theorem xjf_ints_get {p : Addr} {ws : List (BitVec 32)} (i : Nat) (h : i < ws.length) :
    bytesAt p rwPerm (xjI32 ws) ⊢ ptsN (p + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 ws[i] ∗
      (ptsN (p + BitVec.ofNat 64 (4 * i)) (.own 1) rwPerm 4 ws[i] -∗ bytesAt p rwPerm (xjI32 ws)) := by
  have hA : (xjI32 (ws.take i)).length = 4 * i := by rw [xjf_I32_length]; simp; omega
  rw [xjf_I32_split ws i h]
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
theorem xjf_msb {v : Int} (hv : -2 ^ 31 ≤ v ∧ v < 2 ^ 31) :
    (BitVec.ofInt 32 v).msb = decide (v < 0) := by
  rw [BitVec.msb_eq_toInt, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by simp; omega) (by simp; omega)]

omit G in
theorem xjf_sw (x : BitVec 32) : BitVec.setWidth 8 (BitVec.setWidth 64 x) = BitVec.setWidth 8 x := by
  bv_decide

omit G in
theorem xjf_byteval (D : BitVec 32) {k : Nat} (hk : k < 4) :
    (D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8 = D.extractLsb' (8 * k) 8 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> bv_decide

omit G in
theorem xjf_cmp32 {k : Nat} (hk : k < 4) :
    (BitVec.ofBool (BitVec.ofNat 32 (8 * (k + 1)) - 32#32 == 0) = 0#1) ↔ k ≠ 3 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide

omit G in
theorem xjf_cmp_eq (x e : BitVec 64) : (BitVec.ofBool (e - x == 0) = 1#1) ↔ x = e := by
  bv_decide

variable [HG : HeapGS]

omit HG in
/-- One byte store of the `rel32` (`0x40b7f8`): `buf[a + k] = D >> 8k`. -/
theorem xjf_byte {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40b7f8#64) (h0 : (g .GPR)[0]! = b + BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (h2 : gpr32 g 2 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40b799#64 xjcFixCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x40b80c#64 else 0x40b7f8#64) ∧
          (g' .GPR)[0]! = b + BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 2 = D ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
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
  have hr' : f .RIP = if k = 3 then 0x40b80c#64 else 0x40b7f8#64 := by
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
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG]; exact h2
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 6 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  ihave Hb := Kb $$ %((D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8) [Hw]
  · rw [ptsN_eq_bytes]; iexact Hw
  rw [xjf_byteval D hk]
  iapply K $$ %f %⟨hcfg, hr', r0, r1', r2, rk⟩ Hb

/-- One fixup `(a, t)` (`0x40b7df` → the loop's test): `pc_map[t] = v`; if `v < 0`, set `r9`,
else patch the `rel32` at `a`. -/
theorem xjf_step {E : CoPset} {Φ : Byte → IP} {g : Regs} {a t r : Nat} {v : Int} {bs : List Byte}
    {cap : Nat} {P : List Int} {b pmp e x : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40b7df#64) (h7 : (g .GPR)[7]! = x) (h8 : (g .GPR)[8]! = e)
    (h10 : (g .GPR)[10]! = b) (h5 : (g .GPR)[5]! = pmp) (h9 : (g .GPR)[9]! = BitVec.ofNat 64 r) (hr : r ≤ 1)
    (ha : a + 4 ≤ bs.length) (hbl : bs.length < 2 ^ 31) (htv : P[t]? = some v) (hv : -1 ≤ v ∧ v < 2 ^ 31)
    (ht : t < 2 ^ 31) (hcap : bs.length ≤ cap) :
    ⊢ codeAt 0x40b799#64 xjcFixCode -∗ ptsN x (.own 1) rwPerm 4 (BitVec.ofNat 32 a) -∗
      ptsN (x + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t) -∗
      bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if x + 8#64 = e then 0x40b815#64 else 0x40b7df#64) ∧
          (g' .GPR)[7]! = x + 8#64 ∧ (g' .GPR)[9]! = BitVec.ofNat 64 (if v < 0 then 1 else r) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → i ≠ 9 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN x (.own 1) rwPerm 4 (BitVec.ofNat 32 a) -∗ ptsN (x + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t) -∗
        bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
        gbuf b cap (if v < 0 then bs else xjSet4 bs a (Jit.relTo a v.toNat)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Ha Ht Hp Hb K
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (x + 4#64)]
  xstep Hc with Ht (v := BitVec.ofNat 32 t)
  all_goals try rw [h7]
  all_goals try pside
  have hti : t < (P.map (BitVec.ofInt 32)).length := by
    simp; exact (List.getElem?_eq_some_iff.1 htv).1
  have hvt : (P.map (BitVec.ofInt 32))[t] = BitVec.ofInt 32 v := by
    simp [List.getElem_map]; rw [(List.getElem?_eq_some_iff.1 htv).2]
  ihave ⟨Hv, Kp⟩ := xjf_ints_get t hti $$ Hp
  rw [hvt, ptsN_eq_bytes 4 (pmp + _)]
  have hadr : G0[5]! + BitVec.signExtend 64 (BitVec.ofNat 32 t) <<< 2#2 + 0#64 = pmp + BitVec.ofNat 64 (4 * t) := by
    rw [h5, cs_sext_ofNat ht]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  xstep Hc with Hv (v := BitVec.ofInt 32 v)
  all_goals try rw [hgpr]
  all_goals try simp (disch := decide) only [vector_set!_getElem!_ne]
  all_goals try rw [hadr]
  all_goals try pside
  have t2 : gpr32 f 2 = BitVec.ofInt 32 v := by
    simp [gpr32, hgpr]
  xstep Hc
  xstep Hc
  rw [t2, xjf_msb (by omega)] at hrip
  by_cases hneg : v < 0
  · rw [if_pos (by simp [hneg])] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    simp only [h7, h8, xjf_cmp_eq] at hrip
    ihave Hp := Kp $$ Hv
    have r7 : (f .GPR)[7]! = x + 8#64 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h7]
    have r9 : (f .GPR)[9]! = BitVec.ofNat 64 (if v < 0 then 1 else r) := by
      rw [if_pos hneg, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → i ≠ 9 → (f .GPR)[i]! = G0[i]! := by
      intro i _ _ _ _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    rw [show (if v < 0 then bs else xjSet4 bs a (Jit.relTo a v.toNat)) = bs from if_pos hneg]
    iapply K $$ %f %⟨hcfg, hrip, r7, r9, rk⟩ Ha Ht Hp Hb
  · rw [if_neg (by simp [hneg])] at hrip
    have ha' : a < 2 ^ 31 := by omega
    rw [ptsN_eq_bytes 4 x]
    xstep Hc with Ha (v := BitVec.ofNat 32 a)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
    all_goals try rw [h7]
    all_goals try pside
    have r0a : (f .GPR)[0]! = BitVec.ofNat 64 a := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact cs_sext_ofNat ha'
    xstep Hc
    xstep Hc
    have t1 : gpr32 f 1 = BitVec.ofNat 32 (a + 4) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [cs_sext_ofNat ha']; apply BitVec.eq_of_toNat_eq; simp; try omega
    have t2' : gpr32 f 2 = BitVec.ofInt 32 v := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      simp
    xstep Hc
    xstep Hc
    have q0 : (f .GPR)[0]! = b + BitVec.ofNat 64 (a + 0) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [cs_sext_ofNat ha', h10]; simp; bv_omega
    have q1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * 0) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try simp
    have q2 : gpr32 f 2 = BitVec.ofInt 32 v - BitVec.ofNat 32 (a + 4) := by
      simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      simp only [gpr32] at t1 t2'; rw [t1, t2']; simp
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
    have rf : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (f .GPR)[i]! = G0[i]! := by
      intro i _ _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    ihave Hv := Kp $$ Hv
    iapply (xjf_byte (k := 0) hcfg hrip q0 q1 q2 (by omega) (by omega) hcap) $$ Hc Hb
    iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hb
    rw [if_neg (by decide)] at p1
    iapply (xjf_byte (k := 1) c1 p1 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
    iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hb
    rw [if_neg (by decide)] at p2
    iapply (xjf_byte (k := 2) c2 p2 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
    iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hb
    rw [if_neg (by decide)] at p3
    iapply (xjf_byte (k := 3) c3 p3 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
    iintro %g4 %⟨c4, p4, -, -, -, e4⟩ Hb
    rw [if_pos rfl] at p4
    have ek : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (g4 .GPR)[i]! = G0[i]! := by
      intro i h0 h1 h2 h6
      rw [e4 i h0 h1 h6, e3 i h0 h1 h6, e2 i h0 h1 h6, e1 i h0 h1 h6, rf i h0 h1 h2 h6]
    have s7 : (g4 .GPR)[7]! = x := by rw [ek 7 (by decide) (by decide) (by decide) (by decide), h7]
    have s8 : (g4 .GPR)[8]! = e := by rw [ek 8 (by decide) (by decide) (by decide) (by decide), h8]
    have s9 : (g4 .GPR)[9]! = BitVec.ofNat 64 r := by rw [ek 9 (by decide) (by decide) (by decide) (by decide), h9]
    clear e1 e2 e3 e4 rf
    generalize hG4 : g4 .GPR = G4 at *
    xstep Hc
    xstep Hc
    xstep Hc
    have hr' : f .RIP = if x + 8#64 = e then 0x40b815#64 else 0x40b7df#64 := by
      rw [hrip, s7, s8]; by_cases h : x + 8#64 = e
      · subst h; simp
      · have h' : (e - (x + 8#64) == 0) = false := by simp; intro h''; exact h (by bv_omega)
        rw [if_neg h, h']; rfl
    have r7 : (f .GPR)[7]! = x + 8#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, s7]
    have r9 : (f .GPR)[9]! = BitVec.ofNat 64 (if v < 0 then 1 else r) := by
      rw [if_neg hneg, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s9]
    have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → i ≠ 9 → (f .GPR)[i]! = G0[i]! := by
      intro i _ _ _ _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact ek i ‹_› ‹_› ‹_› ‹_›
    rw [show (if v < 0 then bs else xjSet4 bs a D) = xjSet4 bs a D from if_neg hneg,
      show xjSet4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
        (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
        (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
    iapply K $$ %f %⟨hcfg, hr', r7, r9, rk⟩ Ha Ht Hv
    iexact Hb

end SafeJIT.X86.Sep
