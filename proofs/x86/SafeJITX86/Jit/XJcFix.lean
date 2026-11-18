import SafeJITX86.Jit.Intf.XJc
import SafeJITX86.Jit.XFinal
import SafeJITX86.Jit.XPcMap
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

omit G HG in
theorem xjf_fixW_cons (A B : List (Nat × Nat)) (a t : Nat) :
    xjI32 (xjFixW (A ++ (a, t) :: B)) = xjI32 (xjFixW A) ++
      (bytesOf 4 (BitVec.ofNat 32 a) ++ (bytesOf 4 (BitVec.ofNat 32 t) ++ xjI32 (xjFixW B))) := by
  simp [xjI32, xjFixW, List.flatMap_append]

omit G HG in
theorem xjf_fixW_length (A : List (Nat × Nat)) : (xjI32 (xjFixW A)).length = 8 * A.length := by
  rw [xjf_I32_length]
  induction A with
  | nil => rfl
  | cons x A ih => simp only [xjFixW, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega

omit HG in
/-- The fixup entry after `A`. -/
theorem xjf_fix_get {fx : Addr} (A B : List (Nat × Nat)) (a t : Nat) :
    bytesAt fx rwPerm (xjI32 (xjFixW (A ++ (a, t) :: B))) ⊢
      ptsN (fx + BitVec.ofNat 64 (8 * A.length)) (.own 1) rwPerm 4 (BitVec.ofNat 32 a) ∗
      ptsN (fx + BitVec.ofNat 64 (8 * A.length) + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t) ∗
      (ptsN (fx + BitVec.ofNat 64 (8 * A.length)) (.own 1) rwPerm 4 (BitVec.ofNat 32 a) -∗
        ptsN (fx + BitVec.ofNat 64 (8 * A.length) + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t) -∗
        bytesAt fx rwPerm (xjI32 (xjFixW (A ++ (a, t) :: B)))) := by
  rw [xjf_fixW_cons]
  iintro H
  ihave ⟨HA, HC⟩ := (bytesQ_append _ _ fx).1 $$ H
  ihave ⟨HB, HC⟩ := (bytesQ_append _ _ _).1 $$ HC
  ihave ⟨HC, HD⟩ := (bytesQ_append _ _ _).1 $$ HC
  rw [xjf_fixW_length, ptsN_eq_bytes, ptsN_eq_bytes]
  simp only [bytesOf_length]
  iframe HB
  isplitl [HC]
  · iexact HC
  iintro HB HC
  iapply (bytesQ_append _ _ fx).2
  rw [xjf_fixW_length]
  iframe HA
  iapply (bytesQ_append _ _ _).2
  simp only [bytesOf_length]
  iframe HB
  iapply (bytesQ_append _ _ _).2
  simp only [bytesOf_length]
  iframe

omit G HG in
theorem xjf_gen_cons (i : Jit.JIn) (s : Jit.JS) (a t : Nat) (R : List (Nat × Nat)) {v : Int}
    (hv : s.pcMap.getD t (-1) = v) :
    (Jit.jexec (Jit.genFixups ((a, t) :: R)) i s).2 = (Jit.jexec (Jit.genFixups R) i
      (if v < 0 then { s with failed := true } else { s with buf := xjSet4 s.buf a (Jit.relTo a v.toNat) })).2 := by
  simp only [Jit.genFixups, Jit.jexec_bind, Jit.jexec_get, Jit.xjexec_ite, hv]
  by_cases hneg : v < 0
  · simp only [if_pos hneg, Jit.fail, Jit.jexec_modify']
  · simp only [if_neg hneg, Jit.patchTo, Jit.jexec_modify']; rfl

omit G HG in
theorem xjf_addr_eq {fx : Addr} {m n : Nat} (hm : m < 2 ^ 27) (hn : n < 2 ^ 27) :
    fx + BitVec.ofNat 64 (8 * m) = fx + BitVec.ofNat 64 (8 * n) ↔ m = n := by
  constructor
  · intro h
    have h' : BitVec.ofNat 64 (8 * m) = BitVec.ofNat 64 (8 * n) := by simpa using congrArg (· - fx) h
    have h' := congrArg BitVec.toNat h'
    simp at h'; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'; omega
  · rintro rfl; rfl

/-- The fixup loop from `0x40b7df` with the entries `(a, t) :: R` left, after `A`. -/
theorem xjf_loop {E : CoPset} {Φ : Byte → IP} (i : Jit.JIn) {F : List (Nat × Nat)} {fx b pmp : Addr}
    {cap : Nat} {s0f : Bool} (hF : ∀ f ∈ F, f.1 < 2 ^ 31 ∧ f.2 < 2 ^ 31) (hFl : F.length < 2 ^ 27) :
    ∀ (R A : List (Nat × Nat)) (a t r : Nat) (s : Jit.JS) (g : Regs), F = A ++ (a, t) :: R →
    Cfg g → g .RIP = 0x40b7df#64 → (g .GPR)[7]! = fx + BitVec.ofNat 64 (8 * A.length) →
    (g .GPR)[8]! = fx + BitVec.ofNat 64 (8 * F.length) → (g .GPR)[10]! = b → (g .GPR)[5]! = pmp →
    (g .GPR)[9]! = BitVec.ofNat 64 r → r ≤ 1 → s.failed = (s0f || r == 1) →
    (∀ f ∈ (a, t) :: R, f.1 + 4 ≤ s.buf.length ∧ f.2 < s.pcMap.length) →
    (∀ v ∈ s.pcMap, -1 ≤ v ∧ v < 2 ^ 31) → s.buf.length < 2 ^ 31 → s.buf.length ≤ cap →
    ⊢ codeAt 0x40b799#64 xjcFixCode -∗ bytesAt fx rwPerm (xjI32 (xjFixW F)) -∗
      bytesAt pmp rwPerm (xjI32 (s.pcMap.map (BitVec.ofInt 32))) -∗ gbuf b cap s.buf -∗
      (∀ g' r', ⌜Cfg g' ∧ g' .RIP = 0x40b815#64 ∧ (g' .GPR)[9]! = BitVec.ofNat 64 r' ∧ r' ≤ 1 ∧
          (Jit.jexec (Jit.genFixups ((a, t) :: R)) i s).2.failed = (s0f || r' == 1) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → i ≠ 7 → i ≠ 9 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        bytesAt fx rwPerm (xjI32 (xjFixW F)) -∗
        bytesAt pmp rwPerm (xjI32 (s.pcMap.map (BitVec.ofInt 32))) -∗
        gbuf b cap (Jit.jexec (Jit.genFixups ((a, t) :: R)) i s).2.buf -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro R
  induction R
  all_goals
    intro A a t r s g hFe hcfg hrip h7 h8 h10 h5 h9 hr hinv hR hP hbl hcap
    iintro #Hc Hf Hp Hb K
    obtain ⟨ha4, htl⟩ := hR (a, t) List.mem_cons_self
    have hat := hF (a, t) (by rw [hFe]; simp)
    obtain ⟨v, htv⟩ : ∃ v, s.pcMap[t]? = some v := ⟨_, List.getElem?_eq_getElem htl⟩
    have hv : -1 ≤ v ∧ v < 2 ^ 31 := by
      obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 htv; exact hP v (e ▸ List.getElem_mem h)
    have hgetD : s.pcMap.getD t (-1) = v := by simp [List.getD_eq_getElem?_getD, htv]
    subst hFe
    ihave ⟨Ha, Ht, Kf⟩ := xjf_fix_get (fx := fx) A _ a t $$ Hf
    iapply (xjf_step (bs := s.buf) (cap := cap) (P := s.pcMap) hcfg hrip h7 h8 h10 h5 h9 hr ha4 hbl htv hv
      hat.2 hcap) $$ Hc Ha Ht Hp Hb
    iintro %g1 %⟨c1, p1, q7, q9, qk⟩ Ha Ht Hp Hb
    ihave Hf := Kf $$ Ha Ht
    rw [xjf_gen_cons i s a t _ hgetD]
    generalize hs1 : (if v < 0 then { s with failed := true } else
      { s with buf := xjSet4 s.buf a (Jit.relTo a v.toNat) } : Jit.JS) = s1
    have hs1p : s1.pcMap = s.pcMap := by subst hs1; split <;> rfl
    have hs1b : s1.buf = if v < 0 then s.buf else xjSet4 s.buf a (Jit.relTo a v.toNat) := by
      subst hs1; split <;> rfl
    have hs1f : s1.failed = (s0f || (if v < 0 then 1 else r) == 1) := by
      subst hs1; by_cases hneg : v < 0 <;> simp [hneg, hinv]
    have hs1l : s1.buf.length = s.buf.length := by
      rw [hs1b]; split <;> simp [xjSet4]
    rw [← hs1b]
    have q7' : (g1 .GPR)[7]! = fx + BitVec.ofNat 64 (8 * (A ++ [(a, t)]).length) := by
      rw [q7, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    have hFl' : (A ++ (a, t) :: _).length < 2 ^ 27 := hFl
    simp only [show fx + BitVec.ofNat 64 (8 * A.length) + 8#64 = fx + BitVec.ofNat 64 (8 * (A ++ [(a, t)]).length) by
      rw [← q7, ← q7']] at p1
  · -- nil
    simp only [if_true] at p1
    have hgn : ∀ s : Jit.JS, (Jit.jexec (Jit.genFixups []) i s).2 = s := fun _ => rfl
    rw [hgn]
    iapply K $$ %g1 %(if v < 0 then 1 else r) %⟨c1, p1, q9, by split <;> omega, hs1f, qk⟩ Hf Hp Hb
  · rename_i y R ih
    have hne : fx + BitVec.ofNat 64 (8 * (A ++ [(a, t)]).length) ≠
        fx + BitVec.ofNat 64 (8 * (A ++ (a, t) :: y :: R).length) := by
      rw [Ne, xjf_addr_eq (by simp at hFl ⊢; omega) hFl]; simp
    rw [if_neg hne] at p1
    obtain ⟨a2, t2⟩ := y
    have := ih (A ++ [(a, t)]) a2 t2 (if v < 0 then 1 else r) s1 g1 (by simp) c1 p1 q7'
      (by rw [qk 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h8])
      (by rw [qk 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10])
      (by rw [qk 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h5]) q9
      (by split <;> omega) hs1f
      (fun f hf => by rw [hs1l, hs1p]; exact hR f (List.mem_cons_of_mem _ hf))
      (by rw [hs1p]; exact hP) (by rw [hs1l]; exact hbl) (by rw [hs1l]; exact hcap)
    rw [hs1p] at this
    iapply this $$ Hc Hf Hp Hb
    iintro %g' %r' %⟨c', p', q9', hr', hf', qk'⟩ Hf Hp Hb
    iapply K $$ %g' %r' %⟨c', p', q9', hr', hf', fun j h0 h1 h2 h6 h7 h9 => by
      rw [qk' j h0 h1 h2 h6 h7 h9, qk j h0 h1 h2 h6 h7 h9]⟩ Hf Hp Hb

theorem xjf_gbuf_len {p : Addr} {cap : Nat} {bs : List Byte} :
    gbuf p cap bs ⊢ ⌜bs.length ≤ cap⌝ ∗ gbuf p cap bs := by
  unfold gbuf
  iintro ⟨%rest, %hr, Ho⟩
  isplitr
  · ipureintro; exact hr.1
  iexists rest; isplitr; · ipureintro; exact hr
  iexact Ho

theorem xjf_gbuf_open {p : Addr} {cap : Nat} {bs : List Byte} (hne : bs ≠ []) :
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

theorem xjf_mblock_open {p : Addr} {n : Nat} {bs : List Byte} :
    mblock p n bs ⊢ bytesAt p rwPerm bs ∗ (bytesAt p rwPerm bs -∗ mblock p n bs) := by
  unfold mblock
  iintro ⟨%hm, H1, H2, Hb⟩
  iframe Hb
  iintro Hb
  isplitr; · ipureintro; exact hm
  iframe

omit G HG in
/-- The `pc_map` entries are `-1` or code offsets. -/
theorem xjf_pcMap_bound (i : Jit.JIn) (hl : (Jit.compile i).buf.length < 2 ^ 31) :
    ∀ v ∈ (Jit.xjLoopEnd i).pcMap, -1 ≤ v ∧ v < 2 ^ 31 := by
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
  have hlen : (Jit.xjLoopEnd i).pcMap.length = i.fc.len := by
    rw [Jit.xjLoopEnd_eq]; exact (Jit.xjtraj_pcMapOK i i.fc.len).1
  obtain ⟨v, hv', h1, h2⟩ := Jit.xjLoopEnd_pcMap i (t := t) (by omega)
  rw [List.getElem?_eq_getElem ht] at hv'
  cases hv'
  refine ⟨h1, ?_⟩
  by_cases h0 : 0 ≤ (Jit.xjLoopEnd i).pcMap[t]
  · obtain ⟨m, -, -, he⟩ := h2 h0
    have := Jit.xj_traj_buf_le i m; omega
  · omega

set_option maxRecDepth 10000 in
/-- After the loop (`0x40b815`): `if (bad) j.failed = 1`. -/
theorem xjf_tail {E : CoPset} {Φ : Byte → IP} {g : Regs} {S : Addr} {r : Nat} {fl : Bool}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40b815#64) (h4 : (g .GPR)[4]! = S) (h9 : (g .GPR)[9]! = BitVec.ofNat 64 r)
    (hr : r ≤ 1) :
    ⊢ codeAt 0x40b799#64 xjcFixCode -∗ xjFailed (S + 0x60#64) fl -∗
      (∀ g', ⌜Cfg g' ∧ (g' .RIP = 0x40c9ce#64 ∨ (g' .RIP = 0x40b826#64 ∧ (fl || r == 1) = true)) ∧
          g' .GPR = g .GPR⌝ -∗ xjFailed (S + 0x60#64) (fl || r == 1) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hf K
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  rw [h9] at hrip
  by_cases h0 : r = 0
  · subst h0
    rw [if_pos (by decide)] at hrip
    rw [show (fl || 0 == 1) = fl by simp]
    iapply K $$ %f %⟨hcfg, Or.inl hrip, hgpr⟩ Hf
  · have h1 : r = 1 := by omega
    subst h1
    rw [if_neg (by decide)] at hrip
    unfold xjFailed
    obtain ⟨w, hw⟩ : ∃ w : BitVec (8 * 1), (if fl = true then (1 : BitVec (8 * 1)) else 0) = w := ⟨_, rfl⟩
    rw [hw, ptsN_eq_bytes]
    have hA : G0[4]! + 0x1b8#64 = S + 0x60#64 + 344#64 := by rw [h4]; bv_omega
    xstep Hc with Hf writes (bytesOf 1 1)
    all_goals try rw [hA]
    all_goals try pside
    rw [show (fl || 1 == 1) = true by simp]
    iapply K $$ %f %⟨hcfg, Or.inr ⟨hrip, rfl⟩, hgpr⟩
    rw [if_pos rfl, ptsN_eq_bytes]; iexact Hf

omit G HG in
/-- The fixups only change the code and `failed`. -/
theorem xjf_gen_shape (i : Jit.JIn) : ∀ (F : List (Nat × Nat)) (s : Jit.JS),
    (Jit.jexec (Jit.genFixups F) i s).2 =
      { s with buf := (Jit.jexec (Jit.genFixups F) i s).2.buf, failed := (Jit.jexec (Jit.genFixups F) i s).2.failed }
  | [], s => rfl
  | (a, t) :: F, s => by
    rw [xjf_gen_cons i s a t F rfl]
    split
    · rw [xjf_gen_shape i F]
    · rw [xjf_gen_shape i F]

/-- Repack the frame and the compiler state after the fixups. -/
theorem xjf_pack {S : Addr} {f : Regs} {p pmp b fx : Addr} {s : Jit.JS} {cap fcap : Nat}
    (hbc : cap ≤ max 4096 (2 * s.buf.length) ∧ s.buf.length < 2 ^ 29)
    (hfc : fcap ≤ max 64 (2 * s.fix.length) ∧ s.fix.length < 2 ^ 27 ∧ ∀ f ∈ s.fix, f.1 < 2 ^ 31 ∧ f.2 < 2 ^ 31) :
    ⊢ slots S 1 -∗ slots (S + 8#64) 1 -∗ ptsN (S + 0x10#64) (.own 1) rwPerm 8 b -∗ slots (S + 24#64) 9 -∗
      xjcFr1 S f p -∗ ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap s.buf -∗
      xjPcMap (S + 0x60#64) pmp s.pcMap -∗ ptsN (S + 0x60#64 + 32#64) (.own 1) rwPerm 8 fx -∗
      ptsN (S + 0x60#64 + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.fix.length) -∗
      ptsN (S + 0x60#64 + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 fcap) -∗
      gbuf fx (8 * fcap) (xjI32 (xjFixW s.fix)) -∗ xjDE (S + 0x60#64) s.deoptExit s.epilogue -∗
      xjGuards (S + 0x60#64) s.guards s.nguardsTotal -∗ xjTypes (S + 0x60#64) s.stype s.ssrc s.ltype -∗
      xjFailed (S + 0x60#64) s.failed -∗
      xjcFrE S f p b ∗ xjStP (S + 0x60#64) pmp b fx s := by
  iintro H0 H8 H10 H18 H1 Hb8 Hb16 Hb20 Hgb Hpm Hf32 Hf40 Hf44 Hfg Hde Hgd Hty Hfl
  unfold xjcFrE xjStP xjBufAt xjFixAt
  isplitl [H0 H8 H10 H18 H1]
  · iframe H0; iframe H8; iframe H10; iframe H18; iexact H1
  iframe Hpm; iframe Hde; iframe Hgd; iframe Hty; iframe Hfl
  isplitl [Hb8 Hb16 Hb20 Hgb]
  · iexists cap; isplitr; · ipureintro; exact hbc
    iframe Hb8; iframe Hb16; iframe Hb20; iexact Hgb
  · iexists fcap; isplitr; · ipureintro; exact hfc
    iframe Hf32; iframe Hf40; iframe Hf44; iexact Hfg

set_option maxRecDepth 10000 in
spec_holds xjc_fix := by
  iintro #HC #Hfn Hfr Hst K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HC
  have hcode := xjc_fix_code (G := G)
  ihave #Hc := hcode $$ Ht
  generalize hSdef : xjcS (f .GPR)[4]! = S at *
  unfold xjcFr xjcFr0
  icases Hfr with ⟨HS0, HS8, Hfr1⟩
  unfold xjSt
  icases Hst with ⟨%hfixT, Hbuf, Hpm, Hfix, Hde, Hgd, Hty, Hfl⟩
  unfold xjBuf
  icases Hbuf with ⟨%b, %cap, %hbc, Hb8, Hb16, Hb20, Hgb⟩
  unfold xjFix
  icases Hfix with ⟨%fx, %fcap, %hfc, Hf32, Hf40, Hf44, Hfg⟩
  ihave ⟨HS8, ⟨%w0, H10⟩, HS18⟩ := slots_pick (b := S + 0x10#64) (c := S + 0x18#64) 1 9 rfl
    (by bv_omega) (by bv_omega) $$ HS8
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 8#64)]
  have hA1 : G0[4]! + 104#64 = S + 0x60#64 + 8#64 := by rw [hS]; bv_omega
  have hA2 : G0[4]! + 16#64 = S + 0x10#64 := by rw [hS]
  have hA3 : G0[4]! + 136#64 = S + 0x60#64 + 40#64 := by rw [hS]; bv_omega
  have hA4 : G0[4]! + 128#64 = S + 0x60#64 + 32#64 := by rw [hS]; bv_omega
  xstep Hc with Hb8 (v := b)
  all_goals try rw [hA1]
  all_goals try pside
  xstep Hc
  rw [ptsN_eq_bytes 8 (S + 0x10#64)]
  xstep Hc with H10 writes (bytesOf 8 b)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try rw [hA2]
  all_goals try pside
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 40#64)]
  xstep Hc with Hf40 (v := BitVec.ofNat 32 (Jit.xjLoopEnd (xjcIn fi fb)).fix.length)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try rw [hA3]
  all_goals try pside
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 32#64)]
  xstep Hc with Hf32 (v := fx)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try rw [hA4]
  all_goals try pside
  have hFl : (Jit.xjLoopEnd (xjcIn fi fb)).fix.length < 2 ^ 27 := hfc.2.1
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 (Jit.xjLoopEnd (xjcIn fi fb)).fix.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have t0 : gpr32 f 0 = BitVec.ofNat 32 (Jit.xjLoopEnd (xjcIn fi fb)).fix.length := by
    simp only [gpr32, r0]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  rw [t0] at hrip
  have hcf := Jit.xj_compile_facts (xjcIn fi fb)
  have hcomp := Jit.xj_compile_eq (xjcIn fi fb)
  have r4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hS
  have r14 : (f .GPR)[14]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14
  have r5 : (f .GPR)[5]! = pmp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h1
  have r15 : (f .GPR)[15]! = fx := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  ihave ⟨%hcapL, Hgb⟩ := xjf_gbuf_len $$ Hgb
  by_cases hFc : (Jit.xjLoopEnd (xjcIn fi fb)).fix = []
  · rw [hFc] at hrip
    rw [if_pos (by simp)] at hrip
    have hc0 : Jit.compile (xjcIn fi fb) = Jit.xjLoopEnd (xjcIn fi fb) := by rw [hcomp, hFc]; rfl
    rw [hc0]
    simp only [← ptsN_eq_bytes]
    ihave ⟨HE, HP⟩ := xjf_pack (s := Jit.xjLoopEnd (xjcIn fi fb)) (cap := cap) (fcap := fcap) hbc hfc $$
      HS0 HS8 H10 HS18 Hfr1 Hb8 Hb16 Hb20 Hgb Hpm Hf32 Hf40 Hf44 Hfg Hde Hgd Hty Hfl
    iapply K $$ %f %b %fx %⟨hcfg, r4, r14, r5, r15, Or.inl hrip⟩ HE HP
  · obtain ⟨⟨a, t⟩, R, hFc⟩ := List.exists_cons_of_ne_nil hFc
    have hn : (Jit.xjLoopEnd (xjcIn fi fb)).fix.length = R.length + 1 := by rw [hFc]; simp
    have hFl' := hFl
    rw [hn] at hFl'
    have hnz : (BitVec.ofNat 32 (R.length + 1) == (0 : BitVec 32)) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
      simp at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    have hmsb : (BitVec.ofNat 32 (R.length + 1)).msb = false := by
      rw [BitVec.msb_eq_decide]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hn, hnz, hmsb, if_neg (by decide)] at hrip
    xstep Hc with H10 (v := b)
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    all_goals try rw [hA2]
    all_goals try pside
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    generalize hL : Jit.xjLoopEnd (xjcIn fi fb) = L at *
    have hfne : xjI32 (xjFixW L.fix) ≠ [] := by rw [hFc]; simp [xjI32, xjFixW, bytesOf]
    ihave ⟨Hfb, Kfg⟩ := xjf_gbuf_open hfne $$ Hfg
    unfold xjPcMap
    icases Hpm with ⟨Hpp, Hmb⟩
    ihave ⟨Hpb, Kmb⟩ := xjf_mblock_open $$ Hmb
    have g7 : (f .GPR)[7]! = fx + BitVec.ofNat 64 (8 * ([] : List (Nat × Nat)).length) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; simp
    have g8 : (f .GPR)[8]! = fx + BitVec.ofNat 64 (8 * L.fix.length) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [cs_sext_ofNat (by omega)]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have g10 : (f .GPR)[10]! = b := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have g5 : (f .GPR)[5]! = pmp := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact h1
    have g9 : (f .GPR)[9]! = BitVec.ofNat 64 0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; try rfl
    have g4 : (f .GPR)[4]! = S := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hS
    have g14 : (f .GPR)[14]! = p := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; try exact h14
    have g15 : (f .GPR)[15]! = fx := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try rfl
    have hok := (Jit.xjLoopEnd_ok (xjcIn fi fb)).1
    rw [hL] at hok
    have hR : ∀ x ∈ (a, t) :: R, x.1 + 4 ≤ L.buf.length ∧ x.2 < L.pcMap.length := by
      intro x hx; rw [← hFc] at hx; exact ⟨hok x hx, hfixT x hx⟩
    have hP := xjf_pcMap_bound (xjcIn fi fb) (by rw [hcf.2.1]; omega)
    rw [hL] at hP
    iapply (xjf_loop (s0f := L.failed) (xjcIn fi fb) hfc.2.2 hfc.2.1 R [] a t 0 L f (by rw [hFc]; rfl)
      hcfg hrip g7 g8 g10 g5 g9 (by omega) (by simp) hR hP (by omega) hcapL) $$ Hc Hfb Hpb Hgb
    iintro %g1 %r1 %⟨c1, p1, q9, hr1, hfl1, qk⟩ Hfb Hpb Hgb
    ihave Hfg := Kfg $$ Hfb
    ihave Hmb := Kmb $$ Hpb
    have q4 : (g1 .GPR)[4]! = S := by rw [qk 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g4]
    iapply (xjf_tail (fl := L.failed) c1 p1 q4 q9 hr1) $$ Hc Hfl
    iintro %g2 %⟨c2, p2, q2⟩ Hfl
    generalize hres : Jit.jexec (Jit.genFixups ((a, t) :: R)) (xjcIn fi fb) L = res at *
    have hcs : Jit.compile (xjcIn fi fb) = { L with buf := res.2.buf, failed := L.failed || r1 == 1 } := by
      have := xjf_gen_shape (xjcIn fi fb) ((a, t) :: R) L
      rw [hres, hFc] at this; rw [hcomp, hFc, hres, ← hfl1]; exact this
    have hbl : res.2.buf.length = L.buf.length := by
      have := hcf.2.1; rw [hcs] at this; exact this
    rw [hcs, show L.buf.length = res.2.buf.length from hbl.symm]
    simp only [← ptsN_eq_bytes]
    ihave ⟨HE, HP⟩ := xjf_pack (s := { L with buf := res.2.buf, failed := L.failed || r1 == 1 })
      (cap := cap) (fcap := fcap) (pmp := pmp) (by rw [hbl]; exact hbc) hfc $$
      HS0 HS8 H10 HS18 Hfr1 Hb8 Hb16 Hb20 Hgb [Hpp Hmb] Hf32 Hf40 Hf44 Hfg Hde Hgd Hty Hfl
    · unfold xjPcMap; isplitl [Hpp]; · iexact Hpp
      iexact Hmb
    have e : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 6 → k ≠ 7 → k ≠ 9 → (g2 .GPR)[k]! = (f .GPR)[k]! := by
      intro k a0 a1 a2 a6 a7 a9; rw [q2]; exact qk k a0 a1 a2 a6 a7 a9
    iapply K $$ %g2 %b %fx %⟨c2, by rw [e 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g4],
      by rw [e 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g14],
      by rw [e 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g5],
      by rw [e 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g15], p2⟩ HE HP

end SafeJIT.X86.Sep
