import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpEm
import SafeJITX86.Jit.XJcIterPatch
import SafeJITX86.Jit.XhGuardIntBase
import SafeJITX86.Jit.XJcIterOpW7M

/-! # `xji_case` for `CALL` and `RETURN`: code, frame and state lemmas -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjo7RetCode : List Byte :=
  [0x48, 0x8b, 0x44, 0x24, 0x60, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc0, 0x31, 0xf6,
   0xb9, 0x8b, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x8b, 0x40, 0x14, 0x8d, 0x44, 0x28,
   0xff, 0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0x62, 0xc8, 0xff,
   0xff, 0x6a, 0x18, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc0, 0x6a, 0x05, 0xb9, 0x89,
   0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00,
   0x00, 0x00, 0xe8, 0x3c, 0xc8, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x20, 0xb9, 0x31, 0x00, 0x00, 0x00,
   0x31, 0xd2, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x45, 0x31, 0xc0, 0x31, 0xf6, 0x6a, 0x00, 0x48, 0x8d,
   0x7c, 0x24, 0x70, 0xe8, 0x1b, 0xc8, 0xff, 0xff, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xbe, 0xff, 0xff,
   0xff, 0xff, 0x8b, 0xac, 0x24, 0xa4, 0x00, 0x00, 0x00, 0xe8, 0x95, 0xc4, 0xff, 0xff, 0x31, 0xc9,
   0x8d, 0x50, 0x04, 0x48, 0x98, 0x48, 0x03, 0x44, 0x24, 0x78, 0x41, 0x5f, 0x29, 0xd5, 0x5a, 0x89,
   0xea, 0x48, 0x83, 0xc0, 0x01, 0xd3, 0xea, 0x83, 0xc1, 0x08, 0x88, 0x50, 0xff, 0x83, 0xf9, 0x20,
   0x75, 0xed, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0xe9, 0x35, 0xf6, 0xff, 0xff]

theorem xjo7_ret_code : textCode ⊢ codeAt 0x40f52d#64 xjo7RetCode := textCode_code (by decide +kernel)

def xjo7CallCode : List Byte :=
  [0x41, 0x0f, 0xb6, 0x03, 0x6a, 0x00, 0x45, 0x31, 0xc9, 0x41, 0xb8, 0x05, 0x00, 0x00, 0x00, 0x6a,
   0x07, 0xb9, 0x89, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x83, 0xed, 0x01,
   0x41, 0x89, 0xc7, 0x29, 0xc5, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0xa6, 0xc7, 0xff, 0xff, 0x41,
   0x8b, 0x56, 0x14, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xbe, 0x06, 0x00, 0x00, 0x00, 0x01, 0xea, 0x48,
   0x63, 0xd2, 0xe8, 0x9e, 0xcc, 0xff, 0xff, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0x41, 0x0f, 0xb6, 0xd7,
   0xbe, 0x02, 0x00, 0x00, 0x00, 0xe8, 0x8b, 0xcc, 0xff, 0xff, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xbe,
   0x38, 0x00, 0x00, 0x00, 0xe8, 0x0c, 0xc6, 0xff, 0xff, 0x48, 0x8b, 0x44, 0x24, 0x70, 0x45, 0x31,
   0xc0, 0x31, 0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x8b, 0x48,
   0x14, 0x01, 0xe9, 0x48, 0x63, 0xed, 0x89, 0xc8, 0xb9, 0x89, 0x00, 0x00, 0x00, 0xc1, 0xe0, 0x03,
   0x50, 0x6a, 0x03, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0xe8, 0x35, 0xc7, 0xff, 0xff,
   0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0xc6, 0x04, 0x28, 0x00, 0x48, 0x8b, 0x84, 0x24,
   0xc8, 0x01, 0x00, 0x00, 0xc7, 0x04, 0xa8, 0xff, 0xff, 0xff, 0xff, 0x8b, 0x84, 0x24, 0xb8, 0x01,
   0x00, 0x00, 0x48, 0x83, 0xc4, 0x20, 0xe9, 0x6a, 0xf5, 0xff, 0xff]

theorem xjo7_call_code : textCode ⊢ codeAt 0x40f5eb#64 xjo7CallCode := textCode_code (by decide +kernel)

variable [HG : HeapGS]

omit HG in
set_option maxHeartbeats 4000000 in
/-- One byte store of the loop at `0x40f5cc`: `buf[a + k] = D >> 8k`. -/
theorem xjo7_byte {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f5cc#64) (h0 : (g .GPR)[0]! = b + BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (h2 : gpr32 g 5 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40f52d#64 xjo7RetCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x40f5df#64 else 0x40f5cc#64) ∧
          (g' .GPR)[0]! = b + BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 5 = D ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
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
  have hr' : f .RIP = if k = 3 then 0x40f5df#64 else 0x40f5cc#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_pos h3, if_neg (by rw [xjf_cmp32 hk]; simpa using h3)]
    · rw [if_neg h3, if_pos ((xjf_cmp32 hk).2 h3)]
  have r1' : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [t1p]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have r0 : (f .GPR)[0]! = b + BitVec.ofNat 64 (a + (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have r2 : gpr32 f 5 = D := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG]; exact h2
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  ihave Hb := Kb $$ %((D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8) [Hw]
  · rw [ptsN_eq_bytes]; iexact Hw
  rw [xjf_byteval D hk]
  iapply K $$ %f %⟨hcfg, hr', r0, r1', r2, rk⟩ Hb

omit HG in
/-- The whole loop at `0x40f5cc`: `buf[a .. a + 3] = D`. -/
theorem xjo7_p4 {E : CoPset} {Φ : Byte → IP} {g : Regs} {a : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f5cc#64) (h0 : (g .GPR)[0]! = b + BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (h2 : gpr32 g 5 = D) (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40f52d#64 xjo7RetCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40f5df#64 ∧ (g' .GPR)[0]! = b + BitVec.ofNat 64 (a + 4) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        gbuf b cap (xjSet4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hb K
  iapply (xjo7_byte (k := 0) (a := a) (bs := bs) (b := b) hcfg hrip (by rw [h0]; rfl) (by rw [h1]; try rfl) h2 (by omega) (by omega) hc) $$ Hc Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hb
  rw [if_neg (by decide)] at p1
  iapply (xjo7_byte (k := 1) c1 p1 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hb
  rw [if_neg (by decide)] at p2
  iapply (xjo7_byte (k := 2) c2 p2 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hb
  rw [if_neg (by decide)] at p3
  iapply (xjo7_byte (k := 3) c3 p3 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g4 %⟨c4, p4, a4, -, -, e4⟩ Hb
  rw [if_pos rfl] at p4
  rw [show xjSet4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, a4, fun i h0 h1 h2 => by rw [e4 i h0 h1 h2, e3 i h0 h1 h2, e2 i h0 h1 h2, e1 i h0 h1 h2]⟩
  iexact Hb

/-- A block of `m` slots below `S`, cut for a call with the return address at `S - 8q` and `k`
slots for the callee below it. -/
theorem xjo7_layc {S : Addr} (m q k : Nat) (hq : 1 ≤ q) (hm : q + k ≤ m) (hm2 : 8 * m < 2 ^ 64) :
    slots (S - BitVec.ofNat 64 (8 * m)) m ⊢
      slots (S - BitVec.ofNat 64 (8 * m)) (m - (q + k)) ∗ slots (S - BitVec.ofNat 64 (8 * (q + k))) k ∗
      (∃ w : BitVec 64, bytesAt (S - BitVec.ofNat 64 (8 * q)) rwPerm (bytesOf 8 w)) ∗
      slots (S - BitVec.ofNat 64 (8 * q) + 8#64) (q - 1) := by
  iintro Hs
  rw [show m = (m - (q + k)) + (k + (1 + (q - 1))) by omega]
  ihave ⟨H0, Hs⟩ := (slots_split (b := S - BitVec.ofNat 64 (8 * (q + k))) _ _
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).1 $$ Hs
  ihave ⟨H1, Hs⟩ := (slots_split (b := S - BitVec.ofNat 64 (8 * q)) _ _
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).1 $$ Hs
  ihave ⟨H2, Hs⟩ := (slots_split (b := S - BitVec.ofNat 64 (8 * q) + 8#64) _ _
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).1 $$ Hs
  ihave H2 := xjo5_cell $$ H2
  rw [show m - (q + k) + (k + (1 + (q - 1))) - (q + k) = m - (q + k) by omega]
  iframe

theorem xjo7_unlayc {S : Addr} (m q k : Nat) (hq : 1 ≤ q) (hm : q + k ≤ m) (hm2 : 8 * m < 2 ^ 64) :
    slots (S - BitVec.ofNat 64 (8 * m)) (m - (q + k)) ∗ slots (S - BitVec.ofNat 64 (8 * (q + k))) (k + 1) ∗
      slots (S - BitVec.ofNat 64 (8 * q) + 8#64) (q - 1) ⊢ slots (S - BitVec.ofNat 64 (8 * m)) m := by
  iintro ⟨H0, H1, H2⟩
  ihave H1 := (slots_split (a := S - BitVec.ofNat 64 (8 * (q + k))) (b := S - BitVec.ofNat 64 (8 * q) + 8#64) (k + 1) (q - 1)
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).2 $$ [H1 H2]
  · iframe
  ihave H := (slots_split (a := S - BitVec.ofNat 64 (8 * m)) (b := S - BitVec.ofNat 64 (8 * (q + k))) (m - (q + k)) (k + 1 + (q - 1))
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega)).2 $$ [H0 H1]
  · iframe
  rw [show m - (q + k) + (k + 1 + (q - 1)) = m by omega]
  iexact H

/-- The return-address cell and the callee's slots, merged back. -/
theorem xjo7_ra {a : Addr} {k : Nat} {w : BitVec 64} :
    slots (a - BitVec.ofNat 64 (8 * k)) k ∗ bytesAt a rwPerm (bytesOf 8 w) ⊢
      slots (a - BitVec.ofNat 64 (8 * k)) (k + 1) := by
  iintro ⟨H0, H1⟩
  ihave H1 := xjo5_uncell $$ H1
  iapply (slots_split (a := a - BitVec.ofNat 64 (8 * k)) (b := a) k 1 (by bv_omega)).2
  iframe

/-- The opcode at `pc`. -/
theorem xjo7_code_byte {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.fc.len) :
    fnRo p fi ⊢ bytesQ (fi.codeP + BitVec.ofNat 64 i) .discard rwPerm
      (bytesOf 1 (BitVec.ofNat 8 (fi.fc.byte i) : BitVec (8 * 1))) := by
  iintro #Hf
  ihave #H := xjo5_code_b (i := i) h $$ Hf
  have : bytesOf 1 (BitVec.ofNat 8 (fi.fc.byte i) : BitVec (8 * 1)) = [fi.fc.code.getD i 0] := by
    rw [xgi_bytesOf1]; simp [FnCode.byte]
  rw [this]
  iexact H

theorem xjo7_tyinv {st : List Nat} {ss : List Int} {lt : List Nat} {k : Nat}
    (h : xjTyInv st ss lt) : xjTyInv (st.set k 0) (ss.set k (-1)) lt := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simp [h1], by simpa using h2, h3, h4, ?_, h6, ?_⟩
  · intro t ht
    rcases List.mem_or_eq_of_mem_set ht with ht | rfl
    · exact h5 t ht
    · omega
  · intro t ht
    rcases List.mem_or_eq_of_mem_set ht with ht | rfl
    · exact h7 t ht
    · omega

theorem xjo7_i32_len : ∀ ws : List (BitVec 32), (xjI32 ws).length = 4 * ws.length
  | [] => rfl
  | w :: ws => by rw [xgi_i32_cons, List.length_append, xjo7_i32_len ws]; simp; omega

/-- `store_stack`'s update of the abstract types: the cells `stype[k]` and `ssrc[k]`. -/
theorem xjo7_sst {j pmp : Addr} {s : Jit.JS} {k : Nat} (hk : k < s.stype.length) :
    xjSt j pmp s ⊢ ∃ ps pq : Addr, bytesAt (j + 320#64) rwPerm (bytesOf 8 ps) ∗
      bytesAt (j + 328#64) rwPerm (bytesOf 8 pq) ∗
      (∃ v : BitVec (8 * 1), bytesAt (ps + BitVec.ofNat 64 k) rwPerm (bytesOf 1 v)) ∗
      (∃ w : BitVec 32, bytesAt (pq + BitVec.ofNat 64 (4 * k)) rwPerm (bytesOf 4 w)) ∗
      (bytesAt (j + 320#64) rwPerm (bytesOf 8 ps) -∗ bytesAt (j + 328#64) rwPerm (bytesOf 8 pq) -∗
        bytesAt (ps + BitVec.ofNat 64 k) rwPerm (bytesOf 1 (0#8 : BitVec (8 * 1))) -∗
        bytesAt (pq + BitVec.ofNat 64 (4 * k)) rwPerm (bytesOf 4 (BitVec.ofInt 32 (-1))) -∗
        xjSt j pmp { s with stype := s.stype.set k 0, ssrc := s.ssrc.set k (-1) }) := by
  iintro HS
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  icases Mq with ⟨%hmq, Mq1, Mq2, Mq⟩
  have hinv' := xjo7_tyinv (k := k) hinv
  obtain ⟨hTsl, -⟩ := hinv
  ihave ⟨Bk, Kb⟩ := xgi_byte_at _ k ps (by simp; omega) $$ Ms
  ihave ⟨Wk, Kw⟩ := xgi_word_at _ k pq (by simp; omega) $$ Mq
  rw [ptsN_eq_bytes 8 (j + 320#64) ps, ptsN_eq_bytes 8 (j + 328#64) pq]
  iexists ps, pq
  iframe Pps Ppq
  isplitl [Bk]
  · iexists _; iexact Bk
  isplitl [Wk]
  · iexists _; iexact Wk
  iintro Pps Ppq Bk Wk
  ihave Ms := Kb $$ %_ Bk
  ihave Mq := Kw $$ %_ Wk
  iapply Hback
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact hinv'
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  iframe Pps Ppq Ppl Ml
  have e1 : (s.stype.map (BitVec.ofNat 8)).set k (0#8 : BitVec (8 * 1)) = (s.stype.set k 0).map (BitVec.ofNat 8) := by
    rw [List.map_set]
  have e2 : (s.ssrc.map (BitVec.ofInt 32)).set k (BitVec.ofInt 32 (-1)) = (s.ssrc.set k (-1)).map (BitVec.ofInt 32) := by
    rw [List.map_set]
  rw [e1, e2, List.length_set, List.length_set]
  isplitl [Ms1 Ms2 Ms]
  · iframe Ms1 Ms2
    isplitr
    · ipureintro; simpa using hms
    iexact Ms
  · iframe Mq1 Mq2
    isplitr
    · ipureintro; refine ⟨hmq.1, hmq.2.1, by simpa using hmq.2.2.1, ?_⟩; rw [xjo7_i32_len]; simp
    iexact Mq

/-- `j.epilogue`. -/
theorem xjo7_epi {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ bytesAt (j + 52#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 s.epilogue)) ∗
      (bytesAt (j + 52#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 s.epilogue)) -∗ xjSt j pmp s) := by
  unfold xjSt xjDE
  iintro ⟨%hf, Hb, Hp, Hx, ⟨Hd, He⟩, Hy, Hz⟩
  rw [ptsN_eq_bytes 4 (j + 52#64)]
  iframe He
  iintro He
  isplitr
  · ipureintro; exact hf
  iframe

end SafeJIT.X86.Sep
