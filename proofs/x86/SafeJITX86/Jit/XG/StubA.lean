import SafeJITX86.Jit.XG.ApplyFixups
import SafeJITX86.Jit.XGenBuf
import SafeJITX86.BridgeW7

/-! `gen_stub` (`src/x86_64/jit.c`), part 1: the model of the stub and the byte-patch loops. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86

/-- `patchAll` of guards to `M`. -/
def xstPA (bs : List Byte) (M : Nat) : List Nat → List Byte
  | [] => bs
  | g :: gs => xstPA (xafSet4 bs g (Jit.relTo g M)) M gs

theorem xstPA_length (M : Nat) : ∀ (gs : List Nat) (bs : List Byte), (xstPA bs M gs).length = bs.length
  | [], _ => rfl
  | g :: gs, bs => by rw [xstPA, xstPA_length M gs, xaf_set4_length]

theorem xst_patchTo (a t : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.patchTo a t) i s = ((), { s with buf := xafSet4 s.buf a (Jit.relTo a t) }) := rfl

theorem xst_patchAll (i : Jit.JIn) : ∀ (gs : List Nat) (s : Jit.JS),
    Jit.jexec (Jit.patchAll gs) i s = ((), { s with buf := xstPA s.buf s.buf.length gs })
  | [], s => rfl
  | g :: gs, s => by
    rw [Jit.patchAll, Jit.jexec_bind]
    have : Jit.jexec (Jit.patchHere g) i s = ((), { s with buf := xafSet4 s.buf g (Jit.relTo g s.buf.length) }) := rfl
    rw [this]; dsimp only
    rw [xst_patchAll i gs, xaf_set4_length]; rfl

/-- The code after the stub. -/
def xstBuf (i : Jit.JIn) (s : Jit.JS) (pc : Nat) : List Byte :=
  let L1 := s.buf ++ Jit.branchFwdB none
  let L2 := xstPA L1 L1.length s.guards
  let L3 := L2 ++ Jit.liB 0 pc ++ Jit.liB 1 (i.fc.depthAt pc) ++ Jit.branchFwdB none
  let L4 := xafSet4 L3 (L3.length - 4) (Jit.relTo (L3.length - 4) s.deoptExit)
  xafSet4 L4 (L1.length - 4) (Jit.relTo (L1.length - 4) L3.length)

theorem xst_model (i : Jit.JIn) (s : Jit.JS) (pc : Nat) (hg : s.guards ≠ []) :
    Jit.jexec (Jit.genStub pc) i s = ((), { s with buf := xstBuf i s pc }) := by
  have hg' : s.guards.length ≠ 0 := by simpa using hg
  simp only [Jit.genStub, Jit.jexec_bind, Jit.jexec_get, hg', if_true, ne_eq, not_false_eq_true]
  rw [show Jit.jumpFwd = Jit.branchFwd none from rfl, Jit.jexec_branchFwdB]; dsimp only
  rw [xst_patchAll]; dsimp only
  rw [Jit.jexec_LI]; dsimp only
  rw [Jit.jexec_LI]; dsimp only
  rw [Jit.jumpBack, Jit.jexec_bind, show Jit.jumpFwd = Jit.branchFwd none from rfl, Jit.jexec_branchFwdB]; dsimp only
  rw [xst_patchTo]; dsimp only
  rw [show ∀ (a : Nat) (s : Jit.JS), Jit.jexec (Jit.patchHere a) i s =
    ((), { s with buf := xafSet4 s.buf a (Jit.relTo a s.buf.length) }) from fun _ _ => rfl]
  simp only [xaf_set4_length]
  rfl

open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]

/-- The bytes of `gen_stub`, `0x40c9a0`–`0x40ca8d`. -/
def xstCode : List Byte :=
  [0x8b, 0x97, 0x38, 0x01, 0x00, 0x00, 0x85, 0xd2, 0x75, 0x06, 0xc3, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x41, 0x54, 0x4c, 0x63, 0xe6, 0xbe, 0xff, 0xff, 0xff, 0xff, 0x55, 0x53, 0x48, 0x89, 0xfb, 0xe8,
   0xac, 0xf2, 0xff, 0xff, 0x48, 0x63, 0xe8, 0x8b, 0x83, 0x38, 0x01, 0x00, 0x00, 0x85, 0xc0, 0x7e,
   0x3b, 0x45, 0x31, 0xc0, 0x0f, 0x1f, 0x40, 0x00, 0x4a, 0x63, 0x44, 0x83, 0x38, 0x8b, 0x7b, 0x10,
   0x31, 0xc9, 0x8d, 0x50, 0x04, 0x29, 0xd7, 0x48, 0x8b, 0x53, 0x08, 0x89, 0xfe, 0xd3, 0xee, 0x83,
   0xc1, 0x08, 0x40, 0x88, 0x34, 0x02, 0x48, 0x83, 0xc0, 0x01, 0x83, 0xf9, 0x20, 0x75, 0xe8, 0x49,
   0x83, 0xc0, 0x01, 0x44, 0x39, 0x83, 0x38, 0x01, 0x00, 0x00, 0x7f, 0xcc, 0x4c, 0x89, 0xe2, 0x31,
   0xf6, 0x48, 0x89, 0xdf, 0xe8, 0x67, 0xfc, 0xff, 0xff, 0x48, 0x8b, 0x03, 0xbe, 0x01, 0x00, 0x00,
   0x00, 0x48, 0x89, 0xdf, 0x48, 0x8b, 0x40, 0x40, 0x4a, 0x0f, 0xbf, 0x14, 0x60, 0xe8, 0x4e, 0xfc,
   0xff, 0xff, 0x44, 0x8b, 0x63, 0x30, 0x48, 0x89, 0xdf, 0xbe, 0xff, 0xff, 0xff, 0xff, 0xe8, 0x2d,
   0xf2, 0xff, 0xff, 0x31, 0xc9, 0x8d, 0x50, 0x04, 0x44, 0x89, 0xe7, 0x48, 0x98, 0x29, 0xd7, 0x48,
   0x8b, 0x53, 0x08, 0x89, 0xfe, 0xd3, 0xee, 0x83, 0xc1, 0x08, 0x40, 0x88, 0x34, 0x02, 0x48, 0x83,
   0xc0, 0x01, 0x83, 0xf9, 0x20, 0x75, 0xe8, 0x8b, 0x73, 0x10, 0x8d, 0x45, 0x04, 0x31, 0xc9, 0x29,
   0xc6, 0x48, 0x8b, 0x43, 0x08, 0x89, 0xf2, 0xd3, 0xea, 0x83, 0xc1, 0x08, 0x88, 0x14, 0x28, 0x48,
   0x83, 0xc5, 0x01, 0x83, 0xf9, 0x20, 0x75, 0xe9, 0x5b, 0x5d, 0x41, 0x5c, 0xc3]

theorem xstCode_code : textCode ⊢ codeAt 0x40c9a0#64 xstCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- One byte store of the `rel32` loop at `0x40c9e7`: `buf[a + k] = D >> 8k`. -/
theorem xst_byteA {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b j : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40c9e7#64) (h3 : (g .GPR)[3]! = j)
    (h0 : (g .GPR)[0]! = BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (h7 : gpr32 g 7 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40c9a0#64 xstCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x40c9ff#64 else 0x40c9e7#64) ∧
          (g' .GPR)[0]! = BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 7 = D ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Hb K
  simp only [gpr32] at h7
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (j + 8#64)]
  xstep Hc with Hp (v := b)
  all_goals try rw [h3]
  all_goals try pside
  have v7 : gpr32 f 7 = D := by
    rw [← h7]; simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [v7] at hgpr
  have v6 : gpr32 f 6 = D := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [v6, h1] at hgpr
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
  have r7 : gpr32 f 7 = D := by
    rw [← h7]; simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (f .GPR)[i]! = G0[i]! := by
    intro i a0 a1 a2 a6; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  simp only [gpr32] at c1 r7
  clear hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc
  xstep Hc
  simp only [gpr32, hF, c1] at hrip
  have hrip' : f .RIP = if k = 3 then 0x40c9ff#64 else 0x40c9e7#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_neg (mt (xaf_cmp32 hk).1 (by simpa using h3)), if_pos h3]
    · rw [if_pos ((xaf_cmp32 hk).2 h3), if_neg h3]
  iapply K $$ %f %⟨hcfg, hrip', by rw [hgpr]; exact r0,
    by rw [hgpr]; exact r1, by simp only [gpr32, hgpr]; exact r7,
    fun i a0 a1 a2 a6 => by rw [hgpr]; exact rk i a0 a1 a2 a6⟩ Hp Hb

set_option maxHeartbeats 4000000 in
/-- One byte store of the `rel32` loop at `0x40ca4f`: `buf[a + k] = D >> 8k`. -/
theorem xst_byteB {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b j : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ca4f#64) (h3 : (g .GPR)[3]! = j)
    (h0 : (g .GPR)[0]! = BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (h7 : gpr32 g 7 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40c9a0#64 xstCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x40ca67#64 else 0x40ca4f#64) ∧
          (g' .GPR)[0]! = BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 7 = D ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Hb K
  simp only [gpr32] at h7
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (j + 8#64)]
  xstep Hc with Hp (v := b)
  all_goals try rw [h3]
  all_goals try pside
  have v7 : gpr32 f 7 = D := by
    rw [← h7]; simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [v7] at hgpr
  have v6 : gpr32 f 6 = D := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [v6, h1] at hgpr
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
  have r7 : gpr32 f 7 = D := by
    rw [← h7]; simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (f .GPR)[i]! = G0[i]! := by
    intro i a0 a1 a2 a6; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  simp only [gpr32] at c1 r7
  clear hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc
  xstep Hc
  simp only [gpr32, hF, c1] at hrip
  have hrip' : f .RIP = if k = 3 then 0x40ca67#64 else 0x40ca4f#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_neg (mt (xaf_cmp32 hk).1 (by simpa using h3)), if_pos h3]
    · rw [if_pos ((xaf_cmp32 hk).2 h3), if_neg h3]
  iapply K $$ %f %⟨hcfg, hrip', by rw [hgpr]; exact r0,
    by rw [hgpr]; exact r1, by simp only [gpr32, hgpr]; exact r7,
    fun i a0 a1 a2 a6 => by rw [hgpr]; exact rk i a0 a1 a2 a6⟩ Hp Hb

set_option maxHeartbeats 4000000 in
/-- One byte store of the `rel32` loop at `0x40ca71`: `buf[a + k] = D >> 8k`. -/
theorem xst_byteC {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b j : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ca71#64) (h3 : (g .GPR)[3]! = j)
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (h6 : gpr32 g 6 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40c9a0#64 xstCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x40ca88#64 else 0x40ca71#64) ∧
          (g' .GPR)[5]! = BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 6 = D ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 5 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
        gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Hb K
  simp only [gpr32] at h6
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (j + 8#64)]
  xstep Hc with Hp (v := b)
  all_goals try rw [h3]
  all_goals try pside
  have v6 : gpr32 f 6 = D := by
    rw [← h6]; simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  xstep Hc
  rw [v6] at hgpr
  have v2 : gpr32 f 2 = D := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [v2, h1] at hgpr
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
  all_goals try (rw [h5])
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
  have r5 : (f .GPR)[5]! = BitVec.ofNat 64 (a + (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h5]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have r6 : gpr32 f 6 = D := by
    rw [← h6]; simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 5 → (f .GPR)[i]! = G0[i]! := by
    intro i a0 a1 a2 a5; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  simp only [gpr32] at c1 r6
  clear hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc
  xstep Hc
  simp only [gpr32, hF, c1] at hrip
  have hrip' : f .RIP = if k = 3 then 0x40ca88#64 else 0x40ca71#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_neg (mt (xaf_cmp32 hk).1 (by simpa using h3)), if_pos h3]
    · rw [if_pos ((xaf_cmp32 hk).2 h3), if_neg h3]
  iapply K $$ %f %⟨hcfg, hrip', by rw [hgpr]; exact r5,
    by rw [hgpr]; exact r1, by simp only [gpr32, hgpr]; exact r6,
    fun i a0 a1 a2 a5 => by rw [hgpr]; exact rk i a0 a1 a2 a5⟩ Hp Hb

/-- The whole loop at `0x40c9e7`: `buf[a .. a + 3] = D`. -/
theorem xst_p4A {E : CoPset} {Φ : Byte → IP} {g : Regs} {a : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b j : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40c9e7#64) (h3 : (g .GPR)[3]! = j) (hI : (g .GPR)[0]! = BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (hD : gpr32 g 7 = D) (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40c9a0#64 xstCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40c9ff#64 ∧ (g' .GPR)[0]! = BitVec.ofNat 64 (a + 4) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xafSet4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Hb K
  iapply (xst_byteA (k := 0) (a := a) (bs := bs) (b := b) hcfg hrip h3 (by rw [hI]; rfl) (by rw [h1]; try rfl) hD (by omega) (by omega) hc) $$ Hc Hp Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hp Hb
  rw [if_neg (by decide)] at p1
  have q3 : (g1 .GPR)[3]! = j := by rw [e1 3 (by decide) (by decide) (by decide) (by decide), h3]
  iapply (xst_byteA (k := 1) c1 p1 q3 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hp Hb
  rw [if_neg (by decide)] at p2
  have q3 : (g2 .GPR)[3]! = j := by rw [e2 3 (by decide) (by decide) (by decide) (by decide), q3]
  iapply (xst_byteA (k := 2) c2 p2 q3 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hp Hb
  rw [if_neg (by decide)] at p3
  have q3 : (g3 .GPR)[3]! = j := by rw [e3 3 (by decide) (by decide) (by decide) (by decide), q3]
  iapply (xst_byteA (k := 3) c3 p3 q3 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g4 %⟨c4, p4, a4, -, -, e4⟩ Hp Hb
  rw [if_pos rfl] at p4
  rw [show xafSet4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, a4, fun i h0 h1 h2 h6 => by
    rw [e4 i h0 h1 h2 h6, e3 i h0 h1 h2 h6, e2 i h0 h1 h2 h6, e1 i h0 h1 h2 h6]⟩ Hp Hb

/-- The whole loop at `0x40ca4f`: `buf[a .. a + 3] = D`. -/
theorem xst_p4B {E : CoPset} {Φ : Byte → IP} {g : Regs} {a : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b j : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ca4f#64) (h3 : (g .GPR)[3]! = j) (hI : (g .GPR)[0]! = BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (hD : gpr32 g 7 = D) (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40c9a0#64 xstCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40ca67#64 ∧ (g' .GPR)[0]! = BitVec.ofNat 64 (a + 4) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xafSet4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Hb K
  iapply (xst_byteB (k := 0) (a := a) (bs := bs) (b := b) hcfg hrip h3 (by rw [hI]; rfl) (by rw [h1]; try rfl) hD (by omega) (by omega) hc) $$ Hc Hp Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hp Hb
  rw [if_neg (by decide)] at p1
  have q3 : (g1 .GPR)[3]! = j := by rw [e1 3 (by decide) (by decide) (by decide) (by decide), h3]
  iapply (xst_byteB (k := 1) c1 p1 q3 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hp Hb
  rw [if_neg (by decide)] at p2
  have q3 : (g2 .GPR)[3]! = j := by rw [e2 3 (by decide) (by decide) (by decide) (by decide), q3]
  iapply (xst_byteB (k := 2) c2 p2 q3 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hp Hb
  rw [if_neg (by decide)] at p3
  have q3 : (g3 .GPR)[3]! = j := by rw [e3 3 (by decide) (by decide) (by decide) (by decide), q3]
  iapply (xst_byteB (k := 3) c3 p3 q3 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g4 %⟨c4, p4, a4, -, -, e4⟩ Hp Hb
  rw [if_pos rfl] at p4
  rw [show xafSet4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, a4, fun i h0 h1 h2 h6 => by
    rw [e4 i h0 h1 h2 h6, e3 i h0 h1 h2 h6, e2 i h0 h1 h2 h6, e1 i h0 h1 h2 h6]⟩ Hp Hb

/-- The whole loop at `0x40ca71`: `buf[a .. a + 3] = D`. -/
theorem xst_p4C {E : CoPset} {Φ : Byte → IP} {g : Regs} {a : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b j : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ca71#64) (h3 : (g .GPR)[3]! = j) (hI : (g .GPR)[5]! = BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (hD : gpr32 g 6 = D) (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40c9a0#64 xstCode -∗ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40ca88#64 ∧ (g' .GPR)[5]! = BitVec.ofNat 64 (a + 4) ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 5 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ gbuf b cap (xafSet4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hp Hb K
  iapply (xst_byteC (k := 0) (a := a) (bs := bs) (b := b) hcfg hrip h3 (by rw [hI]; rfl) (by rw [h1]; try rfl) hD (by omega) (by omega) hc) $$ Hc Hp Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hp Hb
  rw [if_neg (by decide)] at p1
  have q3 : (g1 .GPR)[3]! = j := by rw [e1 3 (by decide) (by decide) (by decide) (by decide), h3]
  iapply (xst_byteC (k := 1) c1 p1 q3 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hp Hb
  rw [if_neg (by decide)] at p2
  have q3 : (g2 .GPR)[3]! = j := by rw [e2 3 (by decide) (by decide) (by decide) (by decide), q3]
  iapply (xst_byteC (k := 2) c2 p2 q3 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hp Hb
  rw [if_neg (by decide)] at p3
  have q3 : (g3 .GPR)[3]! = j := by rw [e3 3 (by decide) (by decide) (by decide) (by decide), q3]
  iapply (xst_byteC (k := 3) c3 p3 q3 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hp Hb
  iintro %g4 %⟨c4, p4, a4, -, -, e4⟩ Hp Hb
  rw [if_pos rfl] at p4
  rw [show xafSet4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, a4, fun i h0 h1 h2 h6 => by
    rw [e4 i h0 h1 h2 h6, e3 i h0 h1 h2 h6, e2 i h0 h1 h2 h6, e1 i h0 h1 h2 h6]⟩ Hp Hb

/-- Open `xgW` for the stub: the code buffer, the guards and `deopt_exit`; a new code of the
same length closes it again. -/
theorem xst_open {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ∃ (b : Addr) (cap : Nat) (vs : List (BitVec 32)),
      ⌜s.buf.length ≤ cap ∧ s.buf.length < 2 ^ 29 ∧ s.guards.length ≤ 64 ∧ vs.length = 64 ∧
        vs.take s.guards.length = s.guards.map (BitVec.ofNat 32) ∧ XTL e.i s⌝ ∗
      ptsN (e.j + 8#64) (.own 1) rwPerm 8 b ∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗ gbuf b cap s.buf ∗
      bytesAt (e.j + 56#64) rwPerm (xjI32 vs) ∗
      ptsN (e.j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) ∗
      ptsN (e.j + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.deoptExit) ∗
      (∀ bs, ⌜bs.length = s.buf.length⌝ -∗ ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗
        ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗ gbuf b cap bs -∗
        bytesAt (e.j + 56#64) rwPerm (xjI32 vs) -∗
        ptsN (e.j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) -∗
        ptsN (e.j + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.deoptExit) -∗
        xgW e n sp { s with buf := bs }) := by
  unfold xgW xgR xjSt xjBuf xjGuards xjDE
  iintro ⟨%hk, Hs, Hos, ⟨%hfx, ⟨%b, %cap, %⟨hc1, hc2⟩, Hb8, Hl, Hcap, Hb⟩, Hpm, Hfx, ⟨Hde, Hep⟩,
    ⟨%vs, %⟨hv1, hv2, hv3⟩, Hv, Hng, Hnt⟩, HT, Hf⟩, Hfn, HL, Hfb, %ht⟩
  ihave ⟨%hbc, Hb⟩ := xaf_gbuf_len $$ Hb
  iexists b, cap, vs
  isplitr; · ipureintro; exact ⟨hbc, hc2, hv1, hv2, hv3, ht⟩
  iframe Hb8 Hl Hb Hv Hng Hde
  iintro %bs %hbs Hb8 Hl Hb Hv Hng Hde
  rw [hbs]
  iframe Hs Hos Hb8 Hl Hcap Hb Hpm Hfx Hde Hep Hv Hng Hnt HT Hf Hfn HL Hfb
  isplitr; · ipureintro; exact hk
  isplitr; · ipureintro; exact ⟨hfx, ⟨hc1, hc2⟩, hv1, hv2, hv3⟩
  ipureintro; exact ht.mono (by omega)

end SafeJIT.X86.Sep
