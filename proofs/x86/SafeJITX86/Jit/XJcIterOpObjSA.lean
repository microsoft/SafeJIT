import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjSM
import SafeJITX86.Jit.XJcIterOpObjGA

/-! # `xji_case` for `SET_PROP` (`0x40b94c`): the slot type read and `loadStack RDI ko` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit

theorem xjo10_spA_model (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    jexec (xo10SpA pc d) i s = jexec (genIcCheck RDI RSI) i
      { s with buf := (s.buf ++ emitB 0 1 0x8b 7 true 3 (((i.fc.nlocals : Int) + (d - 2)) * 8) ++
        liB 6 (icAddr i pc) ++ emitB 0 1 0x8b 2 true 3 (((i.fc.nlocals : Int) + (d - 1)) * 8)) } := by
  simp only [xo10SpA, loadStack, LOAD, stackOff, jexec_bind, jexec_emit, jexec_LI, RDI, RSI, RDX,
    R_SLOTS, RBX]
  rfl

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoSaCode : List Byte :=
  [0x48, 0x8b, 0x94, 0x24, 0xa0, 0x01, 0x00, 0x00, 0x8d, 0x4d, 0xfe, 0x49, 0x63, 0xf7, 0x41, 0xb9,
   0x01, 0x00, 0x00, 0x00, 0x01, 0xc8, 0x89, 0x4c, 0x24, 0x08, 0x41, 0xb8, 0x07, 0x00, 0x00, 0x00,
   0xb9, 0x8b, 0x00, 0x00, 0x00, 0x0f, 0xb6, 0x34, 0x32, 0xc1, 0xe0, 0x03, 0xba, 0x01, 0x00, 0x00,
   0x00, 0x40, 0x88, 0x74, 0x24, 0x10, 0x31, 0xf6, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70,
   0xe8, 0x2f, 0xcf, 0xff, 0xff, 0x48, 0x8b, 0x44, 0x24, 0x70, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xbe,
   0x06, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x50, 0x20, 0x48, 0x8b, 0x40, 0x78, 0x42, 0x0f, 0xb7, 0x54,
   0x2a, 0x01, 0x48, 0x8d, 0x14, 0x52, 0x48, 0x8d, 0x14, 0xd0, 0xe8, 0x15, 0xd4, 0xff, 0xff, 0x48,
   0x8b, 0x44, 0x24, 0x70, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x02, 0x00, 0x00, 0x00,
   0xb9, 0x8b, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x44, 0x03, 0x78, 0x14,
   0x44, 0x89, 0xf8, 0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00,
   0x00, 0xe8, 0xce, 0xce, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x20, 0x48, 0x8d, 0x6c, 0x24, 0x50, 0x48,
   0x8d, 0x7c, 0x24, 0x60, 0x48, 0x89, 0xee, 0xe8, 0x48, 0xdf, 0xff, 0xff]

theorem xjo10_sa_code : textCode ⊢ codeAt 0x40b94c#64 xjoSaCode := textCode_code (by decide +kernel)

theorem xjo10_sx32 (x : Nat) (h : x < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x)) = BitVec.ofNat 64 x := by
  have e : BitVec.setWidth 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  rw [e, BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · simp [BitVec.msb_eq_decide]; omega

theorem xjo10_m2 (d : Nat) (h1 : 2 ≤ d) (h2 : d < 2 ^ 16) :
    BitVec.ofNat 64 d + 18446744073709551614#64 = BitVec.ofNat 64 (d - 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40b94c` → `0x40b991`: `vtype = stype[d - 1]` (kept at `S + 0x10`), `ko` at `S + 8` and
`loadStack RDI ko`. -/
theorem xjo10_spA1 {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm}
    {S pmp : Addr} {i : Jit.JIn} {s : Jit.JS} {nl d : Nat} {w8 : BitVec 32} {w10 : BitVec (8 * 1)}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40b94c#64) (h4 : (f .GPR)[4]! = S)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 nl) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 (d - 1))
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 d) (hnli : i.fc.nlocals = nl)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hd1 : 2 ≤ d) (hd2 : d < 2 ^ 16)
    (hnl : nl ≤ 65535) (hk : d - 1 < s.stype.length) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ codeAt 0x40b94c#64 xjoSaCode -∗
      slots (S - 360#64) 45 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 w8) -∗ bytesAt (S + 0x10#64) rwPerm (bytesOf 1 w10) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b991#64 ∧ (f' .GPR)[4]! = S - 16#64 ∧
          (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
        slots (S - 360#64) 45 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp { s with buf := s.buf ++ Jit.emitB 0 1 0x8b 7 true 3 (((nl : Int) + ((d : Int) - 2)) * 8) } -∗
        bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 (d - 2))) -∗
        bytesAt (S + 0x10#64) rwPerm (bytesOf 1 (BitVec.ofNat 8 (s.stype.getD (d - 1) 0) : BitVec (8 * 1))) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hc Hs Hos Hst H8 H10 K
  ihave ⟨%ps, Hps, Hty, Kty⟩ := xjo10_styR (k := d - 1) hk $$ Hst
  have L := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  generalize hG0 : f .GPR = G0 at *
  xstep Hc with Hps (v := ps)
  all_goals try (rw [h4, show S + 416#64 = S + 0x60#64 + 320#64 by bv_omega])
  all_goals try pside
  xstep Hc
  have hse : BitVec.signExtend 64 (gpr32 f 15) = BitVec.ofNat 64 (d - 1) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
    exact xjo10_sx32 _ (by omega)
  xstep Hc
  xstep Hc
  have hp0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 nl := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h0]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have hp1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 (d - 2) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
    rw [xjo10_m2 d hd1 (by omega)]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  have hcx : gpr32 f 1 = BitVec.ofNat 32 (d - 2) := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
    rw [xjo10_m2 d hd1 (by omega)]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with H8 writes (bytesOf 4 (BitVec.ofNat 32 (d - 2)))
  all_goals try (rw [h4]; (try rw [hcx]))
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc with Hty (v := (BitVec.ofNat 8 (s.stype.getD (d - 1) 0) : BitVec (8 * 1)))
  all_goals try rw [hse]
  all_goals try pside
  have hq : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (nl + (d - 2)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, hp0, hp1]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  xstep Hc
  xstep Hc with H10 writes (bytesOf 1 (BitVec.ofNat 8 (s.stype.getD (d - 1) 0) : BitVec (8 * 1)))
  all_goals try (rw [h4])
  all_goals try pside
  ihave Hst := Kty $$ Hps Hty
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((nl + (d - 2)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, hq]
    exact xjo5_shl3 _ (by omega)
  have hk0 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have eF := hgpr
  clear hq hcx hp0 hp1 hse
  generalize hF : f .GPR = F1 at *
  xstep Hc
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((nl + (d - 2)) * 8)))
  all_goals try (rw [hsp]; (try rw [hrax]); rw [show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40b991#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 7 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk0 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((nl + (d - 2)) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((nl : Int) + ((d : Int) - 2)) * 8) := by
    rw [show ((nl : Int) + ((d : Int) - 2)) * 8 = (((nl + (d - 2)) * 8 : Nat) : Int) by omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := i)
    (s := s) (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((nl + (d - 2)) * 8)) (rm := 3)
    (disp := ((nl : Int) + ((d : Int) - 2)) * 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4'⟩ Hs31 Hos Hst
  subst hra2
  rw [Jit.jexec_emit]
  have U := xjo5_unlay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  iapply K $$ %f4 %⟨hcfg4, hrip4, by rw [h44]; bv_omega, fun i hi => (hk4' i hi).trans (hk1 i hi)⟩
    Hs Hos Hst H8 H10
end


end SafeJIT.X86.Sep
