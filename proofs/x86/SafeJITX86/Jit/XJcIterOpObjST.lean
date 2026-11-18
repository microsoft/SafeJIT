import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjSF
import SafeJITX86.Jit.XJcIterOpObjNT

/-! # `xji_case` for `SET_PROP`: `storeStack RAX (d - 2) t` and the test of the number of guards
(`0x40bc78` → `0x40b728` / `0x40bce0`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoStCode : List Byte :=
  [0x48, 0x8b, 0x44, 0x24, 0x60, 0x48, 0x63, 0x6c, 0x24, 0x08, 0x45, 0x31, 0xc0, 0x31, 0xf6, 0x41,
   0xb9, 0x01, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x8b, 0x48, 0x14, 0x01, 0xe9, 0x89,
   0xc8, 0xb9, 0x89, 0x00, 0x00, 0x00, 0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24,
   0x70, 0xe8, 0x12, 0xcc, 0xff, 0xff, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x0f, 0xb6,
   0x4c, 0x24, 0x20, 0x88, 0x0c, 0x28, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xc7, 0x04,
   0xa8, 0xff, 0xff, 0xff, 0xff, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x41, 0x59, 0x41, 0x5a,
   0x85, 0xc0, 0x0f, 0x84, 0x48, 0xfa, 0xff, 0xff]

theorem xjo10_st_code : textCode ⊢ codeAt 0x40bc78#64 xjoStCode := textCode_code (by decide +kernel)

variable [HG : HeapGS]

omit HG in
theorem xjo10_g64 {j pmp : Addr} {s : Jit.JS} : xjSt j pmp s ⊢ ⌜s.guards.length ≤ 64⌝ ∗ xjSt j pmp s := by
  unfold xjSt xjGuards
  iintro ⟨%hfx, Hb, Hpm, Hfx, Hde, ⟨%vs, %hv, Hv, Hn, Ht⟩, Hty, Hf⟩
  isplitr
  · ipureintro; exact hv.1
  isplitr
  · ipureintro; exact hfx
  iframe Hb; iframe Hpm; iframe Hfx; iframe Hde
  isplitl [Hv Hn Ht]
  · iexists vs
    isplitr
    · ipureintro; exact hv
    iframe
  iframe

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40bc78` → `0x40b728` / `0x40bce0`: `STORE R_SLOTS ((nlocals + k) * 8) RAX`, record the type
`t` and source of slot `k`, reload the number of guards and branch on it. -/
theorem xjo10_spStore {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {i : Jit.JIn} {s : Jit.JS} {k nl t : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bc78#64) (h4 : (f .GPR)[4]! = S)
    (hnl : i.fc.nlocals = nl) (hnl2 : nl ≤ 65535)
    (hk : k < 2 ^ 15) (hks : k < s.stype.length) (ht : t < 256)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ codeAt 0x40bc78#64 xjoStCode -∗
      □ bytesQ (p + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 nl)) -∗
      bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 k)) -∗
      bytesAt (S + 0x10#64) rwPerm (bytesOf 1 (BitVec.ofNat 8 t : BitVec (8 * 1))) -∗
      slots (S - 360#64) 45 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ ((f' .RIP = 0x40b728#64 ∧ s.guards = []) ∨ (f' .RIP = 0x40bce0#64 ∧ s.guards ≠ [])) ∧
          (f' .GPR)[4]! = S ∧ (∀ i ∈ [3, 12, 13, 14, 15], (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
        bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
        bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 k)) -∗
        bytesAt (S + 0x10#64) rwPerm (bytesOf 1 (BitVec.ofNat 8 t : BitVec (8 * 1))) -∗
        slots (S - 360#64) 45 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp { s with
          buf := s.buf ++ Jit.emitB 0 1 0x89 0 true 3 (((nl : Int) + (k : Int)) * 8)
          stype := s.stype.set k t
          ssrc := s.ssrc.set k (-1) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hc #Hnl Hp H8 H10 Hs Hos Hst K
  ihave ⟨%hg64, Hst⟩ := xjo10_g64 $$ Hst
  have L := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  generalize hG0 : f .GPR = G0 at *
  xstep Hc with Hp (v := p)
  all_goals try rw [h4]
  all_goals try pside
  xstep Hc with H8 (v := BitVec.ofNat 32 k)
  all_goals try rw [h4]
  all_goals try pside
  have h5k : (f .GPR)[5]! = BitVec.ofNat 64 k := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    have := xjo10_sx32 k (by omega)
    rwa [show BitVec.setWidth 32 (BitVec.ofNat 64 k) = BitVec.ofNat 32 k from by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega] at this
  have e5 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Hnl (v := BitVec.ofNat 32 nl)
  all_goals try (rw [e5]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have g5 : gpr32 f 5 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, h5k]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have g1 : gpr32 f 1 = BitVec.ofNat 32 nl := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have e6 := hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  have hbp : gpr32 f 1 = BitVec.ofNat 32 (nl + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g1, g5]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have e7 := hgpr
  generalize hG3 : f .GPR = G3 at *
  xstep Hc
  xstep Hc
  have hdx : gpr32 f 0 = BitVec.ofNat 32 (nl + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hbp]
    try (apply BitVec.eq_of_toNat_eq; simp)
  xstep Hc
  have hrdx : (f .GPR)[0]! = BitVec.ofNat 64 ((nl + k) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hdx]
    exact xjo5_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr, e7, e6, e5]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((nl + k) * 8)))
  all_goals try (rw [hsp]; (try rw [hrdx]); rw [show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40bcae#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF, e7, e6]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF, e7, e6]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF, e7, e6]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF, e7, e6]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk4 : ∀ i ∈ [3, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, e7, e6, e5]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have h5c : (f .GPR)[5]! = BitVec.ofNat 64 k := by
    rw [hgpr, eF, e7, e6]; simp (disch := decide) only [vector_set!_getElem!_ne, h5k]
  have hvd : (BitVec.ofNat 64 ((nl + k) * 8)).setWidth 32 = BitVec.ofInt 32 (((nl : Int) + (k : Int)) * 8) := by
    rw [show ((nl : Int) + (k : Int)) * 8 = (((nl + k) * 8 : Nat) : Int) by omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := i)
    (s := s) (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((nl + k) * 8)) (rm := 3)
    (disp := ((nl : Int) + (k : Int)) * 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4'⟩ Hs31 Hos Hst
  subst hra2
  have hk5 : ∀ i ∈ [3, 12, 13, 14, 15], (f4 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hk4' i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [calleeSaved]), hk4 i hi]
  have h5' : (f4 .GPR)[5]! = BitVec.ofNat 64 k := by
    rw [hk4' 5 (by simp [calleeSaved]), h5c]
  have h4' : (f4 .GPR)[4]! = S - 16#64 := by rw [h44]; bv_omega
  clear hk4' hk4 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h44 M h5c
  have es : (Jit.jexec (Jit.emit 0 1 137 0 true 3 (((nl : Int) + (k : Int)) * 8)) i s).2 =
      { s with buf := s.buf ++ Jit.emitB 0 1 137 0 true 3 (((nl : Int) + (k : Int)) * 8) } := by
    rw [Jit.jexec_emit]
  rw [es]
  generalize hs2 : ({ s with buf := s.buf ++ Jit.emitB 0 1 137 0 true 3 (((nl : Int) + (k : Int)) * 8) } : Jit.JS) = s2 at *
  have hsd2 : k < s2.stype.length := by rw [← hs2]; exact hks
  have hg2 : s2.guards = s.guards := by rw [← hs2]
  rw [← hg2]
  rw [← hg2] at hg64
  ihave ⟨%ps, %pq, Hps, Hpq, ⟨%v1, H1⟩, ⟨%v4, H4⟩, Hst⟩ := xjo10_sstT (k := k) (t := t) hsd2 ht $$ Hst
  rw [show S + 0x60#64 + 320#64 = S + 0x1a0#64 by bv_omega, show S + 0x60#64 + 328#64 = S + 0x1a8#64 by bv_omega]
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc with Hps (v := ps)
  all_goals try (rw [h4', show S - 16#64 + 432#64 = S + 0x1a0#64 by bv_omega])
  all_goals try pside
  xstep Hc with H10 (v := (BitVec.ofNat 8 t : BitVec (8 * 1)))
  all_goals try (rw [h4', show S - 16#64 + 32#64 = S + 0x10#64 by bv_omega])
  all_goals try pside
  have hax : (f .GPR)[0]! = ps := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hbx : (f .GPR)[5]! = BitVec.ofNat 64 k := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5']
  have hcl : (f .GPR)[1]!.setWidth 8 = (BitVec.ofNat 8 t : BitVec (8 * 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have e6 := hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc with H1 writes (bytesOf 1 (BitVec.ofNat 8 t : BitVec (8 * 1)))
  all_goals try (rw [hax, hbx])
  all_goals try (rw [hcl])
  all_goals try pside
  have hs6 : F1[4]! = S - 16#64 := by
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  xstep Hc with Hpq (v := pq)
  all_goals try (rw [hs6, show S - 16#64 + 440#64 = S + 0x1a8#64 by bv_omega])
  all_goals try pside
  have hdx : (f .GPR)[0]! = pq := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have hcx' : (f .GPR)[5]! = BitVec.ofNat 64 k := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hbx]
  have hs7 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hs6]
  have e7 := hgpr
  generalize hF2 : f .GPR = F2 at *
  have ha4 : F2[0]! + F2[5]! <<< (2#2) = pq + BitVec.ofNat 64 (4 * k) := by rw [hdx, hcx', xjo10_shl2]
  rw [← ha4]
  obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
  xstep Hc with H4 writes (bytesOf 4 w1)
  all_goals try pside
  all_goals try (subst hw1; pside)
  rw [ha4, hw1.trans xjo10_m1]
  ihave Hst := Hst $$ Hps Hpq H1 H4
  ihave ⟨Hn, Hst⟩ := xjo5_ng $$ Hst
  rw [show S + 0x60#64 + 312#64 = S + 0x198#64 by bv_omega]
  ihave ⟨Hs29, Hs2⟩ := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).1 $$ Hs31
  ihave ⟨Hs16, Hs8⟩ := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).1 $$ Hs2
  ihave ⟨%wd, Hd⟩ := xjo5_cell $$ Hs16
  ihave ⟨%we, He⟩ := xjo5_cell $$ Hs8
  have hs8 : F2[4]! = S - 16#64 := hs7
  xstep Hc with Hn (v := BitVec.ofNat 32 s2.guards.length)
  all_goals try (rw [hs8, show S - 16#64 + 424#64 = S + 0x198#64 by bv_omega])
  all_goals try pside
  have e9 := hgpr
  have hs9 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hs8]
  generalize hF3 : f .GPR = F3 at *
  xstep Hc with Hd (v := wd)
  all_goals try (rw [hs9])
  all_goals try pside
  have eP := hgpr
  have hs10 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs9]; bv_omega
  generalize hF4 : f .GPR = F4 at *
  xstep Hc with He (v := we)
  all_goals try (rw [hs10])
  all_goals try pside
  have eQ := hgpr
  have g0 : gpr32 f 0 = BitVec.ofNat 32 s2.guards.length := by
    simp only [gpr32]; rw [hgpr, eP, e9]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have q4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs10]; bv_omega
  have hcs : ∀ i ∈ [3, 12, 13, 14, 15], (f .GPR)[i]! = G4[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eP, e9, e7, e6]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have eR := hgpr
  generalize hF5 : f .GPR = F5 at *
  xstep Hc
  xstep Hc
  rw [g0] at hrip
  have hR : (f .RIP = 0x40b728#64 ∧ s2.guards = []) ∨ (f .RIP = 0x40bce0#64 ∧ s2.guards ≠ []) := by
    by_cases hg : s2.guards = []
    · left; refine ⟨?_, hg⟩; rw [hrip, hg]; decide
    · right; refine ⟨?_, hg⟩
      have hn0 : 0 < s2.guards.length := List.length_pos_iff.2 hg
      have : BitVec.ofNat 32 s2.guards.length ≠ 0#32 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [hrip, show (BitVec.ofNat 32 s2.guards.length == (0 : BitVec 32)) = false from
        beq_eq_false_iff_ne.2 this]
      decide
  have hc4 : (f .GPR)[4]! = S := by rw [hgpr]; exact q4
  have hcs' : ∀ i ∈ [3, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := fun i hi => by
    rw [hgpr]; exact (hcs i hi).trans (hk5 i hi)
  ihave Hd := xjo5_uncell $$ Hd
  ihave He := xjo5_uncell $$ He
  ihave Hs2 := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).2 $$ [Hd He]
  · iframe
  ihave Hs31 := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).2 $$ [Hs29 Hs2]
  · iframe
  have U := xjo5_unlay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  ihave Hst := Hst $$ Hn
  subst hs2
  iapply K $$ %f %⟨hcfg, hR, hc4, hcs'⟩ Hp H8 H10 Hs Hos Hst

end

end SafeJIT.X86.Sep
