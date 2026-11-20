import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjSC2

/-! # `xji_case` for `SET_PROP`: `mov [T0 + OB_SHAPE], rcx; patchHere(same)` (`0x40f053` → `0x40f0ab`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xjo10_spD_model (same : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.xo10SpD same) i s).2 =
      { s with buf := (xjSet4 (s.buf ++ Jit.emitB 0 1 0x89 1 true 11 8) same
          (Jit.relTo same (s.buf ++ Jit.emitB 0 1 0x89 1 true 11 8).length)) } := by
  simp [Jit.xo10SpD, Jit.STORE, Jit.patchHere, Jit.patchTo, Jit.jexec_bind, Jit.len, xjSet4, Jit.jexec_emit,
    Jit.T0, Jit.R11, Jit.OB_SHAPE, Jit.RCX]

variable [G : EngineGS]

def xjoSdCode : List Byte :=
  [0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x89, 0x44, 0x24,
   0x18, 0xba, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x08, 0x6a, 0x0b,
   0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0x43, 0xcd, 0xff, 0xff, 0x48, 0x63, 0x44, 0x24, 0x28, 0x8b,
   0xb4, 0x24, 0x80, 0x00, 0x00, 0x00, 0x31, 0xc9, 0x8d, 0x50, 0x04, 0x48, 0x03, 0x44, 0x24, 0x78,
   0x5f, 0x29, 0xd6, 0x41, 0x58, 0x89, 0xf2, 0x48, 0x83, 0xc0, 0x01, 0xd3, 0xea, 0x83, 0xc1, 0x08,
   0x88, 0x50, 0xff, 0x83, 0xf9, 0x20, 0x75, 0xed]

theorem xjo10_sd_code : textCode ⊢ codeAt 0x40f053#64 xjoSdCode := textCode_code (by decide +kernel)

variable [HG : HeapGS]

omit HG in
set_option maxHeartbeats 4000000 in
/-- One byte store of the loop at `0x40f098`: `buf[a + k] = D >> 8k`. -/
theorem xjo10_sdB {E : CoPset} {Φ : Byte → IP} {g : Regs} {a k : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f098#64) (h0 : (g .GPR)[0]! = b + BitVec.ofNat 64 (a + k))
    (h1 : (g .GPR)[1]! = BitVec.ofNat 64 (8 * k)) (hD : gpr32 g 6 = D) (hk : k < 4) (hak : a + k < bs.length)
    (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40f053#64 xjoSdCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if k = 3 then 0x40f0ab#64 else 0x40f098#64) ∧
          (g' .GPR)[0]! = b + BitVec.ofNat 64 (a + (k + 1)) ∧ (g' .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) ∧
          gpr32 g' 6 = D ∧ ∀ i, i ≠ 1 → i ≠ 0 → i ≠ 2 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        gbuf b cap (bs.set (a + k) (D.extractLsb' (8 * k) 8)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hb K
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  have t6 : gpr32 f 2 = D := by simp [gpr32, hgpr, ← hD]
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
  have hr' : f .RIP = if k = 3 then 0x40f0ab#64 else 0x40f098#64 := by
    rw [hrip]; by_cases h3 : k = 3
    · rw [if_pos h3, if_neg (by rw [xjf_cmp32 hk]; simpa using h3)]
    · rw [if_neg h3, if_pos ((xjf_cmp32 hk).2 h3)]
  have r1' : (f .GPR)[1]! = BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [t1p]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have r0 : (f .GPR)[0]! = b + BitVec.ofNat 64 (a + (k + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    rw [h0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have r2 : gpr32 f 6 = D := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [← hG]; exact hD
  have rk : ∀ i, i ≠ 1 → i ≠ 0 → i ≠ 2 → (f .GPR)[i]! = G0[i]! := by
    intro i _ _ _; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  ihave Hb := Kb $$ %((D >>> (BitVec.setWidth 8 (BitVec.ofNat 64 (8 * k)) &&& 31#8)).setWidth 8) [Hw]
  · rw [ptsN_eq_bytes]; iexact Hw
  rw [xjf_byteval D hk]
  iapply K $$ %f %⟨hcfg, hr', r0, r1', r2, rk⟩ Hb

omit HG in
/-- The whole inner loop at `0x40f098`: `buf[a .. a + 3] = D`. -/
theorem xjo10_sdP {E : CoPset} {Φ : Byte → IP} {g : Regs} {a : Nat} {D : BitVec 32} {bs : List Byte}
    {cap : Nat} {b : Addr}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f098#64) (h0 : (g .GPR)[0]! = b + BitVec.ofNat 64 a)
    (h1 : (g .GPR)[1]! = 0#64) (hD : gpr32 g 6 = D) (hak : a + 4 ≤ bs.length) (hc : bs.length ≤ cap) :
    ⊢ codeAt 0x40f053#64 xjoSdCode -∗ gbuf b cap bs -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40f0ab#64 ∧
          ∀ i, i ≠ 1 → i ≠ 0 → i ≠ 2 → (g' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        gbuf b cap (xjSet4 bs a D) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hb K
  iapply (xjo10_sdB (k := 0) (a := a) (bs := bs) (b := b) hcfg hrip (by rw [h0]; rfl) (by rw [h1]; try rfl) hD (by omega) (by omega) hc) $$ Hc Hb
  iintro %g1 %⟨c1, p1, a1, b1, d1, e1⟩ Hb
  rw [if_neg (by decide)] at p1
  iapply (xjo10_sdB (k := 1) c1 p1 a1 b1 d1 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g2 %⟨c2, p2, a2, b2, d2, e2⟩ Hb
  rw [if_neg (by decide)] at p2
  iapply (xjo10_sdB (k := 2) c2 p2 a2 b2 d2 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g3 %⟨c3, p3, a3, b3, d3, e3⟩ Hb
  rw [if_neg (by decide)] at p3
  iapply (xjo10_sdB (k := 3) c3 p3 a3 b3 d3 (by omega) (by simp; omega) (by simp; omega)) $$ Hc Hb
  iintro %g4 %⟨c4, p4, -, -, -, e4⟩ Hb
  rw [if_pos rfl] at p4
  rw [show xjSet4 bs a D = ((((bs.set (a + 0) (BitVec.extractLsb' (8 * 0) 8 D)).set (a + 1)
      (BitVec.extractLsb' (8 * 1) 8 D)).set (a + 2) (BitVec.extractLsb' (8 * 2) 8 D)).set
      (a + 3) (BitVec.extractLsb' (8 * 3) 8 D)) from rfl]
  iapply K $$ %g4 %⟨c4, p4, fun i h0 h1 h2 => by rw [e4 i h0 h1 h2, e3 i h0 h1 h2, e2 i h0 h1 h2, e1 i h0 h1 h2]⟩
  iexact Hb

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40f053` → `0x40f0ab`: store `same`, emit `mov [T0 + OB_SHAPE], rcx` and patch `same` to here. -/
theorem xjo10_spD {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm}
    {S pmp : Addr} {i : Jit.JIn} {s : Jit.JS} {done : Nat} {w18 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40f053#64) (h4 : (f .GPR)[4]! = S)
    (h0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 done)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hl : s.buf.length + 2048 < 2 ^ 29)
    (hdn : done + 4 ≤ s.buf.length) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ codeAt 0x40f053#64 xjoSdCode -∗
      bytesAt (S + 0x18#64) rwPerm (bytesOf 4 w18) -∗
      slots (S - 360#64) 45 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40f0ab#64 ∧ (f' .GPR)[4]! = S ∧
          (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
        bytesAt (S + 0x18#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 done)) -∗
        slots (S - 360#64) 45 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp { s with
          buf := xjSet4 (s.buf ++ Jit.emitB 0 1 0x89 1 true 11 8) done
            (Jit.relTo done (s.buf ++ Jit.emitB 0 1 0x89 1 true 11 8).length) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hc H8 Hs Hos Hst K
  have L := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  generalize hG0 : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have hsp0 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hax : gpr32 f 0 = BitVec.ofNat 32 done := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h0]
  have e0 := hgpr
  generalize hF0 : f .GPR = F0 at *
  xstep Hc with H8 writes (bytesOf 4 (BitVec.ofNat 32 done))
  all_goals try (rw [hsp0, show S + 24#64 = S + 0x18#64 by bv_omega]; (try rw [hax]))
  all_goals try pside
  xstep Hc
  xstep Hc
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp0]
  have eF := hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (8#64))
  all_goals try (rw [hsp, show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  have hsp2 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have eF2 := hgpr
  generalize hF2 : f .GPR = F2 at *
  xstep Hc with Hb writes (bytesOf 8 (0xb#64))
  all_goals try (rw [hsp2, show S - 8#64 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f07d#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp2, show S - 8#64 - 8 - 8 = S - 24#64 by bv_omega]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp2]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp2]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF2, eF, e0]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF2, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr, eF2, eF, e0]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF2, eF, e0]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF2, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF2, eF, e0]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := i)
    (s := s) (ra := ra1) (va := 0xb#64) (vd := 8#64) (rm := 11) (disp := 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4'⟩ Hs31 Hos Hst
  subst hra1
  have hk5 : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi => (hk4' i hi).trans (hk1 i hi)
  have h4' : (f4 .GPR)[4]! = S - 16#64 := by rw [h44]; bv_omega
  clear hk4' hk1 h6c h7c h4c h2c h1c h8c h9c eF eF2 e0 hcfg hrip h44 M hsp hsp2 hsp0 hax
  have es : (Jit.jexec (Jit.emit 0 1 0x89 1 true 11 8) i s).2 =
      { s with buf := s.buf ++ Jit.emitB 0 1 0x89 1 true 11 8 } := by
    rw [Jit.jexec_emit]
  rw [es]
  have hdn' : done + 4 ≤ (s.buf ++ Jit.emitB 0 1 0x89 1 true 11 8).length := by
    simp only [List.length_append]; omega
  have hl' : (s.buf ++ Jit.emitB 0 1 0x89 1 true 11 8).length < 2 ^ 29 := by
    have := xp_emitB_len 0 1 0x89 1 true 11 8
    rw [List.length_append]; omega
  ihave ⟨HB, Hstc⟩ := xjo10_xjB $$ Hst
  generalize hbs : s.buf ++ Jit.emitB 0 1 0x89 1 true 11 8 = bs at *
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  ihave ⟨Hs29, Hs2⟩ := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).1 $$ Hs31
  ihave ⟨Hs16, Hs8⟩ := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).1 $$ Hs2
  ihave ⟨%wd, Hd⟩ := xjo5_cell $$ Hs16
  ihave ⟨%we, He⟩ := xjo5_cell $$ Hs8
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64) (BitVec.ofNat 32 bs.length),
    ptsN_eq_bytes 8 (S + 0x60#64 + 8#64) b]
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc with H8 (v := BitVec.ofNat 32 done)
  all_goals try (rw [h4', show S - 16#64 + 40#64 = S + 0x18#64 by bv_omega])
  all_goals try pside
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h4', show S - 16#64 + 128#64 = S + 0x60#64 + 16#64 by bv_omega])
  all_goals try pside
  xstep Hc
  xstep Hc
  have q6 : gpr32 f 6 = BitVec.ofNat 32 bs.length := by
    have : (f .GPR)[6]! = BitVec.setWidth 64 (BitVec.ofNat 32 bs.length) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [gpr32, this]; bv_decide
  have q2 : gpr32 f 2 = BitVec.ofNat 32 (done + 4) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h4', show S - 16#64 + 120#64 = S + 0x60#64 + 8#64 by bv_omega])
  all_goals try mside
  have q6a : gpr32 f 6 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  have q2a : gpr32 f 2 = BitVec.ofNat 32 (done + 4) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have q0 : (f .GPR)[0]! = b + BitVec.ofNat 64 done := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; bv_omega
  have q1 : (f .GPR)[1]! = 0#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_decide
  have hs5 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  have q6s : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 bs.length := q6a
  have q2s : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (done + 4) := q2a
  have e5 := hgpr
  generalize hF5 : f .GPR = F5 at *
  xstep Hc with Hd (v := wd)
  all_goals try (rw [hs5])
  all_goals try pside
  have hs6 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs5]; bv_omega
  have p6 : gpr32 f 6 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q6s]
  have p2 : gpr32 f 2 = BitVec.ofNat 32 (done + 4) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q2s]
  have p0 : (f .GPR)[0]! = b + BitVec.ofNat 64 done := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q0]
  have p1 : (f .GPR)[1]! = 0#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q1]
  have e6 := hgpr
  generalize hF6 : f .GPR = F6 at *
  xstep Hc
  have r6 : (f .GPR)[6]!.setWidth 32 = Jit.relTo done bs.length := by
    rw [xjo10_rel]
    have : (f .GPR)[6]! = BitVec.setWidth 64 (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 (done + 4)) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [p6, p2]
    simp only [this]; bv_decide
  have hs7 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hs6]
  have r0 : (f .GPR)[0]! = b + BitVec.ofNat 64 done := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p0]
  have r1 : (f .GPR)[1]! = 0#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p1]
  have e7 := hgpr
  generalize hF7 : f .GPR = F7 at *
  xstep Hc with He (v := we)
  all_goals try (rw [hs7])
  all_goals try pside
  have r4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs7]; bv_omega
  have r0' : (f .GPR)[0]! = b + BitVec.ofNat 64 done := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r0]
  have r1' : (f .GPR)[1]! = 0#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r1]
  have r6' : gpr32 f 6 = Jit.relTo done bs.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r6]
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 6 → i ≠ 7 → i ≠ 8 → (f .GPR)[i]! = G4[i]! := by
    intro i _ _ _ _ _ _ _; rw [hgpr, e7, e6, e5]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply xjo10_sdP (a := done) (bs := bs) (b := b) (cap := cap) (D := Jit.relTo done bs.length)
    hcfg hrip r0' r1' r6' hdn' hle $$ Hc Bc
  iintro %g5 %⟨hcfg5, hrip5, e5⟩ Bc
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave HB := xjo10_closeS (j := S + 0x60#64) (bs := bs) (bs' := xjSet4 bs done (Jit.relTo done bs.length))
    (by simp [xjSet4]) hc1 hc2 $$ [Hpb Hlen Hcap Bc]
  · iframe
  ihave Hst := Hstc $$ HB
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
  have ek : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 6 → i ≠ 7 → i ≠ 8 → (g5 .GPR)[i]! = G4[i]! := by
    intro i n0 n1 n2 n4 n6 n7 n8; rw [e5 i n1 n0 n2, rk i n0 n1 n2 n4 n6 n7 n8]
  iapply K $$ %g5 %⟨hcfg5, hrip5, by rw [e5 4 (by decide) (by decide) (by decide), r4],
    fun i hi => by
      rw [ek i (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega)
        (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega)
        (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega)
        (by simp [calleeSaved] at hi; omega)]
      exact hk5 i hi⟩ H8 Hs Hos Hst

end

end SafeJIT.X86.Sep
