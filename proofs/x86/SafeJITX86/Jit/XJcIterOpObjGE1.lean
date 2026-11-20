import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjGE

/-! # `xji_case` for `GET_PROP`: `call [r13 + 72]; patchHere(done)` (`0x4109d3` → `0x410a28`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x4109d3` → `0x410a28`: store `done`, emit `call [r13 + 72]` and patch `done` to here. -/
theorem xjo10_geA {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm}
    {S pmp : Addr} {i : Jit.JIn} {s : Jit.JS} {done : Nat} {w8 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4109d3#64) (h4 : (f .GPR)[4]! = S)
    (h0 : gpr32 f 0 = BitVec.ofNat 32 done)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hl : s.buf.length + 2048 < 2 ^ 29)
    (hdn : done + 4 ≤ s.buf.length) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ codeAt 0x4109d3#64 xjoGeCode -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 w8) -∗
      slots (S - 360#64) 45 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x410a28#64 ∧ (f' .GPR)[4]! = S ∧
          (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
        bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 done)) -∗
        slots (S - 360#64) 45 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp { s with
          buf := xjSet4 (s.buf ++ Jit.callMB 13 72) done (Jit.relTo done (s.buf ++ Jit.callMB 13 72).length) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hc H8 Hs Hos Hst K
  have L := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  generalize hG0 : f .GPR = G0 at *
  xstep Hc with H8 writes (bytesOf 4 (BitVec.ofNat 32 done))
  all_goals try (rw [h4]; (try rw [h0]))
  all_goals try pside
  have hsp0 : (f .GPR)[4]! = S := by rw [hgpr, h4]
  have e0 := hgpr
  generalize hF0 : f .GPR = F0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp0]
  have eF := hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (72#64))
  all_goals try (rw [hsp, show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  have hsp2 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have eF2 := hgpr
  generalize hF2 : f .GPR = F2 at *
  xstep Hc with Hb writes (bytesOf 8 (13#64))
  all_goals try (rw [hsp2, show S - 8#64 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4109fa#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp2, show S - 8#64 - 8 - 8 = S - 24#64 by bv_omega]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp2]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp2]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF2, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF2, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xff := by
    rw [hgpr, eF2, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 2 := by
    rw [hgpr, eF2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF2, eF, e0]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := i)
    (s := s) (ra := ra1) (va := 13#64) (vd := 72#64) (rm := 13) (disp := 72)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4'⟩ Hs31 Hos Hst
  subst hra1
  have hk5 : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi => (hk4' i hi).trans (hk1 i hi)
  have h4' : (f4 .GPR)[4]! = S - 16#64 := by rw [h44]; bv_omega
  clear hk4' hk1 h6c h7c h4c h2c h1c h8c h9c eF eF2 hcfg hrip h44 M hsp hsp2
  have es : (Jit.jexec (Jit.emit 0 0 255 2 true 13 72) i s).2 = { s with buf := s.buf ++ Jit.callMB 13 72 } := by
    rw [Jit.jexec_emit]
  rw [es]
  have hdn' : done + 4 ≤ (s.buf ++ Jit.callMB 13 72).length := by simp only [List.length_append]; omega
  have hl' : (s.buf ++ Jit.callMB 13 72).length < 2 ^ 29 := by
    have := xp_emitB_len 0 0 255 2 true 13 72
    rw [List.length_append]; show s.buf.length + (Jit.emitB 0 0 255 2 true 13 72).length < _; omega
  ihave ⟨HB, Hstc⟩ := xjo10_xjB $$ Hst
  generalize hbs : s.buf ++ Jit.callMB 13 72 = bs at *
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
  all_goals try (rw [h4', show S - 16#64 + 24#64 = S + 8#64 by bv_omega])
  all_goals try pside
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h4', show S - 16#64 + 128#64 = S + 0x60#64 + 16#64 by bv_omega])
  all_goals try pside
  xstep Hc
  have q2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    have : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 32 bs.length) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [gpr32, this]; bv_decide
  have q1 : gpr32 f 1 = BitVec.ofNat 32 (done + 4) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have e3 := hgpr
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h4', show S - 16#64 + 120#64 = S + 0x60#64 + 8#64 by bv_omega])
  all_goals try mside
  have q2a : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_decide
  have q1a : gpr32 f 1 = BitVec.ofNat 32 (done + 4) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  have q2' : gpr32 f 2 = Jit.relTo done bs.length := by
    rw [xjo10_rel]
    have : (f .GPR)[2]! = BitVec.setWidth 64 (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 (done + 4)) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [q2a, q1a]
    simp only [gpr32, this]; bv_decide
  have q0 : (f .GPR)[0]! = b + BitVec.ofNat 64 done := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; bv_omega
  have hs5 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  have q2s : (f .GPR)[2]!.setWidth 32 = Jit.relTo done bs.length := q2'
  have e5 := hgpr
  generalize hF5 : f .GPR = F5 at *
  xstep Hc with Hd (v := wd)
  all_goals try (rw [hs5])
  all_goals try pside
  xstep Hc
  xstep Hc with He (v := we)
  all_goals try (rw [hs5, show S - 16#64 + 8 = S - 8#64 by bv_omega])
  all_goals try pside
  have r4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs5]; bv_omega
  have r0 : (f .GPR)[0]! = b + BitVec.ofNat 64 done := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q0]
  have r1 : (f .GPR)[1]! = 0#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try bv_decide
  have r2 : gpr32 f 2 = Jit.relTo done bs.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q2s]
  have rk : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 6 → (f .GPR)[i]! = G4[i]! := by
    intro i _ _ _ _ _; rw [hgpr, e5]; simp (disch := omega) only [vector_set!_getElem!_ne]
  iapply xjo10_geP (a := done) (bs := bs) (b := b) (cap := cap) (D := Jit.relTo done bs.length)
    hcfg hrip r0 r1 r2 hdn' hle $$ Hc Bc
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
  have ek : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 4 → i ≠ 6 → (g5 .GPR)[i]! = G4[i]! := by
    intro i n0 n1 n2 n4 n6; rw [e5 i n1 n0 n6, rk i n0 n1 n2 n4 n6]
  iapply K $$ %g5 %⟨hcfg5, hrip5, by rw [e5 4 (by decide) (by decide) (by decide), r4],
    fun i hi => by
      rw [ek i (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega)
        (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega)
        (by simp [calleeSaved] at hi; omega)]
      exact hk5 i hi⟩ H8 Hs Hos Hst

end

end SafeJIT.X86.Sep
