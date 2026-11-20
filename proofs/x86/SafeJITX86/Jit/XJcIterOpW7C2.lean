import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpW7C1

/-! # `xji_case` for `CALL`, part 2 (`0x40f654` → `0x40ec20`)

`STORE R_SLOTS (8 * (nlocals + k)) RAX` (an `emit`) and `store_stack`'s type update of slot `k`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 4000000 in
theorem xjo7_call2t {E : CoPset} {Φ : Byte → IP} {g : Regs} {pm : Perm}
    {S pmp : Addr} {k : Nat} {s : Jit.JS}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f68b#64) (g4 : (g .GPR)[4]! = S - 32#64)
    (g5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (hk : k < s.stype.length) (hk2 : k ≤ 30001) :
    ⊢ □ rtCtx pm -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40ec20#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 s.guards.length ∧
          ∀ i ∈ [3, 12, 13, 14], (f' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        xjSt (S + 0x60#64) pmp { s with stype := s.stype.set k 0, ssrc := s.ssrc.set k (-1) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR Hst K
  ihave #Hc := (rtCtx_text.trans xjo7_call_code) $$ HR
  ihave ⟨%ps, %pq, Hps, Hpq, ⟨%v, Hv⟩, ⟨%w, Hw⟩, Kst⟩ :=
    xjo7_sst hk $$ Hst
  generalize hG2 : g .GPR = G2 at *
  xstep Hc with Hps (v := ps)
  all_goals try (rw [g4, show S - 32#64 + 448#64 = S + 0x60#64 + 320#64 by bv_omega])
  all_goals try pside
  have e0 := hgpr
  xstep Hc with Hv writes (bytesOf 1 (0#8 : BitVec (8 * 1)))
  all_goals try (rw [g5])
  · simpa using (huser 0 (by simp)).canonical
  · simpa using hdat.readable hfit rfl (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (off := 0) (by simp)
  · exact writes_store _
  · exact hdat.store (by simp) (by decide) _
  have e1 := hgpr
  xstep Hc with Hpq (v := pq)
  all_goals try (rw [g4, show S - 32#64 + 456#64 = S + 0x60#64 + 328#64 by bv_omega])
  all_goals try pside
  have e2 := hgpr
  have hsh : BitVec.ofNat 64 k <<< 2#2 = BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have hm1 : BitVec.ofInt 32 (-1) = 0xffffffff#32 := by decide
  rw [hm1]
  obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
  xstep Hc with Hw writes (bytesOf 4 w1)
  all_goals try (rw [g5, hsh])
  · simpa using (huser 0 (by simp)).canonical
  · simpa using hdat.readable hfit rfl (off := 0) (by simp)
  · simpa using hdat.writable hfit rfl (off := 0) (by simp)
  · exact writes_store _
  · subst hw1; exact hdat.store (by simp) (by decide) _
  subst hw1
  ihave Hst := Kst $$ Hps Hpq Hv Hw
  ihave ⟨Hn, Hst⟩ := xjo5_ng $$ Hst
  xstep Hc with Hn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (rw [g4, show S - 32#64 + 440#64 = S + 0x60#64 + 312#64 by bv_omega])
  · simpa using (huser 0 (by simp)).canonical
  · exact hdat.loadW hfit
  · simpa using hdat.readable hfit rfl (off := 0) (by simp)
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc
  have r4 : (f .GPR)[4]! = S := by
    simp (disch := decide) only [hgpr, e4, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
    bv_omega
  have r0 : gpr32 f 0 = BitVec.ofNat 32 s.guards.length := by
    simp only [gpr32]
    simp (disch := decide) only [hgpr, e4, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have rk : ∀ i ∈ [3, 12, 13, 14], (f .GPR)[i]! = G2[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, e4, e3, e2, e1, e0, vector_set!_getElem!_ne]
  ihave Hst := Hst $$ Hn
  iapply K $$ %f %⟨hcfg, hrip, r4, r0, rk⟩ Hst

set_option maxHeartbeats 8000000 in
theorem xjo7_call2 {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f654#64) (h4 : (g .GPR)[4]! = S - 16#64)
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (hk : k < s.stype.length) (hk2 : k ≤ 30001)
    (hnl : fi.fc.nlocals ≤ 65535) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
      slots (S - 328#64) 41 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40ec20#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 s.guards.length ∧
          ∀ i ∈ [3, 12, 13, 14], (f' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ slots (S - 328#64) 41 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp { s with
          buf := s.buf ++ Jit.emitB 0 1 0x89 0 true 3 (((fi.fc.nlocals : Int) + (k : Int)) * 8),
          stype := s.stype.set k 0, ssrc := s.ssrc.set k (-1) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hfn Hp Hs Hos Hst K
  ihave #Hc := (rtCtx_text.trans xjo7_call_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  have L := xjo5_lay (S := S) 41 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4, show S - 16#64 + 112#64 = S + 0x60#64 by bv_omega])
  all_goals try pside
  have e0 := hgpr
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  have hrax : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [hrax])
  all_goals try pside
  have e5 := hgpr
  xstep Hc
  have e6 := hgpr
  xstep Hc
  have e7 := hgpr
  xstep Hc
  have e8 := hgpr
  xstep Hc
  have e9 := hgpr
  xstep Hc
  have e10 := hgpr
  have q0 : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8) := by
    simp only [gpr32, hgpr, e10, e9, e8, e7, e6, e5]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have q5 : (f .GPR)[5]! = BitVec.ofNat 64 k := by
    simp only [gpr32, hgpr, e10, e9, e8, e7, e6, e5]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
    rw [show (BitVec.ofNat 64 k).setWidth 32 = BitVec.ofNat 32 k by
      apply BitVec.eq_of_toNat_eq; simp <;> omega]
    exact cs_sext_ofNat (by omega)
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have h6F : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2F : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1F : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8F : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9F : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hkF : ∀ i ∈ [3, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)))
  all_goals try (rw [hsp]; (try rw [q0]); rw [show S - 16#64 - 8 = S - 40#64 + 16#64 by bv_omega]; mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 = S - 40#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f68b#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 - 8 = S - 40#64 by bv_omega]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6F]
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h2F]
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h1F]
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h8F]
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h9F]
  have h5c : (f .GPR)[5]! = BitVec.ofNat 64 k := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q5]
  have hk1 : ∀ i ∈ [3, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hkF i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((fi.fc.nlocals : Int) + (k : Int)) * 8) := by
    rw [show ((fi.fc.nlocals : Int) + (k : Int)) * 8 = (((fi.fc.nlocals + k) * 8 : Nat) : Int) by omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi []) (s := s)
    (ra := ra1) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)) (rm := 3)
    (disp := ((fi.fc.nlocals : Int) + (k : Int)) * 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) hl
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs31 Hos Hst
  subst hra1
  rw [Jit.jexec_emit]
  have U := xjo5_unlay (S := S) 41 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have g4 : (f2 .GPR)[4]! = S - 32#64 := by rw [h42]; bv_omega
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 k := by rw [hk2 5 (by decide), h5c]
  have gk : ∀ i ∈ [3, 12, 13, 14], (f2 .GPR)[i]! = G0[i]! := by
    intro i hi
    have hi' : i ∈ calleeSaved := by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    rw [hk2 i hi', hk1 i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega)]
  clear M hk2 hk1 hkF h4c h7c h6c h2c h1c h8c h9c h5c h42 hcfg hrip hgpr hsp q0 q5 hvd
  iapply xjo7_call2t (S := S) (k := k)
    (s := { s with buf := s.buf ++ Jit.emitB 0 1 0x89 0 true 3 (((fi.fc.nlocals : Int) + (k : Int)) * 8) })
    hcfg2 hrip2 g4 g5 hk hk2 $$ HR Hst
  iintro %f %⟨hcfg, hrip, r4, r0, rk⟩ Hst
  iapply K $$ %f %⟨hcfg, hrip, r4, r0, fun i hi => (rk i hi).trans (gk i hi)⟩ Hp Hs Hos Hst

end

end SafeJIT.X86.Sep
