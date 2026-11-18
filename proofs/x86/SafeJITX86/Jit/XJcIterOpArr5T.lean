import SafeJITX86.Jit.XJcIterOpArr5A

/-! # `xji_case` for `GET_LENGTH` (41): `storeStack`'s type-array update and the jump back -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

set_option maxHeartbeats 8000000 in
/-- `0x40c251`: `stype[k] = AT_UNKNOWN; ssrc[k] = -1; eax = nguards; pop r10; pop r11` → loop tail. -/
theorem xjo5a_t41G {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pmp : Addr} {s : Jit.JS} {k : Nat}
    {wb wc : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c251#64) (h4 : (f .GPR)[4]! = S - 16#64)
    (h15 : (f .GPR)[15]! = BitVec.ofNat 64 k) (hk : k < s.stype.length) :
    ⊢ □ rtCtx pm -∗ xjSt (S + 0x60#64) pmp s -∗
      bytesAt (S - 16#64) rwPerm (bytesOf 8 wb) -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 wc) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b720#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 s.guards.length ∧
          ∀ i, i ≠ 0 → i ≠ 4 → i ≠ 10 → i ≠ 11 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xjSt (S + 0x60#64) pmp (Jit.xjo5aSst s k 0) -∗
        bytesAt (S - 16#64) rwPerm (bytesOf 8 wb) -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 wc) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold Jit.xjo5aSst
  generalize hG : f .GPR = G0 at *
  iintro #HR HS Hb Hcc K
  ihave #Hc := (rtCtx_text.trans xjo5a_l41_code) $$ HR
  ihave ⟨%ps, %pq, Pps, Ppq, ⟨%w0, Bk⟩, ⟨%w1, Wk⟩, Hback⟩ := xjo14_ty_open (k := k) 0 hk (by decide) $$ HS
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h4, show S - 16#64 + 432#64 = S + 0x60#64 + 320#64 by bv_omega])
  all_goals try mside
  have hb : ps + BitVec.ofNat 64 k = (f .GPR)[0]! + (f .GPR)[15]! := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
  have hG0e := hgpr
  generalize hG0' : f .GPR = G0' at *
  rw [hb]
  xstep Hc with Bk writes (bytesOf 1 (BitVec.ofNat 8 0 : BitVec (8 * 1)))
  all_goals try xjo5_wside
  all_goals try mside
  all_goals try pside
  xstep Hc with Ppq (v := pq)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hG0e, h4])
  all_goals try (rw [show S - 16#64 + 440#64 = S + 0x60#64 + 328#64 by bv_omega])
  all_goals try mside
  have hsh : BitVec.ofNat 64 k <<< 2#2 = BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have ha : pq + BitVec.ofNat 64 (4 * k) = (f .GPR)[0]! + (f .GPR)[15]! <<< 2#2 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hG0e, h15, hsh]
  have hG1e := hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ha]
  obtain ⟨w2, hw2⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
  xstep Hc with Wk writes (bytesOf 4 w2)
  all_goals try (subst hw2; xjo5_wside)
  subst hw2
  ihave HS := Hback $$ Pps Ppq Bk Wk
  ihave ⟨Hn, HS⟩ := xjo5_ng $$ HS
  xstep Hc with Hn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (simp (disch := decide) only [hG1e, hG0e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 16#64 + 424#64 = S + 0x60#64 + 312#64 by bv_omega])
  all_goals try mside
  all_goals try xjo5_wside
  have e1 := hgpr
  have hs4 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hG1e, hG0e, h4]
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with Hb (v := wb)
  all_goals try (rw [hs4])
  all_goals try pside
  xstep Hc with Hcc (v := wc)
  all_goals try (rw [hs4, show S - 16#64 + 8 = S - 8#64 by bv_omega])
  all_goals try pside
  xstep Hc
  ihave HS := HS $$ Hn
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_, ?_⟩ HS Hb Hcc
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs4]
    bv_omega
  · simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]
    apply BitVec.eq_of_toNat_eq; simp
  · intro i h0' h4' h10' h11'
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h11'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4'),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h10'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4'),
      e1, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), hG1e,
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), hG0e, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0')]

set_option maxHeartbeats 8000000 in
/-- `0x40d09d`: `stype[k] = AT_INT; ssrc[k] = -1; eax = nguards; add rsp, 32` → loop tail. -/
theorem xjo5a_t41A {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pmp : Addr} {s : Jit.JS} {k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d09d#64) (h4 : (f .GPR)[4]! = S - 32#64)
    (h15 : (f .GPR)[15]! = BitVec.ofNat 64 k) (hk : k < s.stype.length) :
    ⊢ □ rtCtx pm -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b720#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 s.guards.length ∧
          ∀ i, i ≠ 0 → i ≠ 4 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xjSt (S + 0x60#64) pmp (Jit.xjo5aSst s k 1) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold Jit.xjo5aSst
  generalize hG : f .GPR = G0 at *
  iintro #HR HS K
  ihave #Hc := (rtCtx_text.trans xjo5a_a41_code) $$ HR
  ihave ⟨%ps, %pq, Pps, Ppq, ⟨%w0, Bk⟩, ⟨%w1, Wk⟩, Hback⟩ := xjo14_ty_open (k := k) 1 hk (by decide) $$ HS
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h4, show S - 32#64 + 448#64 = S + 0x60#64 + 320#64 by bv_omega])
  all_goals try mside
  have hb : ps + BitVec.ofNat 64 k = (f .GPR)[0]! + (f .GPR)[15]! := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
  have hG0e := hgpr
  generalize hG0' : f .GPR = G0' at *
  rw [hb]
  xstep Hc with Bk writes (bytesOf 1 (BitVec.ofNat 8 1 : BitVec (8 * 1)))
  all_goals try xjo5_wside
  all_goals try mside
  all_goals try pside
  xstep Hc with Ppq (v := pq)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hG0e, h4])
  all_goals try (rw [show S - 32#64 + 456#64 = S + 0x60#64 + 328#64 by bv_omega])
  all_goals try mside
  have hsh : BitVec.ofNat 64 k <<< 2#2 = BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have ha : pq + BitVec.ofNat 64 (4 * k) = (f .GPR)[0]! + (f .GPR)[15]! <<< 2#2 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hG0e, h15, hsh]
  have hG1e := hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ha]
  obtain ⟨w2, hw2⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
  xstep Hc with Wk writes (bytesOf 4 w2)
  all_goals try (subst hw2; xjo5_wside)
  subst hw2
  ihave HS := Hback $$ Pps Ppq Bk Wk
  ihave ⟨Hn, HS⟩ := xjo5_ng $$ HS
  xstep Hc with Hn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (simp (disch := decide) only [hG1e, hG0e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 32#64 + 440#64 = S + 0x60#64 + 312#64 by bv_omega])
  all_goals try mside
  all_goals try xjo5_wside
  have e1 := hgpr
  have hs4 : (f .GPR)[4]! = S - 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hG1e, hG0e, h4]
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  xstep Hc
  ihave HS := HS $$ Hn
  iapply K $$ %f %⟨hcfg, hrip, ?_, ?_, ?_⟩ HS
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs4]
    bv_omega
  · simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]
    apply BitVec.eq_of_toNat_eq; simp
  · intro i h0' h4'
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4'), e1, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), hG1e,
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), hG0e, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0')]

end SafeJIT.X86.Sep
