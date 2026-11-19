import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpArrGeT
import SafeJITX86.Jit.XJcIterOpArrGeM
import SafeJITX86.Jit.XJcIterOpW7C0

/-! # `xji_case` for `GET_ELEM`: the generic path (`0x40c47d`)

`CALL_M(j, H_GET_ELEM)` and the `STORE` of the result (then the tail `xjo12_tg`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjo12GeGCode : List Byte :=
  [0x48, 0x8d, 0x7c, 0x24, 0x60, 0xbe, 0x18, 0x00, 0x00, 0x00, 0xe8, 0xd4, 0xc2, 0xff, 0xff, 0x48,
   0x8b, 0x44, 0x24, 0x60, 0x45, 0x31, 0xc0, 0x31, 0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xb9,
   0x89, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x44, 0x03, 0x78, 0x14, 0x44, 0x89, 0xf8,
   0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0x03, 0xc4, 0xff, 0xff]

theorem xjo12_pg_code : textCode ⊢ codeAt 0x40c47d#64 xjo12GeGCode := textCode_code (by decide +kernel)

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- The generic path of `GET_ELEM` (`0x40c47d`, `rsp = S`, `r15d = d - 2`). -/
theorem xjo12_pg {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {d : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40c47d#64) (h4 : (g .GPR)[4]! = S)
    (h15 : (g .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (d - 2))
    (hd : 2 ≤ d) (hdm : d ≤ fi.fc.maxStack) (hnl : fi.fc.nlocals + d < 2 ^ 20)
    (hTL : Jit.XJiTL (xjcIn fi fb) s) (hl : s.buf.length < 2 ^ 28) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
      slots (S - 360#64) 45 -∗ bytesAt (S + 8#64) rwPerm (bytesOf 8 (BitVec.ofNat 64 (d - 2))) -∗
      xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b720#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 (Jit.xjo12GeG (xjcIn fi fb) d s).guards.length ∧
          ∀ i ∈ calleeSaved, i ≠ 15 → (f' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ slots (S - 360#64) 45 -∗
        bytesAt (S + 8#64) rwPerm (bytesOf 8 (BitVec.ofNat 64 (d - 2))) -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp (Jit.xjo12GeG (xjcIn fi fb) d s) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hfc : (xjcIn fi fb).fc = fi.fc := rfl
  simp only [Jit.xjo12GeG, Jit.xjo12Sst, hfc]
  generalize hG : g .GPR = G0 at *
  iintro #HR #HΦ #Hfn Hp Hs Hr Hos Hst K
  ihave #Hc := (rtCtx_text.trans xjo12_pg_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  have hst0 : s.stype.length = fi.fc.maxStack := hTL.1
  -- `CALL_M(j, H_GET_ELEM)`
  ihave ⟨Hs20, H3⟩ := (slots_split (a := S - 360#64) (b := S - 200#64) 20 25 (by bv_omega)).1 $$ Hs
  ihave ⟨H24, H1⟩ := (slots_split (a := S - 200#64) (b := S - 8#64) 24 1 (by bv_omega)).1 $$ H3
  ihave ⟨%wr, H0⟩ := xjo5_cell $$ H1
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  generalize hF : f .GPR = F3 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40c48c#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra3)
  all_goals try (rw [hs8])
  all_goals try (subst hra3; mside)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 24 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo7_callm (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (s := s)
    (ra := ra3) (off := 24)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c (by decide) (by decide) (by omega)
  rw [h4c, show S - 8#64 - BitVec.ofNat 64 (8 * 24) = S - 200#64 by bv_omega] at M
  have eC : ∀ s' : Jit.JS, ({ s' with buf := s'.buf ++ Jit.callMB Jit.R_HELPERS 24 } : Jit.JS) =
      (Jit.jexec (Jit.CALL_M 13 24) (xjcIn fi fb) s').2 := fun s' => by rw [Jit.jexec_CALL_M]; rfl
  rw [eC] at M
  iapply M $$ HR HΦ H24 Hos Hst H0
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ Hs25 Hos Hst
  subst hra3
  have hk4' : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi => (hk4 i hi).trans (hk1 i hi)
  have h4' : (f4 .GPR)[4]! = S := by rw [h44]; bv_omega
  clear hk4 hk1 h6c h7c h4c eF hcfg hrip h44 M hs8
  ihave Hs := (slots_split (a := S - 360#64) (b := S - 200#64) 20 25 (by bv_omega)).2 $$ [Hs20 Hs25]
  · iframe
  have hb1 : (Jit.jexec (Jit.CALL_M 13 24) (xjcIn fi fb) s).2.buf.length < 2 ^ 28 + 64 := by
    have : (Jit.callMB 13 24).length ≤ 10 := xp_emitB_len 0 0 0xff 2 true 13 24
    simp only [Jit.jexec_CALL_M, List.length_append]; omega
  have tl1 : (Jit.jexec (Jit.CALL_M 13 24) (xjcIn fi fb) s).2.stype.length = fi.fc.maxStack := by
    simp only [Jit.jexec_CALL_M]; exact hst0
  generalize (Jit.jexec (Jit.CALL_M 13 24) (xjcIn fi fb) s).2 = s4 at *
  -- `STORE(j, T0, d - 2)`
  have L2 := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG7 : f4 .GPR = G7 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4'])
  all_goals try pside
  have hrax : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have g15 : gpr32 f 15 = BitVec.ofNat 32 (d - 2) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk4' 15 (by simp [calleeSaved])]; exact h15
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hrax])
  all_goals try pside
  rw [g15] at hgpr
  have g15' : gpr32 f 15 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 2)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [g15'] at hgpr
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 2)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [g0] at hgpr
  have hrdx : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - 2)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xjo14_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  generalize hF : f .GPR = F4 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 2)) * 8)))
  all_goals try (rw [hsp]; (try rw [hrdx]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra5, hra5⟩ : ∃ v : BitVec 64, v = 0x40c4bd#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra5)
  all_goals try (rw [hsp, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra5; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have hk1 : ∀ i ∈ calleeSaved, i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h15'
    have := hk4' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h15' | simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : ∀ x : Nat, x < 2 ^ 31 → (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofInt 32 (x : Int) := by
    intro x hx; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s4)
    (ra := ra5) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + (d - 2)) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + (d - 2)) * 8 : Nat) : Int))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (hvd _ (by omega)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega, show S - 24#64 + 8#64 = S - 16#64 by bv_omega,
    show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6⟩ Hs31 Hos Hst
  subst hra5
  have hk6' : ∀ i ∈ calleeSaved, i ≠ 15 → (f6 .GPR)[i]! = G0[i]! :=
    fun i hi h => (hk6 i hi).trans (hk1 i hi h)
  have h4'' : (f6 .GPR)[4]! = S - 16#64 := by rw [h46]; bv_omega
  clear hk6 hk1 h6c h7c h4c h2c h1c h8c h9c eF hsp hrdx hcfg hrip h46 M hk4' h4'
  have tl5 : (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + (d - 2)) * 8 : Nat) : Int))
      (xjcIn fi fb) s4).2.stype.length = fi.fc.maxStack := by
    simp only [Jit.jexec_emit]; exact tl1
  generalize (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + (d - 2)) * 8 : Nat) : Int))
    (xjcIn fi fb) s4).2 = s5 at *
  have hk : d - 2 < s5.stype.length := by omega
  ihave ⟨Hs29, H2⟩ := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).1 $$ Hs31
  ihave ⟨H1a, H1b⟩ := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).1 $$ H2
  ihave ⟨%w1, H1a⟩ := xjo5_cell $$ H1a
  ihave ⟨%w2, H1b⟩ := xjo5_cell $$ H1b
  iapply (xjo12_tg (E := E) (Φ := Φ) (S := S) (pm := pm) (pmp := pmp) (k := d - 2) hcfg6 hrip6 h4'' hk)
    $$ HR Hst Hr H1a H1b
  iintro %f7 %⟨hcfg7, hrip7, h47, hg7, hk7⟩ Hr H1a H1b Hst
  ihave H1a := xjo5_uncell $$ H1a
  ihave H1b := xjo5_uncell $$ H1b
  ihave H2 := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).2 $$ [H1a H1b]
  · iframe
  ihave Hs31 := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).2 $$ [Hs29 H2]
  · iframe
  have U := xjo5_unlay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have hpure : Cfg f7 ∧ f7 .RIP = 0x40b720#64 ∧ (f7 .GPR)[4]! = S ∧
      gpr32 f7 0 = BitVec.ofNat 32 s5.guards.length ∧
      ∀ i ∈ calleeSaved, i ≠ 15 → (f7 .GPR)[i]! = G0[i]! := by
    refine ⟨hcfg7, hrip7, h47, hg7, fun i hi h15' => ?_⟩
    have hi' := hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi'
    exact (hk7 i (by omega) (by omega) (by omega) (by omega)).trans (hk6' i hi h15')
  iapply K $$ %f7 %hpure Hp Hs Hr Hos Hst

end

end SafeJIT.X86.Sep
