import SafeJITX86.Jit.XJcIterOpUnDblP

/-! # `xji_case`, unary operators with double feedback, `TONUM`: the inlined `put32(j, 0xfff9)` loop
(`0x40d1b9`, grow path `0x40d9c9`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The registers kept across the inlined `put32` loop. -/
def xjo15Kl (Gr : Vector (BitVec 64) 16) (f : Regs) : Prop :=
  ∀ i, (i = 5 ∨ i = 13 ∨ i = 14) → (f .GPR)[i]! = Gr[i]!

/-- The loop state at the head `0x40d1b9` (`i < 4`) or the exit `0x40d1ef` (`i = 4`). -/
def xjo15LPost (Gr : Vector (BitVec 64) 16) (S b : Addr) (n i : Nat) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = (if i = 4 then 0x40d1ef#64 else 0x40d1b9#64) ∧ (f .GPR)[4]! = S ∧ (f .GPR)[7]! = b ∧
    (f .GPR)[15]! = BitVec.ofNat 64 n ∧ (f .GPR)[12]! = BitVec.ofNat 64 n ∧
    (f .GPR)[3]! = BitVec.ofNat 64 (8 * i) ∧ xjo15Kl Gr f

theorem xjo15_b4 (w : BitVec 32) :
    bytesOf 4 w = [w.extractLsb' 0 8] ++ bytesOf 3 (w.extractLsb' 8 24) := rfl

section
variable [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- `0x40d1d1`: `buf[len++] = (uint8_t)spill; i += 8`, then the loop test. -/
theorem xjo15_tA {Gr : Vector (BitVec 64) 16} {f : Regs} {S b : Addr} {cap i : Nat} {code : List Byte}
    {w : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d1d1#64) (h4 : (f .GPR)[4]! = S) (h7 : (f .GPR)[7]! = b)
    (h15 : (f .GPR)[15]! = BitVec.ofNat 64 code.length) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 code.length)
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 (8 * i))
    (hr : xjo15Kl Gr f) (hi : i < 4) (hlt : code.length < cap) (hl : code.length < 2 ^ 29) :
    ⊢ codeAt 0x40d110#64 xjo15TnCode -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 w) -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗ gbuf b cap code -∗
      (∀ f', ⌜xjo15LPost Gr S b (code.length + 1) (i + 1) f'⌝ -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 w) -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        gbuf b cap (code ++ [w.extractLsb' 0 8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold xjo15Kl at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc H8 Hlen Bc K
  rw [xjo15_b4 w]
  ihave ⟨H80, H83⟩ := (bytesQ_append _ _ _).1 $$ H8
  rw [← xgi_bytesOf1 (w.extractLsb' 0 8)]
  xstep Hc with H80 (v := (w.extractLsb' 0 8 : BitVec (8 * 1)))
  all_goals try (rw [h4])
  all_goals try pside
  have e0 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g4 : G1[4]! = S := by rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have g7 : G1[7]! = b := by rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have g0 : G1[0]!.setWidth 8 = w.extractLsb' 0 8 := by
    rw [e0]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_decide
  have g3 : G1[3]! = BitVec.ofNat 64 (8 * i) := by rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have g15 : G1[15]! = BitVec.ofNat 64 code.length := by rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  have g12 : G1[12]! = BitVec.ofNat 64 code.length := by rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  have hl1 : gpr32 f 15 = BitVec.ofNat 32 (code.length + 1) := by
    simp only [gpr32, e2, e1, hG1, e0]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have hsp : (f .GPR)[4]! = S := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64)]
  xstep Hc with Hlen writes (bytesOf 4 (BitVec.ofNat 32 (code.length + 1)))
  all_goals try (rw [g4, show S + 112#64 = S + 0x60#64 + 16#64 by bv_omega])
  all_goals try (rw [hl1])
  all_goals try pside
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 1 (b + BitVec.ofNat 64 code.length)]
  have ha : (f .GPR)[7]! + (f .GPR)[12]! = b + BitVec.ofNat 64 code.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e0, h7, h12, hG1]
  have hal : (f .GPR)[0]!.setWidth 8 = w.extractLsb' 0 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e0, hG1]
    bv_decide
  xstep Hc with Hb writes (bytesOf 1 (w.extractLsb' 0 8 : BitVec (8 * 1)))
  all_goals try (rw [ha])
  all_goals try (rw [g7, g12])
  all_goals try (rw [hal])
  all_goals try (rw [g0])
  all_goals try pside
  have q3 : (f .GPR)[3]! = BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [hgpr]; simp only [gpr32, e1, hG1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g3]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have q15 : (f .GPR)[15]! = BitVec.ofNat 64 (code.length + 1) := by
    rw [hgpr]; simp only [gpr32, hG1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g15]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have hx3 : gpr32 f 3 = BitVec.ofNat 32 (8 * (i + 1)) := by
    simp only [gpr32, q3]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have q12 : (f .GPR)[12]! + 1 = BitVec.ofNat 64 (code.length + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g12]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have hkp : ∀ j, (j = 4 ∨ j = 5 ∨ j = 7 ∨ j = 13 ∨ j = 14) → (f .GPR)[j]! = G0[j]! := fun j hj => by
    rw [hgpr, e0]
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  clear e0 e1 e2 hal ha hl1 hsp
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  have hx3' : gpr32 f 3 = BitVec.ofNat 32 (8 * (i + 1)) := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [← hG2]; exact hx3
  xstep Hc
  rw [hx3'] at hzf
  xstep Hc
  have hpost : xjo15LPost Gr S b (code.length + 1) (i + 1) f := by
    refine ⟨hcfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrip]; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkp 4 (by omega), h4]
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkp 7 (by omega), h7]
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q15
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact q12
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact q3
    · intro j hj; rw [hgpr, ← hr j hj, ← hkp j (by omega)]
      rcases hj with rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  ihave H8 := (bytesQ_append _ _ _).2 $$ [H80 H83]
  · iframe
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ Hb
  iapply K $$ %f %hpost H8 Hlen Bc

end

section g
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- The grow path `0x40d9c9` (`r15 = len = cap ≠ 0`): `cap = 2 len; buf = xrealloc(buf, 2 len)`, then
the append at `0x40d1d1`. -/
theorem xjo15_tG {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {os : OS}
    {S b : Addr} {code : List Byte} {wc w : BitVec 32} {i : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d9c9#64) (h4 : (f .GPR)[4]! = S) (h7 : (f .GPR)[7]! = b)
    (h15 : (f .GPR)[15]! = BitVec.ofNat 64 code.length) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 code.length)
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 (8 * i))
    (hr : xjo15Kl Gr f) (hi : i < 4) (hn0 : 0 < code.length) (hn1 : code.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40d110#64 xjo15TnCode -∗ codeAt 0x40d9c9#64 xjo15DbCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      slots (S - 152#64) 19 -∗ xjOs os -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 w) -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 wc -∗ gbuf b code.length code -∗
      (∀ f' (b' : Addr), ⌜xjo15LPost Gr S b' (code.length + 1) (i + 1) f'⌝ -∗ slots (S - 152#64) 19 -∗
        xjOs os -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 w) -∗
        ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (2 * code.length)) -∗
        gbuf b' (2 * code.length) (code ++ [w.extractLsb' 0 8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold xjo15Kl at hr
  generalize hG : f .GPR = G0 at *
  iintro #Ht #Hc #HR #HΦ Hs HW H8 Hpb Hlen Hcap Bc K
  ihave ⟨Hs, Hs1⟩ := (slots_split (b := S - 8#64) 18 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 20#64) wc, ptsN_eq_bytes 8 (S - 8#64) w1]
  have g15 : gpr32 f 15 = BitVec.ofNat 32 code.length := by
    simp only [gpr32]; rw [hG, h15]; apply BitVec.eq_of_toNat_eq; simp
  have hz : (BitVec.ofNat 32 code.length == 0) = false := by
    simp only [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h; simp at this; omega
  xstep Hc
  rw [g15, hz] at hzf
  xstep Hc
  rw [if_neg (by decide)] at hrip
  have e1 := hgpr
  xstep Hc
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 (2 * code.length) := by
    simp only [gpr32, hgpr, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have hx2' : G2[0]!.setWidth 32 = BitVec.ofNat 32 (2 * code.length) := by
    simp only [gpr32] at hx0; rw [hG2] at hx0; exact hx0
  xstep Hc
  have h6 : (f .GPR)[6]! = BitVec.ofNat 64 (2 * code.length) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hx0]; exact cs_sext_ofNat (by omega)
  have hx3 : gpr32 f 0 = BitVec.ofNat 32 (2 * code.length) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hx2'
  have hsp2 : G2[4]! = S := by
    simp only [e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp2]
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 (2 * code.length)))
  all_goals try ((first | rw [hsp] | rw [hsp2]); rw [show S + 116#64 = S + 0x60#64 + 20#64 by bv_omega])
  all_goals try (rw [hx3])
  all_goals try pside
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp2]; rfl
  have e4 := hgpr
  generalize hG3 : f .GPR = G3 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d9e2#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = b := by
    simp only [hgpr, e4, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have h6c : (f .GPR)[6]! = BitVec.ofNat 64 (2 * code.length) := by
    rw [hgpr, e4]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hx0]
    exact cs_sext_ofNat (by omega)
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := fun i hi => by
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    simp only [hgpr, e4, e2, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xp_xrealloc_os (os := os) (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (cap := code.length) (n := 2 * code.length) (bs := code) hcfg hrip rfl h6c (by omega) (by omega) (by omega)
  rw [h4c, h7c, show S - 8#64 - 144 = S - 152#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs HW Bc H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs, HW, Bc⟩ H0
  subst hra1
  ihave H0 := xji_slot $$ H0
  ihave Hs := (slots_split (a := S - 152#64) (b := S - 8#64) 18 1 (by bv_omega)).2 $$ [Hs H0]
  · iframe
  clear hgpr e1 e2 e4 hcfg hrip M
  generalize hG4 : f2 .GPR = G4 at *
  have h43 : G4[4]! = S := by rw [h42]; bv_omega
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 64, v = G4[0]! := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 8#64) b]
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [h43, show S + 104#64 = S + 0x60#64 + 8#64 by bv_omega])
  all_goals try (subst hb2; mside)
  xstep Hc
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  subst hb2
  have hkk : ∀ i, i ∈ calleeSaved → (f .GPR)[i]! = G0[i]! := fun i hi => by
    have := hk2 i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> rw [this, hk1 _ (by decide)]
  iapply xjo15_tA (Gr := Gr) (S := S) (b := G4[0]!) (cap := 2 * code.length) (code := code) (i := i) (w := w)
    hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h43])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
    (by rw [hkk 15 (by decide)]; exact h15)
    (by rw [hkk 12 (by decide)]; exact h12)
    (by rw [hkk 3 (by decide)]; exact h3)
    (fun j hj => by
      rw [hkk j (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false]; omega)]
      exact hr j hj)
    hi (by omega) (by omega) $$ Ht H8 Hlen Bc
  iintro %f' %hp H8 Hlen Bc
  iapply K $$ %f' %(G4[0]!) %hp Hs HW H8 Hpb Hlen Hcap Bc

end g

end SafeJIT.X86.Sep
