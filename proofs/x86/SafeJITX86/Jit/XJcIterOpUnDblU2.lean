import SafeJITX86.Jit.XJcIterOpUnDblU1

/-! # `xji_case`, unary operators with double feedback, `TONUM`: the loop head `0x4106b9` of the inlined
`put32(j, 0xfff9)` and the whole loop -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The spill `0xfff9 >> 8 i` of iteration `i`. -/
def xjo15Sw (i : Nat) : BitVec 32 := 0xfff9#32 >>> (8 * i)

section g
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- `0x4106b9`: one iteration of the inlined `put32(j, 0xfff9)`. -/
theorem xjo15_tI {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {os : OS}
    {S b : Addr} {code : List Byte} {w0 : BitVec 32} {i : Nat}
    (hp : xjo15LPost Gr S b code.length i f) (hi : i < 4) (hn0 : 0 < code.length)
    (hn1 : code.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x410610#64 xjo15TnCode -∗ codeAt 0x410ec9#64 xjo15DbCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      slots (S - 152#64) 19 -∗ xjOs os -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 w0) -∗
      xjBufAt (S + 0x60#64) b code -∗
      (∀ f' (b' : Addr), ⌜xjo15LPost Gr S b' (code.length + 1) (i + 1) f'⌝ -∗ slots (S - 152#64) 19 -∗
        xjOs os -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 (xjo15Sw i)) -∗
        xjBufAt (S + 0x60#64) b' (code ++ [(xjo15Sw i).extractLsb' 0 8]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, h7, h15, h12, h3, hr⟩ := hp
  rw [if_neg (by omega)] at hrip
  unfold xjo15Kl at hr
  generalize hG : f .GPR = G0 at *
  iintro #Ht #Hc #HR #HΦ Hs HW H8 HB K
  unfold xjBufAt
  icases HB with ⟨%cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  xstep Ht
  have e1 := hgpr
  xstep Ht
  have e2 := hgpr
  xstep Ht
  have hx0 : gpr32 f 0 = xjo15Sw i := by
    simp only [gpr32, hgpr, e2, e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
    unfold xjo15Sw
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
  have hsp : (f .GPR)[4]! = S := by
    simp only [hgpr, e2, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hkp : ∀ j, (j = 3 ∨ j = 5 ∨ j = 7 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) → (f .GPR)[j]! = G0[j]! :=
    fun j hj => by
      simp only [hgpr, e2, e1]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
  clear e1 e2
  simp only [gpr32] at hx0
  generalize hG1 : f .GPR = G1 at *
  xstep Ht with H8 writes (bytesOf 4 (xjo15Sw i))
  all_goals try (rw [hsp])
  all_goals try (simp only [gpr32, hG1, hx0])
  all_goals try pside
  have g15 : gpr32 f 15 = BitVec.ofNat 32 code.length := by
    simp only [gpr32, hgpr, hkp 15 (by omega), h15]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have hsp' : (f .GPR)[4]! = S := by rw [hgpr]; exact hsp
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 20#64) (BitVec.ofNat 32 cap)]
  xstep Ht with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try ((first | rw [hsp'] | rw [hsp]); rw [show S + 116#64 = S + 0x60#64 + 20#64 by bv_omega])
  all_goals try pside
  rw [g15] at hzf
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : code.length = cap
  · subst hc
    xstep Ht
    rw [if_pos (by simp)] at hrip
    iapply xjo15_tG (Gr := Gr) (S := S) (b := b) (code := code) (i := i) (w := xjo15Sw i) hcfg hrip
      (by rw [hgpr]; exact hsp) (by rw [hgpr, hkp 7 (by omega)]; exact h7)
      (by rw [hgpr, hkp 15 (by omega)]; exact h15) (by rw [hgpr, hkp 12 (by omega)]; exact h12)
      (by rw [hgpr, hkp 3 (by omega)]; exact h3)
      (fun j hj => by rw [hgpr, hkp j (by omega)]; exact hr j hj) hi hn0 hn1
      $$ Ht Hc HR HΦ Hs HW H8 Hpb Hlen Hcap Bc
    iintro %f' %b' %hp Hs HW H8 Hpb Hlen Hcap Bc
    iapply K $$ %f' %b' %hp Hs HW H8
    iexists 2 * code.length
    isplitr
    · ipureintro; simp only [List.length_append, List.length_singleton]; omega
    rw [show (code ++ [(xjo15Sw i).extractLsb' 0 8]).length = code.length + 1 by simp]
    iframe
  · have hne2 : (BitVec.ofNat 32 cap - BitVec.ofNat 32 code.length == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    xstep Ht
    rw [if_neg (by rw [hne2]; decide)] at hrip
    iapply xjo15_tA (Gr := Gr) (S := S) (b := b) (cap := cap) (code := code) (i := i) (w := xjo15Sw i) hcfg hrip
      (by rw [hgpr]; exact hsp) (by rw [hgpr, hkp 7 (by omega)]; exact h7)
      (by rw [hgpr, hkp 15 (by omega)]; exact h15) (by rw [hgpr, hkp 12 (by omega)]; exact h12)
      (by rw [hgpr, hkp 3 (by omega)]; exact h3)
      (fun j hj => by rw [hgpr, hkp j (by omega)]; exact hr j hj) hi (by omega) (by omega)
      $$ Ht H8 Hlen Bc
    iintro %f' %hp H8 Hlen Bc
    iapply K $$ %f' %b %hp Hs HW H8
    iexists cap
    isplitr
    · ipureintro; simp only [List.length_append, List.length_singleton]; omega
    rw [show (code ++ [(xjo15Sw i).extractLsb' 0 8]).length = code.length + 1 by simp]
    iframe

/-- The byte appended by iteration `j`. -/
def xjo15Sb (j : Nat) : Byte := (xjo15Sw j).extractLsb' 0 8

theorem xjo15_sb4 : (List.range' 0 4).map xjo15Sb = [0xf9#8, 0xff#8, 0#8, 0#8] := by decide

/-- The remaining iterations `i, …, 3` of the inlined `put32(j, 0xfff9)` loop. -/
theorem xjo15_tLoop {Gr : Vector (BitVec 64) 16} {pm : Perm} {os : OS} {S : Addr} :
    ∀ (n i : Nat) (code : List Byte) (b : Addr) (f : Regs), i + n = 4 →
    xjo15LPost Gr S b code.length i f → 0 < code.length → code.length + n < 2 ^ 29 →
    ⊢ codeAt 0x410610#64 xjo15TnCode -∗ codeAt 0x410ec9#64 xjo15DbCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      slots (S - 152#64) 19 -∗ xjOs os -∗ (∃ w : BitVec 32, bytesAt (S + 8#64) rwPerm (bytesOf 4 w)) -∗
      xjBufAt (S + 0x60#64) b code -∗
      (∀ f' (b' : Addr), ⌜xjo15LPost Gr S b' (code.length + n) 4 f'⌝ -∗ slots (S - 152#64) 19 -∗
        xjOs os -∗ (∃ w : BitVec 32, bytesAt (S + 8#64) rwPerm (bytesOf 4 w)) -∗
        xjBufAt (S + 0x60#64) b' (code ++ (List.range' i n).map xjo15Sb) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}
  | 0, i, code, b, f, hn, hp, _, _ => by
    obtain rfl : i = 4 := by omega
    iintro #Ht #Hc #HR #HΦ Hs HW H8 HB K
    simp only [List.range'_zero, List.map_nil, List.append_nil, Nat.add_zero]
    iapply K $$ %f %b %hp Hs HW H8 HB
  | n + 1, i, code, b, f, hn, hp, h0, hl => by
    iintro #Ht #Hc #HR #HΦ Hs HW ⟨%w0, H8⟩ HB K
    iapply xjo15_tI (w0 := w0) hp (by omega) h0 (by omega) $$ Ht Hc HR HΦ Hs HW H8 HB
    iintro %f1 %b1 %hp1 Hs HW H8 HB
    have IH := xjo15_tLoop (Gr := Gr) (pm := pm) (os := os) (S := S) n (i + 1)
      (code ++ [(xjo15Sw i).extractLsb' 0 8]) b1 f1 (by omega)
      (by simpa only [List.length_append, List.length_singleton] using hp1)
      (by simp) (by simp only [List.length_append, List.length_singleton]; omega)
    iapply IH $$ Ht Hc HR HΦ Hs HW [H8] HB
    · iexists xjo15Sw i; iexact H8
    iintro %f2 %b2 %hp2 Hs HW H8 HB
    have e1 : (code ++ [(xjo15Sw i).extractLsb' 0 8]).length + n = code.length + (n + 1) := by simp; omega
    have e2 : code ++ [(xjo15Sw i).extractLsb' 0 8] ++ (List.range' (i + 1) n).map xjo15Sb =
        code ++ (List.range' i (n + 1)).map xjo15Sb := by
      simp [List.range'_succ, xjo15Sb]
    rw [e1] at hp2
    rw [e2]
    iapply K $$ %f2 %b2 %hp2 Hs HW H8 HB

end g

end SafeJIT.X86.Sep
