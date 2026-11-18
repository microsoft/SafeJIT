import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpUnBoolD

/-! # `xji_case`, unary operators with bool feedback: the `guard_bool` (`0x40d8f2` → `0x40d913`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}
theorem Jit.xjo7u_gb_len (r k : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.guardBool r (k : Int)) i s).2.stype.length = s.stype.length := by
  by_cases h : s.stype.getD k 0 = 3
  · rw [Jit.xjo14_gb_id r (k : Int) i s (by simpa using h)]
  · rw [xgb_jexec r k i s h]
    unfold xgbRef xeaDeopt
    split <;> split <;> simp

variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_bool_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40d8f2`: pop the `emit` arguments; `guard_bool(j, 0, k)` unless `stype[k]` is `AT_BOOL`. -/
theorem xjo7u_C {f : Regs} {V : Vector (BitVec 64) 16} {pm : Perm} {S p pmp : Addr} {os : OS}
    {nl k : Nat} {i : Jit.JIn} {sa : Jit.JS}
    (hI : xjo7uI V 0x40d8f2#64 (S - 16#64) f) (h15 : gpr32 f 15 = BitVec.ofNat 32 k)
    (h5 : V[5]! = BitVec.ofNat 64 k)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hk : k < sa.stype.length) (hkn : nl + k < 2 ^ 20)
    (hl : sa.buf.length + 1024 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ bytesQ (p + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 nl)) -∗
      slots (S - 2056#64) 257 -∗ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 k)) -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp sa -∗
      xjo7uK E Φ V S p pmp k os
        { (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((nl + k) * 8 : Nat) : Int)) i
            { (Jit.jexec (Jit.guardBool 0 (k : Int)) i sa).2 with
              buf := (Jit.jexec (Jit.guardBool 0 (k : Int)) i sa).2.buf ++ Jit.emitB 0 1 0x83 6 false 0 0 ++ [1] }).2 with
          stype := (Jit.jexec (Jit.guardBool 0 (k : Int)) i sa).2.stype.set k 3,
          ssrc := (Jit.jexec (Jit.guardBool 0 (k : Int)) i sa).2.ssrc.set k (-1) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hV⟩ := hI
  iintro #HR #HΦ #Hnl Hs Hp H8 Hos Hst K
  ihave #Hc := (rtCtx_text.trans xjo7u_a_code) $$ HR
  have hgl := (Jit.xg_guardBool 0 (k : Int)).le i sa
  have hkl := Jit.xjo7u_gb_len 0 k i sa
  have g5 : (f .GPR)[5]! = BitVec.ofNat 64 k := by rw [hV 5 (by decide), h5]
  unfold gpr32 at h15
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S2, P2⟩ := x14_top 255 (b := S - 16#64) (by bv_omega) $$ Hs
  xstep Hc with P2 (v := S2)
  all_goals try (rw [h4])
  all_goals try xd7m
  xstep Hc with P1 (v := S1)
  all_goals try (rw [h4])
  all_goals try xd7m
  ihave Hs := x14_untop 255 (b := S - 16#64) (by bv_omega) $$ Hs P2
  ihave Hs := x14_untop 256 (b := S - 8#64) (by bv_omega) $$ Hs P1
  have q4 : (f .GPR)[4]! = S := by xd7r [h4]
  ihave ⟨%ps, %hT, Pps, Bk, Kst⟩ := xjo14_sty (pmp := pmp) hk $$ Hst
  rw [show S + 0x60#64 + 320#64 = S + 0x1a0#64 by bv_omega]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [q4])
  all_goals try xd7m
  xstep Hc with Bk (v := (BitVec.ofNat 8 (sa.stype.getD k 0) : BitVec (8 * 1)))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, g5])
  all_goals try mside
  all_goals try (pside)
  have hq : (BitVec.ofNat 8 (sa.stype.getD k 0) - 3#8 == 0) = decide (sa.stype.getD k 0 = 3) := by
    by_cases h : sa.stype.getD k 0 = 3
    · rw [h]; decide
    · rw [decide_eq_false h, beq_eq_false_iff_ne]; intro he
      have h2 : BitVec.ofNat 8 (sa.stype.getD k 0) = 3#8 := by bv_omega
      have := congrArg BitVec.toNat h2; simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hT] at this; exact h this
  rw [hq] at hzf
  xstep Hc
  ihave Hst := Kst $$ Pps Bk
  have m4 : (f .GPR)[4]! = S := by xd7r [q4]
  have gV : ∀ i, (i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14) → (f .GPR)[i]! = V[i]! := by xj7v
  have m15 : gpr32 f 15 = BitVec.ofNat 32 k := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  clear hgpr hV
  by_cases h3s : sa.stype.getD k 0 = 3
  · simp only [h3s, _root_.decide_true, ↓reduceIte] at hrip
    have e := Jit.xjo14_gb_id 0 (k : Int) i sa (by simpa using h3s)
    rw [e]
    iapply xjo7u_D (E := E) (Φ := Φ) (f := f) (V := V) (pm := pm) (S := S) (p := p) (pmp := pmp) (os := os)
      (nl := nl) (k := k) (i := i) (sb := sa) ⟨hcfg, hrip, m4, gV⟩ h5 hS hsl hk hkn (by omega)
      $$ HR HΦ Hnl Hs Hp H8 Hos Hst K
  simp only [h3s, _root_.decide_false, Bool.false_eq_true, ↓reduceIte] at hrip
  rw [if_neg (by decide)] at hrip
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  rw [m15] at hgpr
  xstep Hc
  xstep Hc
  have e1 := hgpr
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨Hs40a, Hs40⟩ := (slots_split (a := S - 2056#64) (b := S - 328#64) 216 40 (by bv_omega)).1 $$ Hs
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by xd7r [m4]
  generalize hG2 : f .GPR = G2 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d913#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, m4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 k := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hk1 : ∀ i, (i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14) → (f .GPR)[i]! = V[i]! := by
    intro i hi; rw [hgpr, e1, ← gV i hi]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hb3 : sa.stype.getD k 0 ≠ Jit.AT_BOOL := h3s
  have M := xh_guard_bool_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (pmp := pmp) (i := i) (s := sa) (r := 0) (k := k)
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c (by decide) hk hb3 hl
  rw [h4c, show S - 8#64 - 320 = S - 328#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs40 Hos Hst P1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs40, Hos, Hst⟩ P1
  subst hra1
  rw [← bytesOf_qword]
  ihave Hs := (slots_split (a := S - 2056#64) (b := S - 328#64) 216 40 (by bv_omega)).2 $$ [Hs40a Hs40]
  · iframe
  ihave Hs := x14_untop 256 (b := S - 8#64) (by bv_omega) $$ Hs P1
  have hV2 : ∀ i, (i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14) → (f2 .GPR)[i]! = V[i]! :=
    fun i hi => (hk2 i (xjo7u_cs hi)).trans (hk1 i hi)
  iapply xjo7u_D (E := E) (Φ := Φ) (f := f2) (V := V) (pm := pm) (S := S) (p := p) (pmp := pmp) (os := os)
    (nl := nl) (k := k) (i := i) (sb := (Jit.jexec (Jit.guardBool 0 (k : Int)) i sa).2)
    ⟨hcfg2, hrip2, by rw [h42]; bv_omega, hV2⟩ h5 hS hsl (by omega) hkn (by omega)
    $$ HR HΦ Hnl Hs Hp H8 Hos Hst K

end SafeJIT.X86.Sep
