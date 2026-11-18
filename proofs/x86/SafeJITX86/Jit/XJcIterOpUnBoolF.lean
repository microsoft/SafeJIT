import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpUnBoolE

/-! # `xji_case`, unary operators with bool feedback: the `LOAD` emit (`0x40d8c1` → `0x40d8f2`) -/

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_bool_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40d8c1`: `emit(j, 0, 1, 0x8b, 0, true, RBX, (nlocals + k) * 8)` (the `LOAD`), then `0x40d8f2`. -/
theorem xjo7u_A {f : Regs} {V : Vector (BitVec 64) 16} {pm : Perm} {S p pmp : Addr} {os : OS}
    {nl k : Nat} {i : Jit.JIn} {s : Jit.JS}
    (hI : xjo7uI V 0x40d8c1#64 S f) (h8 : (f .GPR)[8]! = p) (h5 : V[5]! = BitVec.ofNat 64 k)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hk : k < s.stype.length) (hkn : nl + k < 2 ^ 20)
    (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ bytesQ (p + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 nl)) -∗
      slots (S - 2056#64) 257 -∗ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 k)) -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      xjo7uK E Φ V S p pmp k os
        { (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((nl + k) * 8 : Nat) : Int)) i
            { (Jit.jexec (Jit.guardBool 0 (k : Int)) i
              (Jit.jexec (Jit.emit 0 1 0x8b 0 true 3 (((nl + k) * 8 : Nat) : Int)) i s).2).2 with
              buf := (Jit.jexec (Jit.guardBool 0 (k : Int)) i
              (Jit.jexec (Jit.emit 0 1 0x8b 0 true 3 (((nl + k) * 8 : Nat) : Int)) i s).2).2.buf ++ Jit.emitB 0 1 0x83 6 false 0 0 ++ [1] }).2 with
          stype := (Jit.jexec (Jit.guardBool 0 (k : Int)) i
              (Jit.jexec (Jit.emit 0 1 0x8b 0 true 3 (((nl + k) * 8 : Nat) : Int)) i s).2).2.stype.set k 3,
          ssrc := (Jit.jexec (Jit.guardBool 0 (k : Int)) i
              (Jit.jexec (Jit.emit 0 1 0x8b 0 true 3 (((nl + k) * 8 : Nat) : Int)) i s).2).2.ssrc.set k (-1) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hV⟩ := hI
  iintro #HR #HΦ #Hnl Hs Hp H8 Hos Hst K
  ihave ⟨HB, Kst⟩ := xjo5_st_buf $$ Hst
  ihave #Hc := (rtCtx_text.trans xjo7u_a_code) $$ HR
  generalize hG : f .GPR = G0 at *
  xstep Hc with H8 (v := BitVec.ofNat 32 k)
  all_goals try (rw [h4])
  all_goals try xd7m
  have r8 : (f .GPR)[8]! = p := by xd7r [h8]
  ihave Hn := Hnl
  xstep Hc with Hn (v := BitVec.ofNat 32 nl)
  all_goals try (rw [r8])
  all_goals try xd7m
  all_goals try (pside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 nl := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have g15 : gpr32 f 15 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [g0, g15] at hgpr
  have g0' : gpr32 f 0 = BitVec.ofNat 32 (nl + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; (try omega)
  xstep Hc
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((nl + k) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g0']
    exact xjo14_shl3 _ (by omega)
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S2, P2⟩ := x14_top 255 (b := S - 16#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S3, P3⟩ := x14_top 254 (b := S - 24#64) (by bv_omega) $$ Hs
  xstep Hc with P1 writes (bytesOf 8 (BitVec.ofNat 64 ((nl + k) * 8)))
  all_goals try (rw [h4])
  all_goals try (rw [hrax])
  all_goals try (rw [g0', xjo14_shl3 _ (by omega)])
  all_goals try xd7m
  obtain ⟨z3, hz3⟩ : ∃ v : BitVec 64, v = 3#64 := ⟨_, rfl⟩
  xstep Hc with P2 writes (bytesOf 8 z3)
  all_goals try (rw [h4])
  all_goals try (subst hz3; xd7m)
  xstep Hc
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40d8f2#64 := ⟨_, rfl⟩
  xstep Hc with P3 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  have hvd : (BitVec.ofNat 64 ((nl + k) * 8)).setWidth 32 = BitVec.ofInt 32 (((nl + k) * 8 : Nat) : Int) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjd7_em (n := 2) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (bs := s.buf) (pfx := 0) (w := 1) (opc := 0x8b) (reg := 0) (rm := 3) (mem := true)
    (disp := (((nl + k) * 8 : Nat) : Int))
    (va := z3) (vd := BitVec.ofNat 64 ((nl + k) * 8)) (Or.inl rfl) hcfg hrip (by xd7r [h4]) hS hsl
    (by xd7r [h4]) (by xrg) (by xrg) (by xrg) (by xrg) (by xrg)
    (by rw [hz3]; decide) hvd
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  rw [show S - BitVec.ofNat 64 16 + 8#64 = S - 8#64 by bv_omega,
    show S - BitVec.ofNat 64 16 + 16#64 = S by bv_omega] at M
  ihave Hz := (slots_zero (a := S))
  iapply M $$ HR HΦ Hs P3 P2 P1 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  have hI2 := xjo7u_ret (V := V) hr (fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> (rw [← hV _ (by decide)]; xd7r [])) (by bv_omega : S - 24#64 + 8#64 = S - 16#64)
  have k15 : gpr32 f2 15 = BitVec.ofNat 32 k := by
    unfold gpr32; rw [hr.2.2.2 15 (by decide)]
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  clear hgpr hrip hcfg M hr
  ihave Hst := Kst $$ HB
  have hEl := xp_emitB_len 0 1 0x8b 0 true 3 (((nl + k) * 8 : Nat) : Int)
  rw [Jit.jexec_emit 0 1 0x8b 0 true 3]
  iapply xjo7u_C (E := E) (Φ := Φ) (f := f2) (V := V) (pm := pm) (S := S) (p := p) (pmp := pmp) (os := os)
    (nl := nl) (k := k) (i := i)
    (sa := { s with buf := s.buf ++ Jit.emitB 0 1 0x8b 0 true 3 (((nl + k) * 8 : Nat) : Int) })
    hI2 k15 h5 hS hsl hk hkn (by simp only [List.length_append]; omega)
    $$ HR HΦ Hnl Hs Hp H8 Hos Hst K

end SafeJIT.X86.Sep
