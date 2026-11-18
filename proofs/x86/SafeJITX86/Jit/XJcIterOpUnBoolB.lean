import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpUnBoolA
import SafeJITX86.Jit.XJcEntD2

/-! # `xji_case`, unary operators with bool feedback: the register invariant, the final
continuation, and the inline `put8(1)` + `storeStack` (`0x40d951` → `0x40b720`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

variable [G : EngineGS]

/-- The registers between the pieces: configuration, `rip`, `rsp`, and `rbx, rbp, r12, r13, r14`
as in `V`. -/
def xjo7uI (V : Vector (BitVec 64) 16) (rip sp : BitVec 64) (f : Regs) : Prop :=
  Cfg f ∧ f .RIP = rip ∧ (f .GPR)[4]! = sp ∧
    ∀ i, (i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14) → (f .GPR)[i]! = V[i]!

theorem xjo7u_cs {i : Nat} (h : i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14) : i ∈ calleeSaved := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [calleeSaved]

theorem xjo7u_ret {Gr V : Vector (BitVec 64) 16} {sp sp' ra : Addr} {f' : Regs} (h : XRet Gr sp ra f')
    (hV : ∀ i, (i = 3 ∨ i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14) → Gr[i]! = V[i]!) (hs : sp + 8#64 = sp') :
    xjo7uI V ra sp' f' :=
  ⟨h.1, h.2.1, by rw [h.2.2.1]; exact hs, fun i hi => (h.2.2.2 i (xjo7u_cs hi)).trans (hV i hi)⟩

variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The final continuation: back at the loop tail `0x40b720` with `eax = nguards`. -/
def xjo7uK (E : CoPset) (Φ : Byte → IP) (V : Vector (BitVec 64) 16) (S p pmp : Addr) (k : Nat) (os : OS)
    (sf : Jit.JS) : IP :=
  iprop(∀ f', ⌜xjo7uI V 0x40b720#64 S f' ∧ gpr32 f' 0 = BitVec.ofNat 32 sf.guards.length⌝ -∗
    slots (S - 2056#64) 257 -∗ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
    bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 k)) -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp sf -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

variable {E : CoPset} {Φ : Byte → IP}
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40d951`: `buf[len] = 1; len++`, then `storeStack(RAX, k, AT_BOOL)`. -/
theorem xjo7u_E {f : Regs} {V : Vector (BitVec 64) 16} {pm : Perm} {S p pmp b : Addr} {os : OS}
    {nl k cap : Nat} {i : Jit.JIn} {sc : Jit.JS}
    (hI : xjo7uI V 0x40d951#64 S f) (h0 : (f .GPR)[0]! = b)
    (h15 : (f .GPR)[15]! = BitVec.ofNat 64 sc.buf.length) (h5 : V[5]! = BitVec.ofNat 64 k)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hk : k < sc.stype.length) (hkn : nl + k < 2 ^ 20)
    (hlt : sc.buf.length < cap) (hcap : cap ≤ max 4096 (2 * (sc.buf.length + 1)))
    (hl : sc.buf.length + 64 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ bytesQ (p + 20#64) .discard rwPerm (bytesOf 4 (BitVec.ofNat 32 nl)) -∗
      slots (S - 2056#64) 257 -∗ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 k)) -∗ xjOs os -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 sc.buf.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap sc.buf -∗
      (∀ bs, xjBuf (S + 0x60#64) bs -∗ xjSt (S + 0x60#64) pmp { sc with buf := bs }) -∗
      xjo7uK E Φ V S p pmp k os
        { (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((nl + k) * 8 : Nat) : Int)) i
            { sc with buf := sc.buf ++ [1] }).2 with
          stype := sc.stype.set k 3, ssrc := sc.ssrc.set k (-1) } -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, hrip, h4, hV⟩ := hI
  iintro #HR #HΦ #Hnl Hs Hp H8 Hos Hpb Hlen Hcap Bc Kst K
  ihave #Hc := (rtCtx_text.trans xjo7u_a_code) $$ HR
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 1 _ vc]
  xstep Hc with Hb writes (bytesOf 1 (1 : Byte))
  all_goals try (rw [h0, h15])
  all_goals try xd7m
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4])
  all_goals try xd7m
  xstep Hc
  xstep Hc
  xstep Hc with H8 (v := BitVec.ofNat 32 k)
  all_goals try (rw [h4])
  all_goals try xd7m
  have e2 : gpr32 f 2 = BitVec.ofNat 32 (sc.buf.length + 1) := by
    unfold gpr32; xd7r [h15]
    try (apply BitVec.eq_of_toNat_eq; simp; omega)
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64)]
  xstep Hc with Hlen writes (bytesOf 4 (BitVec.ofNat 32 (sc.buf.length + 1)))
  all_goals try (rw [h4])
  all_goals try (rw [e2])
  all_goals try xd7m
  xstep Hc
  xstep Hc
  have r0 : (f .GPR)[0]! = p := by xd7r []
  have g1 : gpr32 f 1 = BitVec.ofNat 32 k := by
    simp only [gpr32]; xd7r []
  xstep Hc with Hnl (v := BitVec.ofNat 32 nl)
  all_goals try (rw [r0])
  all_goals try xd7m
  all_goals try (pside)
  rw [g1] at hgpr
  have g1' : gpr32 f 1 = BitVec.ofNat 32 (nl + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  have g1'' : gpr32 f 1 = BitVec.ofNat 32 (nl + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  rw [g1''] at hgpr
  xstep Hc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (nl + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((nl + k) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g0]
    exact xjo14_shl3 _ (by omega)
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S2, P2⟩ := x14_top 255 (b := S - 16#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S3, P3⟩ := x14_top 254 (b := S - 24#64) (by bv_omega) $$ Hs
  xstep Hc with P1 writes (bytesOf 8 (BitVec.ofNat 64 ((nl + k) * 8)))
  all_goals try (rw [h4])
  all_goals try (rw [hrax])
  all_goals try (rw [g0, xjo14_shl3 _ (by omega)])
  all_goals try xd7m
  obtain ⟨z3, hz3⟩ : ∃ v : BitVec 64, v = 3#64 := ⟨_, rfl⟩
  xstep Hc with P2 writes (bytesOf 8 z3)
  all_goals try (rw [h4])
  all_goals try (subst hz3; xd7m)
  xstep Hc
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40d991#64 := ⟨_, rfl⟩
  xstep Hc with P3 writes (bytesOf 8 ra)
  all_goals try (rw [h4])
  all_goals try (subst hra; xd7m)
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ %(1 : Byte) Hb
  rw [← xp_byte sc.buf 1]
  ihave HB := xjd7_cl (j := S + 0x60#64) (bs := sc.buf ++ [1]) (by simp; omega) (by simp; omega) $$ Hpb
    [Hlen] Hcap Bc
  · rw [show (sc.buf ++ [(1 : Byte)]).length = sc.buf.length + 1 by simp]; iexact Hlen
  have hvd : (BitVec.ofNat 64 ((nl + k) * 8)).setWidth 32 = BitVec.ofInt 32 (((nl + k) * 8 : Nat) : Int) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjd7_em (n := 2) (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (j := S + 0x60#64) (ra := ra)
    (bs := sc.buf ++ [1]) (pfx := 0) (w := 1) (opc := 0x89) (reg := 0) (rm := 3) (mem := true)
    (disp := (((nl + k) * 8 : Nat) : Int))
    (va := z3) (vd := BitVec.ofNat 64 ((nl + k) * 8)) (Or.inl rfl) hcfg hrip (by xd7r [h4]) hS hsl
    (by xd7r [h4]) (by xrg) (by xrg) (by xrg) (by xrg) (by xrg)
    (by rw [hz3]; decide) hvd
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by simp; omega)
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] at M
  rw [show S - BitVec.ofNat 64 16 + 8#64 = S - 8#64 by bv_omega,
    show S - BitVec.ofNat 64 16 + 16#64 = S by bv_omega] at M
  ihave Hz := (slots_zero (a := S))
  iapply M $$ HR HΦ Hs P3 P2 P1 Hz Hos HB
  iintro %f2 %hr Hs Hos HB
  subst hra
  have hI2 := xjo7u_ret (V := V) hr (fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> (rw [← hV _ (by decide)]; xd7r [])) (by bv_omega : S - 24#64 + 8#64 = S - 16#64)
  obtain ⟨hcfg2, hrip2, h42, hV2⟩ := hI2
  clear hgpr hrip hcfg M hr
  ihave Hst := Kst $$ HB
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  ihave ⟨Hs, %S2, P2⟩ := x14_top 255 (b := S - 16#64) (by bv_omega) $$ Hs
  have T := xjo7u_stB (E := E) (Φ := Φ) (pm := pm) (pmp := pmp) (d := k)
    (s := (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((nl + k) * 8 : Nat) : Int)) i
      { sc with buf := sc.buf ++ [1] }).2)
    (wb := S2) (wc := S1) hcfg2 hrip2 h42 (by rw [hV2 5 (by decide), h5]) (by rw [Jit.jexec_emit]; exact hk)
  rw [Jit.jexec_emit] at T ⊢
  iapply T $$ HR [Hst] P2 P1
  · iexact Hst
  iintro %f4 %⟨hcfg4, hrip4, h44, h04, hk4⟩ Hst P2 P1
  rw [bytesOf_qword S1, bytesOf_qword S2]
  ihave P1 := xeb_slot $$ P1
  ihave P2 := xeb_slot $$ P2
  ihave Hs := slots_cat (a := S - 2056#64) 255 1 (by bv_omega) $$ Hs P2
  ihave Hs := slots_cat (a := S - 2056#64) 256 1 (by bv_omega) $$ Hs P1
  unfold xjo7uK
  iapply K $$ %f4 %⟨⟨hcfg4, hrip4, h44, fun i hi => by
    rw [hk4 i (by omega) (by omega) (by omega) (by omega)]; exact hV2 i hi⟩, h04⟩ Hs Hp H8 Hos
  iexact Hst

end SafeJIT.X86.Sep
