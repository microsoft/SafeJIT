import SafeJITX86.Jit.EmitOsP5

/-! `emit` (`0x40bdc0`): the prefix byte. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

theorem xeo_lo8 (pfx : Nat) (h : pfx < 256) : (BitVec.ofNat 32 pfx).setWidth 8 = BitVec.ofNat 8 pfx := by
  apply BitVec.eq_of_toNat_eq; simp; all_goals omega

theorem xeo_beq0 (a : Nat) (h : a < 2 ^ 32) : (BitVec.ofNat 32 a == 0) = decide (a = 0) := by
  by_cases ha : a = 0
  · subst ha; decide
  · have : BitVec.ofNat 32 a ≠ 0 := by
      intro he; apply ha; have := congrArg BitVec.toNat he; simp at this; omega
    simp only [ha, _root_.decide_false]
    exact beq_false_of_ne this

set_option maxHeartbeats 8000000 in
/-- The prefix byte (`0x40bff0`). -/
theorem xeo12_pP {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {w pfx opc reg rm : Nat} {disp : Int} {mem : Bool} {a8 a12 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bff0#64) (h4 : (f .GPR)[4]! = s) (h7j : (f .GPR)[7]! = j)
    (hj : Gr[3]! = j) (hr : xpK Gr f) (hw2 : gpr32 f 2 = BitVec.ofNat 32 w) (hw : w < 2)
    (h6 : gpr32 f 6 = BitVec.ofNat 32 pfx) (hpfx : pfx < 256)
    (h5 : Gr[5]!.setWidth 32 = BitVec.ofNat 32 reg) (hreg : reg < 16)
    (h13 : Gr[13]!.setWidth 32 = BitVec.ofNat 32 rm) (hrm : rm < 16)
    (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp) (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31)
    (h14 : Gr[14]!.setWidth 8 = if mem then 1#8 else 0#8)
    (h15 : Gr[15]!.setWidth 32 = BitVec.ofNat 32 opc) (hopc : opc < 65536)
    (hl : bs.length + 10 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗ xjBuf j bs -∗
      xeoK2 E Φ os s j (bs ++ BitVec.ofNat 8 pfx :: xeoPX w opc reg rm mem disp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have hr' := hr
  unfold xpK at hr
  simp only [gpr32] at hw2 h6
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW H8 H12 HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, h7j])
  all_goals try pside
  xeo_norm
  xstep Hc
  xeo_norm
  xstep Hc with Hpb (v := b)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h7j])
  all_goals try mside
  xeo_norm
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hlen := ptsN_of_bytes $$ Hlen
  iapply xeo12_sP (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) (u2 := BitVec.ofNat 32 w)
    (u10 := BitVec.ofNat 32 pfx) hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]) hj
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, hw2])
    (by simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h6]
        bv_decide)
    (fun i hi => by
      rw [← hr i hi]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
    (by omega) hle (by omega) $$ Hc HR HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc
  iintro %f2 %a8' %a12' %⟨⟨hc2, hr2, h42, hk2⟩, hq2⟩ Hs HW H8 H12 HB
  clear hgpr hrip hcfg
  rename Regs => f
  xstep Hc
  iapply xeo12_pRex (E := E) (Φ := Φ) (os := os) (pm := pm) (disp := disp) (mem := mem) hcfg hrip
    (by rw [hgpr]; exact h42) (by simp only [gpr32] at hq2 ⊢; rw [hgpr]; exact hq2) hw
    hj (fun i hi => by rw [hgpr]; exact hk2 i hi) h5 hreg h13 hrm h12 hd1 hd2 h14 h15 hopc (by simp; omega)
    $$ Hc HR HΦ Hs HW H8 H12 HB
  rw [xeo_lo8 pfx hpfx, List.append_assoc, List.singleton_append]
  iexact K

/-- The bytes `emit` appends. -/
def xeoPE (pfx w opc reg rm : Nat) (mem : Bool) (disp : Int) : List Byte :=
  (if pfx ≠ 0 then [BitVec.ofNat 8 pfx] else []) ++ xeoPX w opc reg rm mem disp

set_option maxHeartbeats 8000000 in
/-- The prefix test (`0x40bde4`): `test esi, esi; jne 0x40bff0`. -/
theorem xeo12_pE {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {w pfx opc reg rm : Nat} {disp : Int} {mem : Bool} {a8 a12 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bde4#64) (h4 : (f .GPR)[4]! = s) (h7j : (f .GPR)[7]! = j)
    (hj : Gr[3]! = j) (hr : xpK Gr f) (hw2 : gpr32 f 2 = BitVec.ofNat 32 w) (hw : w < 2)
    (h6 : gpr32 f 6 = BitVec.ofNat 32 pfx) (hpfx : pfx < 256)
    (h5 : Gr[5]!.setWidth 32 = BitVec.ofNat 32 reg) (hreg : reg < 16)
    (h13 : Gr[13]!.setWidth 32 = BitVec.ofNat 32 rm) (hrm : rm < 16)
    (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp) (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31)
    (h14 : Gr[14]!.setWidth 8 = if mem then 1#8 else 0#8)
    (h15 : Gr[15]!.setWidth 32 = BitVec.ofNat 32 opc) (hopc : opc < 65536)
    (hl : bs.length + 10 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗ xjBuf j bs -∗
      xeoK2 E Φ os s j (bs ++ xeoPE pfx w opc reg rm mem disp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HW H8 H12 HB K
  xstep Hc
  rw [h6] at hzf
  xstep Hc
  rw [xeo_beq0 pfx (by omega)] at hrip
  by_cases hp : pfx = 0
  · subst hp
    replace hrip : f .RIP = 0x40bdec#64 := by rw [hrip]; decide
    rw [show xeoPE 0 w opc reg rm mem disp = xeoPX w opc reg rm mem disp by simp [xeoPE]]
    iapply xeo12_pRex (E := E) (Φ := Φ) (os := os) (pm := pm) (disp := disp) (mem := mem) hcfg hrip
      (by rw [hgpr]; exact h4) (by simp only [gpr32] at hw2 ⊢; rw [hgpr]; exact hw2) hw
      hj (fun i hi => by rw [hgpr]; exact hr i hi) h5 hreg h13 hrm h12 hd1 hd2 h14 h15 hopc (by omega)
      $$ Hc HR HΦ Hs HW H8 H12 HB K
  · replace hrip : f .RIP = 0x40bff0#64 := by rw [hrip]; simp [hp]
    rw [show xeoPE pfx w opc reg rm mem disp = BitVec.ofNat 8 pfx :: xeoPX w opc reg rm mem disp by
      simp [xeoPE, hp]]
    iapply xeo12_pP (E := E) (Φ := Φ) (os := os) (pm := pm) (disp := disp) (mem := mem) hcfg hrip
      (by rw [hgpr]; exact h4) (by rw [hgpr]; exact h7j) hj (fun i hi => by rw [hgpr]; exact hr i hi)
      (by simp only [gpr32] at hw2 ⊢; rw [hgpr]; exact hw2) hw
      (by simp only [gpr32] at h6 ⊢; rw [hgpr]; exact h6) hpfx
      h5 hreg h13 hrm h12 hd1 hd2 h14 h15 hopc hl $$ Hc HR HΦ Hs HW H8 H12 HB K

end SafeJIT.X86.Sep
