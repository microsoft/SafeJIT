import SafeJIT.X86.Jit.EmitOsP4

/-! `emit` (`0x40c320`): the REX and prefix bytes. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

/-- `edx` after the REX computation at `0x40c34c`. -/
def xeoUe (A R M : BitVec 32) : BitVec 32 :=
  BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      ((BitVec.setWidth 32 (BitVec.setWidth 64 R)) >>> (1#8 &&& 31#8))) &&& 4#32)) |||
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.setWidth 64
        ((BitVec.setWidth 32 (BitVec.setWidth 64 M)).sshiftRight' (3#8 &&& 31#8))) &&& 1#32)) |||
      BitVec.setWidth 32 (BitVec.setWidth 64 (A <<< (3#8 &&& 31#8)))))

/-- The low bits of the REX byte. -/
def xeoU (w reg rm : Nat) : BitVec 32 := BitVec.ofNat 32 (w <<< 3 ||| (reg / 8 % 2) <<< 2 ||| rm / 8 % 2)

theorem xeo_U (w reg rm : Nat) (hw : w < 2) (hreg : reg < 16) (hrm : rm < 16) :
    xeoUe (BitVec.ofNat 32 w) (BitVec.ofNat 32 reg) (BitVec.ofNat 32 rm) = xeoU w reg rm := by
  have key : ∀ w, w < 2 → ∀ reg, reg < 16 → ∀ rm, rm < 16 →
      xeoUe (BitVec.ofNat 32 w) (BitVec.ofNat 32 reg) (BitVec.ofNat 32 rm) = xeoU w reg rm := by decide
  exact key w hw reg hreg rm hrm

theorem xeo_U0 (w reg rm : Nat) (hw : w < 2) (hreg : reg < 16) (hrm : rm < 16) :
    (xeoU w reg rm == 0) = decide (SafeJIT.X86.Jit.rexOf w reg rm = 0x40) := by
  have key : ∀ w, w < 2 → ∀ reg, reg < 16 → ∀ rm, rm < 16 →
      (xeoU w reg rm == 0) = decide (SafeJIT.X86.Jit.rexOf w reg rm = 0x40) := by decide
  exact key w hw reg hreg rm hrm

theorem xeo_U8 (w reg rm : Nat) (hw : w < 2) (hreg : reg < 16) (hrm : rm < 16) :
    (xeoU w reg rm ||| 0x40#32).setWidth 8 = BitVec.ofNat 8 (SafeJIT.X86.Jit.rexOf w reg rm) := by
  have key : ∀ w, w < 2 → ∀ reg, reg < 16 → ∀ rm, rm < 16 →
      (xeoU w reg rm ||| 0x40#32).setWidth 8 = BitVec.ofNat 8 (SafeJIT.X86.Jit.rexOf w reg rm) := by decide
  exact key w hw reg hreg rm hrm

set_option maxHeartbeats 8000000 in
/-- The REX byte (`0x40c4c8`). -/
theorem xeo12_pX {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {w opc reg rm : Nat} {disp : Int} {mem : Bool} {a8 a12 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c4c8#64) (h4 : (f .GPR)[4]! = s)
    (hw2 : gpr32 f 2 = xeoU w reg rm) (hw : w < 2)
    (hj : Gr[3]! = j) (hr : xpK Gr f)
    (h5 : Gr[5]!.setWidth 32 = BitVec.ofNat 32 reg) (hreg : reg < 16)
    (h13 : Gr[13]!.setWidth 32 = BitVec.ofNat 32 rm) (hrm : rm < 16)
    (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp) (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31)
    (h14 : Gr[14]!.setWidth 8 = if mem then 1#8 else 0#8)
    (h15 : Gr[15]!.setWidth 32 = BitVec.ofNat 32 opc) (hopc : opc < 65536)
    (hl : bs.length + 9 < 2 ^ 29) :
    ⊢ codeAt 0x40c320#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗ xjBuf j bs -∗
      xeoK2 E Φ os s j (bs ++ BitVec.ofNat 8 (SafeJIT.X86.Jit.rexOf w reg rm) :: xeoPA opc reg rm mem disp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have hr' := hr
  unfold xpK at hr
  simp only [gpr32] at hw2
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW H8 H12 HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (simp (disch := decide) only [vector_set!_getElem!_ne, h3])
  all_goals try pside
  xeo_norm
  xstep Hc with Hpb (v := b)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
  all_goals try mside
  xeo_norm
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hlen := ptsN_of_bytes $$ Hlen
  iapply xeo12_sX (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) (u2 := xeoU w reg rm) hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]) hj
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, hw2])
    (fun i hi => by
      rw [← hr i hi]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
    (by omega) hle (by omega) $$ Hc HR HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc
  iintro %f2 %a8' %a12' %⟨hc2, hr2, h42, hk2⟩ Hs HW H8 H12 HB
  iapply xeo12_pA (E := E) (Φ := Φ) (os := os) (pm := pm) (disp := disp) (mem := mem) hc2 (Or.inr hr2) h42
    hj hk2 h5 hreg h13 hrm h12 hd1 hd2 h14 h15 hopc (by simp; omega) $$ Hc HR HΦ Hs HW H8 H12 HB
  rw [xeo_U8 w reg rm hw hreg hrm, List.append_assoc, List.singleton_append]
  iexact K

/-- The REX, opcode and r/m bytes. -/
def xeoPX (w opc reg rm : Nat) (mem : Bool) (disp : Int) : List Byte :=
  (if SafeJIT.X86.Jit.rexOf w reg rm ≠ 0x40 then [BitVec.ofNat 8 (SafeJIT.X86.Jit.rexOf w reg rm)] else []) ++
    xeoPA opc reg rm mem disp

set_option maxHeartbeats 8000000 in
/-- The REX test (`0x40c34c`). -/
theorem xeo12_pRex {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {w opc reg rm : Nat} {disp : Int} {mem : Bool} {a8 a12 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c34c#64) (h4 : (f .GPR)[4]! = s)
    (hw2 : gpr32 f 2 = BitVec.ofNat 32 w) (hw : w < 2)
    (hj : Gr[3]! = j) (hr : xpK Gr f)
    (h5 : Gr[5]!.setWidth 32 = BitVec.ofNat 32 reg) (hreg : reg < 16)
    (h13 : Gr[13]!.setWidth 32 = BitVec.ofNat 32 rm) (hrm : rm < 16)
    (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp) (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31)
    (h14 : Gr[14]!.setWidth 8 = if mem then 1#8 else 0#8)
    (h15 : Gr[15]!.setWidth 32 = BitVec.ofNat 32 opc) (hopc : opc < 65536)
    (hl : bs.length + 9 < 2 ^ 29) :
    ⊢ codeAt 0x40c320#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗ xjBuf j bs -∗
      xeoK2 E Φ os s j (bs ++ xeoPX w opc reg rm mem disp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 reg := by simp only [gpr32]; rw [hr 5 (by decide)]; exact h5
  have hx13 : gpr32 f 13 = BitVec.ofNat 32 rm := by simp only [gpr32]; rw [hr 13 (by decide)]; exact h13
  simp only [gpr32] at hw2 hx5 hx13
  iintro #Hc #HR #HΦ Hs HW H8 H12 HB K
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  simp only [gpr32] at hzf
  simp (disch := decide) only [*, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hzf
  change f .ZF = BitVec.ofBool (xeoUe (BitVec.ofNat 32 w) (BitVec.ofNat 32 reg) (BitVec.ofNat 32 rm) == 0) at hzf
  rw [xeo_U w reg rm hw hreg hrm, xeo_U0 w reg rm hw hreg hrm] at hzf
  xstep Hc
  have hu : gpr32 f 2 = xeoU w reg rm := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [show ∀ x : BitVec 32, (x.setWidth 64).setWidth 32 = x from fun x => by bv_decide]
    exact xeo_U w reg rm hw hreg hrm
  have hk : xpK Gr f := fun i hi => by
    rw [← hr i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;> simp only [*]
  have h4' : (f .GPR)[4]! = s := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne] <;> simp only [*]
  by_cases hx : SafeJIT.X86.Jit.rexOf w reg rm = 0x40
  · rw [show xeoPX w opc reg rm mem disp = xeoPA opc reg rm mem disp by simp [xeoPX, hx]]
    replace hrip : f .RIP = 0x40c369#64 := by rw [hrip]; simp [hx]
    iapply xeo12_pA (E := E) (Φ := Φ) (os := os) (pm := pm) (disp := disp) (mem := mem) hcfg (Or.inl hrip)
      h4' hj hk h5 hreg h13 hrm h12 hd1 hd2 h14 h15 hopc
      (by omega) $$ Hc HR HΦ Hs HW H8 H12 HB K
  · rw [show xeoPX w opc reg rm mem disp =
      BitVec.ofNat 8 (SafeJIT.X86.Jit.rexOf w reg rm) :: xeoPA opc reg rm mem disp by simp [xeoPX, hx]]
    replace hrip : f .RIP = 0x40c4c8#64 := by rw [hrip]; simp [hx]
    iapply xeo12_pX (E := E) (Φ := Φ) (os := os) (pm := pm) (disp := disp) (mem := mem) hcfg hrip
      h4' hu hw
      hj hk h5 hreg h13 hrm h12 hd1 hd2 h14 h15 hopc
      hl $$ Hc HR HΦ Hs HW H8 H12 HB K

end SafeJIT.X86.Sep
