import SafeJITX86.Jit.EmitOsL

/-! `emit` (`0x40bdc0`): the SIB and displacement bytes of a memory operand. -/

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

theorem xeo_beq (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
  · rintro rfl; simp

theorem xeo_ofInt8 (x : BitVec 64) (d : Int) (h : x.setWidth 32 = BitVec.ofInt 32 d) :
    x.setWidth 8 = BitVec.ofInt 8 d := by
  have : x.setWidth 8 = (x.setWidth 32).setWidth 8 := by bv_decide
  rw [this, h]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega

/-- The disp32 bytes of mode `md`. -/
def xeoPR2 (md : Nat) (disp : Int) : List Byte :=
  if md = 2 then SafeJIT.X86.Jit.le32 (BitVec.ofInt 32 disp) else []

/-- The displacement bytes of mode `md`. -/
def xeoPR (md : Nat) (disp : Int) : List Byte :=
  (if md = 1 then [BitVec.ofInt 8 disp] else []) ++ xeoPR2 md disp

set_option maxHeartbeats 8000000 in
/-- The disp8 byte (`0x40bf38`). -/
theorem xeo12_pD8 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {disp : Int}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf38#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      xeoK E Φ os s j (bs ++ [BitVec.ofInt 8 disp]) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have hr' := hr
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  unfold xeoK
  iintro #Hc #HR #HΦ Hs HW HB K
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
  iapply xeo12_sD8 (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]) hj
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (fun i hi => by
      rw [← hr i hi]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
    (by omega) hle (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  iintro %f2 %⟨hc2, hr2, h42, _⟩ Hs HW HB
  iapply K $$ %f2 %⟨hc2, Or.inr (Or.inl hr2), h42⟩ Hs HW
  rw [← xeo_ofInt8 _ _ h12]
  iexact HB

set_option maxHeartbeats 8000000 in
/-- The disp32 test `0x40be88`: `cmp r14d, 2; je 0x40c0c0`. -/
theorem xeo12_pR2 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {disp : Int} {md : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40be88#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp)
    (h14 : Gr[14]!.setWidth 32 = BitVec.ofNat 32 md) (hmd : md ≤ 2) (hl : bs.length + 4 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      xeoK E Φ os s j (bs ++ xeoPR2 md disp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hx : gpr32 f 14 = BitVec.ofNat 32 md := by simp only [gpr32]; rw [hr 14 (by decide)]; exact h14
  iintro #Hc #HR #HΦ Hs HW HB K
  xstep Hc
  rw [hx] at hzf
  xstep Hc
  rw [xeo_beq _ _ (by omega) (by omega)] at hrip
  by_cases hm : md = 2
  · subst hm
    replace hrip : f .RIP = 0x40c0c0#64 := by rw [hrip]; decide
    rw [show xeoPR2 2 disp = SafeJIT.X86.Jit.le32 (BitVec.ofInt 32 disp) by simp [xeoPR2]]
    iapply xeo12_pD32 (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip (by rw [hgpr]; exact h4) hj
      (fun i hi => by rw [hgpr]; exact hr i hi) h12 hl $$ Hc HR HΦ Hs HW HB K
  · replace hrip : f .RIP = 0x40be92#64 := by rw [hrip]; simp [hm]
    rw [show xeoPR2 md disp = [] by simp [xeoPR2, hm], List.append_nil]
    unfold xeoK
    iapply K $$ %f %⟨hcfg, Or.inl hrip, by rw [hgpr]; exact h4⟩ Hs HW HB

set_option maxHeartbeats 8000000 in
/-- The disp8 test `0x40be7e`: `cmp r14d, 1; je 0x40bf38`. -/
theorem xeo12_pR {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {disp : Int} {md : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40be7e#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp)
    (h14 : Gr[14]!.setWidth 32 = BitVec.ofNat 32 md) (hmd : md ≤ 2) (hl : bs.length + 4 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      xeoK E Φ os s j (bs ++ xeoPR md disp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hx : gpr32 f 14 = BitVec.ofNat 32 md := by simp only [gpr32]; rw [hr 14 (by decide)]; exact h14
  iintro #Hc #HR #HΦ Hs HW HB K
  xstep Hc
  rw [hx] at hzf
  xstep Hc
  rw [xeo_beq _ _ (by omega) (by omega)] at hrip
  by_cases hm : md = 1
  · subst hm
    replace hrip : f .RIP = 0x40bf38#64 := by rw [hrip]; decide
    rw [show xeoPR 1 disp = [BitVec.ofInt 8 disp] by simp [xeoPR, xeoPR2]]
    iapply xeo12_pD8 (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip (by rw [hgpr]; exact h4) hj
      (fun i hi => by rw [hgpr]; exact hr i hi) h12 (by omega) $$ Hc HR HΦ Hs HW HB K
  · replace hrip : f .RIP = 0x40be88#64 := by rw [hrip]; simp [hm]
    rw [show xeoPR md disp = xeoPR2 md disp by simp [xeoPR, hm]]
    iapply xeo12_pR2 (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip (by rw [hgpr]; exact h4) hj
      (fun i hi => by rw [hgpr]; exact hr i hi) h12 h14 hmd hl $$ Hc HR HΦ Hs HW HB K

set_option maxHeartbeats 8000000 in
/-- The SIB byte (`0x40bf13`). -/
theorem xeo12_pSIB {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {disp : Int} {md : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bf13#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp)
    (h14 : Gr[14]!.setWidth 32 = BitVec.ofNat 32 md) (hmd : md ≤ 2) (hl : bs.length + 5 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      xeoK E Φ os s j (bs ++ ((0x24#8 : BitVec 8) :: xeoPR md disp)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have hr' := hr
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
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
  iapply xeo12_sS (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]) hj
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (fun i hi => by
      rw [← hr i hi]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne])
    (by omega) hle (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HW HB
  clear hgpr hrip hcfg
  have hx : gpr32 f2 14 = BitVec.ofNat 32 md := by simp only [gpr32]; rw [hk2 14 (by decide)]; exact h14
  rename Regs => f
  xstep Hc
  rw [hx] at hzf
  xstep Hc
  rw [xeo_beq _ _ (by omega) (by omega)] at hrip
  rw [show bs ++ ((0x24#8 : BitVec 8) :: xeoPR md disp) = (bs ++ [0x24#8]) ++ xeoPR md disp by simp]
  by_cases hm : md = 1
  · subst hm
    replace hrip : f .RIP = 0x40bf38#64 := by rw [hrip]; decide
    rw [show xeoPR 1 disp = [BitVec.ofInt 8 disp] by simp [xeoPR, xeoPR2]]
    iapply xeo12_pD8 (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip (by rw [hgpr]; exact h42) hj
      (fun i hi => by rw [hgpr]; exact hk2 i hi) h12 (by simp; omega) $$ Hc HR HΦ Hs HW HB K
  · replace hrip : f .RIP = 0x40be88#64 := by rw [hrip]; simp [hm]
    rw [show xeoPR md disp = xeoPR2 md disp by simp [xeoPR, hm]]
    iapply xeo12_pR2 (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip (by rw [hgpr]; exact h42) hj
      (fun i hi => by rw [hgpr]; exact hk2 i hi) h12 h14 hmd (by simp; omega) $$ Hc HR HΦ Hs HW HB K

/-- The SIB and displacement bytes of a memory operand with `rm % 8 = r8`. -/
def xeoPRm (r8 md : Nat) (disp : Int) : List Byte :=
  (if r8 = 4 then [(0x24#8 : BitVec 8)] else []) ++ xeoPR md disp

set_option maxHeartbeats 8000000 in
/-- The SIB test (`0x40be74` / `0x40bf09`): `cmp r13d, 4`. -/
theorem xeo12_pRm {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {disp : Int} {md r8 : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40be74#64 ∨ f .RIP = 0x40bf09#64) (h4 : (f .GPR)[4]! = s)
    (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp)
    (h13 : Gr[13]!.setWidth 32 = BitVec.ofNat 32 r8) (hr8 : r8 < 8)
    (h14 : Gr[14]!.setWidth 32 = BitVec.ofNat 32 md) (hmd : md ≤ 2) (hl : bs.length + 5 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      xeoK E Φ os s j (bs ++ xeoPRm r8 md disp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hx : gpr32 f 13 = BitVec.ofNat 32 r8 := by simp only [gpr32]; rw [hr 13 (by decide)]; exact h13
  iintro #Hc #HR #HΦ Hs HW HB K
  rcases hrip with hrip | hrip
  all_goals
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    rw [xeo_beq _ _ (by omega) (by omega)] at hrip
    by_cases hm : r8 = 4
    · subst hm
      replace hrip : f .RIP = 0x40bf13#64 := by rw [hrip]; decide
      rw [show xeoPRm 4 md disp = (0x24#8 : BitVec 8) :: xeoPR md disp by simp [xeoPRm]]
      iapply xeo12_pSIB (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip
        (by rw [hgpr]; exact h4) hj (fun i hi => by rw [hgpr]; exact hr i hi) h12 h14 hmd hl
        $$ Hc HR HΦ Hs HW HB K
    · replace hrip : f .RIP = 0x40be7e#64 := by rw [hrip]; simp [hm]
      rw [show xeoPRm r8 md disp = xeoPR md disp by simp [xeoPRm, hm]]
      iapply xeo12_pR (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip
        (by rw [hgpr]; exact h4) hj (fun i hi => by rw [hgpr]; exact hr i hi) h12 h14 hmd (by omega)
        $$ Hc HR HΦ Hs HW HB K

end SafeJIT.X86.Sep
