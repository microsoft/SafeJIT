import SafeJITX86.Jit.EmitOsP1

/-! `emit` (`0x40bdc0`): the ModRM byte. -/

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

set_option hygiene false in
/-- `xeo_norm`, also unfolding `gprAt`. -/
macro "xeo_norm2" : tactic => `(tactic| (try simp only [gpr32, gprAt] at hgpr; try simp (disch := decide) only [*, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hgpr))

theorem xeo_ofNat_or (a b : Nat) (ha : a < 256) (hb : b < 256) :
    BitVec.ofNat 8 (a ||| b) = BitVec.ofNat 8 a ||| BitVec.ofNat 8 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow (n := 8) (by omega) (by omega))]

theorem xeo_cf (g : BitVec 64) (disp : Int) (h : g.setWidth 32 = BitVec.ofInt 32 disp)
    (h1 : -2 ^ 31 ≤ disp) (h2 : disp < 2 ^ 31) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (g + 128#64)))).usubOverflow 256#32 =
      decide (-128 ≤ disp ∧ disp < 128) := by
  have : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (g + 128#64))) =
      g.setWidth 32 + 128#32 := by bv_decide
  rw [this, h]
  simp only [BitVec.usubOverflow, BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem xeo_or8 (a x : BitVec 64) :
    (a &&& ~~~255#64 ||| BitVec.setWidth 64 (BitVec.setWidth 8 x ||| 192#8)).setWidth 8 =
      x.setWidth 8 ||| 192#8 := by bv_decide

set_option maxHeartbeats 8000000 in
/-- The register ModRM byte (`0x40c018`): `or bpl, 0xc0`. -/
theorem xeo12_pM0 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {x5 : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c018#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h5 : Gr[5]!.setWidth 8 = BitVec.ofNat 8 x5) (hx5 : x5 < 64)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      xeoK E Φ os s j (bs ++ [BitVec.ofNat 8 (0xc0 ||| x5)]) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have h5' : (f .GPR)[5]! = Gr[5]! := hr 5 (by decide)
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
  xstep Hc
  have hy : (f .GPR)[5]!.setWidth 8 = BitVec.ofNat 8 (0xc0 ||| x5) := by
    rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), h5', xeo_or8, h5]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (Nat.or_lt_two_pow (by omega) (by omega)), Nat.or_comm]
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hlen := ptsN_of_bytes $$ Hlen
  iapply xeo12_sM0 (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr.set! 5 (f .GPR)[5]!) hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, hj])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (fun i hi => by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact hr _ (by decide))
    (by omega) hle (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  iintro %f2 %⟨hc2, hr2, h42, _⟩ Hs HW HB
  iapply K $$ %f2 %⟨hc2, Or.inr (Or.inr hr2), h42⟩ Hs HW
  rw [vector_set!_getElem!_self _ _ _ (by decide), hy]
  iexact HB

set_option maxHeartbeats 8000000 in
theorem xeo12_pM1b {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {x5 r8 : Nat} {disp : Int}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40be4a#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h5 : Gr[5]!.setWidth 8 = BitVec.ofNat 8 x5) (hx5 : x5 < 64)
    (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp) (hd : disp = 0) (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31)
    (h13 : Gr[13]!.setWidth 32 = BitVec.ofNat 32 r8) (hr8 : r8 < 8)
    (hl : bs.length + 6 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      xeoK E Φ os s j (bs ++ BitVec.ofNat 8 (SafeJIT.X86.Jit.modOf r8 disp <<< 6 ||| x5) ::
        xeoPRm r8 (SafeJIT.X86.Jit.modOf r8 disp) disp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have hr' := hr
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc
  have hx : gpr32 f 13 = BitVec.ofNat 32 r8 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hr 13 (by decide)]; exact h13
  xstep Hc
  rw [hx] at hzf
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
  all_goals try pside
  xeo_norm2
  xstep Hc with Hpb (v := b)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
  all_goals try mside
  xeo_norm2
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  obtain ⟨md, hmd, hmd2, h14', hy⟩ : ∃ md, SafeJIT.X86.Jit.modOf r8 disp = md ∧ md ≤ 2 ∧
      (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 md ∧
      (f .GPR)[5]!.setWidth 8 = BitVec.ofNat 8 (md <<< 6 ||| x5) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [xeo_beq _ _ (by omega) (by omega)]
    by_cases hm : r8 = 5
    · refine ⟨1, by simp [SafeJIT.X86.Jit.modOf, SafeJIT.X86.Jit.RBP, hm, hd], by omega, by simp [hm], ?_⟩
      rw [xeo_ofNat_or _ _ (by omega) (by omega), ← h5]
      simp only [hm, _root_.decide_true]
      generalize Gr[5]! = g
      bv_decide
    · refine ⟨0, by simp [SafeJIT.X86.Jit.modOf, SafeJIT.X86.Jit.RBP, hm, hd, Nat.mod_eq_of_lt hr8], by omega, by simp [hm], ?_⟩
      rw [xeo_ofNat_or _ _ (by omega) (by omega), ← h5]
      simp only [hm, _root_.decide_false]
      generalize Gr[5]! = g
      bv_decide
  rw [hmd]
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hlen := ptsN_of_bytes $$ Hlen
  iapply xeo12_sM1b (E := E) (Φ := Φ) (os := os) (pm := pm)
    (Gr := (Gr.set! 14 (f .GPR)[14]!).set! 5 (f .GPR)[5]!) hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, hj])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (fun i hi => by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact hr _ (by decide))
    (by omega) hle (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HW HB
  iapply xeo12_pRm (E := E) (Φ := Φ) (os := os) (pm := pm) (disp := disp) hc2 hr2 h42
    (by simp (disch := decide) only [vector_set!_getElem!_ne, hj]) hk2
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h12])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h13]) hr8
    (by simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h14']) hmd2
    (by simp; omega) $$ Hc HR HΦ Hs HW HB
  rw [vector_set!_getElem!_self _ _ _ (by decide), hy, List.append_assoc, List.singleton_append]
  iexact K

set_option maxHeartbeats 8000000 in
theorem xeo12_pM1a {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {x5 r8 : Nat} {disp : Int}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bea8#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h5 : Gr[5]!.setWidth 8 = BitVec.ofNat 8 x5) (hx5 : x5 < 64)
    (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp) (hd : disp ≠ 0) (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31)
    (h13 : Gr[13]!.setWidth 32 = BitVec.ofNat 32 r8) (hr8 : r8 < 8)
    (hl : bs.length + 6 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      xeoK E Φ os s j (bs ++ BitVec.ofNat 8 (SafeJIT.X86.Jit.modOf r8 disp <<< 6 ||| x5) ::
        xeoPRm r8 (SafeJIT.X86.Jit.modOf r8 disp) disp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have hr' := hr
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc
  xeo_norm2
  xstep Hc with Hpb (v := b)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
  all_goals try mside
  xeo_norm2
  xstep Hc
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  xstep Hc
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3])
  all_goals try pside
  xeo_norm2
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  xstep Hc
  xeo_norm2
  obtain ⟨md, hmd, hmd2, h14', hy⟩ : ∃ md, SafeJIT.X86.Jit.modOf r8 disp = md ∧ md ≤ 2 ∧
      (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 md ∧
      (f .GPR)[5]!.setWidth 8 = BitVec.ofNat 8 (md <<< 6 ||| x5) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [xeo_cf _ _ h12 hd1 hd2]
    by_cases hm : -128 ≤ disp ∧ disp < 128
    · refine ⟨1, by simp [SafeJIT.X86.Jit.modOf, hm, hd], by omega, ?_, ?_⟩
      · simp only [hm, and_self, _root_.decide_true]
        generalize Gr[14]! = g
        bv_decide
      rw [xeo_ofNat_or _ _ (by omega) (by omega), ← h5]
      simp only [hm, and_self, _root_.decide_true]
      generalize Gr[5]! = g; generalize G0[0]! = c
      bv_decide
    · refine ⟨2, by simp [SafeJIT.X86.Jit.modOf, hm, hd], by omega, ?_, ?_⟩
      · simp only [hm, _root_.decide_false]
        generalize Gr[14]! = g
        bv_decide
      rw [xeo_ofNat_or _ _ (by omega) (by omega), ← h5]
      simp only [hm, _root_.decide_false]
      generalize Gr[5]! = g; generalize G0[0]! = c
      bv_decide
  rw [hmd]
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hlen := ptsN_of_bytes $$ Hlen
  iapply xeo12_sM1a (E := E) (Φ := Φ) (os := os) (pm := pm)
    (Gr := (Gr.set! 14 (f .GPR)[14]!).set! 5 (f .GPR)[5]!) hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, hj])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact cs_sext_ofNat (by omega))
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (fun i hi => by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;>
        exact hr _ (by decide))
    (by omega) hle (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HW HB
  iapply xeo12_pRm (E := E) (Φ := Φ) (os := os) (pm := pm) (disp := disp) hc2 hr2 h42
    (by simp (disch := decide) only [vector_set!_getElem!_ne, hj]) hk2
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h12])
    (by simp (disch := decide) only [vector_set!_getElem!_ne, h13]) hr8
    (by simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h14']) hmd2
    (by simp; omega) $$ Hc HR HΦ Hs HW HB
  rw [vector_set!_getElem!_self _ _ _ (by decide), hy, List.append_assoc, List.singleton_append]
  iexact K

/-- The ModRM, SIB and displacement bytes (`x5 = (reg % 8) <<< 3 ||| rm % 8`, `r8 = rm % 8`). -/
def xeoPM (mem : Bool) (x5 r8 : Nat) (disp : Int) : List Byte :=
  if !mem then [BitVec.ofNat 8 (0xc0 ||| x5)] else
    BitVec.ofNat 8 (SafeJIT.X86.Jit.modOf r8 disp <<< 6 ||| x5) ::
      xeoPRm r8 (SafeJIT.X86.Jit.modOf r8 disp) disp

set_option maxHeartbeats 8000000 in
/-- The r/m operand (`0x40be3c`): `test r14b, r14b; je 0x40c018; test r12d, r12d; jne 0x40bea8`. -/
theorem xeo12_pMem {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    {x5 r8 : Nat} {disp : Int} {mem : Bool}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40be3c#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xpK Gr f) (h5 : Gr[5]!.setWidth 8 = BitVec.ofNat 8 x5) (hx5 : x5 < 64)
    (h12 : Gr[12]!.setWidth 32 = BitVec.ofInt 32 disp) (hd1 : -2 ^ 31 ≤ disp) (hd2 : disp < 2 ^ 31)
    (h13 : Gr[13]!.setWidth 32 = BitVec.ofNat 32 r8) (hr8 : r8 < 8)
    (h14 : Gr[14]!.setWidth 8 = if mem then 1#8 else 0#8)
    (hl : bs.length + 6 < 2 ^ 29) :
    ⊢ codeAt 0x40bdc0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      xeoK E Φ os s j (bs ++ xeoPM mem x5 r8 disp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hx14 : (f .GPR)[14]!.setWidth 8 = if mem then 1#8 else 0#8 := by rw [hr 14 (by decide)]; exact h14
  iintro #Hc #HR #HΦ Hs HW HB K
  xstep Hc
  rw [hx14] at hzf
  xstep Hc
  cases mem
  · replace hrip : f .RIP = 0x40c018#64 := by rw [hrip]; decide
    iapply xeo12_pM0 (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip
      (by rw [hgpr]; exact h4) hj (fun i hi => by rw [hgpr]; exact hr i hi) h5 hx5 (by omega)
      $$ Hc HR HΦ Hs HW HB
    rw [show [BitVec.ofNat 8 (0xc0 ||| x5)] = xeoPM false x5 r8 disp from rfl]
    iexact K
  replace hrip : f .RIP = 0x40be45#64 := by rw [hrip]; decide
  have hx12 : gpr32 f 12 = BitVec.ofInt 32 disp := by
    simp only [gpr32]; rw [hgpr, hr 12 (by decide)]; exact h12
  xstep Hc
  rw [hx12] at hzf
  xstep Hc
  rw [show xeoPM true x5 r8 disp = BitVec.ofNat 8 (SafeJIT.X86.Jit.modOf r8 disp <<< 6 ||| x5) ::
      xeoPRm r8 (SafeJIT.X86.Jit.modOf r8 disp) disp from rfl]
  by_cases hd : disp = 0
  · subst hd
    replace hrip : f .RIP = 0x40be4a#64 := by rw [hrip]; decide
    iapply xeo12_pM1b (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip
      (by rw [hgpr]; exact h4) hj (fun i hi => by rw [hgpr]; exact hr i hi) h5 hx5 h12 rfl hd1 hd2 h13 hr8
      (by omega) $$ Hc HR HΦ Hs HW HB K
  · have hne : (BitVec.ofInt 32 disp == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; apply hd
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofInt] at this
      omega
    replace hrip : f .RIP = 0x40bea8#64 := by rw [hrip, hne]; decide
    iapply xeo12_pM1a (E := E) (Φ := Φ) (os := os) (pm := pm) (Gr := Gr) hcfg hrip
      (by rw [hgpr]; exact h4) hj (fun i hi => by rw [hgpr]; exact hr i hi) h5 hx5 h12 hd hd1 hd2 h13 hr8
      (by omega) $$ Hc HR HΦ Hs HW HB K

end SafeJIT.X86.Sep
