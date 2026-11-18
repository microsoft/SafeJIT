/-
`emit` (`0x4088c0`): the `cmp len, cap` of the `put8` sites that spill registers.
-/
import SafeJITX86.Jit.EmitOsGx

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

set_option maxHeartbeats 8000000 in
theorem xeo12_cP {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j b : Addr} {cap : Nat}
    {bs : List Byte} {a8 a12 : BitVec 32} {u2 : BitVec 32} {u10 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408afb#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[1]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b) (hq2 : gpr32 f 2 = u2) (hq10 : gpr32 f 10 = u10)
    (hr : xpK Gr f) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x4088c0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      xeoJ E Φ os Gr s 0x408b04#64 1 [(2, u2), (10, u10)] j bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  simp only [gpr32] at hq2 hq10
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc K
  rw [ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap)]
  have hx2 : gpr32 f 1 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hG, h2]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [h3])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hk2 : (f .GPR)[1]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h2]
  have hk7 : (f .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have hw2 : (f .GPR)[2]!.setWidth 32 = u2 := by
    first | (simp only [hgpr, hq2]; done) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hq2])
  have hw10 : (f .GPR)[10]!.setWidth 32 = u10 := by
    first | (simp only [hgpr, hq10]; done) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hq10])
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp (disch := decide) only [vector_set!_getElem!_ne]) <;> exact hr _ (by decide))
  clear hgpr
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 1 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    by_cases hz : bs.length = 0
    · rw [if_pos (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xeo12_gP (E := E) (Φ := Φ) (os := os) (Gr := Gr) (j := j) (b := b) (nc := 4096) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk7])
        (by first | (simp only [gpr32, hgpr, hw2]; done) | (simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw2]; done) | (simp only [gpr32] at hw2 ⊢; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw2]))
        (by first | (simp only [gpr32, hgpr, hw10]; done) | (simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw10]; done) | (simp only [gpr32] at hw10 ⊢; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw10]))
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc K
    · rw [if_neg (by
        have : BitVec.ofNat 32 bs.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 bs.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)] at hrip
      have hx2 : gpr32 f 1 = BitVec.ofNat 32 bs.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 1 = BitVec.ofNat 32 (2 * bs.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      iapply xeo12_gP (E := E) (Φ := Φ) (os := os) (Gr := Gr) (j := j) (b := b) (nc := (2 * bs.length)) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; simp; omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            exact cs_sext_ofNat (by omega))
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk7])
        (by first | (simp only [gpr32, hgpr, hw2]; done) | (simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw2]; done) | (simp only [gpr32] at hw2 ⊢; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw2]))
        (by first | (simp only [gpr32, hgpr, hw10]; done) | (simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw10]; done) | (simp only [gpr32] at hw10 ⊢; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw10]))
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc K
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    have hp : xeoJP Gr s 0x408b04#64 1 [(2, u2), (10, u10)] bs.length b cap f := by
      refine ⟨⟨hcfg, hrip, hk4, hkr⟩, hk7, hk2, by omega, by omega, ?_⟩
      intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hq
      rcases hq with rfl | rfl <;> (simp only [gpr32]; assumption)
    unfold xeoJ
    iapply K $$ %f %b %cap %_ %_ %hp Hs HW H8 H12 Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
theorem xeo12_cX {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j b : Addr} {cap : Nat}
    {bs : List Byte} {a8 a12 : BitVec 32} {u2 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408a70#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[1]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b) (hq2 : gpr32 f 2 = u2)
    (hr : xpK Gr f) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x4088c0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      xeoJ E Φ os Gr s 0x408a79#64 1 [(2, u2)] j bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  simp only [gpr32] at hq2
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc K
  rw [ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap)]
  have hx2 : gpr32 f 1 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hG, h2]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [h3])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hk2 : (f .GPR)[1]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h2]
  have hk7 : (f .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have hw2 : (f .GPR)[2]!.setWidth 32 = u2 := by
    first | (simp only [hgpr, hq2]; done) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hq2])
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp (disch := decide) only [vector_set!_getElem!_ne]) <;> exact hr _ (by decide))
  clear hgpr
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 1 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    by_cases hz : bs.length = 0
    · rw [if_pos (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xeo12_gX (E := E) (Φ := Φ) (os := os) (Gr := Gr) (j := j) (b := b) (nc := 4096) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk7])
        (by first | (simp only [gpr32, hgpr, hw2]; done) | (simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw2]; done) | (simp only [gpr32] at hw2 ⊢; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw2]))
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc K
    · rw [if_neg (by
        have : BitVec.ofNat 32 bs.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 bs.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)] at hrip
      have hx2 : gpr32 f 1 = BitVec.ofNat 32 bs.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 1 = BitVec.ofNat 32 (2 * bs.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      iapply xeo12_gX (E := E) (Φ := Φ) (os := os) (Gr := Gr) (j := j) (b := b) (nc := (2 * bs.length)) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; simp; omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            exact cs_sext_ofNat (by omega))
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk7])
        (by first | (simp only [gpr32, hgpr, hw2]; done) | (simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw2]; done) | (simp only [gpr32] at hw2 ⊢; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw2]))
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc K
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    have hp : xeoJP Gr s 0x408a79#64 1 [(2, u2)] bs.length b cap f := by
      refine ⟨⟨hcfg, hrip, hk4, hkr⟩, hk7, hk2, by omega, by omega, ?_⟩
      intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hq
      rcases hq with rfl <;> (simp only [gpr32]; assumption)
    unfold xeoJ
    iapply K $$ %f %b %cap %_ %_ %hp Hs HW H8 H12 Hpb Hlen Hcap Bc

set_option maxHeartbeats 8000000 in
theorem xeo12_cH {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j b : Addr} {cap : Nat}
    {bs : List Byte} {a8 a12 : BitVec 32} {u1 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x408aa2#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (h2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length) (h7 : (f .GPR)[7]! = b) (hq1 : gpr32 f 1 = u1)
    (hr : xpK Gr f) (hc1 : cap ≤ max 4096 (2 * bs.length)) (hle : bs.length ≤ cap)
    (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x4088c0#64 xeo12Code -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗
      ptsN (s + 8#64) (.own 1) rwPerm 4 a8 -∗ ptsN (s + 12#64) (.own 1) rwPerm 4 a12 -∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      xeoJ E Φ os Gr s 0x408aab#64 2 [(1, u1)] j bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  simp only [gpr32] at hq1
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc K
  rw [ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap)]
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hG, h2]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [h3])
  all_goals try pside
  rw [hx2] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h2]
  have hk7 : (f .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have hw1 : (f .GPR)[1]!.setWidth 32 = u1 := by
    first | (simp only [hgpr, hq1]; done) | (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hq1])
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp (disch := decide) only [vector_set!_getElem!_ne]) <;> exact hr _ (by decide))
  clear hgpr
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    by_cases hz : bs.length = 0
    · rw [if_pos (by rw [hz]; decide)] at hrip
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xeo12_gH (E := E) (Φ := Φ) (os := os) (Gr := Gr) (j := j) (b := b) (nc := 4096) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk7])
        (by first | (simp only [gpr32, hgpr, hw1]; done) | (simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw1]; done) | (simp only [gpr32] at hw1 ⊢; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw1]))
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc K
    · rw [if_neg (by
        have : BitVec.ofNat 32 bs.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 bs.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * bs.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      iapply xeo12_gH (E := E) (Φ := Φ) (os := os) (Gr := Gr) (j := j) (b := b) (nc := (2 * bs.length)) (code := bs) hcfg hrip
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            apply BitVec.eq_of_toNat_eq; simp; omega)
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
            exact cs_sext_ofNat (by omega))
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk7])
        (by first | (simp only [gpr32, hgpr, hw1]; done) | (simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw1]; done) | (simp only [gpr32] at hw1 ⊢; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hw1]))
        (fun i hi => by
          rw [hgpr]
          simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
        (by omega) (by omega) (by omega) $$ Hc HR HΦ Hs HW H8 H12 Hpb Hlen Hcap Bc K
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    have hp : xeoJP Gr s 0x408aab#64 2 [(1, u1)] bs.length b cap f := by
      refine ⟨⟨hcfg, hrip, hk4, hkr⟩, hk7, hk2, by omega, by omega, ?_⟩
      intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hq
      rcases hq with rfl <;> (simp only [gpr32]; assumption)
    unfold xeoJ
    iapply K $$ %f %b %cap %_ %_ %hp Hs HW H8 H12 Hpb Hlen Hcap Bc

end SafeJIT.X86.Sep
