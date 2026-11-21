/-
`call_helper` (`0x40bf70`), continued: the size-dependent sites, the `disp32` loop and the
whole function (`call_helper_spec`).
-/
import SafeJITX86.Jit.XG.CallHelper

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

set_option maxHeartbeats 8000000 in
/-- The `0x95` (`ModRM` of `[r13 + disp32]`) site, ending at the loop entry `0x40bfe4`. -/
theorem xgch_sC {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bfc7#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xgpK Gr f) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bf70#64 xgchCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xchPost Gr s 0x40bfe4#64 f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ [0x95#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xgpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xgp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xgp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h3])
  all_goals try pside
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h3])
  all_goals try pside
  xstep Hc with Hpb (v := b)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h3])
  all_goals try mside
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 cap := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx2, hx0] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have hk7 : (f .GPR)[7]! = b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hk0 : (f .GPR)[0]! = BitVec.ofNat 64 cap := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  clear hgpr
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  ihave Hpb := ptsN_of_bytes $$ Hpb
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    xstep Hc
    xstep Hc
    xstep Hc
    obtain ⟨G1, hG1⟩ : ∃ G, f .GPR = G := ⟨_, rfl⟩
    iapply xgch_G (Gr := G1) (j := j) (b := b) (bs := bs) (y := 0x95#8) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4])
      (by rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkr 3 (by decide), hj])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk7])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk0])
      (fun i _ => by rw [hG1]) hl
      (by rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide)
      $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
    iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hs HW HB
    have h12 : gpr32 f' 12 = 2#32 := by
      simp only [gpr32]; rw [hk' 12 (by decide), ← hG1, hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide
    have e1 := hgpr
    clear hgpr
    xstep Hc
    rw [h12] at hzf
    xstep Hc
    first | rw [if_pos (by decide)] at hrip | rw [if_neg (by decide)] at hrip
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ Hs HW HB
    · rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact h4'
    · intro i hi h12 h13
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (try contradiction) <;>
        (try simp (disch := decide) only [vector_set!_getElem!_ne]) <;>
        (rw [hk' _ (by decide), ← hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
         exact hkr _ (by decide))
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    ihave K := (xgp_close_room (P := xgpPost Gr s (fun r => r = 0x40bfe4#64))
      (Ψ := fun f' => WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})
      (y := 0x95#8) (by omega) (by omega)) $$ Hs HW Hpb Hcap
      [K]
    · iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hs HW HB
      iapply K $$ %f' %⟨hcfg', hrip', h4', fun i hi _ _ => hk' i hi⟩ Hs HW HB
    iapply xgch_tC (Np := fun r => r = 0x40bfe4#64) (Gr := Gr) (s := s) (j := j) (b := b) (cap := cap) (code := bs)
      hcfg hrip hk4 hj hk7 hk2 hkr (by omega) rfl $$ Hc Hlen Bc K

set_option maxHeartbeats 8000000 in
/-- The `0x55` (`ModRM` of `[r13 + disp8]`) site, ending at the `disp8` site `0x40c086`. -/
theorem xgch_sD {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c020#64) (h4 : (f .GPR)[4]! = s) (hj : Gr[3]! = j)
    (hr : xgpK Gr f) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ codeAt 0x40bf70#64 xgchCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xchPost Gr s 0x40c086#64 f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ [0x55#8]) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xgpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xgp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xgp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length), ptsN_eq_bytes 4 (j + 20#64) (BitVec.ofNat 32 cap),
    ptsN_eq_bytes 8 (j + 8#64) b]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h3])
  all_goals try pside
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h3])
  all_goals try pside
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 bs.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 cap := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx2, hx0] at hzf
  xstep Hc
  have hk4 : (f .GPR)[4]! = s := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have hk3 : (f .GPR)[3]! = j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have hk0 : (f .GPR)[0]! = BitVec.ofNat 64 cap := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hkr : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
  clear hgpr
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : bs.length = cap
  · subst hc
    rw [if_neg (by simp)] at hrip
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    xstep Hc
    xstep Hc
    obtain ⟨G1, hG1⟩ : ∃ G, f .GPR = G := ⟨_, rfl⟩
    iapply xgch_G (Gr := G1) (j := j) (b := b) (bs := bs) (y := 0x55#8) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4])
      (by rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [hkr 3 (by decide), hj])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk0])
      (fun i _ => by rw [hG1]) hl
      (by rw [← hG1, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide)
      $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
    iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hs HW HB
    have h12 : gpr32 f' 12 = 1#32 := by
      simp only [gpr32]; rw [hk' 12 (by decide), ← hG1, hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide
    have e1 := hgpr
    clear hgpr
    xstep Hc
    rw [h12] at hzf
    xstep Hc
    rw [if_neg (by decide)] at hrip
    xstep Hc
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ Hs HW HB
    · rw [hgpr]; (try simp (disch := decide) only [vector_set!_getElem!_ne]); exact h4'
    · intro i hi h12 h13
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (try contradiction) <;>
        (try simp (disch := decide) only [vector_set!_getElem!_ne]) <;>
        (rw [hk' _ (by decide), ← hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
         exact hkr _ (by decide))
  · have hne2 : (BitVec.ofNat 32 bs.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_pos (by rw [hne2]; decide)] at hrip
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave K := (xgp_close_room (P := xgpPost Gr s (fun r => r = 0x40c086#64))
      (Ψ := fun f' => WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})
      (y := 0x55#8) (by omega) (by omega)) $$ Hs HW Hpb Hcap
      [K]
    · iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hs HW HB
      iapply K $$ %f' %⟨hcfg', hrip', h4', fun i hi _ _ => hk' i hi⟩ Hs HW HB
    iapply xgch_tD (Np := fun r => r = 0x40c086#64) (Gr := Gr) (s := s) (j := j) (b := b) (cap := cap) (code := bs)
      hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk4]) hj
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hk2])
      (fun i hi => by
        rw [hgpr]
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hkr _ (by decide))
      (by omega) rfl $$ Hc Hlen Bc K

end SafeJIT.X86.Sep
