/-
`call_helper` (`0x40bf70`), continued: the size-dependent sites, the `disp32` loop and the
whole function (`call_helper_spec`).
-/
import SafeJITX86.Jit.XG.CallHelper
import SafeJITX86.Jit.XG.Arr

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

/-- The `disp32` bytes `k, …, k + n - 1` of `8h`. -/
def xchD (h : Nat) : Nat → Nat → List Byte
  | _, 0 => []
  | k, n + 1 => xchY h k :: xchD h (k + 1) n

set_option maxHeartbeats 8000000 in
/-- The `disp32` loop (`0x40bfe7`–`0x40c013`), from iteration `k` with `n = 4 - k` iterations left. -/
theorem xgch_loop {pm : Perm} {s j : Addr} {h : Nat} (hh : h < 2 ^ 16) (n : Nat) :
    ∀ (k : Nat) (Gk : Vector (BitVec 64) 16) (f : Regs) (bs : List Byte), k + n = 4 → 0 < n →
    Cfg f → f .RIP = 0x40bfe7#64 → (f .GPR)[4]! = s → Gk[3]! = j →
    (∀ i ∈ calleeSaved, i ≠ 13 → (f .GPR)[i]! = Gk[i]!) → Gk[12]! = BitVec.ofNat 64 (8 * k) →
    Gk[5]! = BitVec.ofNat 64 (8 * h) → bs.length + n < 2 ^ 29 →
    ⊢ codeAt 0x40bf70#64 xgchCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜xchPost Gk s 0x40c015#64 f'⌝ -∗ slots (s - 152) 19 -∗ xjOs os -∗
        xjBuf j (bs ++ xchD h k n) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  induction n with
  | zero => intro _ _ _ _ _ h0; omega
  | succ n ih =>
  intro k Gk f bs hkn _ hcfg hrip h4 hj hr h12 h5 hl
  have hk : k < 4 := by omega
  rw [show xchD h k (n + 1) = [xchY h k] ++ xchD h (k + 1) n from rfl, ← List.append_assoc]
  iintro #Hc #HR #HΦ Hs HW HB K
  iapply xgch_sL (Gr := Gk.set! 13 (BitVec.ofNat 64 (8 * h / 2 ^ (8 * k)))) (h := h) (k := k) hcfg hrip h4
    (by simp (disch := decide) only [vector_set!_getElem!_ne]; exact hj)
    (fun i hi h13 => by rw [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h13)]; exact hr i hi h13)
    (by omega) hk hh (by simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12)
    (by simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5)
    (by simp (disch := decide) only [vector_set!_getElem!_self]) $$ Hc HR HΦ Hs HW HB
  iintro %f' %⟨hcfg', hrip', h4', hk'⟩ Hs HW HB
  have h12' : gpr32 f' 12 = BitVec.ofNat 32 (8 * k + 8) := by
    simp only [gpr32]; rw [hk' 12 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [h12'] at hzf
  xstep Hc
  rcases n with _ | n
  · obtain rfl : k = 3 := by omega
    rw [if_neg (by decide)] at hrip
    rw [show xchD h (3 + 1) 0 = [] from rfl, List.append_nil]
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_⟩ Hs HW HB
    · rw [hgpr]; exact h4'
    · intro i hi h12 h13
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (try contradiction) <;>
        (rw [hk' _ (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne])
  · rw [if_pos (by rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> decide)] at hrip
    iapply ih (k + 1) ((Gk.set! 13 (BitVec.ofNat 64 (8 * h / 2 ^ (8 * k)))).set! 12 (BitVec.ofNat 64 (8 * k + 8)))
      f (bs ++ [xchY h k]) (by omega) (by omega) hcfg hrip (by rw [hgpr]; exact h4')
      (by simp (disch := decide) only [vector_set!_getElem!_ne]; exact hj)
      (fun i hi _ => by rw [hgpr]; exact hk' i hi)
      (by simp (disch := decide) only [vector_set!_getElem!_self]; congr 1)
      (by simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) $$ Hc HR HΦ Hs HW HB
    iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs HW HB
    iapply K $$ %f2 %⟨hc2, hr2, h42, fun i hi a b => by
      rw [hk2 i hi a b, vector_set!_getElem!_ne _ _ _ _ (Ne.symm a), vector_set!_getElem!_ne _ _ _ _ (Ne.symm b)]⟩ Hs HW HB

set_option maxHeartbeats 8000000 in
/-- The two epilogues `add $8,rsp; pop rbx; pop rbp; pop r12; pop r13; ret`. -/
theorem xgch_end {Gr : Vector (BitVec 64) 16} {f : Regs} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c015#64 ∨ f .RIP = 0x40c0a1#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40bf70#64 xgchCode -∗
      bytesQ (sp - 32) (.own 1) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesQ (sp - 24) (.own 1) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesQ (sp - 16) (.own 1) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesQ (sp - 8) (.own 1) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 32) 1 -∗ slots (sp - 24) 1 -∗ slots (sp - 16) 1 -∗
        slots (sp - 8) 1 -∗ bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc S3 S2 S1 S0 Hra K
  rcases hrip with hrip | hrip
  all_goals
    xstep Hc
    have e1 := hgpr
    generalize hG2 : f .GPR = G2 at *
    have g2 : G2[4]! = sp - 32 := by rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
    xstep Hc with S3 (v := Gr[3]!)
    all_goals try (rw [g2])
    all_goals try mside
    have e2 := hgpr
    generalize hG3 : f .GPR = G3 at *
    have g3 : G3[4]! = sp - 24 := by
      rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g2]; bv_omega
    xstep Hc with S2 (v := Gr[5]!)
    all_goals try (rw [g3])
    all_goals try mside
    have e3 := hgpr
    generalize hG4 : f .GPR = G4 at *
    have g4 : G4[4]! = sp - 16 := by
      rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g3]; bv_omega
    xstep Hc with S1 (v := Gr[12]!)
    all_goals try (rw [g4])
    all_goals try mside
    have e4 := hgpr
    generalize hG5 : f .GPR = G5 at *
    have g5 : G5[4]! = sp - 8 := by
      rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g4]; bv_omega
    xstep Hc with S0 (v := Gr[13]!)
    all_goals try (rw [g5])
    all_goals try mside
    have e5 := hgpr
    generalize hG6 : f .GPR = G6 at *
    have g6 : G6[4]! = sp := by
      rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g5]; bv_omega
    xstep Hc with Hra (v := ra)
    all_goals try (rw [g6])
    all_goals try exact hdat.load8 hfit
    all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g6]
      · intro i hi
        simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rw [hgpr]
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e5, e4, e3, e2, e1,
            h14, h15]
    ihave S0 := ptsN_of_bytes $$ S0
    ihave S0 := slots_of_ptsN $$ S0
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S1 := slots_of_ptsN $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    ihave S2 := slots_of_ptsN $$ S2
    ihave S3 := ptsN_of_bytes $$ S3
    ihave S3 := slots_of_ptsN $$ S3
    iapply K $$ %f %hret S3 S2 S1 S0 Hra

/-- The bytes `call_helper(j, h)` appends. -/
def xchB (h : Nat) : List Byte := SafeJIT.X86.Jit.emitB 0 0 0xff 2 true 13 ((h : Int) * 8)

theorem xgch_bytes_d8 {h : Nat} (hh : h < 16) :
    xchB h =
      [0x41#8, 0xff#8, 0x55#8, BitVec.ofNat 8 (8 * h)] := by
  have hm : SafeJIT.X86.Jit.modOf 13 ((h : Int) * 8) = 1 := by
    unfold SafeJIT.X86.Jit.modOf; simp [SafeJIT.X86.Jit.RBP]; omega
  simp only [xchB, SafeJIT.X86.Jit.emitB, SafeJIT.X86.Jit.memB, hm]
  simp [SafeJIT.X86.Jit.rexOf, SafeJIT.X86.Jit.RSP]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem xgch_bytes_d32 {h : Nat} (h16 : 16 ≤ h) (hh : h < 2 ^ 16) :
    xchB h =
      [0x41#8, 0xff#8, 0x95#8] ++ xchD h 0 4 := by
  have hm : SafeJIT.X86.Jit.modOf 13 ((h : Int) * 8) = 2 := by
    unfold SafeJIT.X86.Jit.modOf; simp [SafeJIT.X86.Jit.RBP]; omega
  simp only [xchB, SafeJIT.X86.Jit.emitB, SafeJIT.X86.Jit.memB, hm]
  simp [SafeJIT.X86.Jit.rexOf, SafeJIT.X86.Jit.RSP, SafeJIT.X86.Jit.le32, xchD, xchY]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp <;> omega

theorem xch_jbe {h : Nat} (hh : h < 2 ^ 16) :
    (BitVec.ofBool ((BitVec.ofNat 32 (8 * h + 128)).usubOverflow 255#32) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 (8 * h + 128) - 255#32 == 0) = 1#1) ↔ h < 16 := by
  have hm : (8 * h + 128) % 2 ^ 32 = 8 * h + 128 := Nat.mod_eq_of_lt (by omega)
  have hb : ∀ b : Bool, BitVec.ofBool b = 1#1 ↔ b = true := by decide
  rw [hb, hb]
  simp only [BitVec.usubOverflow, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_ofNat, hm]
  constructor
  · rintro (h1 | h1)
    · simp at h1; omega
    · have := congrArg BitVec.toNat h1
      simp [BitVec.toNat_sub, hm] at this
      omega
  · intro h1; left; simp; omega

theorem xch_lea {x : BitVec 64} {h : Nat} (h6 : x.setWidth 32 = BitVec.ofNat 32 h) (hh : h < 2 ^ 16) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (x <<< 3#2 + 0#64)) = BitVec.ofNat 64 (8 * h) := by
  have := congrArg BitVec.toNat h6
  simp at this
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- The epilogue and the return, closing the generator's 24 slots. -/
theorem xgch_fin {f : Regs} {sp ra j : Addr} {dq : DFrac} {pm : Perm} {Gr : Vector (BitVec 64) 16}
    {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c015#64 ∨ f .RIP = 0x40c0a1#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40bf70#64 xgchCode -∗
      bytesQ (sp - 32) (.own 1) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesQ (sp - 24) (.own 1) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesQ (sp - 16) (.own 1) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesQ (sp - 8) (.own 1) rwPerm (bytesOf 8 Gr[13]!) -∗
      slots (sp - 40) 1 -∗ slots (sp - 40 - 152) 19 -∗ xjOs os -∗ xjBuf j bs -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ slots (sp - 40 - 152) 24 ∗ xjOs os ∗ xjBuf j bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc S3 S2 S1 S0 S40 Hs Hos HB Hr Hk
  iapply (xgch_end (E := E) (Φ := Φ) (Gr := Gr) hcfg hrip h4 h14 h15 hpm) $$ Hc S3 S2 S1 S0 Hr
  iintro %f' %hret T3 T2 T1 T0 Hr
  iapply Hk $$ %f' %hret [-Hr] Hr
  isplitr
  · ipureintro; trivial
  iframe Hos HB
  iapply (slots_split (a := sp - 40 - 152) (b := sp - 40) 19 5 (by bv_omega)).2
  iframe Hs
  iapply (slots_split (a := sp - 40) (b := sp - 32) 1 4 (by bv_omega)).2
  iframe S40
  iapply (slots_split (a := sp - 32) (b := sp - 24) 1 3 (by bv_omega)).2
  iframe T3
  iapply (slots_split (a := sp - 24) (b := sp - 16) 1 2 (by bv_omega)).2
  iframe T2
  iapply (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).2
  iframe T1 T0

set_option maxHeartbeats 64000000 in
spec_holds call_helper_spec := by
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40bf70#64 := hc.rip
  have h7 := hc.r7
  have hm : Jit.jexec (Jit.callHelper h) e.i s = ((), { s with buf := s.buf ++ xchB h }) := by
    rw [Jit.callHelper, Jit.CALL_M, Jit.jexec_emit]; rfl
  refine xgspecR_of_buf 24 (by omega) hm ?_ (Q' := fun f' => iprop(⌜noRes () f'⌝)) (fun _ => .rfl)
  intro hn8
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hn8 ⊢
  rw [show sp - BitVec.ofNat 64 (8 * 24) = sp - 40 - 152 by bv_omega]
  iintro %ra %dq %pm %hpm #HP Hs Hos HB - Hr Hk
  ihave #Hc := (gP_text.trans xgch_code) $$ HP
  ihave #HR := gP_ctx $$ HP
  ihave #HΦ := gP_phi $$ HP
  ihave ⟨Hs, Hf⟩ := (slots_split (a := sp - 40 - 152) (b := sp - 40) 19 5 (by bv_omega)).1 $$ Hs
  ihave ⟨S40, Hf⟩ := (slots_split (a := sp - 40) (b := sp - 32) 1 4 (by bv_omega)).1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w0, P0⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push r13; push r12; push rbp
  rw [ptsN_eq_bytes 8 (sp - 8) w0]
  xstep Hc with P0 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) w1, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 24) w2, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [hsp])
  all_goals try mside
  -- lea 0(,rsi,8),ebp
  xstep Hc
  rw [xch_lea h6 hh] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 32) w3, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [hsp])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [show sp - 8 - 8 = sp - 16 by bv_omega, show sp - 16 - 8 = sp - 24 by bv_omega,
    show sp - 24 - 8 = sp - 32 by bv_omega]
  have f4 : (f .GPR)[4]! = sp - 40 := by xreg; rw [hsp]; bv_omega
  have f3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have f7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have f5 : (f .GPR)[5]! = BitVec.ofNat 64 (8 * h) := by xreg
  have f14 : (f .GPR)[14]! = Gr[14]! := by xreg
  have f15 : (f .GPR)[15]! = Gr[15]! := by xreg
  clear hgpr
  iapply (xgch_sA (Gr := f .GPR) (pm := e.pm) (bs := s.buf) hcfg hrip f4 f3 f7 (fun _ _ => rfl) (by omega))
    $$ Hc HR HΦ Hs Hos HB
  iintro %f1 %⟨hc1, hr1, h41, hk1⟩ Hs Hos HB
  iapply (xgch_sB (Gr := f .GPR) (pm := e.pm) hc1 hr1 h41 f3 hk1 (by simp; omega)) $$ Hc HR HΦ Hs Hos HB
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ Hs Hos HB
  have hr2' : f2 .RIP = 0x40bfba#64 := hr2
  have q5 : (f2 .GPR)[5]! = BitVec.ofNat 64 (8 * h) := by rw [hk2 5 (by decide), f5]
  clear hr1 hr2 hk1 hc1 h41
  unfold xgpK at hk2
  generalize hG2 : f2 .GPR = G2 at *
  -- lea 0x80(rbp),eax; cmp $0xff,eax; jbe
  xstep Hc
  have g0 : gpr32 f2 0 = BitVec.ofNat 32 (8 * h + 128) := by
    simp only [gpr32]; xreg; rw [q5]; apply BitVec.eq_of_toNat_eq; simp; try omega
  have g0' : gpr32 f2 Functions.RAX = BitVec.ofNat 32 (8 * h + 128) := g0
  xstep Hc
  rw [g0'] at hzf hcf
  xstep Hc
  have r4 : (f2 .GPR)[4]! = sp - 40 := by xreg; exact h42
  have hk : xgpK (f .GPR) f2 := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; apply hk2; decide)
  clear hgpr g0
  split at hrip
  · rename_i hcd
    have h16 : h < 16 := (xch_jbe hh).1 hcd
    iapply (xgch_sD (Gr := f .GPR) (pm := e.pm) hcfg hrip r4 f3 hk (by simp; omega)) $$ Hc HR HΦ Hs Hos HB
    iintro %g3 %⟨hc3, hr3, h43, hk3⟩ Hs Hos HB
    iapply (xgch_sE (Gr := g3 .GPR) (pm := e.pm) (y := BitVec.ofNat 8 (8 * h)) hc3 hr3 h43
      (by rw [hk3 3 (by decide) (by decide) (by decide), f3]) (fun _ _ => rfl) (by simp; omega)
      (by rw [hk3 5 (by decide) (by decide) (by decide), f5]; apply BitVec.eq_of_toNat_eq; simp; try omega))
      $$ Hc HR HΦ Hs Hos HB
    iintro %g4 %⟨hc4, hr4, h44, hk4⟩ Hs Hos HB
    rw [show s.buf ++ [65#8] ++ [255#8] ++ [0x55#8] ++ [BitVec.ofNat 8 (8 * h)] = s.buf ++ xchB h by
      rw [xgch_bytes_d8 h16]; simp]
    iapply (xgch_fin (Gr := Gr) hc4 (Or.inr hr4) h44
      (by rw [hk4 14 (by decide), hk3 14 (by decide) (by decide) (by decide), f14])
      (by rw [hk4 15 (by decide), hk3 15 (by decide) (by decide) (by decide), f15]) hpm)
      $$ Hc P3 P2 P1 P0 S40 Hs Hos HB Hr Hk
  · rename_i hcd
    have h16 : 16 ≤ h := Nat.le_of_not_lt fun h' => hcd ((xch_jbe hh).2 h')
    iapply (xgch_sC (Gr := f .GPR) (pm := e.pm) hcfg hrip r4 f3 hk (by simp; omega)) $$ Hc HR HΦ Hs Hos HB
    iintro %g3 %⟨hcfg, hrip, h43, hk3⟩ Hs Hos HB
    -- xor r12d,r12d
    xstep Hc
    iapply (xgch_loop (pm := e.pm) (s := sp - 40) (j := e.j) hh 4 0 (g3 .GPR) g3
      (s.buf ++ [65#8] ++ [255#8] ++ [0x95#8]) rfl (by decide) hcfg hrip (by xreg; exact h43)
      (by xreg; rw [hk3 3 (by decide) (by decide) (by decide), f3]) (fun _ _ _ => rfl)
      (by xreg; try simp) (by xreg; rw [hk3 5 (by decide) (by decide) (by decide), f5]) (by simp; omega))
      $$ Hc HR HΦ Hs Hos HB
    iintro %g4 %⟨hc4, hr4, h44, hk4⟩ Hs Hos HB
    rw [show s.buf ++ [65#8] ++ [255#8] ++ [0x95#8] ++ xchD h 0 4 = s.buf ++ xchB h by
      rw [xgch_bytes_d32 h16 hh]; simp]
    iapply (xgch_fin (Gr := Gr) hc4 (Or.inl hr4) h44
      (by rw [hk4 14 (by decide) (by decide) (by decide)]; xreg; rw [hk3 14 (by decide) (by decide) (by decide), f14])
      (by rw [hk4 15 (by decide) (by decide) (by decide)]; xreg; rw [hk3 15 (by decide) (by decide) (by decide), f15])
      hpm) $$ Hc P3 P2 P1 P0 S40 Hs Hos HB Hr Hk

end SafeJIT.X86.Sep
